// squeeze.ts — a PNG squeezer for the make.fun "Squeeze screenshots into the
// smallest PNG" solver bounty.
//
// The program reads every <id>/image.png under MAKEFUN_INPUT_DIR (default
// /input), re-encodes each 1280x720 screenshot as the smallest PNG it can
// find, and writes <id>/image.png under MAKEFUN_OUTPUT_DIR (default
// /output). It is deterministic: the same input always yields the same
// output bytes, and it never reads the wall clock.
//
// How it squeezes, in two stages:
//
//   1. SCREEN. The image is tried in every colour form it can take —
//      palette (two entry orders), grey, grey+alpha, RGB, RGBA, plus a
//      single-colour transparency key where one exists — and each form is
//      tried under several per-row filter plans (fixed filters, a
//      minimum-sum plan, a fewest-pairs plan, and a per-row brute-force
//      plan that weighs each filter by actually compressing the row).
//      Every (form, plan) pair is scored by compressing its filtered
//      bytes at zlib level 6 and adding the palette/transparency chunk
//      bytes; the smallest total wins.
//
//   2. DEFLATE. The winning filtered bytes are compressed by a
//      zopfli-style optimal parse: a sublen match finder (best distance
//      per length, segment ends), a forward dynamic-programming parse
//      that minimises the true bit cost under the block's Huffman
//      tables, a cheap greedy first parse to fit the tables, then one
//      refinement parse against freshly fitted tables. Chain length
//      adapts to the filtered size (768 short / 384 long) to stay
//      inside the 60 s wall. The stream is emitted as dynamic-Huffman
//      blocks with hand-built canonical codes.
//
// Only Node built-ins are used. No file outside /input and /output is
// touched, and nothing is read after the run starts except the inputs.

import { readdirSync, readFileSync, writeFileSync, mkdirSync, existsSync, statSync } from 'node:fs';
import { join } from 'node:path';
import { inflateSync, deflateSync } from 'node:zlib';

// ---------------------------------------------------------------------------
// PNG codec: the only chunks the checker accepts are IHDR, PLTE, tRNS,
// IDAT and IEND, bit depth 8, no interlace. The decoder below reads exactly
// those; the encoder below writes exactly those.
// ---------------------------------------------------------------------------

const PNG_SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = (() => {
  const table = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) !== 0 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c;
  }
  return table;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function chunkBytes(type, data) {
  const out = new Uint8Array(12 + data.length);
  const view = new DataView(out.buffer);
  view.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  view.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}

function pngFile(chunks) {
  let size = PNG_SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  out.set(PNG_SIGNATURE, 0);
  let at = PNG_SIGNATURE.length;
  for (const [type, data] of chunks) {
    out.set(chunkBytes(type, data), at);
    at += 12 + data.length;
  }
  return out;
}

function ihdrData(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// The Paeth predictor behind PNG filter 4.
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Reverse one filtered row into `out`. `cur` is the filtered row, `prev`
// the reconstructed row above (or null for the first row).
function unfilterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] + (i >= bpp ? out[i - bpp] : 0)) & 0xff;
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] + (prev === null ? 0 : prev[i])) & 0xff;
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      out[i] = (cur[i] + ((a + b) >> 1)) & 0xff;
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? out[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = (cur[i] + paeth(a, b, c)) & 0xff;
    }
  }
}

// Decode a PNG file into { width, height, rgba }. Only bit depth 8,
// non-interlaced files with colour types 0, 2, 3, 4 and 6 are accepted.
function decodePng(bytes) {
  for (let i = 0; i < 8; i++) {
    if (bytes[i] !== PNG_SIGNATURE[i]) throw new Error('bad PNG signature');
  }
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = 0;
  let palette = null;
  let trns = null;
  const idat = [];
  while (at + 8 <= bytes.length) {
    const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      const v = new DataView(data.buffer, data.byteOffset, data.byteLength);
      width = v.getUint32(0);
      height = v.getUint32(4);
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported PNG: depth/interlace');
      colourType = data[9];
      if (!(colourType in CHANNELS)) throw new Error('unsupported colour type ' + colourType);
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    } else {
      throw new Error('unsupported chunk ' + type);
    }
    at += 12 + len;
  }
  const total = idat.reduce((s, d) => s + d.length, 0);
  const stream = new Uint8Array(total);
  let off = 0;
  for (const d of idat) { stream.set(d, off); off += d.length; }
  const raw = inflateSync(stream);
  const ch = CHANNELS[colourType];
  const stride = width * ch;
  if (raw.length !== height * (stride + 1)) throw new Error('bad IDAT length');
  const samples = new Uint8Array(height * stride);
  let prev = null;
  for (let y = 0; y < height; y++) {
    const rowAt = y * (stride + 1);
    const type = raw[rowAt];
    if (type > 4) throw new Error('bad filter ' + type);
    const cur = raw.subarray(rowAt + 1, rowAt + 1 + stride);
    const out = samples.subarray(y * stride, (y + 1) * stride);
    unfilterRow(type, cur, prev, ch, out);
    prev = out;
  }
  // Expand whatever the file held into RGBA.
  const rgba = new Uint8Array(width * height * 4);
  for (let i = 0, s = 0, d = 0; i < width * height; i++, s += ch, d += 4) {
    if (colourType === 0) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
      rgba[d + 3] = trns && g === trns[1] ? 0 : 255;
    } else if (colourType === 2) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = trns && samples[s] === trns[1] && samples[s + 1] === trns[3] && samples[s + 2] === trns[5] ? 0 : 255;
    } else if (colourType === 3) {
      const idx = samples[s];
      if (palette === null || idx * 3 + 2 >= palette.length) throw new Error('bad palette index');
      rgba[d] = palette[idx * 3]; rgba[d + 1] = palette[idx * 3 + 1]; rgba[d + 2] = palette[idx * 3 + 2];
      rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
    } else if (colourType === 4) {
      const g = samples[s];
      rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1];
    } else {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = samples[s + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Screen: pick the colour form and the per-row filter plan whose filtered
// bytes compress smallest at zlib level 6 (plus the palette/transparency
// chunk bytes the form needs). The winner's filtered bytes are what the
// optimal deflate in stage 2 compresses.
// ---------------------------------------------------------------------------

// Forward-filter one row: `cur` is the row's samples, `prev` the row above
// (or null), `bpp` the bytes per pixel of the form.
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 0xff;
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (prev === null ? 0 : prev[i])) & 0xff;
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = (cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1)) & 0xff;
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = (cur[i] - paeth(a, b, c)) & 0xff;
    }
  }
}

// Sum of a filtered row's bytes read as signed values, absolute. The
// minimum-sum plan picks the filter with the smallest such sum per row.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// Read the image's pixels as 32-bit words (little-endian RGBA words).
function wordsOf(rgba) {
  const n = rgba.length >>> 2;
  if (rgba.byteOffset % 4 === 0) return new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  return new Uint32Array(rgba.slice().buffer);
}

// What the screen needs to know about an image: whether every pixel is
// opaque, whether every pixel is grey, and — when there are at most 256
// distinct colours — the colours themselves with their counts.
function analyseImage(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else {
        counts.set(c, k + 1);
      }
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}

// The one fully-transparent colour value (grey sample or RGB triple) the
// image may mark with a tRNS key instead of carrying an alpha channel:
// every non-opaque pixel is exactly that value at alpha 0, and no opaque
// pixel shares the value. Null when there is no such value.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in a channel colour type (0, 2, 4 or 6).
function samplesOf(rgba, colourType) {
  const n = rgba.length >>> 2;
  if (colourType === 6) return rgba;
  const ch = colourType === 0 ? 1 : colourType === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (colourType === 0) {
      out[s] = rgba[d];
    } else if (colourType === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// Order a palette's entries: transparent entries first (by alpha, most
// transparent first), then either by how often the colour occurs (count
// order) or by brightness (luminance order). Transparent-first keeps the
// tRNS chunk short; count order keeps the commonest indices small.
function orderPalette(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

// Build a palette form: its PLTE bytes, its tRNS bytes (null when every
// entry is opaque) and the per-pixel palette indices.
function paletteForm(rgba, colours, order) {
  const entries = orderPalette(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// How many distinct neighbouring-byte pairs a filtered row holds. The
// fewest-pairs plan picks the filter with the smallest such count per row.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

const SCREEN_ZLIB = { level: 6, memLevel: 8 };
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// Filter every row of `samples` by `choice` into `raw`: a fixed filter
// type (0-4) for all rows, or a per-row plan — 'minsum' (smallest signed
// sum), 'pairs' (fewest distinct byte pairs) or 'brute' (smallest level-4
// deflate of the row, with the previous 32 KiB of filtered data as its
// dictionary). Ties keep the lower filter type.
function filterImage(samples, width, height, bpp, choice, raw) {
  const stride = width * bpp;
  if (raw === undefined) raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') {
        cost = signedSum(trial[t].subarray(1));
      } else if (choice === 'pairs') {
        cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      } else {
        cost = deflateSync(trial[t], before.length === 0
          ? { level: BRUTE_LEVEL, memLevel: 9 }
          : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// The filter plans each kind of form is screened with.
const PLANS = {
  paletteCount: [0],
  paletteLuminance: [0, 'minsum', 'brute'],
  channels: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
};

// Every colour form an image can take: palette forms when it has at most
// 256 colours (count order, then luminance order), and a channel form
// otherwise — grey when every pixel is grey, RGB/RGBA otherwise, with a
// tRNS key when one exists. A non-grey image with a palette stops at the
// palette forms: the channel form cannot beat a palette there.
function formsOfImage(rgba) {
  const { opaque, grey, colours } = analyseImage(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, plans] of [['count', PLANS.paletteCount], ['luminance', PLANS.paletteLuminance]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, plans });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let colourType;
  let trns = null;
  if (grey) {
    colourType = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    colourType = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[colourType];
  forms.push({ colourType, bpp, samples: samplesOf(rgba, colourType), plte: null, trns, plans: PLANS.channels });
  return forms;
}

// Bytes a form's PLTE and tRNS chunks add to its file (12 bytes of length,
// type and CRC around each chunk's data).
function extraChunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// Screen an image: try every form under every one of its plans, score each
// by its level-6 zlib bytes plus its palette/transparency chunk bytes, and
// keep the smallest (the first on a tie). Returns the winning form and its
// filtered bytes.
function screenImage(rgba, width, height) {
  let best = null;
  let spare = null;
  for (const form of formsOfImage(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = extraChunkBytes(form);
    for (const plan of form.plans) {
      const data = filterImage(form.samples, width, height, form.bpp, plan,
        spare !== null && spare.length === size ? spare : undefined);
      spare = null;
      const zlib = deflateSync(data, SCREEN_ZLIB);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, plan, data, bytes };
      } else {
        spare = data;
      }
    }
  }
  return best;
}

// ---------------------------------------------------------------------------
// Optimal-parse deflate, in the manner of zopfli.
//
// A hash chain finds candidate matches; a forward dynamic program picks
// the cheapest token sequence under the block's Huffman costs; the parse
// is then re-run against freshly fitted per-block tables. The result is
// emitted as dynamic-Huffman blocks with hand-built canonical codes.
//
// Two details that are easy to get wrong and cost real bytes or a broken
// stream, both learned the hard way while testing this code:
//   - A symbol absent from a block's table is NOT free. Pricing it at 0
//     lets the parse abuse symbols the table never saw, and the block
//     re-encoded from that parse balloons. Absent symbols cost 15 bits.
//   - The dynamic header's HCLEN field holds (number of code-length
//     codes - 4), and HLIT's last transmitted litlen index is 256+HLIT —
//     both are off-by-one traps that produce a stream inflate rejects.
// ---------------------------------------------------------------------------

// DEFLATE length codes: base length and extra bits per symbol 257..285.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// DEFLATE distance codes: base distance and extra bits per symbol 0..29.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymOf(len) {
  let lo = 0;
  let hi = LEN_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return 257 + lo;
}

function distSymOf(dist) {
  let lo = 0;
  let hi = DIST_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

// The length codes worth trying as parse steps: every code's base length.
// Any optimal parse can be moved to one of these (or to the longest match
// itself) without changing its cost, so trying only these is enough.
const TRIAL_LENS = LEN_BASE.slice();

// Costs under the fixed Huffman tables, in sixteenths of a bit.
function fixedCosts() {
  const litCost = new Int32Array(288);
  for (let s = 0; s < 288; s++) litCost[s] = (s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8) * 16;
  const lenCost = new Int32Array(259);
  for (let L = 3; L <= 258; L++) {
    const sym = lenSymOf(L);
    lenCost[L] = ((sym < 280 ? 7 : 8) + LEN_EXTRA[sym - 257]) * 16;
  }
  const distCost = new Int32Array(32769);
  for (let d = 1; d <= 32768; d++) distCost[d] = (5 + DIST_EXTRA[distSymOf(d)]) * 16;
  return { litCost, lenCost, distCost };
}

// Costs under a block's fitted Huffman tables, in sixteenths of a bit.
// A symbol the table never saw costs 15 bits: it is rare by definition,
// so the rebuilt table would give it a long code.
function dynamicCosts(litLen, distLen) {
  const litCost = new Int32Array(288);
  for (let s = 0; s < 288; s++) litCost[s] = (litLen[s] || 15) * 16;
  const lenCost = new Int32Array(259);
  for (let L = 3; L <= 258; L++) {
    const sym = lenSymOf(L);
    lenCost[L] = ((litLen[sym] || 15) + LEN_EXTRA[sym - 257]) * 16;
  }
  const distCost = new Int32Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const ds = distSymOf(d);
    distCost[d] = ((distLen[ds] || 15) + DIST_EXTRA[ds]) * 16;
  }
  return { litCost, lenCost, distCost };
}

// Huffman code lengths from symbol frequencies, capped at `maxBits`.
// Builds the optimal tree with a binary heap, caps any depth over the
// limit, then repairs the Kraft sum to exactly 2^maxBits by moving single
// leaves up or down one depth at a time (always the largest step that
// does not overshoot). Returns null when no complete code exists.
function huffLengths(freq, maxBits) {
  const n = freq.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return len;
  if (syms.length === 1) {
    len[syms[0]] = 1;
    return len;
  }
  const heap = syms.map((s) => ({ f: freq[s], sym: s, left: null, right: null }));
  const cmp = (a, b) => a.f - b.f || a.sym - b.sym;
  const swap = (i, j) => {
    const t = heap[i];
    heap[i] = heap[j];
    heap[j] = t;
  };
  const down = (i) => {
    for (;;) {
      const l = 2 * i + 1;
      const r = l + 1;
      let m = i;
      if (l < heap.length && cmp(heap[l], heap[m]) < 0) m = l;
      if (r < heap.length && cmp(heap[r], heap[m]) < 0) m = r;
      if (m === i) break;
      swap(i, m);
      i = m;
    }
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) down(i);
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      down(0);
    }
    return top;
  };
  const push = (node) => {
    heap.push(node);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (cmp(heap[i], heap[p]) < 0) {
        swap(i, p);
        i = p;
      } else break;
    }
  };
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    push({ f: a.f + b.f, sym: -1, left: a, right: b });
  }
  const depth = new Int32Array(n);
  const walk = (node, d) => {
    if (node.sym >= 0) {
      depth[node.sym] = d;
      return;
    }
    walk(node.left, d + 1);
    walk(node.right, d + 1);
  };
  walk(heap[0], 0);
  for (let i = 0; i < n; i++) if (depth[i] > maxBits) depth[i] = maxBits;
  const K = 1 << maxBits;
  const kraft = () => {
    let s = 0;
    for (let i = 0; i < n; i++) if (depth[i] > 0) s += 1 << (maxBits - depth[i]);
    return s;
  };
  let s = kraft();
  let guard = 0;
  while (s !== K && guard++ < 100000) {
    if (s > K) {
      // Shrink the sum: deepen a leaf below the limit. Deepening a leaf
      // at depth d removes 2^(maxBits-d-1) from the sum.
      const excess = s - K;
      let best = -1;
      let bestStep = 0;
      for (let i = 0; i < n; i++) {
        if (depth[i] > 0 && depth[i] < maxBits) {
          const step = 1 << (maxBits - depth[i] - 1);
          if (step <= excess && step > bestStep) {
            best = i;
            bestStep = step;
          }
        }
      }
      if (best < 0) {
        for (let i = 0; i < n; i++) {
          if (depth[i] > 0 && depth[i] < maxBits) {
            const step = 1 << (maxBits - depth[i] - 1);
            if (best < 0 || step < bestStep) {
              best = i;
              bestStep = step;
            }
          }
        }
      }
      if (best < 0) return null;
      depth[best]++;
      s -= bestStep;
    } else {
      // Grow the sum: shorten a leaf above depth 1. Shortening a leaf
      // at depth d adds 2^(maxBits-d) to the sum.
      const deficit = K - s;
      let best = -1;
      let bestStep = 0;
      for (let i = 0; i < n; i++) {
        if (depth[i] > 1) {
          const step = 1 << (maxBits - depth[i]);
          if (step <= deficit && step > bestStep) {
            best = i;
            bestStep = step;
          }
        }
      }
      if (best < 0) {
        for (let i = 0; i < n; i++) {
          if (depth[i] > 1) {
            const step = 1 << (maxBits - depth[i]);
            if (best < 0 || step < bestStep) {
              best = i;
              bestStep = step;
            }
          }
        }
      }
      if (best < 0) return null;
      depth[best]--;
      s += bestStep;
    }
  }
  if (kraft() !== K) return null;
  for (let i = 0; i < n; i++) len[i] = depth[i];
  return len;
}

// Canonical Huffman codes for a length table: codes of equal length are
// assigned in symbol order, and shorter codes sort before longer ones.
function huffCodes(len) {
  const n = len.length;
  const codes = new Uint32Array(n);
  const blCount = new Int32Array(16);
  for (let i = 0; i < n; i++) if (len[i] > 0) blCount[len[i]]++;
  const next = new Int32Array(16);
  let code = 0;
  for (let b = 1; b < 16; b++) {
    code = (code + blCount[b - 1]) << 1;
    next[b] = code;
  }
  for (let i = 0; i < n; i++) if (len[i] > 0) codes[i] = next[len[i]]++;
  return codes;
}

function revBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

// A least-significant-bit-first writer. Plain values go in low bit first;
// Huffman codes go in most-significant bit first, which is the same as
// writing the bit-reversed code low bit first.
class BitWriter {
  constructor(cap) {
    this.buf = new Uint8Array(cap);
    this.pos = 0;
    this.bit = 0;
    this.acc = 0;
  }
  writeBits(value, count) {
    this.acc |= (value & (count === 32 ? 0xffffffff : (1 << count) - 1)) << this.bit;
    this.bit += count;
    while (this.bit >= 8) {
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc >>>= 8;
      this.bit -= 8;
    }
  }
  writeCode(code, len) {
    this.writeBits(revBits(code, len), len);
  }
  align() {
    if (this.bit > 0) {
      this.buf[this.pos++] = this.acc & 0xff;
      this.acc = 0;
      this.bit = 0;
    }
  }
  bytes() {
    return this.buf.subarray(0, this.pos);
  }
}

// A 3-byte rolling hash into 15 bits, and the hash chains the match
// finder walks: head[h] is the newest position with hash h, prev[i] the
// previous one.
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;

function hash3(d, i) {
  return ((((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) * 2654435761) >>> (32 - HASH_BITS)) & (HASH_SIZE - 1);
}

function tokenPos(tokLen) {
  const pos = new Int32Array(tokLen.length + 1);
  let p = 0;
  for (let t = 0; t < tokLen.length; t++) {
    pos[t] = p;
    p += tokLen[t] === 0 ? 1 : tokLen[t];
  }
  pos[tokLen.length] = p;
  return pos;
}

// Literal/length and distance frequencies of tokens [from, to). The
// end-of-block symbol is always counted once.
function tokenFreq(tokLen, tokVal, from, to) {
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(30);
  for (let t = from; t < to; t++) {
    if (tokLen[t] === 0) {
      litFreq[tokVal[t]]++;
    } else {
      litFreq[lenSymOf(tokLen[t])]++;
      distFreq[distSymOf(tokVal[t])]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}

// Emit one block's tokens as a dynamic-Huffman block (or a fixed-Huffman
// block when no complete dynamic table exists). The code-length code's
// lengths are run-length coded with symbols 16 (repeat previous 3-6),
// 17 (repeat zero 3-10) and 18 (repeat zero 11-138).
function emitBlock(bw, tokLen, tokVal, from, to, isLast) {
  const { litFreq, distFreq } = tokenFreq(tokLen, tokVal, from, to);
  if (distFreq.every((v) => v === 0)) distFreq[0] = 1;
  let litLen = huffLengths(litFreq, 15);
  let distLen = huffLengths(distFreq, 15);
  let useFixed = litLen === null || distLen === null;
  let litCodes;
  let distCodes;
  let hlit = 0;
  let hdist = 0;
  let seq = null;
  let clLen = null;
  let clCode = null;
  if (!useFixed) {
    // HLIT is the litlen count minus 257; the last transmitted litlen
    // index is 256+HLIT, so trim on that index.
    hlit = 29;
    while (hlit > 0 && litLen[256 + hlit] === 0) hlit--;
    hdist = 29;
    while (hdist > 0 && distLen[hdist] === 0) hdist--;
    const nLit = 257 + hlit;
    const nDist = hdist + 1;
    const all = new Uint8Array(nLit + nDist);
    for (let i = 0; i < nLit; i++) all[i] = litLen[i];
    for (let i = 0; i < nDist; i++) all[nLit + i] = distLen[i];
    seq = [];
    let i = 0;
    while (i < all.length) {
      const v = all[i];
      let run = 1;
      while (i + run < all.length && all[i + run] === v) run++;
      if (v === 0) {
        let r = run;
        while (r >= 11) {
          const take = Math.min(r, 138);
          seq.push([18, take]);
          r -= take;
        }
        if (r >= 3) {
          seq.push([17, r]);
          r = 0;
        }
        for (let k = 0; k < r; k++) seq.push([0, 1]);
      } else {
        seq.push([v, 1]);
        let r = run - 1;
        while (r >= 3) {
          const take = Math.min(r, 6);
          seq.push([16, take]);
          r -= take;
        }
        for (let k = 0; k < r; k++) seq.push([v, 1]);
      }
      i += run;
    }
    const clFreq = new Int32Array(19);
    for (const [s] of seq) clFreq[s]++;
    clLen = huffLengths(clFreq, 7);
    let k = 0;
    if (clLen) for (let j = 0; j < 19; j++) if (clLen[j] > 0) k += 1 << (7 - clLen[j]);
    // The code-length code must be complete (Kraft 2^7) or inflate
    // rejects the block; fall back to fixed Huffman when it is not.
    if (!clLen || k !== 128) {
      useFixed = true;
    } else {
      clCode = huffCodes(clLen);
    }
  }
  if (!useFixed) {
    litCodes = huffCodes(litLen);
    distCodes = huffCodes(distLen);
  }
  bw.writeBits(isLast ? 1 : 0, 1);
  if (useFixed) {
    bw.writeBits(1, 2);
    const fLitLen = new Uint8Array(288);
    for (let s = 0; s < 288; s++) fLitLen[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
    const fDistLen = new Uint8Array(30).fill(5);
    litLen = fLitLen;
    distLen = fDistLen;
    litCodes = huffCodes(fLitLen);
    distCodes = huffCodes(fDistLen);
  } else {
    bw.writeBits(2, 2);
    const order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
    let hclen = 18;
    while (hclen > 3 && clLen[order[hclen]] === 0) hclen--;
    bw.writeBits(hlit, 5);
    bw.writeBits(hdist, 5);
    // HCLEN holds the code-length code count minus 4; hclen+1 codes are
    // written (order[0..hclen]), so the field is hclen - 3.
    bw.writeBits(hclen - 3, 4);
    for (let k = 0; k <= hclen; k++) bw.writeBits(clLen[order[k]], 3);
    for (const [s, rep] of seq) {
      bw.writeCode(clCode[s], clLen[s]);
      if (s === 16) bw.writeBits(rep - 3, 2);
      else if (s === 17) bw.writeBits(rep - 3, 3);
      else if (s === 18) bw.writeBits(rep - 11, 7);
    }
  }
  for (let t = from; t < to; t++) {
    if (tokLen[t] === 0) {
      bw.writeCode(litCodes[tokVal[t]], litLen[tokVal[t]]);
    } else {
      const L = tokLen[t];
      const D = tokVal[t];
      const ls = lenSymOf(L);
      bw.writeCode(litCodes[ls], litLen[ls]);
      const le = LEN_EXTRA[ls - 257];
      if (le > 0) bw.writeBits(L - LEN_BASE[ls - 257], le);
      const ds = distSymOf(D);
      bw.writeCode(distCodes[ds], distLen[ds]);
      const de = DIST_EXTRA[ds];
      if (de > 0) bw.writeBits(D - DIST_BASE[ds], de);
    }
  }
  bw.writeCode(litCodes[256], litLen[256]);
}

// 4-byte hash: chains only hold positions matching 4 bytes, so they are
// far shorter on textured data (length-3 matches are lost).
function hash4(d, i) {
  const h = (((d[i] * 31 + d[i + 1]) * 31 + d[i + 2]) * 31 + d[i + 3]) >>> 0;
  return ((h * 2654435761) >>> 17) & (HASH_SIZE - 1);
}

// same[i]: length of the run of identical bytes starting at i, capped at 2000.
function computeSame(data) {
  const n = data.length;
  const same = new Uint16Array(n + 1);
  let run = 0;
  for (let i = n - 1; i >= 0; i--) {
    if (i + 1 < n && data[i] === data[i + 1]) run++;
    else run = 1;
    same[i] = run > 2000 ? 2000 : run;
  }
  return same;
}

// Find the longest match at pos; fill sublen[j] (j = 3..length) with the
// smallest distance achieving a match of length >= j, and record in `ends`
// (reused scratch, returns count) the segment ends: the best lengths
// achieved during the walk. Within a segment the distance is constant, so
// besides the base lengths only the segment ends need trying.
// Chain reduction (zlib-style): once a good match is found, the remaining
// chain budget shrinks — a much longer match is the only thing still worth
// searching for, and it is usually found early in the chain.
function findMatch(data, n, pos, head, prev, same, maxChain, sublen, ends, hashFn, stallLimit = 0) {
  const maxLen = Math.min(258, n - pos);
  if (maxLen < 3) return { length: 0, nEnds: 0 };
  const h = hashFn(data, pos);
  let cand = head[h];
  let bestLen = 0;
  let nEnds = 0;
  let chain = 0;
  let sinceImprove = 0;
  const winStart = pos > 32768 ? pos - 32768 : 0;
  while (cand >= winStart && chain < maxChain) {
    chain++;
    const dist = pos - cand;
    if (bestLen > 0 && data[cand + bestLen] !== data[pos + bestLen]) {
      cand = prev[cand];
      if (bestLen >= 3) {
        sinceImprove++;
        if (stallLimit > 0 && sinceImprove >= stallLimit) break;
      }
      continue;
    }
    let l = 0;
    if (same[pos] > 2 && data[cand] === data[pos]) {
      l = Math.min(same[pos], same[cand], maxLen);
    }
    while (l < maxLen && data[cand + l] === data[pos + l]) l++;
    if (l > bestLen) {
      for (let j = bestLen + 1; j <= l; j++) sublen[j] = dist;
      ends[nEnds++] = l;
      bestLen = l;
      sinceImprove = 0;
      if (l >= maxLen) break;
    } else {
      sinceImprove++;
      if (stallLimit > 0 && bestLen >= 3 && sinceImprove >= stallLimit) break;
    }
    cand = prev[cand];
  }
  return { length: bestLen, nEnds };
}

const IS_BASE = new Uint8Array(259);
for (const L of TRIAL_LENS) IS_BASE[L] = 1;

// Forward DP. costAt(i) returns {litCost, lenCost, distCost} for position i.
// Returns {tokLen, tokVal, cost}.
function zParse(data, costAt, opts) {
  const n = data.length;
  const maxChain = opts.maxChain ?? 1024;
  const INF = 1 << 30;
  const dp = new Int32Array(n + 1);
  dp.fill(INF);
  dp[0] = 0;
  const prevPos = new Int32Array(n + 1);
  const prevLen = new Uint16Array(n + 1);
  const prevDist = new Int32Array(n + 1);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const same = opts.same ?? computeSame(data);
  const sublen = new Uint16Array(259);
  const ends = new Uint16Array(300);
  const shortcut = opts.shortcut ?? false;
  const hashWidth = opts.hashWidth ?? 3;
  const hashFn = hashWidth === 4 ? hash4 : hash3;
  // Cheapest possible match-token cost under the current tables, cached
  // per table object (tables change only at block boundaries). A trial
  // length L from i cannot improve dp[i+L] when dp[i+L] is already at or
  // below base + lenCost[L] + minDist, so those trials are skipped.
  let lastTable = null;
  let lastMinDist = 0;
  const minDistOf = (t) => {
    if (t === lastTable) return lastMinDist;
    lastTable = t;
    let m = Infinity;
    const dc = t.distCost;
    for (let d = 1; d < dc.length; d++) if (dc[d] < m) m = dc[d];
    lastMinDist = m;
    return m;
  };
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base !== INF) {
      // Deep inside a long run of one byte, the optimal encoding is
      // repeated (258, dist 1) tokens: jump 258 positions at a time,
      // inserting the skipped positions into the hash chains. Stops
      // while the run still has >600 bytes ahead, so run boundaries
      // keep full DP treatment.
      if (shortcut && same[i] > 600 && i >= 258 && same[i - 258] > 258 && i + 258 <= n) {
        const { lenCost, distCost } = costAt(i);
        const c = base + lenCost[258] + distCost[1];
        if (c < dp[i + 258]) {
          dp[i + 258] = c;
          prevPos[i + 258] = i;
          prevLen[i + 258] = 258;
          prevDist[i + 258] = 1;
        }
        for (let k = 0; k < 258; k++) {
          const p = i + k;
          if (p + hashWidth - 1 < n && !(p >= 1 && same[p - 1] >= hashWidth + 1)) {
            const h = hashFn(data, p);
            prev[p] = head[h];
            head[h] = p;
          }
        }
        i += 257;
        continue;
      }
      const table = costAt(i);
      const { litCost, lenCost, distCost } = table;
      const minDist = minDistOf(table);
      const cLit = base + litCost[data[i]];
      if (cLit < dp[i + 1]) {
        dp[i + 1] = cLit;
        prevPos[i + 1] = i;
        prevLen[i + 1] = 0;
      }
      if (i + 3 <= n) {
        const { length: mlen, nEnds } = findMatch(data, n, i, head, prev, same, maxChain, sublen, ends, hashFn, opts.stallLimit ?? 0);
        if (mlen >= 3) {
          let last = 0;
          for (let t = 0; t < TRIAL_LENS.length; t++) {
            const L = TRIAL_LENS[t];
            if (L > mlen) break;
            if (dp[i + L] <= base + lenCost[L] + minDist) continue;
            const d = sublen[L];
            if (d === 0) continue;
            const c = base + lenCost[L] + distCost[d];
            if (c < dp[i + L]) {
              dp[i + L] = c;
              prevPos[i + L] = i;
              prevLen[i + L] = L;
              prevDist[i + L] = d;
            }
            last = L;
          }
          if (mlen !== last) {
            if (dp[i + mlen] > base + lenCost[mlen] + minDist) {
              const d = sublen[mlen];
              if (d !== 0) {
                const c = base + lenCost[mlen] + distCost[d];
                if (c < dp[i + mlen]) {
                  dp[i + mlen] = c;
                  prevPos[i + mlen] = i;
                  prevLen[i + mlen] = mlen;
                  prevDist[i + mlen] = d;
                }
              }
            }
          }
          // Segment ends: lengths where the best distance changes. Within
          // a segment the distance is constant, so besides the base
          // lengths only the segment end can be optimal.
          for (let e = 0; e < nEnds; e++) {
            const L = ends[e];
            if (L >= mlen || IS_BASE[L]) continue;
            if (dp[i + L] <= base + lenCost[L] + minDist) continue;
            const d = sublen[L];
            if (d === 0) continue;
            const c = base + lenCost[L] + distCost[d];
            if (c < dp[i + L]) {
              dp[i + L] = c;
              prevPos[i + L] = i;
              prevLen[i + L] = L;
              prevDist[i + L] = d;
            }
          }
        }
      }
    }
    if (i + hashWidth - 1 < n) {
      const h = hashFn(data, i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  const tokLen = [];
  const tokVal = [];
  let p = n;
  while (p > 0) {
    const from = prevPos[p];
    const Lg = prevLen[p];
    if (Lg === 0) {
      tokLen.push(0);
      tokVal.push(data[from]);
    } else {
      tokLen.push(Lg);
      tokVal.push(prevDist[p]);
    }
    p = from;
  }
  tokLen.reverse();
  tokVal.reverse();
  return { tokLen, tokVal, cost: dp[n] };
}

function zDeflate(data, { maxChain = 1024, rounds = 1, blockBytes = 131072, firstChain = 64, shortcut = false, hashWidth = 3, greedyFirst = false, stallLimit = 0 } = {}) {
  const n = data.length;
  const same = computeSame(data);
  const fc = fixedCosts();
  let parse = greedyFirst
    ? greedyParse(data, fc, { maxChain: firstChain, same, hashWidth, stallLimit })
    : zParse(data, () => fc, { maxChain: firstChain, same, shortcut, hashWidth, stallLimit });
  const fitTables = (parse) => {
    const pos = tokenPos(parse.tokLen);
    const nBlocks = Math.max(1, Math.ceil(n / blockBytes));
    const shift = Math.round(Math.log2(blockBytes));
    const tables = [];
    for (let b = 0; b < nBlocks; b++) {
      const from = b * blockBytes;
      const to = Math.min(n, (b + 1) * blockBytes);
      let t0 = 0;
      while (t0 < parse.tokLen.length && pos[t0] < from) t0++;
      let t1 = t0;
      while (t1 < parse.tokLen.length && pos[t1] < to) t1++;
      const { litFreq, distFreq } = tokenFreq(parse.tokLen, parse.tokVal, t0, t1);
      if (distFreq.every((v) => v === 0)) distFreq[0] = 1;
      const ll = huffLengths(litFreq, 15) ?? (() => {
        const a = new Uint8Array(288);
        for (let s = 0; s < 288; s++) a[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
        return a;
      })();
      const dl = huffLengths(distFreq, 15) ?? new Uint8Array(30).fill(5);
      tables.push(dynamicCosts(ll, dl));
    }
    return { tables, nBlocks, shift };
  };
  let f = fitTables(parse);
  for (let r = 0; r < rounds; r++) {
    parse = zParse(data, (i) => f.tables[Math.min(f.nBlocks - 1, i >> f.shift)], { maxChain, same, shortcut, hashWidth });
    f = fitTables(parse);
  }
  const pos = tokenPos(parse.tokLen);
  const bw = new BitWriter(n + 65536);
  bw.writeBits(0x78, 8);
  bw.writeBits(0x9c, 8);
  for (let b = 0; b < f.nBlocks; b++) {
    const from = b * blockBytes;
    const to = Math.min(n, (b + 1) * blockBytes);
    let t0 = 0;
    while (t0 < parse.tokLen.length && pos[t0] < from) t0++;
    let t1 = t0;
    while (t1 < parse.tokLen.length && pos[t1] < to) t1++;
    emitBlock(bw, parse.tokLen, parse.tokVal, t0, t1, b === f.nBlocks - 1);
  }
  bw.align();
  const adler = adler32(data);
  bw.writeBits((adler >>> 24) & 0xff, 8);
  bw.writeBits((adler >>> 16) & 0xff, 8);
  bw.writeBits((adler >>> 8) & 0xff, 8);
  bw.writeBits(adler & 0xff, 8);
  return bw.bytes();
}

// Greedy LZ77 parse (zopfli-style first pass): at each position take the
// longest match when it beats literals under `costs`, else a literal.
// Only used to fit the first Huffman tables; much cheaper than a DP parse
// because positions inside a match are jumped over.
function greedyParse(data, costs, opts) {
  const n = data.length;
  const maxChain = opts.maxChain ?? 64;
  const same = opts.same ?? computeSame(data);
  const hashWidth = opts.hashWidth ?? 3;
  const hashFn = hashWidth === 4 ? hash4 : hash3;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const sublen = new Uint16Array(259);
  const ends = new Uint16Array(300);
  const tokLen = [];
  const tokVal = [];
  const { litCost, lenCost, distCost } = costs;
  let i = 0;
  const insert = (p) => {
    if (p + hashWidth - 1 < n) {
      const h = hashFn(data, p);
      prev[p] = head[h];
      head[h] = p;
    }
  };
  while (i < n) {
    let mlen = 0;
    let mdist = 0;
    if (i + 3 <= n) {
      const r = findMatch(data, n, i, head, prev, same, maxChain, sublen, ends, hashFn, opts.stallLimit ?? 0);
      mlen = r.length;
      mdist = mlen >= 3 ? sublen[mlen] : 0;
    }
    if (mlen >= 3) {
      let litSum = 0;
      for (let k = 0; k < mlen; k++) litSum += litCost[data[i + k]];
      if (lenCost[mlen] + distCost[mdist] < litSum) {
        tokLen.push(mlen);
        tokVal.push(mdist);
        for (let k = 0; k < mlen; k++) insert(i + k);
        i += mlen;
        continue;
      }
    }
    tokLen.push(0);
    tokVal.push(data[i]);
    insert(i);
    i++;
  }
  return { tokLen, tokVal };
}

// v2 deflate entry: zopfli-style optimal parse (sublen match finder +
// forward DP + one refinement round). Chain length adapts to the
// filtered size: long streams get a shorter chain to stay inside the
// 60 s wall; short streams get the full chain for max quality.
function optimalDeflate(data) {
  const maxChain = data.length > 2000000 ? 384 : 768;
  return zDeflate(data, { maxChain, rounds: 1, greedyFirst: true, stallLimit: 128 });
}

// ---------------------------------------------------------------------------
// Driver: squeeze one image, then every image under the input directory.
// ---------------------------------------------------------------------------

// Squeeze one decoded image into its smallest PNG bytes: screen it, then
// compress the winner's filtered bytes with the optimal deflate.
function squeezeImage(width, height, rgba) {
  const best = screenImage(rgba, width, height);
  const idat = optimalDeflate(best.data);
  const chunks = [['IHDR', ihdrData(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngFile(chunks);
}

function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const names = readdirSync(inDir).sort();
  for (const name of names) {
    const inPath = join(inDir, name, 'image.png');
    if (!existsSync(inPath)) continue;
    const stat = statSync(inPath);
    if (!stat.isFile()) continue;
    const { width, height, rgba } = decodePng(new Uint8Array(readFileSync(inPath)));
    const out = squeezeImage(width, height, rgba);
    const dir = join(outDir, name);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'image.png'), out);
  }
}

main();
