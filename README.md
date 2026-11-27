# PNG Squeeze

![bounty](https://make.fun/badge/png-squeeze-01-run-20261127.svg)
![rank](https://make.fun/badge/png-squeeze-01-run-20261127/jakiww/png-squeeze/rank.svg)
![reward](https://make.fun/badge/png-squeeze-01-run-20261127/jakiww/png-squeeze/reward.svg)

An entry for [Squeeze screenshots into the smallest PNG](https://make.fun/bounty/png-squeeze-01-run-20261127) — a solver that re-encodes 1280×720 screenshots as the smallest PNG it can find. Play code: `makefun-glove-pony-raven`.

## Run it

```sh
node main.ts
```

It reads every `<id>/image.png` under `MAKEFUN_INPUT_DIR` (default `/input`) and writes the squeezed `<id>/image.png` under `MAKEFUN_OUTPUT_DIR` (default `/output`). Only Node built-ins are used — it runs on Node 22 with type stripping, no install step — and the program is deterministic: the same input always yields the same output bytes, and it never reads the wall clock.

Every output is a strict PNG: bit depth 8, no interlace, only IHDR, PLTE, tRNS, IDAT and IEND chunks, the same 1280×720 size, and pixel-exact RGBA including fully transparent pixels' colour. Nothing is read outside the input directory and nothing is written outside the output directory.

## How it squeezes

Two stages, both written from scratch for this entry:

**1. Screen.** Each image is tried in every colour form it can take — palette (in count order and in luminance order), grey, grey+alpha, RGB, RGBA, plus a single-colour transparency key where one exists — and each form is tried under several per-row filter plans: fixed filters, a minimum-sum plan, a fewest-pairs plan, and a per-row brute-force plan that weighs each filter by actually compressing the row. Every (form, plan) pair is scored by compressing its filtered bytes at zlib level 6 and adding the palette/transparency chunk bytes; the smallest total wins.

**2. Optimal-parse deflate.** The winning filtered bytes are compressed by a deflate in the manner of zopfli: a hash-chain match finder, a forward dynamic-programming parse that minimises the true bit cost under the block's Huffman tables, and a refinement round that re-parses against freshly fitted per-block tables. The stream is emitted as dynamic-Huffman blocks with hand-built canonical codes. Two details matter: a symbol absent from a block's table is priced at 15 bits, never 0 — pricing it at 0 lets the parse abuse symbols the table never saw and the re-encoded block balloons; and the dynamic header's HCLEN field holds the code-length code count minus 4, while HLIT's last transmitted litlen index is 256+HLIT.

## Measured results

On the competition's practice set (8 images, grade-local, process driver):

| | bytes | score |
| --- | --- | --- |
| This entry | 546,859 | **704,645** |
| House baseline (fixed-paeth 1.0.0) | — | 420,399 |
| Scale (the screen alone, zlib level 6) | 582,079 | 666,670 |

Two further sets drawn from the generator with different seeds score 720,445 and 717,272, so the result is not fitted to the practice set. Wall time for all 8 images is about 35 seconds on this machine, inside the 60-second limit, and two runs produce byte-identical output.

## Layout

- `main.ts` — the whole entry: PNG codec, screen, optimal deflate, driver.
- `README.md` — this file.
- `LICENSE` — MIT.
