# Recall v2 · Round 57A

At main `e6d5d67`, **all ten Round 55–56 opening predecessor searches now return the correct ledger, at least one manuscript passage and a referee finding**. Only one original response included a passage. Seven of the ten replays use the labeled partial-topic fallback. These are source-coverage checks. A hit still needs a reading of its hypotheses.

## Usage evidence

I read the 25 manuscripts and examined command activity in the 25 hunts and 25 independent reviews (4,337 activity items). All 25 hunts invoked recall. I found no referee invocation. The 52X referee inspected the wrapper. A lowercase word search finds 18 manuscripts. Manual classification gives 19 tool mentions after adding capitalized mentions in 53X and 56W and excluding ordinary prose in 54S. The other prose-only uses were 53S and 54N.

| Round | Reports citing tool | Visible replies / empty | Examples from the hunts |
|---|---:|---:|---|
| 52 | 3 | 17 / 5 | W lost Lee's handle. X retried absent 39B and 40A. F followed Andreev to the main cache. S searched depth-three Frege and Res(MOD6). N found the 50N wall. |
| 53 | 3 | 37 / 4 | W used Lee and vocabulary pivots. X tried correlation and 52S. F shortened a failed six-term composition query. S tried DAG sharing. N followed 52N with failed literals. |
| 54 | 3 | 20 / 6 | W pivoted through signed sums. X tried Tseitin and 44Q. F missed a high-rate LCC conjunction. S missed vertex-star spread. N missed nested trial costs. |
| 55 | 5 | 9 / 2 | All five tried the unsupported `query` verb and retried with `ask`. Four opening retries returned just a ledger. W got no hit. |
| 56 | 5 | 29 / 10 | Only N's opening search returned a passage (55N L263). F's `ref_seam55f` missed. W shortened branching-order queries. X used witness secrecy. S sought quotas and deaths. |

These counts cover 112 visible `H=… reviews` headers and 27 explicit empty answers in captured command output. They include retries and exclude help, syntax errors, `show` and clipped-away replies. They are not a complete invocation log. The ten literal predecessor strings are in `test_predecessor_queries`. On a replay of v1 at the newer base, the empty 55W search instead picked the successor 55W ledger for a 54W query.

## What changed

V1 already indexed seam tags. It dropped parent headings, split bullets from their equations, required every term in one passage, then deduplicated the entire report. V2 indexes round, lane, path terms and heading ancestry. It restricts candidates by seam before the ranking cutoff, keeps continued claims together and allows a second section. Only the topic conjunction can relax. The direct verdict has its own slot. `query` aliases `ask`.

| Run after `tools/recall ask` | V1 on this base | V2 |
|---|---|---|
| `"56F three-fifths universal composition"` | H1012 alone | H1012, theorem L14–25 and exponent argument L528–542 at `e2e35e1`, plus P2 |
| `"56F three-fifths"` | Stage 1 preamble and ledger | Same two substantive passages and verdict |
| `"56S pair-drop sampler"` | Remaining issues L289 and ledger | H1011, sampling L240 and L202 at `4c25696`, plus P2 |
| `"56S P2"` | Empty | Count distinct nonempty shift-normalized pair classes fixed before sampling |
| `"56F audit"` | Exponent table header and ledger | All three P2 issues, starting with 340.5 bits of slack, then P3 and verdict |

`referee_ledger.tsv` contains 25 commit-pinned reviews, all sound with minor fixes, 39 P2 and 75 P3 findings. I used 22 saved reports and the original final referee messages for 52N, 53S and 54W, cross-checking the latter against the saved experiments. M and P denote manuscript and probe lines at the reviewed commit. Within a severity, ` | ` separates findings. Probe notes keep extra mutation observations separate from the tally. Use `ask "56S probe mutations"` or `ask "56F audit" --only warnings`, then `show ID` for the full entry. No fixes to those papers or probes are implied.

`tools/recall lane F` reads one main snapshot without building SQLite. It selects three reviews numerically, checks each SHA before attaching details, and shows walls, applicable retirements and the latest report and probe. A newer ledger row without a matching distillation says details are pending.

## Sources and verification

The bundled catalog covers nine ECCC reports, three arXiv editions and four Hexagon editions. The latter include 2612.02958 and 2612.03796. The 53X referee found a v3 stamp in the former's v1 PDF. TR26-167 and TR26-348 use labeled topics where a formal title could not be established locally. TR26-127 and TR26-167 are earlier comparison records (H931 and H928). Blank dates keep undated items out of `new`. Only `sync` fetches public sources. Four historical handles from 52X and 53W can fall back to labeled citations offline.

On Core 3, Python 3.14.10, local status gave 124/124 reviews, 25 referee reports, 120 tracks, 859 documents and 85,192 cards. Five CLI runs per lane gave 1,163–1,315 UTF-8 bytes including newline, 56.3 ms maximum. Five repetitions of each example above stayed within 1,200 bytes and 65.8 ms warm. Each command repeated byte-for-byte with unchanged inputs.

Run from this directory with `taskset -c 3 python3 -W error -B test_recall.py`, adding `-O` before `-W` for optimized Python. Offline both modes passed 22 tests with one live-only skip. Adding `--live` passed all 23 in both modes. The existing adapters returned 752 OpenAI, 6 Anthropic, 143 DeepMind, 19 arXiv cs.CC, 161 arXiv math.CO and 50 Hexagon entries. Repeat refresh changed zero handles. ECCC was read solely from the bundled file.
