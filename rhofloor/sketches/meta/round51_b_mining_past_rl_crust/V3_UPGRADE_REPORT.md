# Meta 61A · Peel v3

## Choosing the inference rule

The original cards, SCCs, backbone, VC and default trials keep their v2 behavior. In particular, **width 3 still uses binary inference** unless an oracle is selected. The new commands also accept the existing JSON `mode` convention.

| Oracle ID | One private pass |
|---|---|
| `binary` | Binary implication closure |
| `ternary_table` | 58N binary backbone plus separate ternary tables, exporting only on each triple |
| `ternary_full` | W₀, all residual bans through size three together |
| `ternary_quat` | W_b, the same base with every maximal choice of up to `b` residual quaternaries, default 1 |

From the repository root, supply projected bans as signed words. The examples use the same JSON protocol as `tools/peel --examples`.

```sh
echo '{"words":[[1,2,3]],"seed":[1,2],"oracle":"ternary_full"}' | taskset -c 3 tools/peel oracle
echo '{"words":[[1,2,3,4]],"oracle":"ternary_quat","b":1,"learn":false}' | taskset -c 3 tools/peel trials
echo '{"candidates":[[[1],[-1]],[[1,2,3]]],"traces":true}' | taskset -c 3 tools/peel scan
echo '{"n":4,"calculus":"reexpress","trace":true}' | taskset -c 3 tools/peel lp
```

* `oracle` retains each pass, including all queries on failure. Query rows are zero-based, `null` means empty and `[]` means no new facts. Emptiness precedes clash. Ternary trials use ≤12 names, ≤5 letters per word, and depth 2 by default. They restart after simultaneous permanent learning. Set `learn=false` to inspect the first batch or `depth=3` to include triples.
* `scan` defaults to W₀. It rejects a model or a failed eligible seed, and checks every eligible seed through pairs for a stall. Only `seed_order` carries across families. A recent failure is tested afresh. `traces=true` retains the tested prefixes. Where binary closure changes the row map, the result supplies the working rows. A budget error gives no verdict.
* `engine=plain` uses packed model sets. The default `cover` keeps one witness for each possible signed literal, at most 2v. If the added bans miss that cover, the full base backbone applies. `transpose` uses per-valuation violated-row masks for W₁ only. For larger windows the cover considers the union of killed models.

## Exact replay

[58N](../../blueprints/seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md) table replay failed all 60 six-name pairs and stalled on seven names. The full oracle closed the latter. The [60N probe](../../blueprints/seam_60n_lp_branch_cost_and_collision_closure_rcp/probe_seam60n.py) rebuilt all 170 lines and checked 517,248 saturation intersections. Both archived solvers agreed with every applicable packed engine on all 201 seeds in each window. W₀ stalled. W₁ failed 89 pairs and closed after learning. The cover reused 2,078 of 3,339 W₁ answers, including base-only queries.

The original family plus four diagnostic single-triple additions gave **2,010 matching traces, 2,952 passes and 17,918 queries**, including 16,173 transposed singletons. The W₀ `(1,8)` regression passed. Both passes have the same 13 models. Subtracting current pins from the cached full backbone imports `−9` once, then nothing.

## Core 3 wall time

Python 3.14.10 on a Ryzen 9 9950X3D. Medians of nine warmed samples with `perf_counter`. A replay generates the fixture, builds masks, runs all seeds and serializes every query. The proof columns additionally reconstruct the proof and check saturation each time. Samples use five replays without proof and one with proof. The baseline calls the archived `trace` solver. Serialized traces matched byte for byte.

| Engine | W₀ replays/s | W₀ with proof/s | W₁ replays/s | W₁ with proof/s |
|---|---:|---:|---:|---:|
| 60N reference | 151.75 | 27.30 | 76.86 | 23.07 |
| Packed plain | 542.38 | 31.54 | 131.69 | 26.61 |
| Packed cover | 539.10 | 31.58 | 137.00 | 26.82 |
| Transpose | — | — | 132.70 | 26.45 |

A separate scan includes generation, JSON round trip, validation, mask setup, screening and result serialization. The fixed stream uses seed 61 and 64 two-step path families per size, 7–9 names. All 192 were distinct and all failed, with zero verdict disagreements. Its SHA-256 is `4e3a4c3380d737c23fb807441db132fbb7c2c8493431aa96b06675673a508e4d`.

| Scan | W₀ candidates/s | W₀ seeds | W₁ candidates/s | W₁ seeds |
|---|---:|---:|---:|---:|
| Plain, fixed order | 8,189.50 | 2,223 | 3,208.70 | 1,906 |
| Plain, recent failures first | 14,263.84 | 300 | 10,218.53 | 334 |
| Cover, recent failures first | 14,304.54 | 300 | 10,403.49 | 334 |
| Transpose, recent failures first | — | — | 7,572.50 | 334 |

Most of the scan gain came from seed order. Transposing cost 96.15 µs per ten-name fixture and 34.39 µs per scan family in isolation. Short rejection prefixes gave that setup little time to pay off. These projected diagnostics establish no new realizability or exclusion result. **The unrestricted interval remains [7, 10].**

## LP certificates

[lp_cancel.py](lp_cancel.py) rebuilds one stored tree with separate clause inputs. Each use records actual retained occurrences, child IDs, sparse multipliers and an affine form. The checker expands the dual to −1 coefficient by coefficient, checks normalization and tests the whole current domain projected to the variables read, including off-store points. Set `trace=true` and pass the returned `certificate` back with the same `n` and `calculus`. Verdicts include `invalid` with a local obligation, `obstruction` with a point and exact values, and `certified_cover`.

For every n from 2 through 8, the same 12n−1 vertices yielded **2ⁿ inherited leaves, 2 proactive cells, and 4 re-expression leaves**. Maximum store size is three for n=2 and four thereafter. At n=4 the counts were 16, 2 and 4 on 47 vertices. These are concrete policies, without a new optimality claim.

In the four-leaf replay, after fixing t₁ the coefficients of the retained pair (s, −s) change to (3,2) or (5,6) with identical real affine form. Both branches expose the second test at a=b=y₁=1, violating the stored guard −y₁. The normalized children are −½ and −½, and the parent is exactly zero. Both resulting sign cells compile. The same coordinate change is rejected in inherited mode.

## Reproduction

Run in this directory. The 22 tests include the original [probe.py](probe.py) regressions for all three tools, independent finite traces, certificate round trips and damaged witnesses. Both discovery runs passed.

```sh
export PYTHONDONTWRITEBYTECODE=1
taskset -c 3 python3 -m unittest discover
taskset -c 3 python3 -O -m unittest discover
taskset -c 3 python3 -B benchmark_peel.py --repeat 9
```
