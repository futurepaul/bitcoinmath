# Track 112 · Lean and replay status

The library uses Lean 4.36.0 with the locked Mathlib dependencies. Its entry point is `RhoFloor.Frontier.Track112`. The 16 component modules supply 165 source theorems and 69 source definitions, abbreviations and inductive types. The master is a conjunction of all 165 theorem types with direct proofs in the declared order. The 537 kernel entries include 196 private entries. The 80 source non-theorems count the 11 constructors separately.

## Reproduction

Run in the `rhofloor` directory on the Linux build host. The verifier only builds the named target, elaborates each module with implicit parameters disabled and warnings fatal, then checks the audit in elaboration and executable modes. Every subprocess inherits the calling scope.

```sh
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 python3 -W error -B sketches/frontier_tracks/track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/verify_track112.py
```

The wrapper may announce its transient scope on its own diagnostic stream. The recorded streams below belong to the verifier process itself.

## Audit boundary

The exact base is `9fce61a3bf03a1c7b85d96e2abc8e3f0d4da5384`. The frozen report and probe are read only for their SHA-256 checks. The replays use separate code and deterministic seeds. Sampled aggregate counts and the 48-bit missing word may therefore differ from the Stage 1 sample. The fixed exhaustive image sizes, histogram masses, bank degrees and six large bills agree.

* Directory checks require every baseline Frontier file and exactly the 17 declared Track 112 modules. The entire `Track112` filename prefix is reserved for those modules. Additional files must be top-level Lean sources for another numbered track above 108 with its own regular master file. The track directory has an exact six-file allowlist. Every component from the package root through each inventoried, sealed or frozen path is checked for symlinks before reading. The self-digest zeroes only its own anchored field.
* Source checks require the exact master header through the namespace, including the ordered public imports. A regression case comments out the canonical imports and reverses the real imports behind inline comments. The scanner also checks the order of leaves, proofs and proof pins and scans every Lean source for banned substrings, including comments.
* The kernel audit compares explicit type representations, printed text in the brief, proof term hashes, and each ordered direct proof against its leaf type. It walks the transitive closure twice, from all 537 entries and independently from the capstone. It includes private and generated entries, hidden proofs, inductive constructors and recursor rules. The allowed foundational set is exactly `[propext, Classical.choice, Quot.sound]` in both closures. Each source definition and constructor is reachable from the capstone. The second pass under `--run` imports a fresh private environment. Only the elaboration pass requires the printer extensions.
* The audit compares namespace prefixes after stripping private name mangling and checks membership using the original kernel names. Only local definitions and theorems are allowed. The parsed main command must end at the final audit command, which must consume the file. An internal stamp covers the rest of the source. Eleven mutations of signatures, commands, declarations and rebuilt modules must fail with the expected diagnostic under strict elaboration and strict execution.
* **Acceptance requires all external SHA-256 checks** for both frozen inputs and all 23 additions, including the audit, brief and stdout record. Each of strict elaboration, plain `--run` and strict `--run` must exit zero with empty stderr and exact stdout, including the final newline. Elaboration must emit the four lines from the ordered proofs through the module inventory below. Each executable mode must emit that block twice, for eight lines total.
* The first command after the imports and open declaration rejects `#exit` anywhere in the source. An exit placed before that guard can prevent it from running and can even return zero. The verifier requires both the external seals and the transcript independently. It tests exits before main, before the final command, and before the first guard with and without a substitute main, each with normal and demoted warnings in all three modes.
* For Lean scope checks the compiler resolves each name. The fixtures inspect actual constants in elaborated types and proofs, including terms before the assignment token, multiline binders, nested conditionals, matches and local bindings. For Python the scanner requires a call event for every named function body in these two files, identified by filename, starting line and name. The trace includes nested functions. The closed controls use the same CPython call events and exercise constant folding, chained comparisons, named empty ranges, singleton loops and comprehensions, decorator replacement and initialization effects, captured functions, computed aliases, and global and nonlocal rebinding. A name lookup alone gives no credit. This is execution coverage of sealed code and deterministic tests. It makes no prediction for arbitrary unexecuted programs. No source from the frozen probe is executed.
* The verifier accepts a Track 109 master and helper together. It rejects an orphan helper, a symlinked master, `Track112Extra.lean`, `Track1120.lean`, misplaced audit and unrelated files, a hidden track build directory and two symlinked ancestors. It also checks 51 negative source controls, 25 digest mutations, 132 dead/live Python pairs, 54 Lean cases, 22 diagnostic rejections and 24 early exit rejections. These are 318 controls counting each Python pair once, or 450 individual cases counting its two sides separately. Replay totals are checked against the expected counts before printing.

In an isolated copy, the verifier rejected `Track1120.lean` and passed with masters and helpers for Tracks 109–111 and 113–114 together. Separate scratch tests rebuilt the target with a private assumption in Track105Systems and refreshed the internal stamp after adding a local assumption. All three audit modes rejected each change. Source checks rejected the masked imports with refreshed digests and directory symlinks at RhoFloor and at the frozen input directory.

## Scope

The finite schedule theorem gives the real mixed price bound. The choice of an oracle machine implementing the uniform enumeration, the complexity-class translations, and several asymptotic instantiations of explicit finite inequalities are paper arguments. In particular the expander construction supplies hypotheses to the projection theorem, normalized two-input descriptions supply the capacity cover, and the bank argument supplies an affine restriction. The proof draft distinguishes these inputs from the kernel conclusions. The code proves no universal mixed $5n$ result or matching-budget bare-cut singleton.

## Double verification

Two consecutive live runs exited zero with empty verifier stderr and identical stdout. The stdout SHA-256 is `c47dd14d44798776b446482e222eed6af8f231b3e8fba31b20dd65cfb228e1c7`.

```text
PASS CPU 0, 1 thread, 8 GiB, 0 swap, 2 frozen inputs, 23 sealed additions
PASS 165 components, 69 definitions, 51 source mutations, 25 hash controls, 132 Python dead/live pairs
PASS sibling track coexistence and 9 directory rejections
PASS 2800 mixed DAGs, 1446 merger tests, 2316 contractions, 57 interacting stops, 16 menu budgets, 256 essential muxes
PASS 19 one-call patterns, 6 commitments, 114 tables, 8960 repairs, 34 exact moments, 300 shared children, 144 width steps
PASS 680 charged relay simulations, 219 original crossings, identity and cancellation
PASS 6 scales (width, routed per 10000, full per 1000) [(526, 140, 1161), (575, 137, 1147), (1039, 132, 1084), (1139, 113, 1077), (2064, 128, 1045), (2266, 83, 1041)]
PASS 11 low-bit collisions missing 01, 100 arbitrary-order majority packet reconstructions
PASS 65536 depth-three tables, 600 grouped depth-four tables, 113 tails, 24 balls, 8448 OR tuples
PASS 65536 padded affine masks, 1152 words, 1755 multiplicity checks, hole 0x000002215088
PASS N=1 modular 4/112 missing x3, exhaustive fallback 112/112, 30 capacity checks, 6 overflows
PASS folded degrees [13, 14, 15, 14, 15, 12, 12, 13, 13, 13] two-gate zero fibers [3940784, 2732736] 66 retag counts
PASS legal bank degrees [8, 12, 16], 120 walks, 395 boundaries, final degrees 9..10
PASS 16 switched verifiers, sparse pruning 104 collisions and 24 distinct reductions
PASS 512 cyclic affine projections and 4 uniform three-coordinate projections
PASS 256 pruned DFS serializations with discovery-order replay
PASS targeted Lake build and 17 strict library elaborations
PASS 165 ordered direct proofs, signatures and body hashes
Closure 537 roots 27984 constants #[propext, Classical.choice, Quot.sound]
Closure 1 roots 27900 constants #[propext, Classical.choice, Quot.sound]
PASS 17 modules 537 entries 537 distinct 196 private 80 source non-theorems
PASS 24 early exit rejections across 3 audit modes
PASS 54 elaborated Lean scope controls
PASS 22 isolated audit rejections across strict and --run modes
PASS 56 executed Python function bodies
```
