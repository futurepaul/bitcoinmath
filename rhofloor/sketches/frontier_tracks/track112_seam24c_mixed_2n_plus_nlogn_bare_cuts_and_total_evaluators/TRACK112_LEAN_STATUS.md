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

* Directory checks compare the entire Frontier inventory against the base tree plus the declared library files. The track directory has an exact six-file allowlist. All digest and inventory keys are POSIX paths relative to the Lean package. The self-digest zeroes only its own anchored field.
* Source checks require the declared sequence of imports, leaves, proofs and proof pins. The capstone is grouped by module. The scanner checks every raw Lean byte string for banned substrings, including comments. SHA-256 covers all additions, including this stdout record.
* The kernel audit compares explicit type representations, printed text in the brief, proof term hashes, and each ordered direct proof against its leaf type. It walks the transitive closure twice, from all 537 entries and independently from the capstone. It includes private and generated entries, hidden proofs, inductive constructors and recursor rules. The allowed foundational set is exactly `[propext, Classical.choice, Quot.sound]` in both closures. Each source definition and constructor is reachable from the capstone. The second pass under `--run` imports a fresh private environment. Only the elaboration pass requires the printer extensions.
* A parsed main command must end at the start of the final audit command. That command must consume the file and its body must parse as one term. A separate source seal checks even otherwise harmless insertions. Ten isolated mutations run in both modes. They alter or omit a recorded signature, interpose a command or theorem, append a command or theorem, add an opaque or ordinary definition, recompile a changed theorem with its umbrella, and import an extra unapproved assumption. Each must return failure for the expected diagnostic.
* For Lean scope checks the compiler resolves each name. The fixtures inspect actual constants in elaborated types and proofs, including terms before the assignment token, multiline binders, nested conditionals, matches and local bindings. For Python the scanner requires a call event for every named function body in these two files, identified by filename, starting line and name. The trace includes nested functions. The closed controls use the same CPython call events and exercise constant folding, chained comparisons, named empty ranges, singleton loops and comprehensions, decorator replacement and initialization effects, captured functions, computed aliases, and global and nonlocal rebinding. A name lookup alone gives no credit. This is execution coverage of sealed code and deterministic tests. It makes no prediction for arbitrary unexecuted programs. No source from the frozen probe is executed.
* The scanner counts 50 negative source controls, 25 digest mutations, 132 dead/live Python pairs, 54 Lean cases and 20 isolated audit rejections. These are 281 controls counting each Python pair once, or 413 individual cases counting its two sides separately.

## Scope

The finite schedule theorem gives the real mixed price bound. The choice of an oracle machine implementing the uniform enumeration, the complexity-class translations, and several asymptotic instantiations of explicit finite inequalities are paper arguments. In particular the expander construction supplies hypotheses to the projection theorem, normalized two-input descriptions supply the capacity cover, and the bank argument supplies an affine restriction. The proof draft distinguishes these inputs from the kernel conclusions. The code proves no universal mixed $5n$ result or matching-budget bare-cut singleton.

## Double verification

Two consecutive live runs exited zero with empty verifier stderr and identical stdout. The stdout SHA-256 is `0b5110b6f0f5dcc05dffe88e8a79cf44b7fc806e39a42136ec28892fbe3a36c8`.

```text
PASS CPU 0, one thread, 8 GiB, no swap, 2 frozen inputs, 23 sealed additions
PASS 165 components, 69 definitions, 50 source mutations, 25 hash controls, 132 Python dead/live pairs
PASS 2800 mixed DAGs, 1446 merger tests, 2316 contractions, 57 interacting stops, 16 menu budgets, 256 essential muxes
PASS 19 one-call patterns, 6 commitments, 114 tables, 8960 repairs, 34 exact moments, 300 shared children, 144 width steps
PASS 680 charged relay simulations, 219 original crossings, identity and cancellation
PASS six scales (width, routed per 10000, full per 1000) [(526, 140, 1161), (575, 137, 1147), (1039, 132, 1084), (1139, 113, 1077), (2064, 128, 1045), (2266, 83, 1041)]
PASS 11 low-bit collisions missing 01, 100 arbitrary-order majority packet reconstructions
PASS 65536 depth-three tables, 600 grouped depth-four tables, 113 tails, 24 balls, 8448 OR tuples
PASS 65536 padded affine masks, 1152 words, 1755 multiplicity checks, hole 0x000002215088
PASS N=1 modular 4/112 missing x3, exhaustive fallback 112/112, 30 capacity checks, 6 overflows
PASS folded degrees [13, 14, 15, 14, 15, 12, 12, 13, 13, 13] two-gate zero fibers [3940784, 2732736] 66 retag counts
PASS legal bank degrees [8, 12, 16], 120 walks, 395 boundaries, final degrees 9..10
PASS 16 switched verifiers, sparse pruning 104 collisions and 24 distinct reductions
PASS 512 cyclic affine projections and four uniform three-coordinate projections
PASS 256 pruned DFS serializations with discovery-order replay
PASS targeted Lake build and 17 strict library elaborations
PASS 165 ordered direct proofs, signatures and body hashes
Closure 537 roots 27985 constants #[propext, Classical.choice, Quot.sound]
Closure 1 roots 27901 constants #[propext, Classical.choice, Quot.sound]
PASS 17 modules 537 entries 537 distinct 196 private 80 source non-theorems
PASS 54 elaborated Lean scope controls
PASS 20 isolated audit rejections across strict and --run modes
PASS 50 executed Python function bodies
```
