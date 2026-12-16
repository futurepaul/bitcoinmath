# Track 105 · Stage 2 verification record

## Checkout and inputs

The additions are based on `ecb9ff60e4c9687b4bd012b5d0f02c1f80854c53` on
`explore/seam-21a-highdeg-3n-influence-and-pcp-door`.
The two frozen Stage 1 inputs have the following whole-file SHA-256 values.

```text
dda6aaa1935dd458254c5d4c9754c6bb6167a5b706321c5434a3ea90f3630686  rhofloor/sketches/blueprints/seam_21a_highdeg_3n_influence_and_pcp_door/SEAM_REPORT.md
0bd84ae1bef45cf9fbff913b9297c86428ef2ea786ffe1c398db222d2369c567  rhofloor/sketches/blueprints/seam_21a_highdeg_3n_influence_and_pcp_door/probe_seam21a.py
```

The verifier also pins all 23 library sources, the audit and the three
Markdown documents, including this record. The verifier itself is tracked
by Git. The Lake configuration, root module and Stage 1 sources are unchanged.

## Scope

* [BRIEF.md](BRIEF.md) lists every capstone conjunct. [PROOF_DRAFT.md](PROOF_DRAFT.md)
  describes their mathematical use, including the clause coverage and
  aggregate selector error requirements in §5.
* The finite circuit identities, branch and terminal bounds, error estimates,
  and conditional reductions are kernel checked. The executable Lean counter
  represents the feasible set explicitly. The paper supplies the implicit
  linear algebra implementation and its polynomial bit cost.
* The sampling hypotheses, encodings, eventual parameter choices, restricted
  prediction models and prefix complexity hypotheses are explicit in the
  finite results. The paper supplies their asymptotic applications and
  complexity class arguments. The finite tests do not certify those steps.
* The audit checks the printed and explicit types, constructor hashes, direct
  constants and definitional equality. It inspects private entries and follows
  definition and opaque references from the capstone and from `main`.
  It parses through the end of `main`, checks adjacency to the last command
  and requires that command to consume the file.
* Source reachability checks are regression tests for a bounded static
  analysis. It unrolls known small finite iterables up to 256 elements and
  approximates unknown values. Kernel checks cover the actual Lean inputs.
  No general decision procedure for Python program behavior is claimed.

## Reproduction

Commands ran in `rhofloor` with Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), the checkout's Mathlib
manifest and CPython 3.14.10. Each invocation used core 2, one Lean thread,
8 GiB memory and zero swap. From Bash with the project dependencies present,
run the following commands.

```bash
set -e
D=sketches/frontier_tracks/track105_seam21a_exact_643_762_counting_and_highdeg
F=RhoFloor/Frontier
function scoped_track105() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 "$@"
}
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
scoped_track105 lake build RhoFloor.Frontier.Track105
for file in "$F"/Track105*.lean; do
  scoped_track105 lake env lean "${strict[@]}" "$file"
done
scoped_track105 lake env lean "${strict[@]}" "$D/Audit.lean"
scoped_track105 lake env lean "${strict[@]}" --run "$D/Audit.lean"
scoped_track105 lake env lean --run scripts/Axioms.lean "$F"/Track105*.lean
scoped_track105 python3 -W error -B "$D/verify_track105.py"
scoped_track105 python3 -W error -B "$D/verify_track105.py"
```

## Captured stdout

All commands above exited successfully. The following blocks preserve stdout
including the empty output of the strict loop. The build used a warm cache.
The transient unit identifiers printed by systemd on stderr are excluded.
Both final verifier runs matched each other and the recorded bytes.

### Targeted build

```text
Build completed successfully (6415 jobs).
```

### Strict library loop over 23 files

```text
```

### Strict Audit.lean elaboration

```text
PASS 188 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 188/188
PASS 34 kernel definitions reachable from main
PASS 188 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track105 1 0 1 1 0 1 0
RhoFloor.Frontier.Track105Adaptive 13 5 18 10 0 11 5
RhoFloor.Frontier.Track105Assembly 6 2 8 6 0 6 2
RhoFloor.Frontier.Track105Bank 7 5 12 7 0 7 5
RhoFloor.Frontier.Track105Batches 12 7 19 10 0 11 7
RhoFloor.Frontier.Track105Branch 13 3 16 8 0 10 3
RhoFloor.Frontier.Track105Certificates 18 10 28 13 0 15 10
RhoFloor.Frontier.Track105Degree 16 3 19 10 0 13 3
RhoFloor.Frontier.Track105Dual 33 17 50 15 0 24 17
RhoFloor.Frontier.Track105Enumeration 10 10 20 8 0 9 10
RhoFloor.Frontier.Track105Fourier 7 4 11 7 0 7 4
RhoFloor.Frontier.Track105Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track105Potential 11 2 13 7 1 10 2
RhoFloor.Frontier.Track105Prediction 5 2 7 5 0 5 2
RhoFloor.Frontier.Track105Readout 8 6 14 8 0 8 6
RhoFloor.Frontier.Track105Reduction 13 5 18 10 0 11 5
RhoFloor.Frontier.Track105Slices 22 6 28 15 0 18 6
RhoFloor.Frontier.Track105Spanning 14 4 18 8 0 10 4
RhoFloor.Frontier.Track105Systems 4 0 4 4 0 4 0
RhoFloor.Frontier.Track105Tail 5 15 20 5 0 5 15
RhoFloor.Frontier.Track105Tensor 8 3 11 8 0 8 3
RhoFloor.Frontier.Track105Terminal 15 10 25 10 0 12 10
RhoFloor.Frontier.Track105Wedge 11 10 21 4 2 10 10
PASS 23 modules 406 entries 266 public 140 private, 406 distinct kernel names
PASS 188 source components + 1 capstone, 3 private source theorems, 37 public helpers
PASS direct proof constants and isDefEq 188/188
PASS 40 kernel definitions reachable from RhoFloor.Track105.track105_master_capstone
Closure 29228 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Strict Audit.lean with --run

```text
PASS 188 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 188/188
PASS 34 kernel definitions reachable from main
PASS 188 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track105 1 0 1 1 0 1 0
RhoFloor.Frontier.Track105Adaptive 13 5 18 10 0 11 5
RhoFloor.Frontier.Track105Assembly 6 2 8 6 0 6 2
RhoFloor.Frontier.Track105Bank 7 5 12 7 0 7 5
RhoFloor.Frontier.Track105Batches 12 7 19 10 0 11 7
RhoFloor.Frontier.Track105Branch 13 3 16 8 0 10 3
RhoFloor.Frontier.Track105Certificates 18 10 28 13 0 15 10
RhoFloor.Frontier.Track105Degree 16 3 19 10 0 13 3
RhoFloor.Frontier.Track105Dual 33 17 50 15 0 24 17
RhoFloor.Frontier.Track105Enumeration 10 10 20 8 0 9 10
RhoFloor.Frontier.Track105Fourier 7 4 11 7 0 7 4
RhoFloor.Frontier.Track105Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track105Potential 11 2 13 7 1 10 2
RhoFloor.Frontier.Track105Prediction 5 2 7 5 0 5 2
RhoFloor.Frontier.Track105Readout 8 6 14 8 0 8 6
RhoFloor.Frontier.Track105Reduction 13 5 18 10 0 11 5
RhoFloor.Frontier.Track105Slices 22 6 28 15 0 18 6
RhoFloor.Frontier.Track105Spanning 14 4 18 8 0 10 4
RhoFloor.Frontier.Track105Systems 4 0 4 4 0 4 0
RhoFloor.Frontier.Track105Tail 5 15 20 5 0 5 15
RhoFloor.Frontier.Track105Tensor 8 3 11 8 0 8 3
RhoFloor.Frontier.Track105Terminal 15 10 25 10 0 12 10
RhoFloor.Frontier.Track105Wedge 11 10 21 4 2 10 10
PASS 23 modules 406 entries 266 public 140 private, 406 distinct kernel names
PASS 188 source components + 1 capstone, 3 private source theorems, 37 public helpers
PASS direct proof constants and isDefEq 188/188
PASS 40 kernel definitions reachable from RhoFloor.Track105.track105_master_capstone
Closure 29228 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 188 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track105 1 0 1 1 0 1 0
RhoFloor.Frontier.Track105Adaptive 13 5 18 10 0 11 5
RhoFloor.Frontier.Track105Assembly 6 2 8 6 0 6 2
RhoFloor.Frontier.Track105Bank 7 5 12 7 0 7 5
RhoFloor.Frontier.Track105Batches 12 7 19 10 0 11 7
RhoFloor.Frontier.Track105Branch 13 3 16 8 0 10 3
RhoFloor.Frontier.Track105Certificates 18 10 28 13 0 15 10
RhoFloor.Frontier.Track105Degree 16 3 19 10 0 13 3
RhoFloor.Frontier.Track105Dual 33 17 50 15 0 24 17
RhoFloor.Frontier.Track105Enumeration 10 10 20 8 0 9 10
RhoFloor.Frontier.Track105Fourier 7 4 11 7 0 7 4
RhoFloor.Frontier.Track105Growth 14 11 25 10 0 11 11
RhoFloor.Frontier.Track105Potential 11 2 13 7 1 10 2
RhoFloor.Frontier.Track105Prediction 5 2 7 5 0 5 2
RhoFloor.Frontier.Track105Readout 8 6 14 8 0 8 6
RhoFloor.Frontier.Track105Reduction 13 5 18 10 0 11 5
RhoFloor.Frontier.Track105Slices 22 6 28 15 0 18 6
RhoFloor.Frontier.Track105Spanning 14 4 18 8 0 10 4
RhoFloor.Frontier.Track105Systems 4 0 4 4 0 4 0
RhoFloor.Frontier.Track105Tail 5 15 20 5 0 5 15
RhoFloor.Frontier.Track105Tensor 8 3 11 8 0 8 3
RhoFloor.Frontier.Track105Terminal 15 10 25 10 0 12 10
RhoFloor.Frontier.Track105Wedge 11 10 21 4 2 10 10
PASS 23 modules 406 entries 266 public 140 private, 406 distinct kernel names
PASS 188 source components + 1 capstone, 3 private source theorems, 37 public helpers
PASS direct proof constants and isDefEq 188/188
PASS 40 kernel definitions reachable from RhoFloor.Track105.track105_master_capstone
Closure 29228 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository declaration checker

```text
RhoFloor.Frontier.Track105: 1 decls checked, bad=0
RhoFloor.Frontier.Track105Adaptive: 18 decls checked, bad=0
RhoFloor.Frontier.Track105Assembly: 8 decls checked, bad=0
RhoFloor.Frontier.Track105Bank: 12 decls checked, bad=0
RhoFloor.Frontier.Track105Batches: 19 decls checked, bad=0
RhoFloor.Frontier.Track105Branch: 16 decls checked, bad=0
RhoFloor.Frontier.Track105Certificates: 28 decls checked, bad=0
RhoFloor.Frontier.Track105Degree: 19 decls checked, bad=0
RhoFloor.Frontier.Track105Dual: 50 decls checked, bad=0
RhoFloor.Frontier.Track105Enumeration: 20 decls checked, bad=0
RhoFloor.Frontier.Track105Fourier: 11 decls checked, bad=0
RhoFloor.Frontier.Track105Growth: 25 decls checked, bad=0
RhoFloor.Frontier.Track105Potential: 13 decls checked, bad=0
RhoFloor.Frontier.Track105Prediction: 7 decls checked, bad=0
RhoFloor.Frontier.Track105Readout: 14 decls checked, bad=0
RhoFloor.Frontier.Track105Reduction: 18 decls checked, bad=0
RhoFloor.Frontier.Track105Slices: 28 decls checked, bad=0
RhoFloor.Frontier.Track105Spanning: 18 decls checked, bad=0
RhoFloor.Frontier.Track105Systems: 4 decls checked, bad=0
RhoFloor.Frontier.Track105Tail: 20 decls checked, bad=0
RhoFloor.Frontier.Track105Tensor: 11 decls checked, bad=0
RhoFloor.Frontier.Track105Terminal: 25 decls checked, bad=0
RhoFloor.Frontier.Track105Wedge: 21 decls checked, bad=0
TOTAL: 23 modules, 406 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Independent verifier, first run

```text
PASS CPU 2, 2 frozen inputs, 27 sealed files
PASS 188 direct components, 51 non-entry definitions and Python function reachability
PASS 622 negative controls and live counterparts
PASS 51 images, 64 ports, 14 chains, 126 circuits, rank 2/3 splits 356/490, 14 weighted leaves, 386 eliminations
PASS adaptive word 0x6cceeb68c06a6c58f0bd645f3e565f9d, 32258 shifts/flats, 129 adaptive counts, 512 slice identities
```

### Independent verifier, second run

```text
PASS CPU 2, 2 frozen inputs, 27 sealed files
PASS 188 direct components, 51 non-entry definitions and Python function reachability
PASS 622 negative controls and live counterparts
PASS 51 images, 64 ports, 14 chains, 126 circuits, rank 2/3 splits 356/490, 14 weighted leaves, 386 eliminations
PASS adaptive word 0x6cceeb68c06a6c58f0bd645f3e565f9d, 32258 shifts/flats, 129 adaptive counts, 512 slice identities
```

## Isolated mutation tests

The mutation harness used separate copies under `/tmp/track105_scratch`.
For library changes it placed the altered modules first on the search path,
rebuilt the affected module and umbrella, then invoked the audit. For audit
changes it strictly elaborated the altered source. Each run required failure
and a matching diagnostic.

1. Change the two rational comparison types in `ratio_window` to real.
2. Add a `False` argument to `integer_checks`, retaining the original proof
   under another name for the remaining library.
3. Insert an unused private opaque constant in the umbrella.
4. Insert an unused private opaque constant before the audit entry point.
5. Insert an evaluation between the entry point and the final command.
6. Insert a private theorem at the same location.
7. Append an evaluation after the final command.

The harness printed these case names and first matching diagnostics.

### Lean rejection harness stdout

```text
coercion
sketches/frontier_tracks/track105_seam21a_exact_643_762_counting_and_highdeg/Audit.lean:434:0: error: Explicit kernel type mismatch at RhoFloor.Track105.ratio_window
false
sketches/frontier_tracks/track105_seam21a_exact_643_762_counting_and_highdeg/Audit.lean:434:0: error: Explicit kernel type mismatch at RhoFloor.Track105.integer_checks
libopaque
sketches/frontier_tracks/track105_seam21a_exact_643_762_counting_and_highdeg/Audit.lean:456:0: error: Module inventory changed at RhoFloor.Frontier.Track105
unused
/tmp/track105_scratch/unused/Audit.lean:457:0: error: Unreachable definition _private._stdin.0.extras
eval
/tmp/track105_scratch/eval/Audit.lean:457:0: error: Unexpected command after main
theorem
/tmp/track105_scratch/theorem/Audit.lean:457:0: error: Unexpected command after main
trailing
/tmp/track105_scratch/trailing/Audit.lean:456:0: error: Expected a single final body <input>:25:0: expected end of input
```

The isolated source tests checked nested tuple unpacking, overwrites through
a computed alias, single-iteration state, diamond inheritance, starred
patterns, an opaque declaration hidden by a pattern binder, an outdented
quantifier and nested conditional scopes. Each required the exact unused-name
diagnostic. The verifier carries the larger positive and negative suite.

### Scanner rejection harness stdout

```text
PASS isolated scanner rejections 5 Python, 3 Lean
```
