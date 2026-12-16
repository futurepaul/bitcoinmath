# Track 103 · Stage 2 verification

The local branch is `explore/seam-21b-breaking-sqrtlog-and-ports-clock-wall`.
The Stage 1 base commit is `6b7962e4fa281f79d9be905418f551f9c4c9c7f7`.
The Stage 2B fixes start from `1bdc42c862a5d05da622ffe05c8e706a837f1d54`.
Lean is `leanprover/lean4:v4.36.0` with the checkout's Mathlib.
All paths in the commands are relative to `rhofloor/`.

The [capstone](../../../RhoFloor/Frontier/Track103.lean) contains 116
direct components. The [brief](BRIEF.md) records the ordinary printer
output. The [proof draft](PROOF_DRAFT.md) explains the six arguments,
the proportional-mass qualification, the two distinct hardness constants,
the matrix-side domain and the corrected forest floor. The spectral
realizability, paper inequalities, source hardness, network charges,
rank input and transfer closure assumptions are explicit. This is a
conditional result for the deterministic joined checker.

## Frozen Stage 1 inputs

SHA-256 over the complete bytes, also enforced by
[verify_track103.py](verify_track103.py), gives the following output.

```text
a0615655d9d530babb18983099ae5e4c28f15c8f8691fa60808ed4b338a893cc  sketches/blueprints/seam_21b_breaking_sqrtlog_and_ports_clock_wall/SEAM_REPORT.md
6f8e8b8140b8780035baf7a2ed43e8a19f8026ae49270c631bf39e810ec8bf0c  sketches/blueprints/seam_21b_breaking_sqrtlog_and_ports_clock_wall/probe_seam21b.py
```

The verifier additionally pins all 18 library sources, [Audit.lean](Audit.lean)
and all three Markdown files here, including this record. It does not
hash itself. The static reachability checks have live and dead controls
for the supported Python and Lean syntax. Kernel dependency traversal
is a separate check. The scripts use only the Python standard library.

## Reproduction

Run under Bash with CPython 3.14. The scope manager writes its transient
unit identifiers on stderr. The blocks below contain stdout. The build
transcript was captured after the targeted dependencies were warm.

```bash
set -euo pipefail
function track103_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
F=RhoFloor/Frontier
T=sketches/frontier_tracks/track103_seam21b_lp_sqrtlog_highgirth_and_coarse_p
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track103_scope lake build RhoFloor.Frontier.Track103
for f in "$F"/Track103*.lean; do
  track103_scope lake env lean "${strict[@]}" "$f"
done
track103_scope lake env lean "${strict[@]}" "$T/Audit.lean"
track103_scope lake env lean "${strict[@]}" --run "$T/Audit.lean"
track103_scope lake env lean --run scripts/Axioms.lean "$F"/Track103*.lean
track103_scope python3 -W error -B "$T/verify_track103.py"
track103_scope python3 -W error -B "$T/verify_track103.py"
```

The audit checks the ordinary text against the brief, the hash of
fully explicit printing and the hash of the complete kernel type
constructor representation. Each proof leaf must be the designated
constant and pass definitional equality. Private imports expose the
full module inventory. It checks definition and opaque reachability
from the capstone and local reachability from `main`. The last
command reparses both `main` and itself for adjacency and end of file.
The standalone run executes the library checks again in a fresh
imported environment.

### Targeted build

```text
Build completed successfully (5489 jobs).
```

### Strict elaboration of all library modules

```text
```

### Strict elaboration of the audit

```text
PASS 116 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 116/116
PASS 34 kernel definitions reachable from main
PASS 116 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track103 1 0 1 1 0 1 0
RhoFloor.Frontier.Track103Backward 19 4 23 10 0 14 4
RhoFloor.Frontier.Track103Bridge 9 5 14 7 0 8 5
RhoFloor.Frontier.Track103Clock 11 0 11 8 0 10 0
RhoFloor.Frontier.Track103Coarea 7 10 17 5 0 6 10
RhoFloor.Frontier.Track103Descent 12 0 12 8 0 9 0
RhoFloor.Frontier.Track103Entropy 13 6 19 7 0 9 6
RhoFloor.Frontier.Track103Expansion 10 14 24 6 0 7 14
RhoFloor.Frontier.Track103Exterior 7 1 8 7 0 7 1
RhoFloor.Frontier.Track103Floor 8 0 8 4 0 7 0
RhoFloor.Frontier.Track103Game 8 15 23 7 0 7 15
RhoFloor.Frontier.Track103Girth 16 21 37 5 0 11 21
RhoFloor.Frontier.Track103Moments 4 1 5 4 0 4 1
RhoFloor.Frontier.Track103Ports 11 0 11 5 0 8 0
RhoFloor.Frontier.Track103Rectangles 16 9 25 9 0 13 9
RhoFloor.Frontier.Track103Residues 15 11 26 11 0 12 11
RhoFloor.Frontier.Track103Threshold 17 5 22 8 0 12 5
RhoFloor.Frontier.Track103Transfer 8 6 14 5 0 5 6
PASS 18 modules 300 entries 192 public 108 private, 300 distinct kernel names
PASS 116 source components + 1 capstone, 0 private source theorems, 33 public helpers
PASS direct proof constants and isDefEq 116/116
PASS 42 kernel definitions reachable from RhoFloor.Track103.track103_master_capstone
Closure 38638 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Standalone audit with strict options

```text
PASS 116 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 116/116
PASS 34 kernel definitions reachable from main
PASS 116 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track103 1 0 1 1 0 1 0
RhoFloor.Frontier.Track103Backward 19 4 23 10 0 14 4
RhoFloor.Frontier.Track103Bridge 9 5 14 7 0 8 5
RhoFloor.Frontier.Track103Clock 11 0 11 8 0 10 0
RhoFloor.Frontier.Track103Coarea 7 10 17 5 0 6 10
RhoFloor.Frontier.Track103Descent 12 0 12 8 0 9 0
RhoFloor.Frontier.Track103Entropy 13 6 19 7 0 9 6
RhoFloor.Frontier.Track103Expansion 10 14 24 6 0 7 14
RhoFloor.Frontier.Track103Exterior 7 1 8 7 0 7 1
RhoFloor.Frontier.Track103Floor 8 0 8 4 0 7 0
RhoFloor.Frontier.Track103Game 8 15 23 7 0 7 15
RhoFloor.Frontier.Track103Girth 16 21 37 5 0 11 21
RhoFloor.Frontier.Track103Moments 4 1 5 4 0 4 1
RhoFloor.Frontier.Track103Ports 11 0 11 5 0 8 0
RhoFloor.Frontier.Track103Rectangles 16 9 25 9 0 13 9
RhoFloor.Frontier.Track103Residues 15 11 26 11 0 12 11
RhoFloor.Frontier.Track103Threshold 17 5 22 8 0 12 5
RhoFloor.Frontier.Track103Transfer 8 6 14 5 0 5 6
PASS 18 modules 300 entries 192 public 108 private, 300 distinct kernel names
PASS 116 source components + 1 capstone, 0 private source theorems, 33 public helpers
PASS direct proof constants and isDefEq 116/116
PASS 42 kernel definitions reachable from RhoFloor.Track103.track103_master_capstone
Closure 38638 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 116 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track103 1 0 1 1 0 1 0
RhoFloor.Frontier.Track103Backward 19 4 23 10 0 14 4
RhoFloor.Frontier.Track103Bridge 9 5 14 7 0 8 5
RhoFloor.Frontier.Track103Clock 11 0 11 8 0 10 0
RhoFloor.Frontier.Track103Coarea 7 10 17 5 0 6 10
RhoFloor.Frontier.Track103Descent 12 0 12 8 0 9 0
RhoFloor.Frontier.Track103Entropy 13 6 19 7 0 9 6
RhoFloor.Frontier.Track103Expansion 10 14 24 6 0 7 14
RhoFloor.Frontier.Track103Exterior 7 1 8 7 0 7 1
RhoFloor.Frontier.Track103Floor 8 0 8 4 0 7 0
RhoFloor.Frontier.Track103Game 8 15 23 7 0 7 15
RhoFloor.Frontier.Track103Girth 16 21 37 5 0 11 21
RhoFloor.Frontier.Track103Moments 4 1 5 4 0 4 1
RhoFloor.Frontier.Track103Ports 11 0 11 5 0 8 0
RhoFloor.Frontier.Track103Rectangles 16 9 25 9 0 13 9
RhoFloor.Frontier.Track103Residues 15 11 26 11 0 12 11
RhoFloor.Frontier.Track103Threshold 17 5 22 8 0 12 5
RhoFloor.Frontier.Track103Transfer 8 6 14 5 0 5 6
PASS 18 modules 300 entries 192 public 108 private, 300 distinct kernel names
PASS 116 source components + 1 capstone, 0 private source theorems, 33 public helpers
PASS direct proof constants and isDefEq 116/116
PASS 42 kernel definitions reachable from RhoFloor.Track103.track103_master_capstone
Closure 38638 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository assumption scan

```text
RhoFloor.Frontier.Track103: 1 decls checked, bad=0
RhoFloor.Frontier.Track103Backward: 23 decls checked, bad=0
RhoFloor.Frontier.Track103Bridge: 14 decls checked, bad=0
RhoFloor.Frontier.Track103Clock: 11 decls checked, bad=0
RhoFloor.Frontier.Track103Coarea: 17 decls checked, bad=0
RhoFloor.Frontier.Track103Descent: 12 decls checked, bad=0
RhoFloor.Frontier.Track103Entropy: 19 decls checked, bad=0
RhoFloor.Frontier.Track103Expansion: 24 decls checked, bad=0
RhoFloor.Frontier.Track103Exterior: 8 decls checked, bad=0
RhoFloor.Frontier.Track103Floor: 8 decls checked, bad=0
RhoFloor.Frontier.Track103Game: 23 decls checked, bad=0
RhoFloor.Frontier.Track103Girth: 37 decls checked, bad=0
RhoFloor.Frontier.Track103Moments: 5 decls checked, bad=0
RhoFloor.Frontier.Track103Ports: 11 decls checked, bad=0
RhoFloor.Frontier.Track103Rectangles: 25 decls checked, bad=0
RhoFloor.Frontier.Track103Residues: 26 decls checked, bad=0
RhoFloor.Frontier.Track103Threshold: 22 decls checked, bad=0
RhoFloor.Frontier.Track103Transfer: 14 decls checked, bad=0
TOTAL: 18 modules, 300 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Adversarial checks

The isolated mutation test compiled copies of the edited library and
capstone on a separate Lean search path. Each changed audit or library
was rejected in both strict elaboration and standalone execution.
The harness required a nonzero exit and matched the expected diagnostic.
The premise test adds a False argument. The coercion test changes
the typed real zero to a rational zero. The two unreachable declarations
are private opaque constants in the library and the audit. Each command
test inserts an evaluation or a private theorem in the gap after main
or after the last command. For each of the two revised signatures,
the harness also changed the length and each of the three hashes
separately. Both audit modes rejected each change.

A separate strict Lean check applied `repeat_barrier` to the product
of a regular input and $\mathrm{Fin}(8^\ell)$ using lane-preserving
permutations and identity histories. Isolated scanner probes checked
pattern scopes across local declarations and sibling arms, named
multipliers and slice bounds, global and nonlocal resets, and guards
using comprehension targets and pattern captures.

### Mutation harness

```text
REJECT premise strict Explicit kernel type mismatch at RhoFloor.Track103.cut_tensor
REJECT premise run Explicit kernel type mismatch at RhoFloor.Track103.cut_tensor
REJECT coercion strict Explicit kernel type mismatch at RhoFloor.Track103.cut_tensor
REJECT coercion run Explicit kernel type mismatch at RhoFloor.Track103.cut_tensor
REJECT opaque strict Module inventory changed at RhoFloor.Frontier.Track103Exterior
REJECT opaque run Module inventory changed at RhoFloor.Frontier.Track103Exterior
REJECT localopaque strict Unreachable audit declaration
REJECT localopaque run Unreachable audit declaration
REJECT intereval strict Unexpected command after main
REJECT intereval run Unexpected command after main
REJECT intertheorem strict Unexpected command after main
REJECT intertheorem run Unexpected command after main
REJECT taileval strict Expected a single final body
REJECT taileval run Expected a single final body
REJECT tailtheorem strict Expected a single final body
REJECT tailtheorem run Expected a single final body
REJECT repeat_barrier_length strict BRIEF.md signature mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_length run BRIEF.md signature mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_ordinary strict BRIEF.md signature mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_ordinary run BRIEF.md signature mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_explicit strict Explicit printer mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_explicit run Explicit printer mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_kernel strict Explicit kernel type mismatch at RhoFloor.Track103.repeat_barrier
REJECT repeat_barrier_kernel run Explicit kernel type mismatch at RhoFloor.Track103.repeat_barrier
REJECT clock_example_length strict BRIEF.md signature mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_length run BRIEF.md signature mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_ordinary strict BRIEF.md signature mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_ordinary run BRIEF.md signature mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_explicit strict Explicit printer mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_explicit run Explicit printer mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_kernel strict Explicit kernel type mismatch at RhoFloor.Track103.clock_example
REJECT clock_example_kernel run Explicit kernel type mismatch at RhoFloor.Track103.clock_example
```

## Independent replay

The two final verifier runs produced byte-identical stdout. Each run
checks the hashes, the source inventory, the controls and independent
finite examples before replaying the frozen probe.

### Verifier run 1

```text
PASS CPU 0, 2 frozen inputs, 22 sealed files
PASS 116 direct components, 53 non-entry definitions and Python function reachability
PASS 792 negative controls and live counterparts
PASS independent cut, real powers, word balls, minimax, exact widths, clocks and dense bills
proxy: 1638 Fourier basis checks, 6561 medoid inequalities
non-Fourier: 576 SL2 pairs, 16 Feistel orbits, 1792 selector cases, 16 codewords
graph: 51480 star games, 52488 coarea tests, seven cube scales, three path bills, finite Dp/Ep max 1.1503
layouts: 216 tripod tests, beta=0.036473588, old ratio=0.006042201, forest floor=82.25130, cube m=10 ratio=2.70927
backward inequality: 290 mass tests, 150 refreshes, 40 girth-six histories, 256 two-stage labelings
metadata: 40 open path entries, 10320 padded widths
clocks: 90 layer budgets, 1980 heavy nodes, 38 descents
MM: 127 optimized bills, 896 exponent ledgers, 228 dense costs, 32768 feedback checks, 1048576 tiled maps
All finite checks passed.
```

### Verifier run 2

```text
PASS CPU 0, 2 frozen inputs, 22 sealed files
PASS 116 direct components, 53 non-entry definitions and Python function reachability
PASS 792 negative controls and live counterparts
PASS independent cut, real powers, word balls, minimax, exact widths, clocks and dense bills
proxy: 1638 Fourier basis checks, 6561 medoid inequalities
non-Fourier: 576 SL2 pairs, 16 Feistel orbits, 1792 selector cases, 16 codewords
graph: 51480 star games, 52488 coarea tests, seven cube scales, three path bills, finite Dp/Ep max 1.1503
layouts: 216 tripod tests, beta=0.036473588, old ratio=0.006042201, forest floor=82.25130, cube m=10 ratio=2.70927
backward inequality: 290 mass tests, 150 refreshes, 40 girth-six histories, 256 two-stage labelings
metadata: 40 open path entries, 10320 padded widths
clocks: 90 layer budgets, 1980 heavy nodes, 38 descents
MM: 127 optimized bills, 896 exponent ledgers, 228 dense costs, 32768 feedback checks, 1048576 tiled maps
All finite checks passed.
```
