# Track 104 · Lean verification record

The local base is `f9e221da08439813fd30f567784b95ba9bf04bea` on
`explore/seam-21c-np-trivalent-escape-and-avoidable-selector`.
The worktree is `/home/futurepaul/dev/bitcoinmath-wt-seam21c`.
All commands below start in its `rhofloor` directory with the project toolchain
`leanprover/lean4:v4.36.0` and the matching Mathlib dependencies.

## Frozen inputs

Both files are in `sketches/blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/`.
Whole-file SHA-256 values at the base and after verification agree.

| File | SHA-256 |
| --- | --- |
| [SEAM_REPORT.md](../../blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/SEAM_REPORT.md) | `dca769c6b39214058ac8950131c7b4cb663f2a2612e19aad4a4955d397046f8c` |
| [probe_seam21c.py](../../blueprints/seam_21c_np_trivalent_escape_and_avoidable_selector/probe_seam21c.py) | `ff24e40b1c700f94df481939ccae03561042e3419f45460f88212f8b2ed577f6` |

## Scope

* [Track104.lean](../../../RhoFloor/Frontier/Track104.lean) imports the 21 supporting
  library modules explicitly. The capstone is `RhoFloor.Track104.track104_master_capstone`.
  The root import list and project configuration are unchanged.
* [BRIEF.md](BRIEF.md) records all 172 component signatures. [PROOF_DRAFT.md](PROOF_DRAFT.md)
  describes the finite theorems and their assumptions, including the stronger additional-edit
  interpretation at report line 217 and the existential YES and universal NO clauses at line 261.
* The volume calculus starts from circuits and signed ternary factors. The cover uses
  supplied evaluation-code dimensions and zero bounds, a normalized local-map presentation
  and wire-level approximation and cost rules. The paper supplies the tower and basis algorithm.
  The uniform list and polynomial-time row verifier are hypotheses for the complexity
  interpretation of the screening theorem. There is no unconditional unrestricted power
  lower bound in this result.
* [Audit.lean](Audit.lean) compares the direct proof constants and their types by
  definitional equality. It checks each module's inventory, traverses proof and definition
  dependencies, and checks reachability of ordinary and opaque definitions from the
  capstone and the audit entry point in their respective environments. It reparses
  `main` and the final command to check immediate adjacency and end of input.
  Elaboration compares exact notation at width 120 and the explicit pretty-printer hash.
  Both passes also check signature chunk lengths and hashes and the constructor
  representation hash of each kernel type. The fresh runtime import lacks the elaborator's
  notation extensions, so this second comparison uses the recorded chunks and kernel types.
* [verify_track104.py](verify_track104.py) pins the 22 modules, audit and three Markdown files
  byte for byte, plus both frozen inputs. The verifier is the digest carrier. Its own checks
  include source reachability and file hygiene. The source scanners are regression checks
  for the covered syntax. Finite Python sequence simulation is bounded at 4096 items and
  unknown data can be treated conservatively. Kernel checks and SHA-256 pins are independent
  of these heuristics.

## Reproduction

Use Bash on the Linux host with the user systemd manager, CPU 1 and CPython 3.14.
The scope wrapper is applied separately to each invocation. The build targets only
the Track 104 entry module. Unit creation notices go to stderr. The following
transcripts retain stdout including final newlines. Cached build progress can vary.

```bash
set -eu
track104_run() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 "$@"
}
support=sketches/frontier_tracks/track104_seam21c_np_ph_trivalent_kill_and_3local_ac0
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track104_run lake build RhoFloor.Frontier.Track104
for module in RhoFloor/Frontier/Track104*.lean
do
  track104_run lake env lean "${strict[@]}" "$module"
done
track104_run lake env lean "${strict[@]}" "$support/Audit.lean"
track104_run lake env lean "${strict[@]}" --run "$support/Audit.lean"
track104_run lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track104*.lean
track104_run python3 -W error -B "$support/verify_track104.py"
track104_run python3 -W error -B "$support/verify_track104.py"
```

### Targeted build

```text
Build completed successfully (6413 jobs).
```

### All 22 library modules under strict flags

The concatenated stdout is empty. Every command exited successfully.

```text
```

### Strict audit elaboration

```text
PASS 172 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 172/172
PASS 34 kernel definitions reachable from main
PASS 172 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track104 1 0 1 1 0 1 0
RhoFloor.Frontier.Track104Adder 11 13 24 4 0 6 13
RhoFloor.Frontier.Track104Approximation 12 12 24 8 0 10 12
RhoFloor.Frontier.Track104Barriers 11 1 12 9 0 10 1
RhoFloor.Frontier.Track104Baseline 18 12 30 12 0 15 12
RhoFloor.Frontier.Track104Circuits 11 2 13 7 0 7 2
RhoFloor.Frontier.Track104Compiler 26 6 32 9 0 18 6
RhoFloor.Frontier.Track104Cover 30 11 41 14 0 20 11
RhoFloor.Frontier.Track104Degree 18 9 27 13 0 15 9
RhoFloor.Frontier.Track104Forest 20 4 24 11 0 13 4
RhoFloor.Frontier.Track104Hierarchy 16 3 19 8 0 11 3
RhoFloor.Frontier.Track104Hole 8 8 16 5 0 7 8
RhoFloor.Frontier.Track104Isolation 18 22 40 8 0 12 22
RhoFloor.Frontier.Track104Majority 13 8 21 8 0 12 8
RhoFloor.Frontier.Track104Models 4 3 7 4 0 4 3
RhoFloor.Frontier.Track104Obstruction 8 7 15 5 0 6 7
RhoFloor.Frontier.Track104Optimal 4 1 5 4 0 4 1
RhoFloor.Frontier.Track104Screen 10 0 10 4 0 7 0
RhoFloor.Frontier.Track104Sparse 10 7 17 9 0 9 7
RhoFloor.Frontier.Track104Tensor 23 6 29 12 0 15 6
RhoFloor.Frontier.Track104Transfer 23 9 32 12 0 18 7
RhoFloor.Frontier.Track104Unroll 8 0 8 6 0 6 0
PASS 22 modules 447 entries 303 public 144 private, 447 distinct kernel names
PASS 172 source components + 1 capstone, 0 private source theorems, 53 public helpers
PASS direct proof constants and isDefEq 172/172
PASS 79 kernel definitions reachable from RhoFloor.Track104.track104_master_capstone
Closure 28297 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Strict audit with runtime import

```text
PASS 172 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 172/172
PASS 34 kernel definitions reachable from main
PASS 172 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track104 1 0 1 1 0 1 0
RhoFloor.Frontier.Track104Adder 11 13 24 4 0 6 13
RhoFloor.Frontier.Track104Approximation 12 12 24 8 0 10 12
RhoFloor.Frontier.Track104Barriers 11 1 12 9 0 10 1
RhoFloor.Frontier.Track104Baseline 18 12 30 12 0 15 12
RhoFloor.Frontier.Track104Circuits 11 2 13 7 0 7 2
RhoFloor.Frontier.Track104Compiler 26 6 32 9 0 18 6
RhoFloor.Frontier.Track104Cover 30 11 41 14 0 20 11
RhoFloor.Frontier.Track104Degree 18 9 27 13 0 15 9
RhoFloor.Frontier.Track104Forest 20 4 24 11 0 13 4
RhoFloor.Frontier.Track104Hierarchy 16 3 19 8 0 11 3
RhoFloor.Frontier.Track104Hole 8 8 16 5 0 7 8
RhoFloor.Frontier.Track104Isolation 18 22 40 8 0 12 22
RhoFloor.Frontier.Track104Majority 13 8 21 8 0 12 8
RhoFloor.Frontier.Track104Models 4 3 7 4 0 4 3
RhoFloor.Frontier.Track104Obstruction 8 7 15 5 0 6 7
RhoFloor.Frontier.Track104Optimal 4 1 5 4 0 4 1
RhoFloor.Frontier.Track104Screen 10 0 10 4 0 7 0
RhoFloor.Frontier.Track104Sparse 10 7 17 9 0 9 7
RhoFloor.Frontier.Track104Tensor 23 6 29 12 0 15 6
RhoFloor.Frontier.Track104Transfer 23 9 32 12 0 18 7
RhoFloor.Frontier.Track104Unroll 8 0 8 6 0 6 0
PASS 22 modules 447 entries 303 public 144 private, 447 distinct kernel names
PASS 172 source components + 1 capstone, 0 private source theorems, 53 public helpers
PASS direct proof constants and isDefEq 172/172
PASS 79 kernel definitions reachable from RhoFloor.Track104.track104_master_capstone
Closure 28297 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 172 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track104 1 0 1 1 0 1 0
RhoFloor.Frontier.Track104Adder 11 13 24 4 0 6 13
RhoFloor.Frontier.Track104Approximation 12 12 24 8 0 10 12
RhoFloor.Frontier.Track104Barriers 11 1 12 9 0 10 1
RhoFloor.Frontier.Track104Baseline 18 12 30 12 0 15 12
RhoFloor.Frontier.Track104Circuits 11 2 13 7 0 7 2
RhoFloor.Frontier.Track104Compiler 26 6 32 9 0 18 6
RhoFloor.Frontier.Track104Cover 30 11 41 14 0 20 11
RhoFloor.Frontier.Track104Degree 18 9 27 13 0 15 9
RhoFloor.Frontier.Track104Forest 20 4 24 11 0 13 4
RhoFloor.Frontier.Track104Hierarchy 16 3 19 8 0 11 3
RhoFloor.Frontier.Track104Hole 8 8 16 5 0 7 8
RhoFloor.Frontier.Track104Isolation 18 22 40 8 0 12 22
RhoFloor.Frontier.Track104Majority 13 8 21 8 0 12 8
RhoFloor.Frontier.Track104Models 4 3 7 4 0 4 3
RhoFloor.Frontier.Track104Obstruction 8 7 15 5 0 6 7
RhoFloor.Frontier.Track104Optimal 4 1 5 4 0 4 1
RhoFloor.Frontier.Track104Screen 10 0 10 4 0 7 0
RhoFloor.Frontier.Track104Sparse 10 7 17 9 0 9 7
RhoFloor.Frontier.Track104Tensor 23 6 29 12 0 15 6
RhoFloor.Frontier.Track104Transfer 23 9 32 12 0 18 7
RhoFloor.Frontier.Track104Unroll 8 0 8 6 0 6 0
PASS 22 modules 447 entries 303 public 144 private, 447 distinct kernel names
PASS 172 source components + 1 capstone, 0 private source theorems, 53 public helpers
PASS direct proof constants and isDefEq 172/172
PASS 79 kernel definitions reachable from RhoFloor.Track104.track104_master_capstone
Closure 28297 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository assumption check

```text
RhoFloor.Frontier.Track104: 1 decls checked, bad=0
RhoFloor.Frontier.Track104Adder: 24 decls checked, bad=0
RhoFloor.Frontier.Track104Approximation: 24 decls checked, bad=0
RhoFloor.Frontier.Track104Barriers: 12 decls checked, bad=0
RhoFloor.Frontier.Track104Baseline: 30 decls checked, bad=0
RhoFloor.Frontier.Track104Circuits: 13 decls checked, bad=0
RhoFloor.Frontier.Track104Compiler: 32 decls checked, bad=0
RhoFloor.Frontier.Track104Cover: 41 decls checked, bad=0
RhoFloor.Frontier.Track104Degree: 27 decls checked, bad=0
RhoFloor.Frontier.Track104Forest: 24 decls checked, bad=0
RhoFloor.Frontier.Track104Hierarchy: 19 decls checked, bad=0
RhoFloor.Frontier.Track104Hole: 16 decls checked, bad=0
RhoFloor.Frontier.Track104Isolation: 40 decls checked, bad=0
RhoFloor.Frontier.Track104Majority: 21 decls checked, bad=0
RhoFloor.Frontier.Track104Models: 7 decls checked, bad=0
RhoFloor.Frontier.Track104Obstruction: 15 decls checked, bad=0
RhoFloor.Frontier.Track104Optimal: 5 decls checked, bad=0
RhoFloor.Frontier.Track104Screen: 10 decls checked, bad=0
RhoFloor.Frontier.Track104Sparse: 17 decls checked, bad=0
RhoFloor.Frontier.Track104Tensor: 29 decls checked, bad=0
RhoFloor.Frontier.Track104Transfer: 32 decls checked, bad=0
RhoFloor.Frontier.Track104Unroll: 8 decls checked, bad=0
TOTAL: 22 modules, 447 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Isolated mutations

The scratch runs used copies under `/tmp/track104_scratch`. Each type mutation
rebuilt the affected hierarchy module and the capstone in an isolated import
directory. Changing the natural-number cast in `large_counts` to an integer
cast and adding a `False` hypothesis both failed at the explicit kernel type
comparison. An unused private opaque in the audit failed reachability. A separate
`#eval` and a private theorem were each tested between `main` and the last
command, then separately after it. The driver required the expected diagnostics
and a failing exit code for each mutant. Its stdout follows.

```text
REJECT coercion
REJECT false_premise
REJECT opaque
REJECT interposed_eval
REJECT interposed_theorem
REJECT trailing_eval
REJECT trailing_theorem
```

The isolated source scanner harness invoked the copied verifier directly on
five Python and four Lean negative fixtures, checking the specific unused-name
error in each case. It also checked live cooperative dispatch and a live outer
reference in an else branch. These tests bypassed file digests.

```text
REJECT python_named_slice
REJECT python_range
REJECT python_nonlocal
REJECT python_c3
REJECT python_decorator
REJECT lean_opaque
REJECT lean_binder
REJECT lean_then_let
REJECT lean_then_have
PASS live cooperative super and outer reference in else
```

## Independent verifier

The two final invocations used identical sealed files. Their stdout matched
byte for byte. The single block below is the complete stdout of each run.
The negative controls include separate mutations to each of the sealed files
and both frozen inputs in memory. The finite computations use the Python standard
library and do not execute the frozen probe.

```text
PASS CPU 1, 2 frozen inputs, 26 sealed files
PASS 172 direct components, 87 non-entry definitions and Python function reachability
PASS 814 negative controls and live counterparts
PASS 6561 signed tables, 65536 alternating predicates in Z, F2 and C
PASS coordinate triples and rank-three obstruction, two corruption budgets
PASS GF(4)/GF(16) 1024 shifted fibers, 1678 checks, 12 saved bits
```
