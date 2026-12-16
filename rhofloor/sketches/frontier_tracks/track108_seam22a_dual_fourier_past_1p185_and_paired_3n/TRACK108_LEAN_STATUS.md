# Track 108 · Stage 2 verification record

The Stage 2 base is `36810bcc3ff791da828eeaf4a3894f0b7593167f` on
`explore/seam-22a-dual-fourier-past-1p185-and-paired-3n`. The two
Stage 1 inputs remain byte-identical. The Stage 2B fixes start from
`6229f9517d30fcd25788ccebc650be88d78e2fd8` and leave all Lean sources unchanged.

```text
c98145fe131ddcb3d72b5df582442a64822660c5530ab8668fbe4050e3bd9ce8  rhofloor/sketches/blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md
468a2f15e8703b64c463a96d69bafc3377a885d572db43d57f7d6f4ab6a66586  rhofloor/sketches/blueprints/seam_22a_dual_fourier_past_1p185_and_paired_3n/probe_seam22a.py
```

[BRIEF.md](BRIEF.md) contains the 169 component types in capstone order.
[PROOF_DRAFT.md](PROOF_DRAFT.md) identifies finite results, machine costs
and the hypotheses of the hierarchy, extractor and direction arguments.
There are 24 supporting modules and one umbrella. The Lake manifest and
root library module are unchanged.

## Reproduction

Use Lean 4.36.0, the checkout's dependency versions and CPython 3.14.10
on Linux with user systemd and cgroup v2. Start in `rhofloor`.
Each run checks its own resource settings. All descendant processes,
including Lake and both Lean audit modes, inherit them.

```bash
set -e
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 bash -lc '
  set -e
  D=sketches/frontier_tracks/track108_seam22a_dual_fourier_past_1p185_and_paired_3n
  python3 -W error -B "$D/verify_track108.py"
  python3 -W error -B "$D/verify_track108.py"
  lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track108*.lean
'
```

The verifier builds only `RhoFloor.Frontier.Track108` and its dependencies.
It obtains the package search path through Lake and strictly elaborates
each Track 108 source with `-DautoImplicit=false -DrelaxedAutoImplicit=false
-DwarningAsError=true`. It checks the ordinary and standalone audit outputs
against the records below. The final two Python invocations exited zero
with empty stderr and identical stdout. The systemd scope announcement
is outside the verifier process.

## Scanner contract

SHA-256 pins cover the exact source inventory, including this record.
Before reading source bytes, the verifier compares paths relative to
`rhofloor` with the pinned set of 25 library and five sketch files.
An isolated control places a clean copy of `Track108Clock.lean` in the
sketch and adds a heartbeat override to the library copy. The extra
sketch path must trigger an inventory error before digest checks.
The verifier's own digest is computed after replacing its single self-hash
field with 64 zeroes. The hashes fix every line. An independent physical
line ceiling below 1,500 applies to every file. The verifier checks the
local-URL ban on all files and case-insensitive raw banned strings on
all new Lean sources, including comments.

The Lean source pass masks nested comments, strings and character literals.
It parses declaration heads, namespace and import visibility, private scope,
typed receivers, nested binders and local shadowing in the conventions
of this track. Imported library declarations come from earlier tracks.
Definitions and abbreviations must be reachable from statements or proofs,
and audit definitions from main. The umbrella import list, types and direct
proof constants must cover exactly the public component theorems. This
source analysis is a regression check for the supported syntax.
The separate kernel pass inspects all actual declarations, including private
and generated entries, traverses types and values, rejects opaque entries
and verifies definition reachability without relying on source token matches.

The Python pass parses the AST and follows reaching definitions in evaluation
order. It models nested scopes, imports, aliases, methods and inheritance,
pattern binding, tuple and starred assignments, comprehensions, branching,
loop transfers and exceptions. Known small iterables are unrolled up to 256
elements. Paired fixtures check empty and nonempty ranges assigned to
a name, including two-argument ranges and negative steps. Unknown
expressions can have multiple abstract values. The checks target unused
functions and dead references within this static model.
Dynamic reflection and arbitrary program behavior lie outside its contract.
The Python fixtures are analyzed without executing their bodies.

The audit compares the whole printed signature block and checks independent
hashes of the explicit printer and kernel expression representation. It
matches each leaf with a direct proof constant and tests definitional equality.
The final command reparses main, requires adjacency and checks end of input.
The verifier additionally builds isolated altered sources under a temporary
directory. The seven live rejection cases are a Nat-to-Real power inequality,
a private opaque library entry, a private opaque audit entry, an interposed
evaluation, an interposed theorem, a trailing evaluation and a trailing
opaque entry. Each case must fail with its expected diagnostic in both modes.

## Finite replays

After checking the frozen source digest, the harness loads only imports,
RNG and counter initializers and function definitions from the frozen AST.
It calls the eight checking functions in their original order. The frozen
module's top-level affinity, niceness and address-space assertions and its
main program are never executed. All checks run on Core 2 with assertions,
warning errors and disabled bytecode. The seed is 220428. The circuit groups
contain 4,096 one-gate cases, 16,384 two-gate cases and 2,252 additional
cases. There are also 240 representation and cyclic trials, 480 special
linear trials, 2,864 triangular mask checks, power checks, depth tests,
obstruction tests and finite field and adaptive tree checks.

A fresh stream with seed 1082201 builds 256 additional instances per
comparison. It uses a separate affine evaluator and pointwise trace loop
for single and paired answers, counts unrestricted product solutions
directly including the empty case, and compares the sorted generated mask
list with full filtering including multiplicity. All enumerations are finite.
They provide checks on normalization and scheduling, without proving uniform
asymptotic claims.

## Captured output

The strict library loop has empty stdout. The build used a warm cache.
The independent repository foundation checker received only the new modules.

### Targeted build

```text
Build completed successfully (6465 jobs).
```

### Module audit

```text
PASS 169 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 169/169
PASS 37 kernel definitions reachable from main
PASS 169 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track108 1 0 1 1 0 1 0
RhoFloor.Frontier.Track108Additive 12 3 15 9 0 11 3
RhoFloor.Frontier.Track108Base 4 1 5 4 0 4 1
RhoFloor.Frontier.Track108Clock 21 6 27 11 0 17 6
RhoFloor.Frontier.Track108Cost 4 0 4 4 0 4 0
RhoFloor.Frontier.Track108Cyclic 8 1 9 8 0 8 1
RhoFloor.Frontier.Track108Depth 17 3 20 11 0 16 3
RhoFloor.Frontier.Track108Directions 16 3 19 8 0 12 3
RhoFloor.Frontier.Track108Entropy 4 5 9 4 0 4 5
RhoFloor.Frontier.Track108Mass 8 0 8 5 0 7 0
RhoFloor.Frontier.Track108Modular 17 11 28 9 0 12 10
RhoFloor.Frontier.Track108Moments 10 3 13 10 0 10 3
RhoFloor.Frontier.Track108Packing 8 6 14 7 0 7 6
RhoFloor.Frontier.Track108Pair 13 5 18 11 0 12 5
RhoFloor.Frontier.Track108Return 16 20 36 10 0 12 20
RhoFloor.Frontier.Track108Reverse 14 7 21 8 0 10 7
RhoFloor.Frontier.Track108Routing 13 3 16 8 0 10 3
RhoFloor.Frontier.Track108Scan 4 1 5 2 0 3 1
RhoFloor.Frontier.Track108Selector 8 3 11 7 0 7 3
RhoFloor.Frontier.Track108Splits 12 4 16 8 0 11 4
RhoFloor.Frontier.Track108Streams 13 8 21 8 0 11 8
RhoFloor.Frontier.Track108Trace 6 4 10 4 0 4 4
RhoFloor.Frontier.Track108Transfer 7 0 7 3 0 4 0
RhoFloor.Frontier.Track108Transform 5 4 9 5 0 5 4
RhoFloor.Frontier.Track108Walsh 10 7 17 5 0 7 7
PASS 25 modules 359 entries 251 public 108 private, 359 distinct kernel names
PASS 169 source components + 1 capstone, 0 private source theorems, 39 public helpers
PASS direct proof constants and isDefEq 169/169
PASS 43 kernel definitions reachable from RhoFloor.Track108.track108_master_capstone
Closure 32557 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Standalone audit

```text
PASS 169 kernel signatures match BRIEF.md and explicit type hashes
PASS direct proof constants and isDefEq 169/169
PASS 37 kernel definitions reachable from main
PASS 169 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track108 1 0 1 1 0 1 0
RhoFloor.Frontier.Track108Additive 12 3 15 9 0 11 3
RhoFloor.Frontier.Track108Base 4 1 5 4 0 4 1
RhoFloor.Frontier.Track108Clock 21 6 27 11 0 17 6
RhoFloor.Frontier.Track108Cost 4 0 4 4 0 4 0
RhoFloor.Frontier.Track108Cyclic 8 1 9 8 0 8 1
RhoFloor.Frontier.Track108Depth 17 3 20 11 0 16 3
RhoFloor.Frontier.Track108Directions 16 3 19 8 0 12 3
RhoFloor.Frontier.Track108Entropy 4 5 9 4 0 4 5
RhoFloor.Frontier.Track108Mass 8 0 8 5 0 7 0
RhoFloor.Frontier.Track108Modular 17 11 28 9 0 12 10
RhoFloor.Frontier.Track108Moments 10 3 13 10 0 10 3
RhoFloor.Frontier.Track108Packing 8 6 14 7 0 7 6
RhoFloor.Frontier.Track108Pair 13 5 18 11 0 12 5
RhoFloor.Frontier.Track108Return 16 20 36 10 0 12 20
RhoFloor.Frontier.Track108Reverse 14 7 21 8 0 10 7
RhoFloor.Frontier.Track108Routing 13 3 16 8 0 10 3
RhoFloor.Frontier.Track108Scan 4 1 5 2 0 3 1
RhoFloor.Frontier.Track108Selector 8 3 11 7 0 7 3
RhoFloor.Frontier.Track108Splits 12 4 16 8 0 11 4
RhoFloor.Frontier.Track108Streams 13 8 21 8 0 11 8
RhoFloor.Frontier.Track108Trace 6 4 10 4 0 4 4
RhoFloor.Frontier.Track108Transfer 7 0 7 3 0 4 0
RhoFloor.Frontier.Track108Transform 5 4 9 5 0 5 4
RhoFloor.Frontier.Track108Walsh 10 7 17 5 0 7 7
PASS 25 modules 359 entries 251 public 108 private, 359 distinct kernel names
PASS 169 source components + 1 capstone, 0 private source theorems, 39 public helpers
PASS direct proof constants and isDefEq 169/169
PASS 43 kernel definitions reachable from RhoFloor.Track108.track108_master_capstone
Closure 32557 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 169 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track108 1 0 1 1 0 1 0
RhoFloor.Frontier.Track108Additive 12 3 15 9 0 11 3
RhoFloor.Frontier.Track108Base 4 1 5 4 0 4 1
RhoFloor.Frontier.Track108Clock 21 6 27 11 0 17 6
RhoFloor.Frontier.Track108Cost 4 0 4 4 0 4 0
RhoFloor.Frontier.Track108Cyclic 8 1 9 8 0 8 1
RhoFloor.Frontier.Track108Depth 17 3 20 11 0 16 3
RhoFloor.Frontier.Track108Directions 16 3 19 8 0 12 3
RhoFloor.Frontier.Track108Entropy 4 5 9 4 0 4 5
RhoFloor.Frontier.Track108Mass 8 0 8 5 0 7 0
RhoFloor.Frontier.Track108Modular 17 11 28 9 0 12 10
RhoFloor.Frontier.Track108Moments 10 3 13 10 0 10 3
RhoFloor.Frontier.Track108Packing 8 6 14 7 0 7 6
RhoFloor.Frontier.Track108Pair 13 5 18 11 0 12 5
RhoFloor.Frontier.Track108Return 16 20 36 10 0 12 20
RhoFloor.Frontier.Track108Reverse 14 7 21 8 0 10 7
RhoFloor.Frontier.Track108Routing 13 3 16 8 0 10 3
RhoFloor.Frontier.Track108Scan 4 1 5 2 0 3 1
RhoFloor.Frontier.Track108Selector 8 3 11 7 0 7 3
RhoFloor.Frontier.Track108Splits 12 4 16 8 0 11 4
RhoFloor.Frontier.Track108Streams 13 8 21 8 0 11 8
RhoFloor.Frontier.Track108Trace 6 4 10 4 0 4 4
RhoFloor.Frontier.Track108Transfer 7 0 7 3 0 4 0
RhoFloor.Frontier.Track108Transform 5 4 9 5 0 5 4
RhoFloor.Frontier.Track108Walsh 10 7 17 5 0 7 7
PASS 25 modules 359 entries 251 public 108 private, 359 distinct kernel names
PASS 169 source components + 1 capstone, 0 private source theorems, 39 public helpers
PASS direct proof constants and isDefEq 169/169
PASS 43 kernel definitions reachable from RhoFloor.Track108.track108_master_capstone
Closure 32557 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository foundation check

```text
RhoFloor.Frontier.Track108: 1 decls checked, bad=0
RhoFloor.Frontier.Track108Additive: 15 decls checked, bad=0
RhoFloor.Frontier.Track108Base: 5 decls checked, bad=0
RhoFloor.Frontier.Track108Clock: 27 decls checked, bad=0
RhoFloor.Frontier.Track108Cost: 4 decls checked, bad=0
RhoFloor.Frontier.Track108Cyclic: 9 decls checked, bad=0
RhoFloor.Frontier.Track108Depth: 20 decls checked, bad=0
RhoFloor.Frontier.Track108Directions: 19 decls checked, bad=0
RhoFloor.Frontier.Track108Entropy: 9 decls checked, bad=0
RhoFloor.Frontier.Track108Mass: 8 decls checked, bad=0
RhoFloor.Frontier.Track108Modular: 28 decls checked, bad=0
RhoFloor.Frontier.Track108Moments: 13 decls checked, bad=0
RhoFloor.Frontier.Track108Packing: 14 decls checked, bad=0
RhoFloor.Frontier.Track108Pair: 18 decls checked, bad=0
RhoFloor.Frontier.Track108Return: 36 decls checked, bad=0
RhoFloor.Frontier.Track108Reverse: 21 decls checked, bad=0
RhoFloor.Frontier.Track108Routing: 16 decls checked, bad=0
RhoFloor.Frontier.Track108Scan: 5 decls checked, bad=0
RhoFloor.Frontier.Track108Selector: 11 decls checked, bad=0
RhoFloor.Frontier.Track108Splits: 16 decls checked, bad=0
RhoFloor.Frontier.Track108Streams: 21 decls checked, bad=0
RhoFloor.Frontier.Track108Trace: 10 decls checked, bad=0
RhoFloor.Frontier.Track108Transfer: 7 decls checked, bad=0
RhoFloor.Frontier.Track108Transform: 9 decls checked, bad=0
RhoFloor.Frontier.Track108Walsh: 17 decls checked, bad=0
TOTAL: 25 modules, 359 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Verifier run 1

```text
PASS CPU 2, one thread, 8 GiB, no swap, 2 frozen inputs, 30 sealed files
PASS 169 direct components, 53 non-entry definitions and Python function reachability
PASS 657 negative controls and live counterparts
PASS frozen functions on CPU 2, 22732 circuits, 480 linear trials, 2864 mask tests
PASS 256 fresh comparisons each for single, paired, cyclic and reverse masks
PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations
PASS 7 isolated Lean mutations rejected in both modes
```

### Verifier run 2

```text
PASS CPU 2, one thread, 8 GiB, no swap, 2 frozen inputs, 30 sealed files
PASS 169 direct components, 53 non-entry definitions and Python function reachability
PASS 657 negative controls and live counterparts
PASS frozen functions on CPU 2, 22732 circuits, 480 linear trials, 2864 mask tests
PASS 256 fresh comparisons each for single, paired, cyclic and reverse masks
PASS strict modules, elaboration and --run, kernel types, reachability and standard foundations
PASS 7 isolated Lean mutations rejected in both modes
```
