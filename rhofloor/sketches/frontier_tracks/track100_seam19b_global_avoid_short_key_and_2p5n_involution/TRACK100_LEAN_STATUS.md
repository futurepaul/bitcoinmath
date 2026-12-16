# Track 100 · Lean status

The local checks passed on Lean 4.36.0, Mathlib 4.36.0 and Python 3.14.10 on Linux.
The parent commit is `5cad65f6ef958d5ad0a8522fbf64369e15250a87` on
`explore/seam-19b-global-whitebox-dag-avoid-and-joint-charts`.
This is the Stage 2 implementation record. Independent review is a separate step.

## What the checks establish

The capstone contains 154 public component theorems over 30 library modules
including the umbrella. The kernel closure contains precisely the standard
foundations propext, Classical.choice and Quot.sound. The two audits check
private entries too. Strict per-file elaboration produced zero bytes of stdout.
The finite polynomial theorem is unconditional, and yields the 78,366,947
lower bound, including the 1,591,971 margin after tripling. See the
[brief](BRIEF.md) for the precise signatures and the [proof notes](PROOF_DRAFT.md)
for the imported volume premise, decoder coverage and cost contracts,
probability assumptions, resource-class closure, and asymptotic arguments.
The proof gives existence and finite dimensional bounds. It does not extract
the full uniform evaluator or an executable matching decoder.

In an isolated scratch copy I separately elaborated two modified libraries
and their capstones. I changed `empirical_rate (k : ℝ)` to a natural-number
binder and then tested a fresh copy with an additional `(_absurd : False)`
binder. Both strict and runtime invocations rejected both modifications with
an explicit kernel type mismatch. Both modes rejected an edited signature
in the brief, a trailing private definition, a trailing private opaque
constant, a trailing evaluation command, and an unused private definition
or opaque constant before main. The last two tests hit the kernel
reachability check and the three trailing tests hit the source boundary.
The independent verifier also runs its own mutation suite.

An earlier standalone run hit the memory limit when a witness imported
the entire Mathlib umbrella transitively. The final witness uses a direct
four-cube calculation. All commands below passed with the original cap.

## Reproduction

From `rhofloor` run the following shell block. Only the named target is built.
The build output records an up-to-date invocation after the dependency build.
The six text blocks below contain the exact command stdout in order. Progress
messages and systemd scope identifiers go to stderr. The runtime invocation
first executes the elaboration checks, then imports the modules in a fresh
private environment.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 bash -ec '
T=sketches/frontier_tracks/track100_seam19b_global_avoid_short_key_and_2p5n_involution
lake build RhoFloor.Frontier.Track100
for f in RhoFloor/Frontier/Track100*.lean; do
  lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"
done
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$T/Audit.lean"
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$T/Audit.lean"
lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track100*.lean
python3 -W error -B "$T/verify_track100.py"
'
```

## Targeted build

```text
Build completed successfully (7979 jobs).
```

## Strict library elaboration

```text
```

## Strict audit elaboration

```text
PASS 154 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track100 1 0 1 1 0 1 0
RhoFloor.Frontier.Track100Avoid 12 6 18 7 0 8 6
RhoFloor.Frontier.Track100Charts 11 1 12 8 0 9 1
RhoFloor.Frontier.Track100Correction 2 0 2 2 0 2 0
RhoFloor.Frontier.Track100Cyclotomic 2 3 5 2 0 2 3
RhoFloor.Frontier.Track100Decoder 10 2 12 10 0 10 2
RhoFloor.Frontier.Track100Directional 6 7 13 4 0 5 7
RhoFloor.Frontier.Track100Existence 2 8 10 2 2 2 8
RhoFloor.Frontier.Track100Field 9 9 18 3 0 8 8
RhoFloor.Frontier.Track100Finite 7 6 13 7 1 7 6
RhoFloor.Frontier.Track100Flags 4 13 17 4 1 4 12
RhoFloor.Frontier.Track100Frontier 9 4 13 9 0 9 4
RhoFloor.Frontier.Track100Gram 5 3 8 5 0 5 3
RhoFloor.Frontier.Track100Grid 3 6 9 3 3 3 6
RhoFloor.Frontier.Track100Guard 7 13 20 6 0 6 12
RhoFloor.Frontier.Track100Isolation 10 18 28 4 4 6 17
RhoFloor.Frontier.Track100Masks 7 3 10 5 1 5 3
RhoFloor.Frontier.Track100Moore 8 3 11 4 0 7 3
RhoFloor.Frontier.Track100Padding 11 4 15 6 0 8 4
RhoFloor.Frontier.Track100Polynomial 5 7 12 4 0 5 7
RhoFloor.Frontier.Track100Restricted 6 13 19 5 0 5 13
RhoFloor.Frontier.Track100Selector 4 1 5 3 0 3 0
RhoFloor.Frontier.Track100ShortKey 16 24 40 11 0 12 24
RhoFloor.Frontier.Track100Switch 6 1 7 4 1 5 1
RhoFloor.Frontier.Track100Tails 4 7 11 4 0 4 7
RhoFloor.Frontier.Track100Tower 19 4 23 15 0 17 4
RhoFloor.Frontier.Track100Transfer 4 9 13 3 2 3 8
RhoFloor.Frontier.Track100TwoPoint 8 23 31 5 5 5 23
RhoFloor.Frontier.Track100Uniform 3 2 5 3 0 3 2
RhoFloor.Frontier.Track100Witnesses 7 0 7 6 0 7 0
PASS 30 modules 408 entries 208 public 200 private, 408 distinct kernel names
PASS 154 source components + 1 capstone, 20 private source theorems, 21 public helpers
PASS direct proof constants and isDefEq 154/154
PASS 38 kernel definitions reachable from RhoFloor.Track100.track100_master_capstone
Closure 60211 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 34 kernel definitions reachable from main
```

## Standalone audit

```text
PASS 154 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track100 1 0 1 1 0 1 0
RhoFloor.Frontier.Track100Avoid 12 6 18 7 0 8 6
RhoFloor.Frontier.Track100Charts 11 1 12 8 0 9 1
RhoFloor.Frontier.Track100Correction 2 0 2 2 0 2 0
RhoFloor.Frontier.Track100Cyclotomic 2 3 5 2 0 2 3
RhoFloor.Frontier.Track100Decoder 10 2 12 10 0 10 2
RhoFloor.Frontier.Track100Directional 6 7 13 4 0 5 7
RhoFloor.Frontier.Track100Existence 2 8 10 2 2 2 8
RhoFloor.Frontier.Track100Field 9 9 18 3 0 8 8
RhoFloor.Frontier.Track100Finite 7 6 13 7 1 7 6
RhoFloor.Frontier.Track100Flags 4 13 17 4 1 4 12
RhoFloor.Frontier.Track100Frontier 9 4 13 9 0 9 4
RhoFloor.Frontier.Track100Gram 5 3 8 5 0 5 3
RhoFloor.Frontier.Track100Grid 3 6 9 3 3 3 6
RhoFloor.Frontier.Track100Guard 7 13 20 6 0 6 12
RhoFloor.Frontier.Track100Isolation 10 18 28 4 4 6 17
RhoFloor.Frontier.Track100Masks 7 3 10 5 1 5 3
RhoFloor.Frontier.Track100Moore 8 3 11 4 0 7 3
RhoFloor.Frontier.Track100Padding 11 4 15 6 0 8 4
RhoFloor.Frontier.Track100Polynomial 5 7 12 4 0 5 7
RhoFloor.Frontier.Track100Restricted 6 13 19 5 0 5 13
RhoFloor.Frontier.Track100Selector 4 1 5 3 0 3 0
RhoFloor.Frontier.Track100ShortKey 16 24 40 11 0 12 24
RhoFloor.Frontier.Track100Switch 6 1 7 4 1 5 1
RhoFloor.Frontier.Track100Tails 4 7 11 4 0 4 7
RhoFloor.Frontier.Track100Tower 19 4 23 15 0 17 4
RhoFloor.Frontier.Track100Transfer 4 9 13 3 2 3 8
RhoFloor.Frontier.Track100TwoPoint 8 23 31 5 5 5 23
RhoFloor.Frontier.Track100Uniform 3 2 5 3 0 3 2
RhoFloor.Frontier.Track100Witnesses 7 0 7 6 0 7 0
PASS 30 modules 408 entries 208 public 200 private, 408 distinct kernel names
PASS 154 source components + 1 capstone, 20 private source theorems, 21 public helpers
PASS direct proof constants and isDefEq 154/154
PASS 38 kernel definitions reachable from RhoFloor.Track100.track100_master_capstone
Closure 60211 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 34 kernel definitions reachable from main
PASS 154 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track100 1 0 1 1 0 1 0
RhoFloor.Frontier.Track100Avoid 12 6 18 7 0 8 6
RhoFloor.Frontier.Track100Charts 11 1 12 8 0 9 1
RhoFloor.Frontier.Track100Correction 2 0 2 2 0 2 0
RhoFloor.Frontier.Track100Cyclotomic 2 3 5 2 0 2 3
RhoFloor.Frontier.Track100Decoder 10 2 12 10 0 10 2
RhoFloor.Frontier.Track100Directional 6 7 13 4 0 5 7
RhoFloor.Frontier.Track100Existence 2 8 10 2 2 2 8
RhoFloor.Frontier.Track100Field 9 9 18 3 0 8 8
RhoFloor.Frontier.Track100Finite 7 6 13 7 1 7 6
RhoFloor.Frontier.Track100Flags 4 13 17 4 1 4 12
RhoFloor.Frontier.Track100Frontier 9 4 13 9 0 9 4
RhoFloor.Frontier.Track100Gram 5 3 8 5 0 5 3
RhoFloor.Frontier.Track100Grid 3 6 9 3 3 3 6
RhoFloor.Frontier.Track100Guard 7 13 20 6 0 6 12
RhoFloor.Frontier.Track100Isolation 10 18 28 4 4 6 17
RhoFloor.Frontier.Track100Masks 7 3 10 5 1 5 3
RhoFloor.Frontier.Track100Moore 8 3 11 4 0 7 3
RhoFloor.Frontier.Track100Padding 11 4 15 6 0 8 4
RhoFloor.Frontier.Track100Polynomial 5 7 12 4 0 5 7
RhoFloor.Frontier.Track100Restricted 6 13 19 5 0 5 13
RhoFloor.Frontier.Track100Selector 4 1 5 3 0 3 0
RhoFloor.Frontier.Track100ShortKey 16 24 40 11 0 12 24
RhoFloor.Frontier.Track100Switch 6 1 7 4 1 5 1
RhoFloor.Frontier.Track100Tails 4 7 11 4 0 4 7
RhoFloor.Frontier.Track100Tower 19 4 23 15 0 17 4
RhoFloor.Frontier.Track100Transfer 4 9 13 3 2 3 8
RhoFloor.Frontier.Track100TwoPoint 8 23 31 5 5 5 23
RhoFloor.Frontier.Track100Uniform 3 2 5 3 0 3 2
RhoFloor.Frontier.Track100Witnesses 7 0 7 6 0 7 0
PASS 30 modules 408 entries 208 public 200 private, 408 distinct kernel names
PASS 154 source components + 1 capstone, 20 private source theorems, 21 public helpers
PASS direct proof constants and isDefEq 154/154
PASS 38 kernel definitions reachable from RhoFloor.Track100.track100_master_capstone
Closure 60211 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository foundation audit on Track 100

```text
RhoFloor.Frontier.Track100: 1 decls checked, bad=0
RhoFloor.Frontier.Track100Avoid: 18 decls checked, bad=0
RhoFloor.Frontier.Track100Charts: 12 decls checked, bad=0
RhoFloor.Frontier.Track100Correction: 2 decls checked, bad=0
RhoFloor.Frontier.Track100Cyclotomic: 5 decls checked, bad=0
RhoFloor.Frontier.Track100Decoder: 12 decls checked, bad=0
RhoFloor.Frontier.Track100Directional: 13 decls checked, bad=0
RhoFloor.Frontier.Track100Existence: 10 decls checked, bad=0
RhoFloor.Frontier.Track100Field: 18 decls checked, bad=0
RhoFloor.Frontier.Track100Finite: 13 decls checked, bad=0
RhoFloor.Frontier.Track100Flags: 17 decls checked, bad=0
RhoFloor.Frontier.Track100Frontier: 13 decls checked, bad=0
RhoFloor.Frontier.Track100Gram: 8 decls checked, bad=0
RhoFloor.Frontier.Track100Grid: 9 decls checked, bad=0
RhoFloor.Frontier.Track100Guard: 20 decls checked, bad=0
RhoFloor.Frontier.Track100Isolation: 28 decls checked, bad=0
RhoFloor.Frontier.Track100Masks: 10 decls checked, bad=0
RhoFloor.Frontier.Track100Moore: 11 decls checked, bad=0
RhoFloor.Frontier.Track100Padding: 15 decls checked, bad=0
RhoFloor.Frontier.Track100Polynomial: 12 decls checked, bad=0
RhoFloor.Frontier.Track100Restricted: 19 decls checked, bad=0
RhoFloor.Frontier.Track100Selector: 5 decls checked, bad=0
RhoFloor.Frontier.Track100ShortKey: 40 decls checked, bad=0
RhoFloor.Frontier.Track100Switch: 7 decls checked, bad=0
RhoFloor.Frontier.Track100Tails: 11 decls checked, bad=0
RhoFloor.Frontier.Track100Tower: 23 decls checked, bad=0
RhoFloor.Frontier.Track100Transfer: 13 decls checked, bad=0
RhoFloor.Frontier.Track100TwoPoint: 31 decls checked, bad=0
RhoFloor.Frontier.Track100Uniform: 5 decls checked, bad=0
RhoFloor.Frontier.Track100Witnesses: 7 decls checked, bad=0
TOTAL: 30 modules, 408 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier

```text
PASS primes 509 65537, coefficient 104 mod 509, scalar 45008538, T 78366947, 3T-7N 1591971
PASS 43680 tables, 23040 zero-mask paths, 12 shortened budgets, degree-12 margins
PASS N=10 joint groups (flats, minimum hits) [(697004, 5), (697004, 6)], rank 372
PASS CPU 1, hashes 2/2 frozen + 33 pinned, 30 modules plus Audit, raw bans 0, unused Python functions 0
PASS 154 public components plus capstone, 46 non-entry definitions and abbreviations, unused 0
PASS 448 category-checked negative controls
```
