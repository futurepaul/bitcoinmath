# Track 98 · Lean status

Stage 2 was checked on branch `explore/seam-18d-polykey-derandomization-and-rr-barrier` above Stage 1 commit `4d59e3424553cf1ca67c72e2551c1438ecde4cc2`. The additions are 16 library modules and five track files. The root import list and both frozen inputs are unchanged. See [BRIEF.md](BRIEF.md) for the two SHA-256 values and the captured kernel signatures and [PROOF_DRAFT.md](PROOF_DRAFT.md) for the hypotheses and finite models.

## Result

Lean 4.36.0 with Mathlib 4.36.0 checked the 96-component capstone and the repository foundation audit checked all 255 module entries, including generated and private bodies. The only foundations found were propext, Classical.choice and Quot.sound. These checks establish the displayed finite and conditional theorems. The raw transcript algorithm for all polynomial keys, the machine-class inputs and the analytic and sampling hypotheses still require the instantiations described in the proof guide.

Both audit invocations execute the final elaborator command. It checks end of input twice, reproduces the exact brief signatures, runs the private-module audit and checks reachability from main. The executable invocation additionally runs main after elaboration, so the repeated output below is intentional. Each component has an independent name, rendered length, rendered hash and full kernel expression hash. The module audit checks every leaf and proof constant, including implicit parameters. Reachability includes both ordinary and opaque definitions. The kernel counts include generated definitions. The Python count covers source definitions and abbreviations other than main.

During development both modes rejected a rebuilt component with an added false premise and a change from real to rational arguments in the feasibility theorem. Both modes also rejected unused private definitions and opaque declarations inserted before the last command and trailing private definitions, opaque declarations and evaluation commands. The Python controls check the intended rejection categories, as well as accepted examples for binders, methods, aliases, decorators and call results. The scanner is a static check for the tested source forms. Full-file SHA-256 pins protect the two inputs, all library sources, the audit, the brief and the proof guide.

## Reproduction

Run from `rhofloor` with Python 3.14 and the repository toolchain. The resource wrapper sends its transient unit identifiers to stderr. The targeted build output is a warm build. Each strict library invocation had zero bytes of stdout. The signature driver in the brief was separately elaborated and its stdout compared byte for byte against the brief. The command outputs below preserve final newlines.

```bash
set -e
function track98_scope() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
D=sketches/frontier_tracks/track98_seam18d_polykey_avoid_omin_and_global_charts
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
track98_scope lake build RhoFloor.Frontier.Track98
for f in RhoFloor/Frontier/Track98*.lean
do
  track98_scope lake env lean "${strict[@]}" "$f"
done
track98_scope lake env lean "${strict[@]}" "$D/Audit.lean"
track98_scope lake env lean "${strict[@]}" --run "$D/Audit.lean"
track98_scope lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track98*.lean
track98_scope python3 -W error -B "$D/verify_track98.py"
```

## Targeted Lake build

```text
Build completed successfully (5551 jobs).
```

## Strict library checks in path order

```text
```

## Strict Audit.lean elaboration

```text
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track98 1 0 1 1 0 1 0
RhoFloor.Frontier.Track98Bridge 4 1 5 4 0 4 1
RhoFloor.Frontier.Track98Budget 20 23 43 13 0 15 23
RhoFloor.Frontier.Track98Charts 18 3 21 10 0 14 3
RhoFloor.Frontier.Track98Codec 6 2 8 6 0 6 2
RhoFloor.Frontier.Track98Coverage 16 12 28 9 0 10 12
RhoFloor.Frontier.Track98Entropy 7 13 20 4 1 5 13
RhoFloor.Frontier.Track98Example 14 7 21 5 1 11 7
RhoFloor.Frontier.Track98Fibers 11 3 14 6 0 7 3
RhoFloor.Frontier.Track98Global 5 5 10 3 0 4 5
RhoFloor.Frontier.Track98Labels 12 2 14 7 0 9 2
RhoFloor.Frontier.Track98Leaves 2 6 8 2 2 2 6
RhoFloor.Frontier.Track98Minimum 14 4 18 6 0 9 4
RhoFloor.Frontier.Track98Selection 4 2 6 4 0 4 2
RhoFloor.Frontier.Track98Transport 9 7 16 9 0 9 7
RhoFloor.Frontier.Track98Tree 17 5 22 8 0 12 5
PASS 16 modules 255 entries 160 public 95 private, 255 distinct kernel names
PASS 96 source components + 1 capstone, 4 private source theorems, 25 public helpers
PASS direct proof constants and isDefEq 96/96
PASS 38 kernel definitions reachable from RhoFloor.Track98.track98_master_capstone
Closure 37911 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 33 kernel definitions reachable from main
```

## Audit.lean with --run

```text
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track98 1 0 1 1 0 1 0
RhoFloor.Frontier.Track98Bridge 4 1 5 4 0 4 1
RhoFloor.Frontier.Track98Budget 20 23 43 13 0 15 23
RhoFloor.Frontier.Track98Charts 18 3 21 10 0 14 3
RhoFloor.Frontier.Track98Codec 6 2 8 6 0 6 2
RhoFloor.Frontier.Track98Coverage 16 12 28 9 0 10 12
RhoFloor.Frontier.Track98Entropy 7 13 20 4 1 5 13
RhoFloor.Frontier.Track98Example 14 7 21 5 1 11 7
RhoFloor.Frontier.Track98Fibers 11 3 14 6 0 7 3
RhoFloor.Frontier.Track98Global 5 5 10 3 0 4 5
RhoFloor.Frontier.Track98Labels 12 2 14 7 0 9 2
RhoFloor.Frontier.Track98Leaves 2 6 8 2 2 2 6
RhoFloor.Frontier.Track98Minimum 14 4 18 6 0 9 4
RhoFloor.Frontier.Track98Selection 4 2 6 4 0 4 2
RhoFloor.Frontier.Track98Transport 9 7 16 9 0 9 7
RhoFloor.Frontier.Track98Tree 17 5 22 8 0 12 5
PASS 16 modules 255 entries 160 public 95 private, 255 distinct kernel names
PASS 96 source components + 1 capstone, 4 private source theorems, 25 public helpers
PASS direct proof constants and isDefEq 96/96
PASS 38 kernel definitions reachable from RhoFloor.Track98.track98_master_capstone
Closure 37911 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS 33 kernel definitions reachable from main
PASS 96 kernel signatures match BRIEF.md and explicit type hashes
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track98 1 0 1 1 0 1 0
RhoFloor.Frontier.Track98Bridge 4 1 5 4 0 4 1
RhoFloor.Frontier.Track98Budget 20 23 43 13 0 15 23
RhoFloor.Frontier.Track98Charts 18 3 21 10 0 14 3
RhoFloor.Frontier.Track98Codec 6 2 8 6 0 6 2
RhoFloor.Frontier.Track98Coverage 16 12 28 9 0 10 12
RhoFloor.Frontier.Track98Entropy 7 13 20 4 1 5 13
RhoFloor.Frontier.Track98Example 14 7 21 5 1 11 7
RhoFloor.Frontier.Track98Fibers 11 3 14 6 0 7 3
RhoFloor.Frontier.Track98Global 5 5 10 3 0 4 5
RhoFloor.Frontier.Track98Labels 12 2 14 7 0 9 2
RhoFloor.Frontier.Track98Leaves 2 6 8 2 2 2 6
RhoFloor.Frontier.Track98Minimum 14 4 18 6 0 9 4
RhoFloor.Frontier.Track98Selection 4 2 6 4 0 4 2
RhoFloor.Frontier.Track98Transport 9 7 16 9 0 9 7
RhoFloor.Frontier.Track98Tree 17 5 22 8 0 12 5
PASS 16 modules 255 entries 160 public 95 private, 255 distinct kernel names
PASS 96 source components + 1 capstone, 4 private source theorems, 25 public helpers
PASS direct proof constants and isDefEq 96/96
PASS 38 kernel definitions reachable from RhoFloor.Track98.track98_master_capstone
Closure 37911 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository foundation audit for Track 98

```text
RhoFloor.Frontier.Track98: 1 decls checked, bad=0
RhoFloor.Frontier.Track98Bridge: 5 decls checked, bad=0
RhoFloor.Frontier.Track98Budget: 43 decls checked, bad=0
RhoFloor.Frontier.Track98Charts: 21 decls checked, bad=0
RhoFloor.Frontier.Track98Codec: 8 decls checked, bad=0
RhoFloor.Frontier.Track98Coverage: 28 decls checked, bad=0
RhoFloor.Frontier.Track98Entropy: 20 decls checked, bad=0
RhoFloor.Frontier.Track98Example: 21 decls checked, bad=0
RhoFloor.Frontier.Track98Fibers: 14 decls checked, bad=0
RhoFloor.Frontier.Track98Global: 10 decls checked, bad=0
RhoFloor.Frontier.Track98Labels: 14 decls checked, bad=0
RhoFloor.Frontier.Track98Leaves: 8 decls checked, bad=0
RhoFloor.Frontier.Track98Minimum: 18 decls checked, bad=0
RhoFloor.Frontier.Track98Selection: 6 decls checked, bad=0
RhoFloor.Frontier.Track98Transport: 16 decls checked, bad=0
RhoFloor.Frontier.Track98Tree: 22 decls checked, bad=0
TOTAL: 16 modules, 255 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier

```text
PASS 65 key budgets, 128 error balls, 174250 unordered pairs, 1799 padding and path checks
PASS 4096 generators, 52480 doubled holes, lengths {0: 38416, 1: 14064}
PASS chart cycle witness with 9 returns, 8 assigned and 76 unassigned centers
PASS even eight-bit matching, all 510 affine hyperplanes and 255 nonzero masks
PASS 256 charts, 225 repairs, wrong-label plane (1, 5, 17, 21) with (1, 0, 0, 1), hits [[21], [17]]
PASS 1024 conditioned label trials and all 64 joint fiber masses
PASS rational entropy bracket, proper-flat costs and inversion parity
PASS CPU 0, hashes 2/2 frozen + 19 pinned, 16 modules plus Audit, raw bans 0, unused Python functions 0
PASS 96 public components plus capstone, 48 non-entry definitions and abbreviations, unused 0
PASS 302 category-checked negative controls
```
