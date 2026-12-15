# Track 86 · Lean status

## Results

The explicit target `RhoFloor.Frontier.Track86` built successfully with Lean 4.36.0. All 25 Track 86 modules and `Audit.lean` passed individual checks with both implicit-variable options disabled and warnings treated as errors. The 107 components include `covers6` and `and5_pin`, giving the five-tail bound $N\ge18(m+1)$ at $M/(uh)=500/29$. The replay checked all 16 endpoint cubics with and without the rounding mesh. Both kernel reports and the independent exact replay passed. The stage-one files were read as bytes and verified against the three supplied SHA-256 values. The source base before this addition was `3c0896f17decf91538e1de5a215de836848339eb`.

**Repository-wide exception.** In the earlier Stage 2 run, the separate default `lake build` did not finish under the required 8 GiB / zero swap scope. The kernel killed Lean during the pre-existing `RhoFloor.ConcreteCircuitPush7` build. A verbose retry and an isolated retry of that target, including a temporary Lake configuration with synchronous elaboration, also reached the limit. The user journal reported `Failed with result 'oom-kill'` and `8G memory peak`. No existing project source, configuration or memory ceiling was changed. The default target is `RhoFloor`. This work adds a separate umbrella, leaving the existing root imports unchanged.

## Source inventory

LOC counts physical lines. The public theorem count includes the umbrella. Def counts include the single private definition. The last two columns count per-module kernel entries including generated helpers and projections. The audit tool itself has 186 lines and eight definitions including its entry point. It is a standalone program outside the 25 audited modules.

| Module | LOC | Public thm | Private thm | Def | Abbrev | Structure | Instance | Kernel public | Kernel private |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Track86 | 247 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| Track86Applications | 66 | 5 | 0 | 0 | 0 | 0 | 0 | 5 | 2 |
| Track86Atlas | 96 | 7 | 0 | 7 | 0 | 1 | 0 | 38 | 6 |
| Track86Coupled | 83 | 6 | 0 | 2 | 0 | 0 | 0 | 8 | 1 |
| Track86Cycles | 77 | 4 | 0 | 3 | 0 | 0 | 0 | 8 | 1 |
| Track86Dual | 81 | 3 | 0 | 3 | 0 | 0 | 0 | 7 | 3 |
| Track86Edges | 107 | 7 | 0 | 3 | 0 | 0 | 0 | 12 | 2 |
| Track86Gates | 119 | 9 | 1 | 3 | 1 | 0 | 0 | 14 | 7 |
| Track86Goldreich | 79 | 1 | 3 | 6 | 1 | 0 | 0 | 32 | 14 |
| Track86Gram | 61 | 3 | 0 | 4 | 0 | 0 | 0 | 8 | 0 |
| Track86Ideals | 79 | 3 | 0 | 3 | 0 | 0 | 0 | 12 | 0 |
| Track86Limits | 114 | 8 | 0 | 2 | 0 | 0 | 0 | 17 | 3 |
| Track86NC | 57 | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 5 |
| Track86Offsets | 111 | 2 | 1 | 5 | 0 | 0 | 0 | 10 | 6 |
| Track86Pairs | 112 | 10 | 2 | 9 | 0 | 0 | 0 | 28 | 2 |
| Track86Pass | 172 | 5 | 0 | 4 | 0 | 0 | 0 | 22 | 7 |
| Track86Plane | 105 | 5 | 1 | 3 | 0 | 0 | 0 | 9 | 12 |
| Track86Product | 90 | 3 | 0 | 4 | 0 | 0 | 0 | 17 | 3 |
| Track86Round | 126 | 4 | 1 | 6 | 0 | 1 | 0 | 34 | 15 |
| Track86SOS | 125 | 4 | 1 | 1 | 0 | 0 | 0 | 10 | 8 |
| Track86Schur | 124 | 3 | 2 | 1 | 0 | 0 | 0 | 5 | 4 |
| Track86Shared | 77 | 2 | 2 | 2 | 0 | 0 | 0 | 7 | 4 |
| Track86Triangle | 57 | 5 | 0 | 1 | 0 | 0 | 0 | 7 | 2 |
| Track86UVLaw | 130 | 3 | 3 | 12 | 4 | 0 | 1 | 47 | 12 |
| Track86Valiant | 72 | 4 | 3 | 1 | 1 | 0 | 0 | 14 | 5 |
| Total | 2567 | 108 | 21 | 86 | 7 | 2 | 1 | 373 | 124 |

The 497 per-module entries correspond to 493 distinct kernel names. Three generated theorem names recur across modules. `ldl.congr_simp` occurs three times, and `quadEq.eq_1` and `xorEq.eq_1` occur twice each. The audit compares the type and body of every entry to its kernel record and verifies that all copies agree. The totals printed by `scripts/Axioms.lean` count entries.

The library contains 86 source definitions and seven abbreviations. The kernel traversal reaches all 93, including the private definition, and the named instance from the capstone. It follows types and bodies in the checked environment with private data loaded. A separate elaboration-time check reaches all eight definitions of `Audit.lean` from `main`. The audit classifies theorem records using source ranges, projection metadata and helper names, checks each of the 107 direct proof constants by definitional equality, and checks the assumptions of the entire module inventory.

The independent Python 3.14 verifier checks 100 non-entry definitions and abbreviations across the library and audit program. Its integer and rational replays supplement the universal Lean statements. The verifier runs neither Lean nor the frozen probe.

### Review 2 checks

The Python scanner resolves lexical scopes before tracking declaration identities in statement order. Assignments, imports, and class-attribute stores/deletions (including statically resolved class aliases) replace prior bindings. Branches merge the sets of possible definitions, and loops iterate until these sets stabilize. Deferred bodies use bindings at potential calls, including forward calls and mutual recursion. This is a conservative source analysis for this verifier. It does not model arbitrary dynamic dispatch or side effects across calls.

The Lean scanner follows balanced groups and indented continuations in binder patterns, including shadowed receivers. The kernel checks elaborated dependencies. The final `run_cmd` reparses itself from its source position and requires the parser to reach the end of the input before it checks reachability from `main`. The Python verifier independently checks that this command ends the file. Ordinary trailing comments passed both checks.

Against the previous revision `3fce9207aa6afacf6a95fd73064215a92268909a`, only the verifier, standalone audit and this report changed. The verifier rejected all 20 independent scratch mutations, including both Python insertions, 16 multiline Lean patterns, an audit-local shadow and a trailing private definition. The 16 examples also passed strict Lean elaboration in isolation. The standalone audit rejected both audit mutations under `--run`. A separate Python matrix rejected 54 overwritten bindings and accepted all 54 counterparts with a prior use.

Against `32a4efdeec5c1029d5b363c4142e0786e15f5d5e`, only `verify_track86.py` and this report changed (zero Lean diff), adding strong class-attribute overwrite/deletion tracking across statically resolved class owners and aliases plus five negative and three positive class-attribute regression controls (199 total negative controls).

## Reproduction

Run in the `rhofloor` directory of this checkout with the pinned toolchain and the existing dependency cache. The initial build used the shared package cache and reused available matching dependency artifacts. The commands use CPU 3, one Lean thread and the specified memory scope. The default build is shown separately so its failure cannot suppress the Track 86 checks.

```bash
cd /home/futurepaul/dev/bitcoinmath-wt-alien14a/rhofloor
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake build
```

```bash
set -eu
cd /home/futurepaul/dev/bitcoinmath-wt-alien14a/rhofloor
out=sketches/frontier_tracks/track86_alien14a_schur_4p5m_sos_collapse_and_1be4_cycles
run_track86_lean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
run_track86_lean lake build RhoFloor.Frontier.Track86
for f in RhoFloor/Frontier/Track86*.lean "$out/Audit.lean"; do
  run_track86_lean lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$f"
done
run_track86_lean lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$out/Audit.lean"
run_track86_lean lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track86*.lean
taskset -c 3 python3 -W error -B "$out/verify_track86.py"
git diff --check
git diff --cached --check
```

To reproduce the component transcript, keep the same directory and function.

```bash
types_source=$(mktemp --suffix=.lean .lake/Track86Types.XXXXXXXX)
{
  echo 'import RhoFloor.Frontier.Track86'
  echo 'open RhoFloor.Track86'
  echo 'set_option pp.proofs true'
  echo 'set_option pp.deepTerms true'
  echo 'set_option pp.maxSteps 1000000'
  sed -nE 's/^ +\(type_of% @([[:alnum:]_.]+)\).*/#check @RhoFloor.Track86.\1/p' RhoFloor/Frontier/Track86.lean
} > "$types_source"
run_track86_lean lake env lean -DwarningAsError=true "$types_source"
rm "$types_source"
```

## Captured stdout

The four commands below exited successfully with empty program stderr. The scope service wrote its unit identifiers separately.

### Audit.lean strict elaboration

```text
PASS 8 ranged definitions reachable from main
```

### Audit.lean

```text
PASS 8 ranged definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track86 1 0 1 1 0 1 0
RhoFloor.Frontier.Track86Applications 5 2 7 5 0 5 2
RhoFloor.Frontier.Track86Atlas 38 6 44 7 0 13 6
RhoFloor.Frontier.Track86Coupled 8 1 9 6 0 6 1
RhoFloor.Frontier.Track86Cycles 8 1 9 4 0 5 1
RhoFloor.Frontier.Track86Dual 7 3 10 3 0 4 3
RhoFloor.Frontier.Track86Edges 12 2 14 7 0 9 2
RhoFloor.Frontier.Track86Gates 14 7 21 9 1 10 7
RhoFloor.Frontier.Track86Goldreich 32 14 46 1 3 20 8
RhoFloor.Frontier.Track86Gram 8 0 8 3 0 4 0
RhoFloor.Frontier.Track86Ideals 12 0 12 3 0 9 0
RhoFloor.Frontier.Track86Limits 17 3 20 8 0 11 3
RhoFloor.Frontier.Track86NC 1 5 6 1 1 1 4
RhoFloor.Frontier.Track86Offsets 10 6 16 2 1 4 6
RhoFloor.Frontier.Track86Pairs 28 2 30 10 2 19 2
RhoFloor.Frontier.Track86Pass 22 7 29 5 0 10 7
RhoFloor.Frontier.Track86Plane 9 12 21 5 1 6 11
RhoFloor.Frontier.Track86Product 17 3 20 3 0 13 3
RhoFloor.Frontier.Track86Round 34 15 49 4 1 9 15
RhoFloor.Frontier.Track86SOS 10 8 18 4 1 9 8
RhoFloor.Frontier.Track86Schur 5 4 9 3 2 4 4
RhoFloor.Frontier.Track86Shared 7 4 11 2 2 5 4
RhoFloor.Frontier.Track86Triangle 7 2 9 5 0 6 2
RhoFloor.Frontier.Track86UVLaw 47 12 59 3 3 25 8
RhoFloor.Frontier.Track86Valiant 14 5 19 4 3 11 5
PASS 25 modules 497 entries 373 public 124 private, 493 distinct kernel names
Repeated RhoFloor.Track86.ldl.congr_simp ×3 with identical types and bodies
Repeated RhoFloor.Track86.quadEq.eq_1 ×2 with identical types and bodies
Repeated RhoFloor.Track86.xorEq.eq_1 ×2 with identical types and bodies
PASS 107 source components + 1 capstone, 21 private source theorems, 111 public helpers
PASS direct proof constants and isDefEq 107/107
PASS 94 ranged definitions reachable from RhoFloor.Track86.track86_master_capstone
Closure 25648 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### scripts/Axioms.lean

```text
RhoFloor.Frontier.Track86: 1 decls checked, bad=0
RhoFloor.Frontier.Track86Applications: 7 decls checked, bad=0
RhoFloor.Frontier.Track86Atlas: 44 decls checked, bad=0
RhoFloor.Frontier.Track86Coupled: 9 decls checked, bad=0
RhoFloor.Frontier.Track86Cycles: 9 decls checked, bad=0
RhoFloor.Frontier.Track86Dual: 10 decls checked, bad=0
RhoFloor.Frontier.Track86Edges: 14 decls checked, bad=0
RhoFloor.Frontier.Track86Gates: 21 decls checked, bad=0
RhoFloor.Frontier.Track86Goldreich: 46 decls checked, bad=0
RhoFloor.Frontier.Track86Gram: 8 decls checked, bad=0
RhoFloor.Frontier.Track86Ideals: 12 decls checked, bad=0
RhoFloor.Frontier.Track86Limits: 20 decls checked, bad=0
RhoFloor.Frontier.Track86NC: 6 decls checked, bad=0
RhoFloor.Frontier.Track86Offsets: 16 decls checked, bad=0
RhoFloor.Frontier.Track86Pairs: 30 decls checked, bad=0
RhoFloor.Frontier.Track86Pass: 29 decls checked, bad=0
RhoFloor.Frontier.Track86Plane: 21 decls checked, bad=0
RhoFloor.Frontier.Track86Product: 20 decls checked, bad=0
RhoFloor.Frontier.Track86Round: 49 decls checked, bad=0
RhoFloor.Frontier.Track86SOS: 18 decls checked, bad=0
RhoFloor.Frontier.Track86Schur: 9 decls checked, bad=0
RhoFloor.Frontier.Track86Shared: 11 decls checked, bad=0
RhoFloor.Frontier.Track86Triangle: 9 decls checked, bad=0
RhoFloor.Frontier.Track86UVLaw: 59 decls checked, bad=0
RhoFloor.Frontier.Track86Valiant: 19 decls checked, bad=0
TOTAL: 25 modules, 497 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### verify_track86.py

```text
PASS CPU 3, hashes 3/3, 25 modules plus Audit, raw bans 0, unused Python functions 0
PASS 107 public components plus capstone, 100 non-entry definitions and abbreviations, unused 0
PASS 199 category-checked negative controls
PASS 16 endpoint cubics with and without mesh, Schur ranks 2/4/6, 3 exact signed passes
PASS Goldreich pivots 1/4, UV pivots 1/6, 6 product-law Grams through dimension 190
PASS 2 x PG(2,4), cyclic and field models, 22156/22156 low weights each, triples and bias 1/4
PASS kernels 256/256, packed substitutions, bent spectrum, 16/18 planes, 2/18 ten-point, 7/18 offsets
```
