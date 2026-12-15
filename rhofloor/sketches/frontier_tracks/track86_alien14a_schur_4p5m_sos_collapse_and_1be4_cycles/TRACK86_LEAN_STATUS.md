# Track 86 · Lean status

## Results

The explicit target `RhoFloor.Frontier.Track86` built successfully with Lean 4.36.0. All 25 Track 86 modules passed individual checks with warnings treated as errors. Both kernel reports and the independent exact replay passed. The stage-one files were read as bytes and verified against the three supplied SHA-256 values. The source base before this addition was `3c0896f17decf91538e1de5a215de836848339eb`.

**Repository-wide exception.** The separate default `lake build` did not finish under the required 8 GiB / zero swap scope. The kernel killed Lean during the pre-existing `RhoFloor.ConcreteCircuitPush7` build. A verbose retry and an isolated retry of that target, including a temporary Lake configuration with synchronous elaboration, also reached the limit. The user journal reported `Failed with result 'oom-kill'` and `8G memory peak`. No existing project source, configuration or memory ceiling was changed. The default target is `RhoFloor`. This work adds a separate umbrella, leaving the existing root imports unchanged.

## Source inventory

LOC counts physical lines. The public theorem count includes the umbrella. Def counts include the single private definition. The last two columns count all kernel declarations including generated helpers and projections. The audit tool itself has 155 lines and eight definitions including its entry point. It is a standalone program outside the 25 audited modules.

| Module | LOC | Public thm | Private thm | Def | Abbrev | Structure | Instance | Kernel public | Kernel private |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Track86 | 243 | 1 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| Track86Applications | 66 | 5 | 0 | 0 | 0 | 0 | 0 | 5 | 2 |
| Track86Atlas | 96 | 7 | 0 | 7 | 0 | 1 | 0 | 38 | 6 |
| Track86Coupled | 83 | 6 | 0 | 2 | 0 | 0 | 0 | 8 | 1 |
| Track86Cycles | 77 | 4 | 0 | 3 | 0 | 0 | 0 | 8 | 1 |
| Track86Dual | 81 | 3 | 0 | 3 | 0 | 0 | 0 | 7 | 3 |
| Track86Edges | 107 | 7 | 0 | 3 | 0 | 0 | 0 | 12 | 2 |
| Track86Gates | 110 | 8 | 1 | 3 | 1 | 0 | 0 | 13 | 7 |
| Track86Goldreich | 79 | 1 | 3 | 6 | 1 | 0 | 0 | 32 | 14 |
| Track86Gram | 61 | 3 | 0 | 4 | 0 | 0 | 0 | 8 | 0 |
| Track86Ideals | 79 | 3 | 0 | 3 | 0 | 0 | 0 | 12 | 0 |
| Track86Limits | 114 | 8 | 0 | 2 | 0 | 0 | 0 | 17 | 3 |
| Track86NC | 57 | 1 | 1 | 1 | 0 | 0 | 0 | 1 | 5 |
| Track86Offsets | 111 | 2 | 1 | 5 | 0 | 0 | 0 | 10 | 6 |
| Track86Pairs | 108 | 9 | 2 | 8 | 0 | 0 | 0 | 25 | 2 |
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
| Total | 2550 | 106 | 21 | 85 | 7 | 2 | 1 | 369 | 124 |

There are 92 source definitions and abbreviations in the library. The source-use check also counts the seven non-entry definitions in `Audit.lean`. The kernel reachability count includes the named instance. The kernel check loads private declaration data from every module, traverses types and bodies from the full root inventory, classifies theorem records by declaration ranges, projection information and helper names, and compares each conjunction leaf with its direct proof constant by definitional equality.

The Python program does not launch Lean or the frozen probe. Its independent lexical check covers the declaration forms used here, import visibility, binding and shadowing, and the exact conjunction syntax. Its negative controls include deliberately malformed source fragments and corrupted numerical witnesses. This parser is a conservative check for this source style. The kernel checks establish elaborated types and dependencies. All numerical replays use integers or rational fractions. The finite examples supplement the universal Lean statements.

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
for f in RhoFloor/Frontier/Track86*.lean; do
  run_track86_lean lake env lean -DwarningAsError=true "$f"
done
run_track86_lean lake env lean -DwarningAsError=true --run "$out/Audit.lean"
run_track86_lean lake env lean -DwarningAsError=true --run scripts/Axioms.lean RhoFloor/Frontier/Track86*.lean
taskset -c 3 python3 -W error -B "$out/verify_track86.py"
git diff --check
git diff --cached --check
```

To reproduce the component transcript, keep the same directory and function.

```bash
types_source=$(mktemp --suffix=.lean)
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

The scope service prints its unit identifier to stderr. The blocks below contain stdout only.

### Audit.lean

```text
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track86 1 0 1 1 0 1 0
RhoFloor.Frontier.Track86Applications 5 2 7 5 0 5 2
RhoFloor.Frontier.Track86Atlas 38 6 44 7 0 13 6
RhoFloor.Frontier.Track86Coupled 8 1 9 6 0 6 1
RhoFloor.Frontier.Track86Cycles 8 1 9 4 0 5 1
RhoFloor.Frontier.Track86Dual 7 3 10 3 0 4 3
RhoFloor.Frontier.Track86Edges 12 2 14 7 0 9 2
RhoFloor.Frontier.Track86Gates 13 7 20 8 1 9 7
RhoFloor.Frontier.Track86Goldreich 32 14 46 1 3 20 8
RhoFloor.Frontier.Track86Gram 8 0 8 3 0 4 0
RhoFloor.Frontier.Track86Ideals 12 0 12 3 0 9 0
RhoFloor.Frontier.Track86Limits 17 3 20 8 0 11 3
RhoFloor.Frontier.Track86NC 1 5 6 1 1 1 4
RhoFloor.Frontier.Track86Offsets 10 6 16 2 1 4 6
RhoFloor.Frontier.Track86Pairs 25 2 27 9 2 17 2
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
PASS 25 modules 493 declarations 369 public 124 private
PASS 105 source components + 1 capstone, 21 private source theorems, 110 public helpers
PASS direct proof constants and isDefEq 105/105
PASS 93 ranged definitions reachable from the capstone
Closure 25644 constants, assumptions #[propext, Classical.choice, Quot.sound]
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
RhoFloor.Frontier.Track86Gates: 20 decls checked, bad=0
RhoFloor.Frontier.Track86Goldreich: 46 decls checked, bad=0
RhoFloor.Frontier.Track86Gram: 8 decls checked, bad=0
RhoFloor.Frontier.Track86Ideals: 12 decls checked, bad=0
RhoFloor.Frontier.Track86Limits: 20 decls checked, bad=0
RhoFloor.Frontier.Track86NC: 6 decls checked, bad=0
RhoFloor.Frontier.Track86Offsets: 16 decls checked, bad=0
RhoFloor.Frontier.Track86Pairs: 27 decls checked, bad=0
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
TOTAL: 25 modules, 493 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### verify_track86.py

```text
PASS CPU 3, hashes 3/3, 25 modules plus Audit, raw bans 0, unused Python functions 0
PASS 105 public components plus capstone, 99 non-entry definitions and abbreviations, unused 0
PASS 90 category-checked negative controls
PASS 14 endpoint cubics with and without mesh, Schur ranks 2/4/6, 3 exact signed passes
PASS Goldreich pivots 1/4, UV pivots 1/6, 6 product-law Grams through dimension 190
PASS 2 x PG(2,4), cyclic and field models, 22156/22156 low weights each, triples and bias 1/4
PASS kernels 256/256, packed substitutions, bent spectrum, 16/18 planes, 2/18 ten-point, 7/18 offsets
```
