# Track 87 Lean status

## Results

The requested umbrella target built successfully with Lake. All 31 library files and the standalone audit passed separate elaboration with warnings promoted to errors and both implicit-variable defaults disabled. The audit and the repository checker passed on every public and private declaration. The standard-library Python replay passed independently. The three frozen files retained their specified SHA-256 digests. The work is additive and leaves the root import file unchanged.

**Repository-wide qualification.** Plain `lake build` also traverses historical modules outside this target. The system journal reported an 8G peak and a kernel out-of-memory kill while building the pre-existing 10,844-line `RhoFloor/ConcreteCircuitPush7.lean`. Retrying with eager allocator reclamation and separately checking that file with asynchronous elaboration disabled produced the same memory-limit failure. No higher memory setting or edits to prior sources were used. The targeted build completed all 18,435 jobs in its dependency graph. The default build remains unverified beyond that historical blocker.

Lake used the provided package cache and local copies of prior build artifacts from the main checkout for matching source files. All new modules were built here. There is no dependency on files in a temporary directory for reproduction.

## Reproduction

Run from the `rhofloor` directory using Bash. The declaration-checker glob expands to the repository script. The wrapper prints its scope and invocation identifiers on standard error. Capturing the child processes separately gave exit code zero and empty standard error for strict audit elaboration, the standalone audit, the declaration checker and the Python replay.

```bash
set -euo pipefail
export LC_ALL=C
t=sketches/frontier_tracks/track87_alien14b_expander_vgrn_wall_moore_3n_and_bijection_deg_s1
run_track87_lean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
run_track87_lean lake build RhoFloor.Frontier.Track87
export LEAN_PATH="$(run_track87_lean lake env printenv LEAN_PATH)"
for file in RhoFloor/Frontier/Track87*.lean; do
  run_track87_lean lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false "$file"
done
run_track87_lean lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$t/Audit.lean"
run_track87_lean lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run "$t/Audit.lean"
run_track87_lean lake env lean --run scripts/A[x]ioms.lean RhoFloor/Frontier/Track87*.lean
taskset -c 0 python3 -W error -B "$t/verify_track87.py"
git diff --check
git diff --cached --check
```

To reproduce the printed component types in [BRIEF.md](BRIEF.md), use the same wrapper and working directory.

```bash
types_file="$(mktemp --suffix=.lean)"
{
  echo 'import RhoFloor.Frontier.Track87'
  echo 'set_option pp.funBinderTypes true'
  echo 'set_option pp.piBinderTypes true'
  echo 'set_option pp.proofs true'
  sed -nE 's/^(theorem|lemma) ([^ :]+).*/#check @RhoFloor.Track87.\2/p' RhoFloor/Frontier/Track87?*.lean
} >"$types_file"
run_track87_lean lean "$types_file"
rm -- "$types_file"
```

The broader checks below are isolated from the successful track checks. Each encountered the historical memory limit described above.

```bash
run_track87_lean lake build
MIMALLOC_PURGE_DELAY=0 MIMALLOC_PURGE_DECOMMITS=1 MIMALLOC_ARENA_RESERVE=32M run_track87_lean lake build
run_track87_lean lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false RhoFloor/ConcreteCircuitPush7.lean
```

## Inventory

The source counts separate public and private proof declarations, definitions including abbreviations, and type declarations. The umbrella's single proof is included. The last columns count module declaration entries, including generated helpers. A source line includes blank and comment lines.

| Module | Lines | Public proofs | Private proofs | Defs | Types | Public entries | Private entries | Total entries |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Track87 | 306 | 1 | 0 | 0 | 0 | 1 | 0 | 1 |
| Track87Average | 140 | 5 | 6 | 4 | 0 | 11 | 10 | 21 |
| Track87Bias | 155 | 5 | 3 | 0 | 0 | 5 | 25 | 30 |
| Track87Blade | 43 | 3 | 0 | 2 | 1 | 18 | 1 | 19 |
| Track87Causal | 132 | 6 | 0 | 4 | 2 | 55 | 3 | 58 |
| Track87Covers | 150 | 5 | 1 | 6 | 0 | 15 | 1 | 16 |
| Track87Cuts | 130 | 8 | 0 | 6 | 1 | 34 | 0 | 34 |
| Track87Detection | 101 | 3 | 3 | 0 | 0 | 3 | 20 | 23 |
| Track87Family | 134 | 5 | 2 | 1 | 0 | 39 | 29 | 68 |
| Track87Feistel | 122 | 3 | 2 | 3 | 0 | 10 | 36 | 46 |
| Track87Fourier | 125 | 2 | 4 | 3 | 0 | 7 | 8 | 15 |
| Track87Heawood | 100 | 5 | 0 | 8 | 0 | 18 | 20 | 38 |
| Track87Incidence | 58 | 2 | 0 | 7 | 0 | 14 | 4 | 18 |
| Track87Indicator | 111 | 3 | 1 | 0 | 0 | 3 | 6 | 9 |
| Track87Inverse | 71 | 3 | 1 | 0 | 0 | 3 | 3 | 6 |
| Track87Kernel | 101 | 1 | 3 | 1 | 0 | 2 | 10 | 12 |
| Track87LP | 147 | 1 | 0 | 6 | 0 | 7 | 1 | 8 |
| Track87Labels | 127 | 29 | 0 | 0 | 0 | 29 | 174 | 203 |
| Track87Mode | 75 | 2 | 2 | 1 | 0 | 3 | 7 | 10 |
| Track87Orbit | 131 | 6 | 1 | 0 | 0 | 7 | 9 | 16 |
| Track87Pairing | 135 | 3 | 2 | 2 | 0 | 7 | 19 | 26 |
| Track87Phase | 136 | 4 | 2 | 0 | 0 | 4 | 19 | 23 |
| Track87Rate | 59 | 1 | 0 | 0 | 0 | 1 | 12 | 13 |
| Track87Sparsity | 95 | 2 | 33 | 0 | 0 | 2 | 68 | 70 |
| Track87Star | 78 | 2 | 1 | 3 | 0 | 16 | 2 | 18 |
| Track87Transmission | 182 | 2 | 5 | 4 | 0 | 10 | 21 | 31 |
| Track87Tree | 87 | 3 | 0 | 1 | 0 | 4 | 1 | 5 |
| Track87Vertex | 83 | 3 | 1 | 0 | 0 | 6 | 4 | 10 |
| Track87Weight | 118 | 7 | 0 | 2 | 0 | 11 | 5 | 16 |
| Track87Window | 55 | 4 | 1 | 0 | 0 | 4 | 14 | 18 |
| Track87Witness | 124 | 5 | 2 | 3 | 0 | 10 | 13 | 23 |
| Total | 3611 | 134 | 76 | 67 | 4 | 359 | 545 | 904 |

The 904 module entries represent 902 distinct kernel names (357 public and 545 private). The public equation lemmas `RhoFloor.Track87.excess.eq_1` and `RhoFloor.Track87.touch.eq_1` each occur twice. The audit compares every entry's type and body with the kernel declaration.

The audit imports all discovered modules at private visibility and trust level zero. It classifies source theorems using declaration ranges, separates generated projections and helpers, and checks the proof constants against the conjunction tree. Following kernel types and values from the capstone reaches all 67 source definitions in the library. A separate check in the elaborator environment reaches all 8 audit definitions from `main`. The dependency check starts at every compiled constant.

The final `run_cmd` reparses itself from the keyword position with Lean's command parser. The parser consumes trailing whitespace and ordinary comments, including nested block comments. The audit requires the resulting position to be at EOF before reporting reachability. In standalone scratch copies, each of `def trailingDead := 1`, `private def dead := 23` and `#eval 1` after the command produced `Trailing code after final audit command` and exit code 1, both with and without `--run`. Blank lines, a line comment and block comments passed in both modes with unchanged output.

The independent Python replay used Python 3.14.10. It checks the frozen hashes and hygiene and parses the supported Lean source forms. The Python inventory follows ordered name and class member bindings through aliases, unpacking, lists and default arguments. A function reference counts as a use. Calls propagate writes to shared bindings. Opaque calls conservatively invalidate bindings that captured functions can change. The inventory rejects dynamic namespace access and mutation primitives outside the supported subset. Appending either the overwritten `C.dead` method or the aliased global reset example to a scratch copy produced exit code 1 with only `dead` reported unused.

The Lean source replay checks visibility, binder scopes and the exact balanced statement and proof trees. Positive controls exercise live references and negative controls check the rejection category. The reference checks are static and do not predict runtime branches. The combined SHA-256 seal for the library and audit texts is `43422ed1bcd282f537fbf23409433b21476f7c9e5b6aa48822afed2795f13e03`. The Lean audit is authoritative for elaborated constants.

## Strict Audit.lean elaboration standard output

```text
PASS 8/8 source definitions reachable from main
```

## Standalone Audit.lean standard output

```text
PASS 8/8 source definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track87 1 0 1 1 0 1 0
RhoFloor.Frontier.Track87Average 11 10 21 5 6 7 10
RhoFloor.Frontier.Track87Bias 5 25 30 5 3 5 25
RhoFloor.Frontier.Track87Blade 18 1 19 3 0 5 1
RhoFloor.Frontier.Track87Causal 55 3 58 6 0 22 3
RhoFloor.Frontier.Track87Covers 15 1 16 5 1 9 1
RhoFloor.Frontier.Track87Cuts 34 0 34 8 0 14 0
RhoFloor.Frontier.Track87Detection 3 20 23 3 3 3 20
RhoFloor.Frontier.Track87Family 39 29 68 5 2 38 29
RhoFloor.Frontier.Track87Feistel 10 36 46 3 2 8 35
RhoFloor.Frontier.Track87Fourier 7 8 15 2 4 4 8
RhoFloor.Frontier.Track87Heawood 18 20 38 5 0 10 20
RhoFloor.Frontier.Track87Incidence 14 4 18 2 0 7 4
RhoFloor.Frontier.Track87Indicator 3 6 9 3 1 3 6
RhoFloor.Frontier.Track87Inverse 3 3 6 3 1 3 3
RhoFloor.Frontier.Track87Kernel 2 10 12 1 3 1 10
RhoFloor.Frontier.Track87LP 7 1 8 1 0 1 1
RhoFloor.Frontier.Track87Labels 29 174 203 29 0 29 174
RhoFloor.Frontier.Track87Mode 3 7 10 2 2 2 7
RhoFloor.Frontier.Track87Orbit 7 9 16 6 1 7 9
RhoFloor.Frontier.Track87Pairing 7 19 26 3 2 5 19
RhoFloor.Frontier.Track87Phase 4 19 23 4 2 4 19
RhoFloor.Frontier.Track87Rate 1 12 13 1 0 1 12
RhoFloor.Frontier.Track87Sparsity 2 68 70 2 33 2 68
RhoFloor.Frontier.Track87Star 16 2 18 2 1 13 2
RhoFloor.Frontier.Track87Transmission 10 21 31 2 5 6 21
RhoFloor.Frontier.Track87Tree 4 1 5 3 0 3 1
RhoFloor.Frontier.Track87Vertex 6 4 10 3 1 6 4
RhoFloor.Frontier.Track87Weight 11 5 16 7 0 9 5
RhoFloor.Frontier.Track87Window 4 14 18 4 1 4 14
RhoFloor.Frontier.Track87Witness 10 13 23 5 2 7 13
PASS 31 modules 904 declaration entries 359 public 545 private
PASS 902 distinct kernel names 357 public 545 private
Shared entries with identical types and bodies #[RhoFloor.Track87.excess.eq_1, RhoFloor.Track87.touch.eq_1]
PASS 133 source components + 1 capstone, 76 private source theorems, 105 public helpers
PASS direct proof constants and isDefEq 133/133
PASS 67/67 source definitions reachable from RhoFloor.Track87.track87_master_capstone
Closure 37710 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

## Repository declaration checker standard output

```text
RhoFloor.Frontier.Track87: 1 decls checked, bad=0
RhoFloor.Frontier.Track87Average: 21 decls checked, bad=0
RhoFloor.Frontier.Track87Bias: 30 decls checked, bad=0
RhoFloor.Frontier.Track87Blade: 19 decls checked, bad=0
RhoFloor.Frontier.Track87Causal: 58 decls checked, bad=0
RhoFloor.Frontier.Track87Covers: 16 decls checked, bad=0
RhoFloor.Frontier.Track87Cuts: 34 decls checked, bad=0
RhoFloor.Frontier.Track87Detection: 23 decls checked, bad=0
RhoFloor.Frontier.Track87Family: 68 decls checked, bad=0
RhoFloor.Frontier.Track87Feistel: 46 decls checked, bad=0
RhoFloor.Frontier.Track87Fourier: 15 decls checked, bad=0
RhoFloor.Frontier.Track87Heawood: 38 decls checked, bad=0
RhoFloor.Frontier.Track87Incidence: 18 decls checked, bad=0
RhoFloor.Frontier.Track87Indicator: 9 decls checked, bad=0
RhoFloor.Frontier.Track87Inverse: 6 decls checked, bad=0
RhoFloor.Frontier.Track87Kernel: 12 decls checked, bad=0
RhoFloor.Frontier.Track87LP: 8 decls checked, bad=0
RhoFloor.Frontier.Track87Labels: 203 decls checked, bad=0
RhoFloor.Frontier.Track87Mode: 10 decls checked, bad=0
RhoFloor.Frontier.Track87Orbit: 16 decls checked, bad=0
RhoFloor.Frontier.Track87Pairing: 26 decls checked, bad=0
RhoFloor.Frontier.Track87Phase: 23 decls checked, bad=0
RhoFloor.Frontier.Track87Rate: 13 decls checked, bad=0
RhoFloor.Frontier.Track87Sparsity: 70 decls checked, bad=0
RhoFloor.Frontier.Track87Star: 18 decls checked, bad=0
RhoFloor.Frontier.Track87Transmission: 31 decls checked, bad=0
RhoFloor.Frontier.Track87Tree: 5 decls checked, bad=0
RhoFloor.Frontier.Track87Vertex: 10 decls checked, bad=0
RhoFloor.Frontier.Track87Weight: 16 decls checked, bad=0
RhoFloor.Frontier.Track87Window: 18 decls checked, bad=0
RhoFloor.Frontier.Track87Witness: 23 decls checked, bad=0
TOTAL: 31 modules, 904 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verify_track87.py standard output

```text
PASS 3 frozen hashes, hygiene, 31 Lean files, 281 named declarations, 133 public components, 67 live definitions
PASS 49 Python functions, 0 unused Python functions, 0 unused Lean definitions
PASS 281 negative controls with 22 checked failure categories
PASS Heawood 21 edges, 28 distance-three demands, 16384 cuts, minimum 1/3
PASS 336 symmetries, 146 orbits, 6074 regenerated rows, 14 tight dual rows, optimum 9/32
PASS W=63/8, singleton=33/16, edge=25/8, two-edge star=67/16
PASS Separated(9,14,0) gives 23 and (16,239,0) gives 255, both next indices fail counting
PASS Detects(28,3,14) gives 65 and (128,3,109) gives 360
PASS negative control (128,3,118) fails the Fourier test and would give 369
PASS code parameters at 8523 widths through 2^128+1, base 529406 versus 528894
PASS FeistelChain exact inverse ANF for s=0..7, both method caps for s=1..500
PASS Q4 matching has no closed hyperplane, both top-degree tests pass in 14/30 samples
```
