# Track 64 validation record

The Stage 2 base is `8f599550a46553294f30c11530cf1e028a4500bb` on
`track64/neon-leapA4-perm4-complex-og714-and-clean-toffoli-2n`.
All commands below run from `rhofloor` on Linux.

## Inventory

LOC counts include comments and blank lines. The two theorem columns count
source declarations. The kernel column includes definitions, private bodies
and generated declarations inspected by the audit.

| Module | LOC | Public theorems | Private theorems | Kernel declarations |
| --- | ---: | ---: | ---: | ---: |
| [Track64](../../../RhoFloor/Frontier/Track64.lean) | 156 | 1 | 0 | 1 |
| [Track64Blade](../../../RhoFloor/Frontier/Track64Blade.lean) | 96 | 2 | 2 | 19 |
| [Track64Clean](../../../RhoFloor/Frontier/Track64Clean.lean) | 249 | 9 | 4 | 62 |
| [Track64Cubics](../../../RhoFloor/Frontier/Track64Cubics.lean) | 274 | 2 | 10 | 36 |
| [Track64Differences](../../../RhoFloor/Frontier/Track64Differences.lean) | 777 | 12 | 28 | 128 |
| [Track64Hooks](../../../RhoFloor/Frontier/Track64Hooks.lean) | 95 | 6 | 2 | 38 |
| [Track64Jets](../../../RhoFloor/Frontier/Track64Jets.lean) | 170 | 8 | 3 | 46 |
| [Track64Moments](../../../RhoFloor/Frontier/Track64Moments.lean) | 257 | 7 | 5 | 45 |
| [Track64Moore](../../../RhoFloor/Frontier/Track64Moore.lean) | 297 | 5 | 11 | 58 |
| [Track64Perm](../../../RhoFloor/Frontier/Track64Perm.lean) | 171 | 3 | 2 | 35 |
| [Track64Registers](../../../RhoFloor/Frontier/Track64Registers.lean) | 188 | 4 | 6 | 35 |
| [Track64Trace](../../../RhoFloor/Frontier/Track64Trace.lean) | 177 | 4 | 6 | 31 |
| [Track64Vandermonde](../../../RhoFloor/Frontier/Track64Vandermonde.lean) | 210 | 3 | 3 | 23 |
| [Track64WeightedFermat](../../../RhoFloor/Frontier/Track64WeightedFermat.lean) | 162 | 4 | 1 | 40 |
| **Total** | 3279 | 70 | 83 | 597 |

## Lean checks

The umbrella build succeeded. Each of the 14 source files also passed directly
with warnings as errors. A separate raw case-insensitive substring scan of these
files, including comments, found zero forbidden tokens. No module imports the
legacy BeyondDegreeMCFloor chain.

The repository audit loaded the modules with private bodies visible and checked
the transitive kernel dependencies. Its final two lines were

```text
TOTAL: 14 modules, 597 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

Use the same resource limits for the build, individual checks, audit and
capstone comparison.

```bash
set -e
run_lean_scoped() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 "$@"
}
F=RhoFloor/Frontier
run_lean_scoped lake build RhoFloor.Frontier.Track64
for file in "$F"/Track64*.lean
do
  run_lean_scoped lake env lean -DwarningAsError=true "$file"
done
run_lean_scoped lake env lean --run scripts/Axioms.lean "$F"/Track64*.lean
```

### Capstone

The umbrella uses `type_of%` for the full, uninstantiated types. The validation
script enumerates the public theorem names from the component sources, checks
each leaf of the right-associated conjunction with `Lean.Meta.isDefEq` and
rejects extra conjuncts. The result was
`isDefEq matched all 69 public component theorems`.

```bash
python3 - <<'PY'
from pathlib import Path
import re
ns=[n for p in sorted(Path("RhoFloor/Frontier").glob("Track64?*.lean"))
    for n in re.findall(r"^(?:theorem|lemma)\s+(\S+)",p.read_text(),re.M)]
assert len(ns) == len(set(ns))
Path("/tmp/Track64Cap.lean").write_text('''import RhoFloor.Frontier.Track64
open Lean Meta
run_meta do
  let names : List Name := [
    '''+',\n    '.join('`RhoFloor.Track64.'+n for n in ns)+''']
  let mut ty := (← getConstInfo `RhoFloor.Track64.track64_master_capstone).type
  for n in names do
    let (leaf, rest) := if ty.isAppOfArity ``And 2 then
      (ty.appFn!.appArg!, ty.appArg!) else (ty, mkConst ``True)
    unless ← isDefEq leaf (← getConstInfo n).type do throwError "mismatch {n}"
    ty := rest
  unless ty.isConstOf ``True do throwError "extra conjunct"
  logInfo m!"isDefEq matched all {names.length} public component theorems"
''')
PY
run_lean_scoped lake env lean -DwarningAsError=true /tmp/Track64Cap.lean
```

## Independent finite verification

The verifier uses only the Python standard library. It constructs the DFT data,
both derivative spaces and both permutations from definitions. It imports no
Stage 1 code. The run exited 0 with empty stderr.

```bash
D=sketches/frontier_tracks/track64_leapA4_perm4_complex_og714_and_clean_toffoli_2n
taskset -c 0 python3 -W error -B "$D/verify_track64.py"
```

Exact stdout follows.

```text
AST: 15 reachable top-level functions, 0 unused
DFT mod 1000033: smooth, Hessian 16/16, 80 nonzeros, parity split, OG ranks [21, 21]
Rational derivative dimensions: padded Perm3 [1, 10, 19, 19, 10, 1], det5 [1, 25, 100, 100, 25, 1]
7-bit even permutation: 2667 planes, ranks [(4, 453), (6, 2214)], criterion >= 12
AES squared even: 10795 planes, ranks [(4, 209), (6, 6058), (8, 4528)]
Two products: 58260615 quadratic pairs, 174101760 cubic cases, 7093 distinct hits
Zero-J survivors 0, double-difference survivors 0, criterion >= 15
Rejected mutations: orphan helper, DFT entry, repeated AES output, odd AES swap
PASS
```

### Negative tests

Each run applies four in-memory mutations and requires the indicated reason
for rejection. Acceptance or a different failure aborts the run.

| Mutation | Expected rejection |
| --- | --- |
| Append an unreferenced top-level function to the parsed source | `unreachable helper` |
| Change the first Fourier entry from 1 to 2 | `permanent` |
| Replace the first squared S-box output by the second | `bijection` |
| Exchange the first two squared S-box outputs | `parity` |

The AST walk starts at module statements outside function definitions and
follows references transitively. Cubic case counts include all 128 members
of each coset. The projection eliminates the seven pivots together, then
reconstructs and checks matching truth tables explicitly.

## Scope

* The three packages and their domain restrictions are listed in [the brief](BRIEF.md).
  The single-direction sharpening of T64.B1c suffices for the full zero-top
  statement and the even boundary. The coupled-form theorem permits c = 0.
* T64.A4 gives local ranks over a prime field. The computation for 64A-2 gives
  rational derivative dimensions. Neither establishes global complex emptiness
  or the full Koszul-flattening claim. T64.B3 verifies finite criteria for the
  thresholds 15 and 12. All three computations remain outside the Lean theorem.
* The entropy and random-permutation arguments of 64B-2 and 64B-3 remain in
  Stage 1. WL64-A1 and WL64-B1 remain open as specified in the brief.

## Provenance

The following SHA-256 digests match the Stage 1 commit byte for byte.

```text
d51182734763e7aa8b60cff2b0fde6b95c7cb2a3d636f33c7c358a60e3630859  SKETCH.md
da4c5d53ab1bda7c6b8480144e6876fb79ebe8c84e02f1e15b2f1e178352a402  WISH_PROOFS.md
f795531cbbd46e11a0b1e1d4a0d385bd7cdc2c3585cc9cb73b31a384b364079a  probe_track64.py
```
