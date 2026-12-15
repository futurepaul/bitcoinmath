# Track 90 Lean status

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Linux x86-64. Branch `explore/alien-hunter-15c-astra-beyond-moore-3n-and-nontree-bijections`. The base is `05966cdc8cdddff860831477f94c445ef7652a7e`. This is an additive library with no change to the project umbrella.

## Check results

| Check | Result |
|---|---|
| Targeted build | Passed, 5591 Lake jobs including dependencies |
| Strict library elaboration | 30/30 files passed |
| Strict standalone audit | Passed, 9/9 ranged definitions reached from main |
| Imported kernel inventory | 30 modules, 750 entries, 749 distinct names |
| Capstone | 125/125 direct proof constants, exact printed types for all components and the capstone |
| Library source definitions | 99/99 ranged definitions reached |
| Repository source and kernel audit | 750 entries, no bad assumptions or banned tokens |
| Independent verifier | 240 negative controls rejected in the expected categories and positive controls accepted |
| Frozen bytes | 3/3 versus the Git base and revision request, 2/3 versus the original list |

The clean lower bounds are implications with explicit layout and signal hypotheses. The finite inequalities do not on their own construct a uniform permutation family. The proof draft and the printed signatures in the brief give the exact scope.

## Frozen SHA-256 values

| File | Base and working tree |
|---|---|
| `ALIEN_HUNT_15C.md` | `88634bf9021dddf5c08809c698d5b98057b69e29f89794928e12d4b6cd292002` |
| `BEYOND_MOORE_NONTREE_PROOFS_15C.md` | `aaf97ed218ab0cac5696ebde43cd69c69b202bc60c18136c585265d1cb03f570` |
| `probe_alien15c.py` | `55edd11fad5f51fddcc47f42b97b4c190d743e69f3c067dfa9896b0f375ecc07` |

The original third digest was `55edd11fad5f51fddcc47f42b72b4c190d743e69f3c067dfa9896b0f375ecc07`. Hashing the Git blob directly gives the value in the table. The verifier uses the frozen Git value, with an explicit diagnostic. All three files were left unchanged.

## Library inventory

The first three numeric columns after LOC count public entries, private entries and total entries in the imported module. The next two count public and private source theorems. The final pair count all public and private theorem records, including generated ones. A kernel name occurring in multiple modules contributes one entry to each. The audit checks the full row for each module, local distinctness, global totals and equality of types and bodies against the canonical kernel declaration. The sole repeated name is the generated equation `RhoFloor.Track90.outputs.eq_1`.

| Module file | LOC | Public | Private | Entries | Source public | Source private | Theorem public | Theorem private |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Track90.lean | 288 | 1 | 0 | 1 | 1 | 0 | 1 | 0 |
| Track90Bridge.lean | 153 | 20 | 16 | 36 | 5 | 5 | 14 | 16 |
| Track90Capacity.lean | 285 | 5 | 80 | 85 | 5 | 46 | 5 | 80 |
| Track90Ceilings.lean | 170 | 4 | 36 | 40 | 3 | 20 | 3 | 36 |
| Track90Charges.lean | 84 | 5 | 10 | 15 | 4 | 1 | 4 | 10 |
| Track90Code.lean | 152 | 15 | 15 | 30 | 10 | 1 | 12 | 15 |
| Track90Cosets.lean | 149 | 21 | 22 | 43 | 3 | 11 | 6 | 22 |
| Track90Cube.lean | 148 | 12 | 11 | 23 | 4 | 4 | 5 | 11 |
| Track90Directions.lean | 204 | 12 | 5 | 17 | 2 | 2 | 3 | 5 |
| Track90Filtration.lean | 90 | 3 | 4 | 7 | 2 | 1 | 3 | 4 |
| Track90Forward.lean | 178 | 16 | 17 | 33 | 6 | 1 | 8 | 17 |
| Track90Four.lean | 141 | 3 | 10 | 13 | 2 | 3 | 3 | 10 |
| Track90Graph.lean | 306 | 12 | 20 | 32 | 5 | 4 | 7 | 20 |
| Track90Inverse.lean | 166 | 9 | 17 | 26 | 3 | 6 | 8 | 17 |
| Track90Layout.lean | 115 | 9 | 5 | 14 | 2 | 2 | 6 | 4 |
| Track90Limit.lean | 72 | 1 | 5 | 6 | 1 | 1 | 1 | 5 |
| Track90Log.lean | 76 | 13 | 10 | 23 | 2 | 1 | 5 | 10 |
| Track90Moore.lean | 179 | 20 | 12 | 32 | 4 | 3 | 15 | 12 |
| Track90Packing.lean | 198 | 15 | 9 | 24 | 12 | 0 | 14 | 9 |
| Track90Parity.lean | 231 | 4 | 33 | 37 | 1 | 16 | 1 | 33 |
| Track90Quotient.lean | 237 | 18 | 7 | 25 | 8 | 1 | 15 | 7 |
| Track90Rank.lean | 115 | 5 | 4 | 9 | 2 | 1 | 4 | 4 |
| Track90Rates.lean | 68 | 8 | 9 | 17 | 4 | 0 | 5 | 9 |
| Track90Ring.lean | 108 | 16 | 2 | 18 | 4 | 1 | 10 | 2 |
| Track90Rows.lean | 145 | 14 | 17 | 31 | 3 | 4 | 6 | 17 |
| Track90Selector.lean | 117 | 5 | 12 | 17 | 3 | 2 | 4 | 12 |
| Track90Shear.lean | 175 | 4 | 7 | 11 | 2 | 3 | 2 | 7 |
| Track90Small.lean | 142 | 13 | 11 | 24 | 8 | 0 | 11 | 11 |
| Track90Tables.lean | 142 | 34 | 5 | 39 | 13 | 0 | 18 | 5 |
| Track90Window.lean | 118 | 9 | 13 | 22 | 2 | 3 | 5 | 13 |
| Total | 4752 | 326 | 424 | 750 | 126 | 143 | 204 | 423 |

| Companion file | LOC |
|---|---:|
| Audit.lean | 258 |
| verify_track90.py | 1452 |
| BRIEF.md | 1360 |
| PROOF_DRAFT.md | 769 |
| TRACK90_LEAN_STATUS.md | 207 |

The Lean audit prints kernel types using the brief’s printer options and checks every byte of its output block. The private import audit checks the proof constants, follows their dependencies and rejects opaque library declarations. The standalone check requires every local definition, theorem and opaque declaration to be reachable from main.

The Python verifier pins all 30 library sources, the audit and both publications by SHA-256. It checks the signature order, shared statement block and recorded line counts. It hashes the status up to the independent verifier section and compares the remaining transcript directly with live output. Its source checks cover Lean binder scopes, Python aliases, instance methods, lexical writes on normal returns and control transfers through finalizers. The source analysis is conservative for unknown calls and iterables.

In isolated copies, both audits rejected an extra False premise on prescribed_rate. Strict elaboration and execution rejected an appended command and unreachable declarations inserted before the final command, including public and private opaque declarations. The verifier rejected edits to the printed cubing cost and unused counts.

## Reproduction from the rhofloor directory

```bash
set -e
track=sketches/frontier_tracks/track90_alien15c_beyond_moore_2p0733_and_nontree_bijections
run_track90_lean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
run_track90_lean lake build RhoFloor.Frontier.Track90
library_path="$(run_track90_lean lake env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for source in RhoFloor/Frontier/Track90*.lean "$track/Audit.lean"
do
  run_track90_lean env LEAN_PATH="$library_path" lean "${strict[@]}" "$source"
done
run_track90_lean env LEAN_PATH="$library_path" lean "${strict[@]}" --run "$track/Audit.lean"
run_track90_lean lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track90*.lean
taskset -c 3 python3 -W error -B "$track/verify_track90.py"
```

## Captured stdout

The following four blocks preserve stdout, including final newlines. Transient systemd scope identifiers are on stderr.

### Strict elaboration of `Audit.lean`

```text
PASS exact printed signatures for 125 components and capstone
PASS 9 ranged definitions reachable from main
```

### Strict `lean --run Audit.lean`

```text
PASS exact printed signatures for 125 components and capstone
PASS 9 ranged definitions reachable from main
Module public private total publicSource privateSource publicThmInfo privateThmInfo
RhoFloor.Frontier.Track90 1 0 1 1 0 1 0
RhoFloor.Frontier.Track90Bridge 20 16 36 5 5 14 16
RhoFloor.Frontier.Track90Capacity 5 80 85 5 46 5 80
RhoFloor.Frontier.Track90Ceilings 4 36 40 3 20 3 36
RhoFloor.Frontier.Track90Charges 5 10 15 4 1 4 10
RhoFloor.Frontier.Track90Code 15 15 30 10 1 12 15
RhoFloor.Frontier.Track90Cosets 21 22 43 3 11 6 22
RhoFloor.Frontier.Track90Cube 12 11 23 4 4 5 11
RhoFloor.Frontier.Track90Directions 12 5 17 2 2 3 5
RhoFloor.Frontier.Track90Filtration 3 4 7 2 1 3 4
RhoFloor.Frontier.Track90Forward 16 17 33 6 1 8 17
RhoFloor.Frontier.Track90Four 3 10 13 2 3 3 10
RhoFloor.Frontier.Track90Graph 12 20 32 5 4 7 20
RhoFloor.Frontier.Track90Inverse 9 17 26 3 6 8 17
RhoFloor.Frontier.Track90Layout 9 5 14 2 2 6 4
RhoFloor.Frontier.Track90Limit 1 5 6 1 1 1 5
RhoFloor.Frontier.Track90Log 13 10 23 2 1 5 10
RhoFloor.Frontier.Track90Moore 20 12 32 4 3 15 12
RhoFloor.Frontier.Track90Packing 15 9 24 12 0 14 9
RhoFloor.Frontier.Track90Parity 4 33 37 1 16 1 33
RhoFloor.Frontier.Track90Quotient 18 7 25 8 1 15 7
RhoFloor.Frontier.Track90Rank 5 4 9 2 1 4 4
RhoFloor.Frontier.Track90Rates 8 9 17 4 0 5 9
RhoFloor.Frontier.Track90Ring 16 2 18 4 1 10 2
RhoFloor.Frontier.Track90Rows 14 17 31 3 4 6 17
RhoFloor.Frontier.Track90Selector 5 12 17 3 2 4 12
RhoFloor.Frontier.Track90Shear 4 7 11 2 3 2 7
RhoFloor.Frontier.Track90Small 13 11 24 8 0 11 11
RhoFloor.Frontier.Track90Tables 34 5 39 13 0 18 5
RhoFloor.Frontier.Track90Window 9 13 22 2 3 5 13
PASS 30 modules 750 entries 326 public 424 private, 749 distinct kernel names
Repeated RhoFloor.Track90.outputs.eq_1 ×2 with identical types and bodies
PASS 125 source components + 1 capstone, 143 private source theorems, 78 public helpers
PASS direct proof constants and isDefEq 125/125
PASS 99 ranged definitions reachable from RhoFloor.Track90.track90_master_capstone
Closure 43880 constants, assumptions #[propext, Classical.choice, Quot.sound]
```

### Repository `scripts/Axioms.lean`

```text
RhoFloor.Frontier.Track90: 1 decls checked, bad=0
RhoFloor.Frontier.Track90Bridge: 36 decls checked, bad=0
RhoFloor.Frontier.Track90Capacity: 85 decls checked, bad=0
RhoFloor.Frontier.Track90Ceilings: 40 decls checked, bad=0
RhoFloor.Frontier.Track90Charges: 15 decls checked, bad=0
RhoFloor.Frontier.Track90Code: 30 decls checked, bad=0
RhoFloor.Frontier.Track90Cosets: 43 decls checked, bad=0
RhoFloor.Frontier.Track90Cube: 23 decls checked, bad=0
RhoFloor.Frontier.Track90Directions: 17 decls checked, bad=0
RhoFloor.Frontier.Track90Filtration: 7 decls checked, bad=0
RhoFloor.Frontier.Track90Forward: 33 decls checked, bad=0
RhoFloor.Frontier.Track90Four: 13 decls checked, bad=0
RhoFloor.Frontier.Track90Graph: 32 decls checked, bad=0
RhoFloor.Frontier.Track90Inverse: 26 decls checked, bad=0
RhoFloor.Frontier.Track90Layout: 14 decls checked, bad=0
RhoFloor.Frontier.Track90Limit: 6 decls checked, bad=0
RhoFloor.Frontier.Track90Log: 23 decls checked, bad=0
RhoFloor.Frontier.Track90Moore: 32 decls checked, bad=0
RhoFloor.Frontier.Track90Packing: 24 decls checked, bad=0
RhoFloor.Frontier.Track90Parity: 37 decls checked, bad=0
RhoFloor.Frontier.Track90Quotient: 25 decls checked, bad=0
RhoFloor.Frontier.Track90Rank: 9 decls checked, bad=0
RhoFloor.Frontier.Track90Rates: 17 decls checked, bad=0
RhoFloor.Frontier.Track90Ring: 18 decls checked, bad=0
RhoFloor.Frontier.Track90Rows: 31 decls checked, bad=0
RhoFloor.Frontier.Track90Selector: 17 decls checked, bad=0
RhoFloor.Frontier.Track90Shear: 11 decls checked, bad=0
RhoFloor.Frontier.Track90Small: 24 decls checked, bad=0
RhoFloor.Frontier.Track90Tables: 39 decls checked, bad=0
RhoFloor.Frontier.Track90Window: 22 decls checked, bad=0
TOTAL: 30 modules, 750 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### Independent `verify_track90.py`

```text
PASS CPU 3, base commit hashes 3/3, 30 modules plus Audit, raw bans 0, unused Python functions 0
PASS SHA-256 for 30 library sources, Audit and both publications, matching signatures and status records
NOTE original digest list matches 2/3, probe pinned to git 05966cdc8cdddff860831477f94c445ef7652a7e
PASS 125 public components plus capstone, 107 non-entry definitions and abbreviations, unused 0
PASS 240 category-checked negative controls
PASS rows(204) 76519096524054417373482885119673105033627004048136827408380579689115201972898803730956557425365433480160854873263, 1113/512, exponent 1.852285994, four packing gains through 733/10000
PASS Moore rank 8/56, nullity 48, all 56 columns active
PASS rings s=2..8 and shears s=3..8, bijective with zero common nonzero normals
PASS cube5 155 products, 31 six-spaces excluded, seven achieved, 31 scalar inverse costs 4, vector >=8
```
