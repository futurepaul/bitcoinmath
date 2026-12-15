# Track 89 · Lean verification record

The local base is `eba1d0f3796d22c2f8a6483049597b62493bdce5` on `explore/alien-hunter-15a-astra-deg3-sos-valiant-uv`. The source tree adds 44 Lean modules and this five-file package. All three blueprint files retain their original SHA-256 values.

## Inventory

The source count includes the capstone once. Its 220 leaves cover all component public theorems and lemmas. The kernel graph starting at the capstone reaches all 170 source definitions and abbreviations. Structure and inductive declarations have separate generated entries. The per-module columns count occurrences in the module arrays, including helpers. The union of kernel names is computed separately and contains **1129 distinct names** among **1129 entries**. The public and private columns classify entries. The two closure sizes below count the transitive dependencies of all entries and of the capstone respectively, including imported constants.

| Module | Lines | Public proofs | Private proofs | Definitions and abbreviations | Public entries | Private entries | All entries |
|---|---:|---:|---:|---:|---:|---:|---:|
| Track89 | 490 | 1 | 0 | 0 | 1 | 0 | 1 |
| Track89Adjoint | 112 | 5 | 2 | 6 | 15 | 4 | 19 |
| Track89Boolean | 96 | 7 | 0 | 3 | 14 | 1 | 15 |
| Track89Calculus | 104 | 5 | 2 | 5 | 28 | 6 | 34 |
| Track89ChainSA | 123 | 6 | 0 | 1 | 28 | 5 | 33 |
| Track89Coloring | 72 | 2 | 0 | 1 | 4 | 7 | 11 |
| Track89Condition | 139 | 5 | 0 | 5 | 38 | 2 | 40 |
| Track89Corner | 79 | 5 | 0 | 0 | 5 | 7 | 12 |
| Track89Cycle | 87 | 5 | 0 | 5 | 25 | 0 | 25 |
| Track89Degree | 138 | 4 | 1 | 1 | 6 | 17 | 23 |
| Track89Differential | 141 | 11 | 2 | 13 | 28 | 11 | 39 |
| Track89Dual | 129 | 5 | 2 | 15 | 34 | 2 | 36 |
| Track89Dual3 | 212 | 2 | 0 | 2 | 4 | 3 | 7 |
| Track89Dual4 | 169 | 2 | 0 | 2 | 4 | 3 | 7 |
| Track89Exactness | 116 | 3 | 2 | 2 | 7 | 3 | 10 |
| Track89Extension | 135 | 6 | 1 | 3 | 42 | 11 | 53 |
| Track89Extraction | 86 | 4 | 1 | 1 | 6 | 4 | 10 |
| Track89Feasible | 145 | 6 | 0 | 2 | 13 | 7 | 20 |
| Track89Filtered | 177 | 7 | 1 | 4 | 15 | 21 | 36 |
| Track89Frame | 88 | 5 | 0 | 3 | 31 | 1 | 32 |
| Track89Gluing | 186 | 9 | 2 | 3 | 15 | 8 | 23 |
| Track89Gram | 90 | 4 | 1 | 3 | 9 | 3 | 12 |
| Track89Hyperbola | 102 | 5 | 0 | 9 | 22 | 7 | 29 |
| Track89Local | 56 | 4 | 0 | 3 | 12 | 0 | 12 |
| Track89Marginals | 105 | 5 | 0 | 3 | 80 | 18 | 98 |
| Track89Matched | 130 | 6 | 2 | 5 | 31 | 4 | 35 |
| Track89Minors | 136 | 5 | 4 | 4 | 15 | 12 | 27 |
| Track89Opposite | 99 | 8 | 0 | 2 | 37 | 0 | 37 |
| Track89ParityPC | 64 | 4 | 0 | 2 | 9 | 0 | 9 |
| Track89Path | 125 | 6 | 0 | 7 | 29 | 25 | 54 |
| Track89Pins | 83 | 4 | 0 | 5 | 11 | 0 | 11 |
| Track89Plane | 107 | 4 | 2 | 1 | 5 | 81 | 86 |
| Track89Polar | 119 | 6 | 1 | 4 | 14 | 4 | 18 |
| Track89Prices | 93 | 5 | 0 | 4 | 11 | 0 | 11 |
| Track89Radius | 217 | 9 | 1 | 3 | 13 | 13 | 26 |
| Track89Recovery | 109 | 6 | 0 | 4 | 14 | 5 | 19 |
| Track89Rectangle | 116 | 3 | 0 | 7 | 12 | 10 | 22 |
| Track89Restriction | 109 | 6 | 0 | 3 | 20 | 28 | 48 |
| Track89Schur | 215 | 3 | 5 | 2 | 6 | 5 | 11 |
| Track89Signing | 190 | 5 | 4 | 2 | 9 | 5 | 14 |
| Track89Simplex | 119 | 4 | 0 | 7 | 12 | 12 | 24 |
| Track89Tensor | 77 | 7 | 0 | 2 | 11 | 2 | 13 |
| Track89Transvection | 84 | 3 | 1 | 0 | 3 | 2 | 5 |
| Track89Twin | 114 | 4 | 1 | 11 | 17 | 5 | 22 |
| **Total** | **5683** | **221** | **38** | **170** | **765** | **364** | **1129** |

## Audit and verifier checks

The final `run_cmd` in `Audit.lean` follows local kernel dependencies from `main`. All 12 local definitions are reachable, including the four source definitions. The command reparses its full syntax and checks the tail with Lean’s whitespace and comment parser. A successful strict elaboration is silent. Scratch copies rejected an unreachable private definition before the guard and a new declaration after it. The Python verifier rejected both copies after their audit digests were refreshed.

The verifier checks all 49 files against the strict 1,500-line limit. It resolves Python names in statement order, follows direct and aliased calls, and merges conditional stores. The Lean source checks distinguish multiline binders from references and require a path from `main` to every audit definition. These static checks complement the kernel audit. Both documents reproduce the same 220 signatures byte for byte.

## Reproduction

Run the following in Bash from `/home/futurepaul/dev/bitcoinmath-wt-alien15a/rhofloor`. The resource scope encloses every build and elaboration. The path lookup uses the same Lake environment as the build. The system manager prints its own unit identifier outside the command captures. The child processes returned zero with empty stderr, and strict individual elaboration also had empty stdout. The Python verifier uses only the standard library on Python 3.14.

```bash
set -euo pipefail
pkg=sketches/frontier_tracks/track89_alien15a_valiant_uv_pc_sos_and_4p309_avoid
mkdir -p .lake/t89
cat >.lake/t89/Types.lean <<'LEAN'
import RhoFloor.Frontier.Track89
set_option format.width 110
set_option pp.proofs true
LEAN
sed -nE 's/^ +\(type_of% @([^)]*)\).*/#check @RhoFloor.Track89.\1/p' RhoFloor/Frontier/Track89.lean >>.lake/t89/Types.lean
cat >.lake/t89/verify-lean.sh <<'SH'
set -euo pipefail
pkg=sketches/frontier_tracks/track89_alien15a_valiant_uv_pc_sos_and_4p309_avoid
logs=.lake/t89
lake build RhoFloor.Frontier.Track89 >"$logs/build" 2>"$logs/berr"
tail -2 "$logs/build"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
strict=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
mods=()
for f in RhoFloor/Frontier/Track89*.lean; do
  mods+=("RhoFloor.Frontier.$(basename "$f" .lean)")
done
: > "$logs/strict"
: > "$logs/serr"
for f in RhoFloor/Frontier/Track89*.lean "$pkg/Audit.lean"; do
  echo "$f"
  lean "${strict[@]}" "$f" >>"$logs/strict" 2>>"$logs/serr"
done
lean "${strict[@]}" --run "$pkg/Audit.lean" >"$logs/audit" 2>"$logs/aerr"
lean --run scripts/Axioms.lean "${mods[@]}" >"$logs/foundations" 2>"$logs/ferr"
lean "${strict[@]}" "$logs/Types.lean" >"$logs/types" 2>"$logs/terr"
wc -c "$logs/"{strict,berr,serr,aerr,ferr,terr}
for f in "$logs/"{strict,berr,serr,aerr,ferr,terr}; do test ! -s "$f"; done
tail -6 "$logs/audit"
tail -2 "$logs/foundations"
SH
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 bash .lake/t89/verify-lean.sh
taskset -c 2 python3 -W error -B "$pkg/verify_track89.py" >.lake/t89/verifier 2>.lake/t89/pyerr
test ! -s .lake/t89/pyerr
cat .lake/t89/verifier
sha256sum sketches/blueprints/alien_hunter_15a/{ALIEN_HUNT_15A.md,HIGHER_ORDER_UV_PROOFS_15A.md,probe_alien15a.py}
```

### Frozen inputs

```text
73f44a7fc1b6957024cb6239dfc0ea586414bf748bb092ea69c917f6966a8f89  sketches/blueprints/alien_hunter_15a/ALIEN_HUNT_15A.md
dcbd984e826029bfc500c2f7e1b2c74b964d05fae21ed0f5e41d8c079fffa072  sketches/blueprints/alien_hunter_15a/HIGHER_ORDER_UV_PROOFS_15A.md
1caf77786848f04f0732b722fb88bd9e4bf8578762cf91afad857a47e079ccb8  sketches/blueprints/alien_hunter_15a/probe_alien15a.py
```

## Standalone kernel audit

```text
RhoFloor.Frontier.Track89Radius 13 public 13 private 26 total
RhoFloor.Frontier.Track89Adjoint 15 public 4 private 19 total
RhoFloor.Frontier.Track89Calculus 28 public 6 private 34 total
RhoFloor.Frontier.Track89Differential 28 public 11 private 39 total
RhoFloor.Frontier.Track89Gluing 15 public 8 private 23 total
RhoFloor.Frontier.Track89Extraction 6 public 4 private 10 total
RhoFloor.Frontier.Track89Exactness 7 public 3 private 10 total
RhoFloor.Frontier.Track89Boolean 14 public 1 private 15 total
RhoFloor.Frontier.Track89Prices 11 public 0 private 11 total
RhoFloor.Frontier.Track89Dual 34 public 2 private 36 total
RhoFloor.Frontier.Track89Marginals 80 public 18 private 98 total
RhoFloor.Frontier.Track89ChainSA 28 public 5 private 33 total
RhoFloor.Frontier.Track89Coloring 4 public 7 private 11 total
RhoFloor.Frontier.Track89Transvection 3 public 2 private 5 total
RhoFloor.Frontier.Track89Frame 31 public 1 private 32 total
RhoFloor.Frontier.Track89Condition 38 public 2 private 40 total
RhoFloor.Frontier.Track89Polar 14 public 4 private 18 total
RhoFloor.Frontier.Track89Recovery 14 public 5 private 19 total
RhoFloor.Frontier.Track89Corner 5 public 7 private 12 total
RhoFloor.Frontier.Track89Matched 31 public 4 private 35 total
RhoFloor.Frontier.Track89Gram 9 public 3 private 12 total
RhoFloor.Frontier.Track89Rectangle 12 public 10 private 22 total
RhoFloor.Frontier.Track89Cycle 25 public 0 private 25 total
RhoFloor.Frontier.Track89Filtered 15 public 21 private 36 total
RhoFloor.Frontier.Track89Minors 15 public 12 private 27 total
RhoFloor.Frontier.Track89Degree 6 public 17 private 23 total
RhoFloor.Frontier.Track89Dual3 4 public 3 private 7 total
RhoFloor.Frontier.Track89Dual4 4 public 3 private 7 total
RhoFloor.Frontier.Track89Opposite 37 public 0 private 37 total
RhoFloor.Frontier.Track89Extension 42 public 11 private 53 total
RhoFloor.Frontier.Track89Tensor 11 public 2 private 13 total
RhoFloor.Frontier.Track89Hyperbola 22 public 7 private 29 total
RhoFloor.Frontier.Track89Path 29 public 25 private 54 total
RhoFloor.Frontier.Track89Feasible 13 public 7 private 20 total
RhoFloor.Frontier.Track89Local 12 public 0 private 12 total
RhoFloor.Frontier.Track89ParityPC 9 public 0 private 9 total
RhoFloor.Frontier.Track89Twin 17 public 5 private 22 total
RhoFloor.Frontier.Track89Plane 5 public 81 private 86 total
RhoFloor.Frontier.Track89Pins 11 public 0 private 11 total
RhoFloor.Frontier.Track89Simplex 12 public 12 private 24 total
RhoFloor.Frontier.Track89Restriction 20 public 28 private 48 total
RhoFloor.Frontier.Track89Schur 6 public 5 private 11 total
RhoFloor.Frontier.Track89Signing 9 public 5 private 14 total
RhoFloor.Frontier.Track89 1 public 0 private 1 total
PASS 44 modules 1129 entries 1129 distinct names 765 public 364 private
PASS completeness 220 component source theorems + 1 capstone = 221, 212 generated helpers
Closure 30242 constants, assumptions #[propext, Classical.choice, Quot.sound]
Closure 29986 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS capstone reaches 170/170 source definitions and abbreviations
PASS isDefEq and proof constants 220/220
```

## Repository scripts/Axioms.lean

```text
RhoFloor.Frontier.Track89: 1 decls checked, bad=0
RhoFloor.Frontier.Track89Adjoint: 19 decls checked, bad=0
RhoFloor.Frontier.Track89Boolean: 15 decls checked, bad=0
RhoFloor.Frontier.Track89Calculus: 34 decls checked, bad=0
RhoFloor.Frontier.Track89ChainSA: 33 decls checked, bad=0
RhoFloor.Frontier.Track89Coloring: 11 decls checked, bad=0
RhoFloor.Frontier.Track89Condition: 40 decls checked, bad=0
RhoFloor.Frontier.Track89Corner: 12 decls checked, bad=0
RhoFloor.Frontier.Track89Cycle: 25 decls checked, bad=0
RhoFloor.Frontier.Track89Degree: 23 decls checked, bad=0
RhoFloor.Frontier.Track89Differential: 39 decls checked, bad=0
RhoFloor.Frontier.Track89Dual: 36 decls checked, bad=0
RhoFloor.Frontier.Track89Dual3: 7 decls checked, bad=0
RhoFloor.Frontier.Track89Dual4: 7 decls checked, bad=0
RhoFloor.Frontier.Track89Exactness: 10 decls checked, bad=0
RhoFloor.Frontier.Track89Extension: 53 decls checked, bad=0
RhoFloor.Frontier.Track89Extraction: 10 decls checked, bad=0
RhoFloor.Frontier.Track89Feasible: 20 decls checked, bad=0
RhoFloor.Frontier.Track89Filtered: 36 decls checked, bad=0
RhoFloor.Frontier.Track89Frame: 32 decls checked, bad=0
RhoFloor.Frontier.Track89Gluing: 23 decls checked, bad=0
RhoFloor.Frontier.Track89Gram: 12 decls checked, bad=0
RhoFloor.Frontier.Track89Hyperbola: 29 decls checked, bad=0
RhoFloor.Frontier.Track89Local: 12 decls checked, bad=0
RhoFloor.Frontier.Track89Marginals: 98 decls checked, bad=0
RhoFloor.Frontier.Track89Matched: 35 decls checked, bad=0
RhoFloor.Frontier.Track89Minors: 27 decls checked, bad=0
RhoFloor.Frontier.Track89Opposite: 37 decls checked, bad=0
RhoFloor.Frontier.Track89ParityPC: 9 decls checked, bad=0
RhoFloor.Frontier.Track89Path: 54 decls checked, bad=0
RhoFloor.Frontier.Track89Pins: 11 decls checked, bad=0
RhoFloor.Frontier.Track89Plane: 86 decls checked, bad=0
RhoFloor.Frontier.Track89Polar: 18 decls checked, bad=0
RhoFloor.Frontier.Track89Prices: 11 decls checked, bad=0
RhoFloor.Frontier.Track89Radius: 26 decls checked, bad=0
RhoFloor.Frontier.Track89Recovery: 19 decls checked, bad=0
RhoFloor.Frontier.Track89Rectangle: 22 decls checked, bad=0
RhoFloor.Frontier.Track89Restriction: 48 decls checked, bad=0
RhoFloor.Frontier.Track89Schur: 11 decls checked, bad=0
RhoFloor.Frontier.Track89Signing: 14 decls checked, bad=0
RhoFloor.Frontier.Track89Simplex: 24 decls checked, bad=0
RhoFloor.Frontier.Track89Tensor: 13 decls checked, bad=0
RhoFloor.Frontier.Track89Transvection: 5 decls checked, bad=0
RhoFloor.Frontier.Track89Twin: 22 decls checked, bad=0
TOTAL: 44 modules, 1129 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verify_track89.py

```text
Source      44 modules, 220 leaves, 170 definitions, 76 Python functions
SHA-256     frozen 3/3, source da0e98a4bb5bad98a3e33f694ee6a0176b9245833ed64e33003002b9f77de538
SHA-256     audit 81a7d8150bc5fad6e91f7ed9a719353def3f6f275618e320dfdbd91ade12ff2c
Rank two    rank 11, 54 rows, exact losses -295/1024 and -7/576
Hyperbola   n=4, r=3, 72 wires, 3328 prescribed triples
Hyperbola   n=3, r=4, 69 wires, 3546 prescribed triples
Binary PC   n=3, r=2, top ranks [9, 108], degree 4
Binary PC   n=4, r=3, top ranks [16, 384, 4280], degree 5
Recovery    n=3, r=2, corner ranks [6, 3], word 0x140, decoded rank 3
Recovery    n=4, r=3, corner ranks [12, 8, 4], word 0xc032, decoded rank 4
Recovery    n=5, r=4, corner ranks [20, 15, 5], word 0xe7a0bd, decoded rank 5
Row errors  radii 1 and 2 for (4,1) at widths 1 and 2, radius 2 for (5,1), (6,2), (7,2)
Prices      31 signed gates, branches 30/1, 0/64 hits
Twin plane  1120 hexagons, 22156 replays, 0/59049 colorings, edges [1, 7, 27, 30, 45]
Matched     2 rank-eight witnesses, 360 lifts, local ranks 8/3/7, 0/1024 hits
Controls    45 positive Python scopes, 155 expected rejections
Rejections  audit=17, audit seal=1, coverage=14, definitions=1, diagonal=1, frozen=1, imports=2, inventory=1, length=1, python=49, source seal=1, syntax=7, token=12, umbrella=1, unused=45, uri=1
PASS Track 89 independent verification
```
