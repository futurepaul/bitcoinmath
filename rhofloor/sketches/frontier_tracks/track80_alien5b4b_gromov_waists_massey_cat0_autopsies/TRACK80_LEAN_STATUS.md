# Track 80 Lean status

The local worktree is on `explore/alien-hunter-5b-nonlinear-waist-ainfty` at base `10858c3dd7b14998483a695423f7a7bc5b7852d4`. The project toolchain is Lean 4.36.0. No existing track or blueprint is part of this change.

## Inventory

Lines include comments and blank lines. Theorem counts use source declarations. Kernel counts use the private module data, including generated instances, recursors and helper declarations. The standalone [Audit.lean](Audit.lean) driver (328 lines, no source theorems) is separate from the library. The 204 public component theorems appear exactly once in the umbrella, including the attributed `Counting.mem_words` and the six point-mass theorems. Its own theorem brings the public source total to 205, verified complete against Lean's declaration-range table alongside 85 separately classified compiler-generated helpers.

| Module | Lines | Public theorems | Private theorems | Public declarations | Private declarations | All declarations |
|---|---:|---:|---:|---:|---:|---:|
| [Track80](../../../RhoFloor/Frontier/Track80.lean) | 442 | 1 | 0 | 1 | 0 | 1 |
| [Track80Cayley](../../../RhoFloor/Frontier/Track80Cayley.lean) | 121 | 6 | 4 | 20 | 10 | 30 |
| [Track80Certificates](../../../RhoFloor/Frontier/Track80Certificates.lean) | 111 | 3 | 5 | 3 | 31 | 34 |
| [Track80Coils](../../../RhoFloor/Frontier/Track80Coils.lean) | 110 | 9 | 2 | 18 | 36 | 54 |
| [Track80Consequences](../../../RhoFloor/Frontier/Track80Consequences.lean) | 89 | 4 | 1 | 4 | 2 | 6 |
| [Track80Counting](../../../RhoFloor/Frontier/Track80Counting.lean) | 117 | 9 | 1 | 23 | 3 | 26 |
| [Track80Descriptions](../../../RhoFloor/Frontier/Track80Descriptions.lean) | 109 | 4 | 0 | 6 | 0 | 6 |
| [Track80Distance](../../../RhoFloor/Frontier/Track80Distance.lean) | 108 | 7 | 3 | 23 | 37 | 60 |
| [Track80Etale](../../../RhoFloor/Frontier/Track80Etale.lean) | 85 | 6 | 0 | 17 | 1 | 18 |
| [Track80Fibers](../../../RhoFloor/Frontier/Track80Fibers.lean) | 177 | 23 | 1 | 78 | 4 | 82 |
| [Track80Koszul](../../../RhoFloor/Frontier/Track80Koszul.lean) | 114 | 10 | 0 | 39 | 0 | 39 |
| [Track80Massey](../../../RhoFloor/Frontier/Track80Massey.lean) | 131 | 6 | 4 | 17 | 4 | 21 |
| [Track80Moments](../../../RhoFloor/Frontier/Track80Moments.lean) | 152 | 7 | 1 | 26 | 10 | 36 |
| [Track80PathRing](../../../RhoFloor/Frontier/Track80PathRing.lean) | 111 | 5 | 2 | 14 | 5 | 19 |
| [Track80Pigeonhole](../../../RhoFloor/Frontier/Track80Pigeonhole.lean) | 135 | 12 | 3 | 13 | 6 | 19 |
| [Track80Planes](../../../RhoFloor/Frontier/Track80Planes.lean) | 222 | 14 | 1 | 25 | 13 | 38 |
| [Track80Projection](../../../RhoFloor/Frontier/Track80Projection.lean) | 139 | 7 | 1 | 10 | 8 | 18 |
| [Track80Scrambler](../../../RhoFloor/Frontier/Track80Scrambler.lean) | 160 | 4 | 2 | 9 | 9 | 18 |
| [Track80Strata](../../../RhoFloor/Frontier/Track80Strata.lean) | 109 | 6 | 0 | 10 | 1 | 11 |
| [Track80Uniform](../../../RhoFloor/Frontier/Track80Uniform.lean) | 115 | 8 | 2 | 18 | 3 | 21 |
| [Track80Waist](../../../RhoFloor/Frontier/Track80Waist.lean) | 195 | 23 | 0 | 32 | 15 | 47 |
| [Track80Walls](../../../RhoFloor/Frontier/Track80Walls.lean) | 190 | 17 | 1 | 18 | 6 | 24 |
| [Track80Walsh](../../../RhoFloor/Frontier/Track80Walsh.lean) | 62 | 4 | 1 | 11 | 4 | 15 |
| [Track80Weighted](../../../RhoFloor/Frontier/Track80Weighted.lean) | 115 | 3 | 1 | 8 | 6 | 14 |
| [Track80Witnesses](../../../RhoFloor/Frontier/Track80Witnesses.lean) | 185 | 7 | 5 | 11 | 20 | 31 |
| **Total** | 3604 | 205 | 41 | 454 | 234 | 688 |

## Reproduction

Run from `rhofloor` on Linux. Each Lake command gets its own scope. The first audit loads every matching module dynamically with full private bodies at trust level zero. It verifies roster completeness directly against Lean's public source `thmInfo` declarations (using declaration ranges and an explicit classifier for compiler-generated helpers), checks the transitive dependency closure of the union of all declaration roots, failing on a missing constant or unapproved assumption, and walks the compiled conjunction and proof in parallel, comparing each complete proposition with `isDefEq` and each proof with the expected named theorem. The repository audit provides a second, per-declaration pass. The verifier independently reconstructs the component roster from source across both `theorem` and `lemma` declarations.

```bash
set -e
dir=sketches/frontier_tracks/track80_alien5b4b_gromov_waists_massey_cat0_autopsies
function track80_lake() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake "$@"
}
track80_lake build RhoFloor.Frontier.Track80
for file in RhoFloor/Frontier/Track80*.lean; do
  track80_lake env lean -DwarningAsError=true "$file"
done
track80_lake env lean -DwarningAsError=true --run "$dir/Audit.lean"
track80_lake env lean --run scripts/Axioms.lean RhoFloor/Frontier/Track80*.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 python3 -W error -B "$dir/verify_track80.py"
sha256sum sketches/blueprints/alien_hunter_5b/*
git diff --cached --check
```

## Build and audit output

The build and both audits exited zero. All 25 library modules and the standalone audit driver produced no diagnostics with warnings promoted to errors. The status lines below omit transient systemd unit identifiers. The module rows above give the complete per-module breakdown.

```text
Build completed successfully (4793 jobs).
PASS 25 modules 688 declarations 454 public 234 private
PASS completeness 204 component source theorems + 1 capstone = 205, 85 generated helpers
Closure 23690 constants, assumptions #[propext, Classical.choice, Quot.sound]
PASS isDefEq and proof constants 204/204
TOTAL: 25 modules, 688 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Independent verifier output

The [stdlib verifier](verify_track80.py) uses binary elimination on restricted monomials, reduced row echelon projections, sparse signed Koszul chains, breadth-first distances and rational arithmetic. The two rank-one enumerations each include 41,664 genuine rank-one tests and 64 linear choices including zero. Complements induce the same partition. The two linear projection counts for six inputs exclude all rank-two or all rank-one projections as appropriate. The seven-bit rank-one interval is an auxiliary finite check.

```text
source 25 modules, 204 conjuncts, 3 hashes, 30 functions, 0 unused
linear n=6 waist=3, excluded 651, witness [17, 10, 4]
linear n=6 waist=2, excluded 63, witness [53, 46]
linear n=7 waist=5, excluded 11811, witness [1, 2, 4, 8, 16]
five-gate SR1 bounds 2..3
SR1=2 and Q=1 for MAJ6 and KILLER6, 41728 one-test cases each, AND n=2..7
P4 Q cycles(3,4)=3, indeterminacy(4,6)=2, augmented=3
P4 F2 cycles(3,4)=3, indeterminacy(4,6)=2, augmented=3
zero-link 128 tables, induced Q3..Q11 odd lengths 6,12,24,48,96
flat cover n=2 discrepancies=1/2, all point-mass cosets
flat cover n=3 discrepancies=8/16, all point-mass cosets
flat cover n=4 discrepancies=16/2048, all point-mass cosets
Walsh all odd tables and whole-cube parity all affine cosets n=2,3,4
Cayley exact weights and both sharp uniform normalizations r=1..4
PASS 13 mutations rejected, 0 failures
```

The negative controls reject unmatched `theorem` and `lemma` declarations, omitted attributed protected and plain `lemma` declarations, two false linear waists, a perturbed quadratic, a reversed rational primitive, a missing cube corner, a chord, restoration of the uncovered origin to the flat-plane union, the one-bit parity extension and the wrong curvature normalization. Each must fail at the expected assertion. The AST check requires a load of every top-level Python function. The raw case-insensitive source scan covers the audit driver as well as all library modules. It found zero banned substrings. The local-URL scan covers the full track directory and all new library sources.

## Protected input hashes

The three original 5B files match the supplied SHA-256 digests before and after the work. The verifier checks them on every run.

```text
5c7e213c87fed7e88b15af640de647dc6335204c25fa7c0d6dfb7576c627f69a  ALIEN_HUNT_5B.md
44afd038352c156b41c9e536c6dfa75b8b12c43792cf49e8ca4abaa66d9d9667  HIGHER_PROOFS_5B.md
bb5b4e2723768bfb388126bddc7df7e34551f3bb9ac4f8485f3db63ce0997927  probe_alien5b.py
```

The 4B reference directory in the sibling worktree was used read-only. See [BRIEF.md](BRIEF.md) and [PROOF_DRAFT.md](PROOF_DRAFT.md) for the exact mathematical qualifications.
