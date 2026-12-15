# Track 73 verification record

The [umbrella module](../../../RhoFloor/Frontier/Track73.lean) exports
`RhoFloor.Track73.track73_master_capstone`. Its 83 components preserve the
complete types of the corresponding theorems. The dependency graph contains
34 Track 73 modules plus Mathlib and Lean's standard library. It has no
imports from earlier tracks or VCVio. The rational pivot and variational
lemmas in Track73Trace adapt the Track 66 argument locally.

## Reproduce

Run from this directory on the Linux build host with the repository's
Lean 4.36.0 toolchain and Mathlib dependencies available.

```sh
taskset -c 1 python3 -W error -B verify_track73.py
taskset -c 1 python3 -W error -B verify_track73.py --lean
```

The first command uses only Python's standard library. It reads the Lean
witness data, enumerates the NPN partition independently and checks the
source digest. The digest identifies the audited sources, so a source
change requires a fresh review before updating it. The second command
also recompiles every module in dependency order using
`-DwarningAsError=true -DautoImplicit=false`. All Lean and Lake invocations
run under the same resource prefix.

```sh
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1
```

The standalone [dependency audit](../../../scripts/Axioms.lean) imports all
target modules at private visibility and follows kernel dependencies.
A separate temporary Lean program imports the umbrella, traverses the
conjunction and compares each type to its named theorem using `isDefEq`.
The verifier also compares the names in the statement and proof in order.

## Results

| Check | Result |
| --- | --- |
| Lean modules | 34 compiled, zero warnings or errors |
| Public and private declarations | 1,020 checked, zero failures |
| Permitted dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Capstone comparison | 83 of 83 definitionally equal |
| Raw case-insensitive Lean source scan | Zero forbidden substrings, including in comments |
| Predicate census | 222 orbits, 65,536 tables, 58,944 covered |
| Affine cut certificates | 52 positive chains and 170 negative closure traces |
| Threshold certificates | 181 quadratic witnesses, 41 quadratic duals, 29 hard cubic witnesses |
| Degree-two volume cutoff | 154 < 163 < 172 |
| Wedges on six vertices | 652 distinct wedges, 18,880 distinct sums of two, witness Pfaffian one |
| MCSP | 1,152 positives, 12,870 eight-subsets, zero errors for both circuits |
| CAPP with error 1/6 | 11, 43, 171 and 342 queries for widths 4, 6, 8 and 9 |
| Verifier mutation tests | Seven rejected |
| Python AST check | Zero unused top-level functions out of 14 |

The seven in-memory negative tests alter a primal coefficient, a dual
weight, an affine cut label, a cover mask, the schedule factor, a capstone
component and a forbidden source token. No source file is changed by these
tests.

## Reading the results

* The [proof draft](PROOF_DRAFT.md) distinguishes deterministic finite
  choices from an extracted executable or a formal complexity bound.
* Unit-margin threshold coefficients are rational. Their numerators,
  denominators and dual weights are integers. Lean's `sharp_norms` certifies
  the natural-number budget lower bounds `L ≥ 19`, `9`, and `7` (`L : ℕ`,
  leaving non-integer rational costs in `(M - 1, M)` outside its exported
  signature), while the exact rational-cost optimum and unique constant
  coefficient `3/2` for 0x0359 in the reduced multilinear Walsh basis are
  checked by exact elimination in Python.
* The codimension statements count free parameters on rank charts and
  independent linear restrictions on the radical. They do not assert a
  global algebraic dimension theorem or count binary points exactly.
* The oracle results concern the stated finite MCSP model, deterministic
  black-box estimation and the worst-case degree of a gate's multilinear
  extension. The proof does not derive an asymptotic lower bound for MCSP.

## File inventory

Line counts use newline characters. The declaration column comes from the
standalone audit, including private and generated declarations.

| File | Lines | Declarations |
| --- | ---: | ---: |
| [Track73.lean](../../../RhoFloor/Frontier/Track73.lean) | 185 | 1 |
| [Track73Annihilator.lean](../../../RhoFloor/Frontier/Track73Annihilator.lean) | 139 | 29 |
| [Track73Atlas.lean](../../../RhoFloor/Frontier/Track73Atlas.lean) | 64 | 54 |
| [Track73Barrier.lean](../../../RhoFloor/Frontier/Track73Barrier.lean) | 162 | 17 |
| [Track73Capp.lean](../../../RhoFloor/Frontier/Track73Capp.lean) | 113 | 58 |
| [Track73Checker.lean](../../../RhoFloor/Frontier/Track73Checker.lean) | 85 | 42 |
| [Track73Classification.lean](../../../RhoFloor/Frontier/Track73Classification.lean) | 101 | 22 |
| [Track73Cliff.lean](../../../RhoFloor/Frontier/Track73Cliff.lean) | 120 | 40 |
| [Track73Codimension.lean](../../../RhoFloor/Frontier/Track73Codimension.lean) | 107 | 9 |
| [Track73Cover.lean](../../../RhoFloor/Frontier/Track73Cover.lean) | 259 | 141 |
| [Track73Coverage.lean](../../../RhoFloor/Frontier/Track73Coverage.lean) | 138 | 22 |
| [Track73CutData.lean](../../../RhoFloor/Frontier/Track73CutData.lean) | 274 | 39 |
| [Track73Cuts.lean](../../../RhoFloor/Frontier/Track73Cuts.lean) | 131 | 31 |
| [Track73Decode.lean](../../../RhoFloor/Frontier/Track73Decode.lean) | 70 | 16 |
| [Track73Density.lean](../../../RhoFloor/Frontier/Track73Density.lean) | 67 | 13 |
| [Track73Dickson.lean](../../../RhoFloor/Frontier/Track73Dickson.lean) | 116 | 23 |
| [Track73Duality.lean](../../../RhoFloor/Frontier/Track73Duality.lean) | 126 | 19 |
| [Track73Gershgorin.lean](../../../RhoFloor/Frontier/Track73Gershgorin.lean) | 106 | 28 |
| [Track73Locality.lean](../../../RhoFloor/Frontier/Track73Locality.lean) | 76 | 50 |
| [Track73Optima.lean](../../../RhoFloor/Frontier/Track73Optima.lean) | 59 | 9 |
| [Track73Oracle.lean](../../../RhoFloor/Frontier/Track73Oracle.lean) | 208 | 93 |
| [Track73Orbit.lean](../../../RhoFloor/Frontier/Track73Orbit.lean) | 55 | 12 |
| [Track73Packed.lean](../../../RhoFloor/Frontier/Track73Packed.lean) | 78 | 37 |
| [Track73Parity.lean](../../../RhoFloor/Frontier/Track73Parity.lean) | 76 | 19 |
| [Track73Peeling.lean](../../../RhoFloor/Frontier/Track73Peeling.lean) | 125 | 16 |
| [Track73Pfaffian.lean](../../../RhoFloor/Frontier/Track73Pfaffian.lean) | 115 | 20 |
| [Track73Resolvent.lean](../../../RhoFloor/Frontier/Track73Resolvent.lean) | 133 | 19 |
| [Track73Schedule.lean](../../../RhoFloor/Frontier/Track73Schedule.lean) | 109 | 10 |
| [Track73Structured.lean](../../../RhoFloor/Frontier/Track73Structured.lean) | 93 | 24 |
| [Track73Symmetry.lean](../../../RhoFloor/Frontier/Track73Symmetry.lean) | 133 | 38 |
| [Track73Tables.lean](../../../RhoFloor/Frontier/Track73Tables.lean) | 254 | 13 |
| [Track73Threshold.lean](../../../RhoFloor/Frontier/Track73Threshold.lean) | 113 | 19 |
| [Track73Trace.lean](../../../RhoFloor/Frontier/Track73Trace.lean) | 146 | 17 |
| [Track73Trades.lean](../../../RhoFloor/Frontier/Track73Trades.lean) | 123 | 20 |
| **Lean subtotal** | **4,259** | **1,020** |
| [BRIEF.md](BRIEF.md) | 85 | |
| [PROOF_DRAFT.md](PROOF_DRAFT.md) | 312 | |
| [verify_track73.py](verify_track73.py) | 315 | |
| [TRACK73_LEAN_STATUS.md](TRACK73_LEAN_STATUS.md) | 126 | |
| **All 38 files** | **5,097** | |
