# Track 79 validation record

The base commit was `5c1355f7a39f8c6861ffd1adf84989750fcf9e39` on `explore/alien-hunter-8c-interactive-proofs-quantum-nonrelativizing`. The toolchain is `leanprover/lean4:v4.36.0`. All checks ran on the Linux build host from `rhofloor`. The [brief](BRIEF.md) and [proof guide](PROOF_DRAFT.md) distinguish kernel proofs, finite computations and complexity-theoretic consequences.

## Reproduction

```bash
set -e
D=sketches/frontier_tracks/track79_alien8c6a_quantum_magic_kloosterman_grassmannian_pmcsp
F=RhoFloor/Frontier
function run_track79_capped() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
run_track79_capped lake build RhoFloor.Frontier.Track79
for f in "$F"/Track79*.lean; do
  run_track79_capped lake env lean -DwarningAsError=true "$f"
done
run_track79_capped lake env lean -DwarningAsError=true --run "$D/Audit.lean"
run_track79_capped lake env lean --run scripts/Axioms.lean "$F"/Track79*.lean
(cd "$D" && taskset -c 3 python3 -W error -B verify_track79.py)
sha256sum sketches/blueprints/alien_hunter_8c/*
```

[Audit.lean](Audit.lean) discovers the source modules, imports each at private visibility with `importAll` and trust level zero, and visits every constant in their module data. It traverses the union of dependencies from types, bodies including opaque bodies, and inductive declarations. The only allowed logical assumptions are `propext`, `Classical.choice` and `Quot.sound`. The separate repository audit uses its own cached collector. The standalone check also compares each conjunct with the type of an independently listed theorem via `Meta.isDefEq` and requires a direct reference in the proof body.

## Inventory

The table counts physical source lines and compiled constants. Private counts use Lean's `isPrivateName`. The theorem column counts `thmInfo` entries, including generated lemmas. There are 280 explicit theorem statements in source. The standalone audit and Python verifier are outside the library counts.

| Module | LOC | Public | Private | Theorems | All declarations |
|---|---:|---:|---:|---:|---:|
| [Track79](../../../RhoFloor/Frontier/Track79.lean) | 177 | 1 | 0 | 1 | 1 |
| [Track79Arf](../../../RhoFloor/Frontier/Track79Arf.lean) | 89 | 11 | 5 | 9 | 16 |
| [Track79Banks](../../../RhoFloor/Frontier/Track79Banks.lean) | 105 | 10 | 1 | 9 | 11 |
| [Track79BigCell](../../../RhoFloor/Frontier/Track79BigCell.lean) | 75 | 7 | 3 | 8 | 10 |
| [Track79Boundary](../../../RhoFloor/Frontier/Track79Boundary.lean) | 120 | 12 | 4 | 9 | 16 |
| [Track79Bounds](../../../RhoFloor/Frontier/Track79Bounds.lean) | 73 | 17 | 0 | 13 | 17 |
| [Track79Cell](../../../RhoFloor/Frontier/Track79Cell.lean) | 117 | 10 | 4 | 11 | 14 |
| [Track79Certificate](../../../RhoFloor/Frontier/Track79Certificate.lean) | 129 | 23 | 3 | 19 | 26 |
| [Track79Chart](../../../RhoFloor/Frontier/Track79Chart.lean) | 143 | 35 | 1 | 25 | 36 |
| [Track79Clifford](../../../RhoFloor/Frontier/Track79Clifford.lean) | 121 | 37 | 4 | 27 | 41 |
| [Track79Compiler](../../../RhoFloor/Frontier/Track79Compiler.lean) | 161 | 15 | 3 | 10 | 18 |
| [Track79CubicCircuit](../../../RhoFloor/Frontier/Track79CubicCircuit.lean) | 123 | 9 | 5 | 11 | 14 |
| [Track79Cycle](../../../RhoFloor/Frontier/Track79Cycle.lean) | 159 | 27 | 23 | 41 | 50 |
| [Track79Decomposition](../../../RhoFloor/Frontier/Track79Decomposition.lean) | 99 | 13 | 19 | 30 | 32 |
| [Track79Degree](../../../RhoFloor/Frontier/Track79Degree.lean) | 149 | 17 | 7 | 20 | 24 |
| [Track79Double](../../../RhoFloor/Frontier/Track79Double.lean) | 71 | 6 | 3 | 8 | 9 |
| [Track79Fibers](../../../RhoFloor/Frontier/Track79Fibers.lean) | 123 | 17 | 5 | 14 | 22 |
| [Track79Games](../../../RhoFloor/Frontier/Track79Games.lean) | 105 | 18 | 1 | 10 | 19 |
| [Track79Gr3](../../../RhoFloor/Frontier/Track79Gr3.lean) | 79 | 4 | 4 | 8 | 8 |
| [Track79Greedy](../../../RhoFloor/Frontier/Track79Greedy.lean) | 75 | 14 | 2 | 10 | 16 |
| [Track79Jump](../../../RhoFloor/Frontier/Track79Jump.lean) | 90 | 20 | 3 | 20 | 23 |
| [Track79Kloosterman](../../../RhoFloor/Frontier/Track79Kloosterman.lean) | 122 | 17 | 10 | 23 | 27 |
| [Track79Koszul](../../../RhoFloor/Frontier/Track79Koszul.lean) | 94 | 30 | 0 | 14 | 30 |
| [Track79Lower](../../../RhoFloor/Frontier/Track79Lower.lean) | 84 | 8 | 5 | 12 | 13 |
| [Track79Magic](../../../RhoFloor/Frontier/Track79Magic.lean) | 127 | 27 | 10 | 29 | 37 |
| [Track79Measures](../../../RhoFloor/Frontier/Track79Measures.lean) | 100 | 13 | 3 | 9 | 16 |
| [Track79Origin](../../../RhoFloor/Frontier/Track79Origin.lean) | 139 | 8 | 0 | 6 | 8 |
| [Track79Pairs](../../../RhoFloor/Frontier/Track79Pairs.lean) | 103 | 10 | 7 | 16 | 17 |
| [Track79Parity](../../../RhoFloor/Frontier/Track79Parity.lean) | 124 | 9 | 3 | 11 | 12 |
| [Track79Partial](../../../RhoFloor/Frontier/Track79Partial.lean) | 132 | 35 | 1 | 23 | 36 |
| [Track79Pauli](../../../RhoFloor/Frontier/Track79Pauli.lean) | 98 | 40 | 4 | 19 | 44 |
| [Track79Pivot](../../../RhoFloor/Frontier/Track79Pivot.lean) | 120 | 16 | 0 | 13 | 16 |
| [Track79Readings](../../../RhoFloor/Frontier/Track79Readings.lean) | 101 | 13 | 0 | 7 | 13 |
| [Track79Residual](../../../RhoFloor/Frontier/Track79Residual.lean) | 81 | 9 | 2 | 10 | 11 |
| [Track79Signature](../../../RhoFloor/Frontier/Track79Signature.lean) | 168 | 28 | 0 | 20 | 28 |
| [Track79Sumcheck](../../../RhoFloor/Frontier/Track79Sumcheck.lean) | 261 | 38 | 16 | 33 | 54 |
| [Track79Top](../../../RhoFloor/Frontier/Track79Top.lean) | 123 | 19 | 2 | 15 | 21 |
| [Track79Total](../../../RhoFloor/Frontier/Track79Total.lean) | 149 | 20 | 7 | 25 | 27 |
| [Track79Triples](../../../RhoFloor/Frontier/Track79Triples.lean) | 119 | 26 | 7 | 25 | 33 |
| [Track79Wedge](../../../RhoFloor/Frontier/Track79Wedge.lean) | 89 | 9 | 3 | 12 | 12 |
| **Total** | 4717 | 698 | 180 | 635 | 878 |

## Build and strict sweep

```text
Build completed successfully (18369 jobs).
40/40 files passed, 0 warnings, 0 errors
```

## Standalone dependency and capstone checks

```text
modules=40 public=698 private=180 theorems=635 declarations=878
roots=878 closure=46136 assumptions=#[propext, Classical.choice, Quot.sound] violations=0
capstone isDefEq=79/79 direct references=79
```

## Repository audit

```text
TOTAL: 40 modules, 878 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

## Standard-library verifier

```text
MC4_KILLER_6 U3^8=821/8192 D=277/64 M2=3.318761588222
CZ HH: 64/64 amplitudes, U3^8=121/1024, double-CCZ derivative tests passed
GF(2^6): 4032 splits including b=0, all a != 0
GF(2^7): 16256 splits including b=0, all a != 0
CHSH: 16 local, 3/4, 2 sqrt(2), signal 4/4; square: 4096 local, 8/9, Pauli and signal 9/9
Sum-check F7 degrees (2,1): honest 49/49, adaptive false claim 19/49 <= 3/7
Gr(2,3): 8/8 accepted, degree=0, AND=14<=14
Gr(2,4): 36/64 accepted, degree=2, AND=33<=35
Gr(2,5): 156/1024 accepted, degree=5, AND=59<=63
Gr(2,6): 652/32768 accepted, degree=9, AND=92<=98
Gr(3,4): 16/16 accepted, degree=0, AND=39<=44
Gr(3,5): 156/1024 accepted, degree=5, AND=99<=111
MCSP(4,1): 1152/65536 accepted, degree=7, AND=38<=40
K3: 6 bits, 13 queries, 6 colorings
C5: 10 bits, 21 queries, 30 colorings
K4: 8 bits, 19 queries, 0 colorings
Pure cubic 507: decomposable, no affine restriction on 62 hyperplanes
tan rank 3; (Phi2,I6) tan=00 hyp=10 ell=11; GL orbit=166656; all 1048576 inputs, ANF 120+240
PASS: 18 mutations rejected, 23 top-level functions, 0 unused
```

## Source integrity

The three 8C digests match the supplied Stage 1 manifest byte for byte. The last three are observations of the read-only 6A checkout.

```text
2e96d612a1bd0d84043620183c1e1f325e935ae78393e0e986c091a93741044a  alien_hunter_8c/ALIEN_HUNT_8C.md
1dff3d6b6dec8a621586b0da19de9ea76d4d589784b4464b547f5627a46754b6  alien_hunter_8c/IP_QUANTUM_PROOFS_8C.md
2a351d2266da0f43ce403889092eef8f6e43ccab84d50c7cf64cbd261620bd1d  alien_hunter_8c/probe_alien8c.py
f51e778b2a4741db550de662207e3e55221cc891fba52ef2813eb97b271a5fc4  alien_hunter_6a/ALIEN_HUNT_6A.md
e30fedef32edf49985a4d1c5a9bc92b412e6cd5c3b68d11e8341b88121ac4657  alien_hunter_6a/MCSP_PROOFS_6A.md
89c4be14dc8e26400a335f365cb7c2c36e6378293882074650440955198ebf7f  alien_hunter_6a/probe_alien6a.py
```

The case-insensitive raw substring scan covered all library sources and the standalone Lean script. It reported zero hits. The local URL scan covered every deliverable and reported zero hits. The largest library file has 261 lines. Both working-tree and staged Git whitespace checks passed.
