# Track 69 · Scalar parity on NIST P-521

[Track69.lean](../../../RhoFloor/Frontier/Track69.lean) exports
`RhoFloor.Frontier.Track69.track69_master_capstone` and the original numerical
targets in `p521_headlines`. The generator is the literal NIST base point.
Only the three-party results require an analytic assumption.

## Results

All entries are lower bounds. Two-party inputs are the low 396 bits and next
124 bits of the abscissa. Integer weight means the sum of absolute top
weights. Unit weights give the same bound on the majority gate count.

| Witness | Sign rank of every completion | Integer weight or MAJ ∘ RealLTF | THR ∘ THR |
|---|---:|---:|---:|
| Plateau, c = 1/10 | 579,142,918,328,559,574 | 21,957,150,655,471,942 | 60 |
| Paired sine | 661,045,473,883,396,953 | 28,289,911,337,927,963 | 60 |

These bounds are unconditional. Track 24's general two-shift theorem applies
to P-521 because its cubic and every nontrivial translate are distinct monic
irreducibles. The sine variance estimate also uses full E1. The threshold
count follows by finding a constant rectangle for any Boolean function of the
bottom gates.

The next table assumes **`Track6.HasLangSheaf4ShiftBound p521FixedGen`**.
This is the genus-37 estimate for four distinct shifts. The proved genus-4
estimate concerns two shifts.

| Witness | Block lengths | MAJ ∘ Poly₂ | SYM ∘ AND₂ | Deterministic 3-party NOF bits |
|---|---|---:|---:|---:|
| Plateau | 99, 99, 322 | 1,223 | 1,494,149 | 11 |
| Paired sine | 99, 100, 321 | 1,007 | 1,013,334 | 10 |

## Promise and inheritance

The input represents an integer in [0, 2^520). Correctness is required only
at valid x-coordinates. The target is the low bit of the scalar for the
even-y lift, in the range 1 through n − 1. For the compressed target the
circuit receives the parity bit as well and must work for both lifts.
Fixing that bit to even transfers every entry in the tables to either
two-party placement and every three-party placement.

The models are Track 6's `ThrOfLTF`, `MajOfLTF`, `RealThrOfLTF`,
`PolyDCylinder`, `CylinderBasis` and `NOFDProtocol`. A bottom comparison
may use arbitrary real functions of the two blocks separately. The
three-party gates allow arbitrary missing-coordinate functions, which
include the indicated degree-two gates. These are exact promise-problem
bounds. They give no running-time estimate for general discrete-log algorithms.

See the [proof draft](PROOF_DRAFT.md) and [build and verification record](TRACK69_LEAN_STATUS.md).
