# Proof guide

The formal source is [CrossingWidthFreeFermion/Proofs.lean](CrossingWidthFreeFermion/Proofs.lean), ported from `RhoFloor/CrossingDecompositionRateFloor.lean` and informed by Sketch 59. The two estimates for the characteristic-two swap rate come from `swap_f2_vs_z_vs_fock_rate_ordering` in `RhoFloor/TorchCutAndCountSwapFloor.lean`.

## Width and rate

Fixing the crossing tensor's first and last coordinates to the same value turns the remaining two coordinates into an identity matrix. A row factorization of the first summand and a column factorization of the second each restrict to a factorization of this slice. Their sum has factor rank at most the sum of the two widths, while the scaled identity requires rank at least `N`.

For a decomposition with `P` summands whose two flattening ranks multiply to at most `M`, partition the summands at the threshold `rᵢ ≤ Nat.sqrt M` (putting `rᵢ ≤ Nat.sqrt M` into `R`, and putting `rᵢ > Nat.sqrt M` into `C`, where `rᵢ * cᵢ ≤ M` forces `cᵢ ≤ Nat.sqrt M`). The width then lies between `N` and `P * Nat.sqrt M`, giving `N² ≤ P²M`. Taking base-two logarithms at `N = 2^λ` gives the finite-size rate floor.

At `N = 3`, a putative width of at most three has a zero- or one-rank side. With a zero-rank side the other flattening is a rank-nine permutation matrix. With a one-rank side the other flattening is the swap matrix minus a Kronecker product. The symmetric-matrix argument bounds its rank from below by three, making the total width at least four over every field.

## Frobenius estimates

For a real matrix of factor rank at most `r`, Gram–Schmidt on a spanning family gives an orthonormal family with at most `r` vectors. Parseval and Cauchy–Schwarz bound the square of its pairing with a permutation matrix by `r` times its squared Frobenius norm.

The crossing tensor is a permutation matrix under either flattening. For each summand the two estimates together give `⟨X, Aᵢ⟩² ≤ √M ‖Aᵢ‖²`. Summing the pairings gives `N²` and Cauchy–Schwarz over the summands yields `N⁸ ≤ P² M (∑ᵢ ‖Aᵢ‖²)²`. The orthogonal wall applies when total squared norm is at most `N²`. Entrywise nonnegativity implies this same energy bound by squaring the entrywise sum, so both walls give `N⁴ ≤ P²M`.

## Locality and integral pairing

If a sequence satisfying an order-`d` forward recurrence has `d` consecutive zeros after the recurrence starts, induction makes the entire remaining sequence zero. Choosing one nonzero index from each of `k` disjoint blocks of length `d` proves the density bound. Every subset of `m` indices whose weights satisfy `wⱼ ≤ d(j+1)` has total weight at or below `d m(m+1)/2`, giving exactly `2^m` subsets at or below the inclusive cutoff.

The Vandermonde identity is obtained by extracting a coefficient from a binomial polynomial identity over the integers. The diagonal coefficient is one, so reduction preserves it in every residue ring. For the separate factorial lemma, divisibility by `p` gives `(h! : ZMod p) = 0` whenever `1 ≤ p ≤ h` (note `1 ≤ p` is required since `1! ≠ 0` in `ZMod 0`).

## Finite characteristic and rate constants

The one-bit difference matrix obeys `D² = -2 • D` by evaluating its four-by-four entries. It has an entry equal to `-1`, giving the field-independent equivalence `D² = 0 ↔ 2 = 0`.

The octonion rate theorem bounds the explicit logarithmic expression `log₂(142129/125) / (4 log₂ 7)`. The hierarchy then compares this and the two swap rates to rational cutoffs and bounds `√2`. The log comparisons reduce to exact rational or integer power inequalities.

## Theorem index

| Declaration in `CrossingWidthFreeFermion` | Checked statement |
| --- | --- |
| `crossing_hwy_width_lower_bound` | `N ≤ r + c` over every field for a nonzero scaled crossing |
| `crossing_decomp_rate_floor_half` | Base-two logarithmic form of the rank-product lower bound |
| `crossing_width_exact_N3_gt_3` | `4 ≤ r + c` at `N = 3` |
| `crossing_orthogonal_wall_rho_one` | `N⁴ ≤ P²M` under the total energy bound |
| `crossing_nonnegative_wall_rho_one` | `N⁴ ≤ P²M` for entrywise nonnegative summands |
| `crossing_frobenius_cancellation_energy_floor` | Quantitative lower bound on total squared Frobenius norm |
| `rational_locality_mode_density_lower_bound` | At least `k` nonzero modes in `k` windows of length `d` |
| `strict_partition_sqrt_entropy_floor` | Exactly `2^m` subsets at or below the inclusive weighted cutoff |
| `free_fermion_unimodular_vandermonde` | Alternating binomial sum equals `choose k n` over `ℤ` |
| `anthropic_boson_vanishes_mod_p` | `h! = 0` in `ZMod p` when `1 ≤ p ≤ h` |
| `swap_1bit_nilpotent_iff_char2` | Square identity and characteristic-two equivalence |
| `octonion_N7_char3_chernoff_rate_bound` | The specified rate lies between `9/10` and `181/200` |
| `crossing_rate_complete_hierarchy` | Exact cutoffs for four rates and the inequality chain `√2 < 1.42 < 1.62` |

Build and audit with `lake build Challenge Solution Audit`. The audit compares the shared declaration types and values and checks transitive theorem axioms against `propext`, `Classical.choice`, and `Quot.sound`.
