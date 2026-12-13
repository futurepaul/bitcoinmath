# Proof guide

This package ports the headline results of `AlmanSuperlogRigidityFloor.lean`, `ResXorEntropyLiftingFloor.lean`, `BorderDetAndDepth5IpsFloor.lean`, and `HybridSwapFmmAndBounty4BFloor.lean`. The source sketches are 48, 52, 54, and 63. The shared statement modules in [AlgebraicRigidityIPS/Statements](AlgebraicRigidityIPS/Statements) give the challenge and the proofs the same definitions for the mathematical objects.

## Binary matrix and tensor rigidity

[AlgebraicRigidityIPS/Rigidity.lean](AlgebraicRigidityIPS/Rigidity.lean) transfers bounds on complex overlaps to rigidity of binary matrices. A low-rank approximation makes many subset probes share an output. Tensor powers suppress overlaps between distinct probes, while the Hamming-distance assumption supplies a lower bound on the signal. The resulting inequality gives the rank threshold expressed by the dyadic parameters in the theorem.

[AlgebraicRigidityIPS/CharacterSums.lean](AlgebraicRigidityIPS/CharacterSums.lean) proves the character-sum estimate used for the overlaps. Distinct subsets of monic irreducible polynomials leave a nonsquare product after canceling their common terms. Linear polynomials give the Legendre Hankel matrix and its column-reindexed circulant form. Irreducible quadratics give the flattening of the explicit three-tensor, with exactly `p(p-1)/2` irreducible monic quadratic columns. CP rank bounds the flattening rank, so matrix rigidity gives the CP-rigidity lower bound.

## Proof complexity and the hybrid swap package

[AlgebraicRigidityIPS/HybridSwap.lean](AlgebraicRigidityIPS/HybridSwap.lean) proves the swap outer-product identity, a `12^λ` product bound on two explicit binomial sums (`swapRowRank` and `swapColRank`), exact rate comparisons, and the numerical hybrid inequality `β < 1/5` under its two linear constraints. Its Bounty #4B proof uses the finite Goldreich4 pin system. An expanding graph controls the closure of small pin sets. Local reductions extend to a linear functional sending the unit to one while annihilating the low-degree shifted pins. This gives the syzygy and split-branch lower bounds.

[AlgebraicRigidityIPS/ResXor.lean](AlgebraicRigidityIPS/ResXor.lean) uses a degree-controlled reduction on the multilinear Boolean ring. In PCR, substituting each twin variable by its Boolean-ring complement carries the twin axioms to zero and preserves the required degree bound. The size–degree argument then gives exponential monomial lower bounds for PC and PCR on the same unsatisfiable pin system. The General-DAG `Res(⊕)` system combines the Itsykson–Sokolov `Res-Lin` / `Sem-Lin` inference rules — full semantic weakening `semWeak` (`lines[j] ⊨ C`), general-side-clause resolution `res` (`(⟨a, 0⟩ :: D₁), (⟨a, 1⟩ :: D₂) ⊢ D₁ ++ D₂`), and two-premise semantic implication `sem2` (`lines[j] ∧ lines[k] ⊨ C`) — with an enlarged `Goldreich4` axiom set `axiom_` (`q * pinPoly i` with `q.deg ≤ 3`, which admits all four 3-literal linear clauses and all eight 4-CNF clauses of every `Goldreich4` pin, so lower bounds transfer directly to both standard encodings). Measuring clause width by falsity-polynomial degree `pf.maxPolyDeg` (bounded above by the maximum across all clauses of affine-codimension width, duplicate-free literal count, and raw list length `pf.maxWidth`), Boolean-ring identities (`P₂ = P₂ · P₁`, `P = P · Q₀ + P · Q₁`, and `P₀ = P₀ · P₁ + P₀ · P₂ + P₀ · P₁ · P₂`) show that under boundary expansion with `5 ≤ D` and `192 * D ≤ s_max`, the degree-`D` operator annihilates every line whenever `3 · pf.maxPolyDeg < D`, forcing `D ≤ 3 · pf.maxPolyDeg` and `pf.maxPolyDeg ≤ pf.maxWidth`. Conversely, `goldreich4_resxor_complete` proves the full soundness-and-completeness biconditional `Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y`, using only standard 3-literal pin clauses with `semWeak` and `res` to construct an explicit refutation from `Avoids y`.

## Determinantal complexity and functional IPS

[AlgebraicRigidityIPS/DeterminantsAndIPS.lean](AlgebraicRigidityIPS/DeterminantsAndIPS.lean) normalizes an affine determinant representation at a zero of its polynomial. After invertible row and column changes, the first two derivatives at the resulting diagonal matrix give a Hessian of rank at most `2n` for determinant size `n`. The proof works over every field. For the four-vertex Hamiltonian cycle polynomial over `𝔽₂`, the explicit zero witness has Hessian rank at least 12, forcing size at least six.

For the functional, linear-in-axioms IPS theorem, the median cut in an arbitrary variable order splits the vertex variables into two sets of size `m`. A restriction fixes the selector variables to pick a matching across that cut. Because the full certificate evaluates identically to one on the Boolean cube while the restricted final product axiom `obliviousG0F2` evaluates to the diagonal identity across the cut, the restricted partial sum of the `2m` matched edge-clause terms has evaluation matrix `J_{2^m} - I_{2^m}` (`allOnesSubOneF2 m`), which is an involution over `𝔽₂` for `m ≥ 1` and therefore has rank `2^m`, whereas the `2m` width-`w` cofactor programs contribute rank at most `2mw`. This proves the any-order bound for the stated cofactor model, including certificates with Boolean-axiom terms.

## Theorem index

| Declaration in `AlgebraicRigidityIPS` | Checked statement |
| --- | --- |
| `legendreHankelF2_superlog_rigidity_any_delta` | Binary Legendre Hankel rigidity at the dyadic rank threshold |
| `circulantLegendreToeplitzF2_superlog_rigidity_any_delta` | The same lower bound for the circulant Legendre matrix |
| `tensor3_quad_f2_cp_superlog_rigidity` | Binary three-tensor CP-rigidity from irreducible quadratics |
| `bounty4b_goldreich4_pcr_and_pc_size_exp_unconditional` | Exponential PC and PCR monomial size and linear degree bounds |
| `bounty4b_goldreich4_resxor_width_omega_m` | General-DAG Itsykson–Sokolov `Res-Lin`/`Sem-Lin` semantic degree-width bound `D ≤ 3 · pf.maxPolyDeg` (`≤ 3 · pf.maxWidth`) under boundary expansion |
| `goldreich4_resxor_complete` | Soundness and refutational completeness (`Nonempty (ResXorProof spec y) ↔ spec.toPrinter.Avoids y`) |
| `wave37_mac_resxor_entropy_and_bounty4b_master` | Inner-product estimates and simultaneous proof lower bounds on one family |
| `mignon_ressayre_hessian_lb_any_field` | Hessian rank bound for affine determinant representations over a field |
| `hc4_exact_det_lb_f2` | Determinantal complexity of `HC₄` over `𝔽₂` is at least six |
| `orderOblivious_roabp_ipsLin_exp_lb_f2` | `2^m ≤ 2mw` for functional roABP cofactors in every variable order |
| `wave36b_hybrid_swap_fmm_and_bounty4b_master` | Swap and hybrid rate estimates with the Bounty #4B syzygy and split-branch bounds |

Build and audit with `lake build Challenge Solution Audit`. The audit compares declaration types and checks transitive theorem axioms against `propext`, `Classical.choice`, and `Quot.sound`.
