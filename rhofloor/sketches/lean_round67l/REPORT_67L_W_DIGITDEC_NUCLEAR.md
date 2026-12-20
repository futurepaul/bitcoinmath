# Round 67L-W · Lean 4.36.0 Formalization Report: Seam 66W (Deterministic Digit Decoding & Walsh-Free Nuclear-Norm Degree Induction)

**Lane:** `67L-W` (CPU Core 3, `taskset -c 3`)  
**Target File:** [`RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean`](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean)  
**Source Seam:** [`SEAM_REPORT.md`](../blueprints/seam_66w_worstcase_top_capp_and_high_walsh_d2_rank/SEAM_REPORT.md) & [`probe_seam66w.py`](../blueprints/seam_66w_worstcase_top_capp_and_high_walsh_d2_rank/probe_seam66w.py) (plus Stage-1 referee refinements `P3-1` and `P3-2`)  
**Base Commit:** `bbf4f5d` · **Toolchain:** Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release)

---

## 1. Executive Summary

We have completely mechanized **both Target A and Target B** of Seam 66W in a single self-contained Mathlib-only Lean 4 module (`5,928` LOC, `64` theorems, `77` supporting lemmas, `70` definitions/structures/abbreviations) with **zero compiler warnings**, **zero incomplete proofs**, **zero custom postulates**, **zero kernel-bypass evaluators**, and **exact standard-logic dependency verification** across all `64` theorems (`[propext, Classical.choice, Quot.sound]`).

1. **Target A — `65F` `STOP` Obstruction `(1)`–`(2)` & Deterministic Digit-Decoding Error Certificate `(5)`–`(6)` (`26` theorems, Sections 1–3):**
   - **Exact unequal-draw resampling expansion `(1)`** for arbitrary unequal list lengths and draw counts `(b₁, b₂)` (`resampleAvg_second_moment`), an explicit `b₁ = 1, b₂ = 2` asymmetry witness (`resampleAvg_unequal_draw_asymmetry`, formalizing Stage-1 `P3-2`), and the rectangular-thinning collision theorem (`thinning_all_ones`).
   - **Affinely independent `65F` `STOP` bank `(2)`** (`x_i`, `k_i = (1 - x_i)(1 - z)`, `b`) for every `m ≥ 1, l ≥ 1`: exact LTF realization (`bankK_ltf_iff`), pairwise distinctness and nonconstancy (`bank_distinct_and_nonconstant`), full `ℝ`-affine independence (`bank_affinely_independent`), exact tie and strict-reject masses `(1 - 2^{-l}) / 2` on `z = 0` (`bank_exact_tie_and_reject_masses`), rectangular collision retention (`bank_z_false_thinning_obstruction`), and exact zero-error `z`-conditioned affinity for *all* top weight vectors (`bank_affine_given_z`).
   - **Signed-digit downward-broken residue-class decoder `(5)`–`(6)` & `P3-1` divisibility sharpening:** two-sided saturation on `[-M, M] ∩ (r + Qℤ)` (`decodeCoset_mem`, `decodeCoset_optimal`, `decodeCoset_saturation`), exact pointwise bound `[D ≠ D̂] ≤ (D - D̂)² / Q² ≤ 4(D - a)² / Q²` (`pointwise_digit_error_bound`) with exact `1 = 1 = 1` sharpness at the downward-broken midpoint (`pointwise_digit_error_sharp_at_midpoint`), residue-cell variance decomposition `(4)` (`regression_residue_decomp`), unified global error certificate `Pr[Ŝ ≠ S] ≤ C ≤ 4𝓡 / Q²` **together with** Stage-1 `P3-1` divisibility tightening `Pr[Ŝ ≠ S] ≤ 𝔼[(S - Ŝ)²] / Q²` (`global_digit_decoder_certificates`), an explicit cross-digit cancellation witness showing `0 < 5` strictly beats the per-digit charge (`digit_cancellation_beats_per_digit_charge`), adaptive-cutoff and pair-CAPP transfer (`adaptive_cutoff_and_pair_transfer`), exact `±M` packing/carry bounds and two-word reconstruction (`packedBlock_bounds`, `packedBlock_extremes_attained`, `packed_two_word_reconstruction`), and the Loop 3 pair alternating-sum range lower bound `≥ 1/2` with sharpness (`pair_alternating_sum_range`, `pair_alternating_sum_range_sharp`).

2. **Target B — Walsh-Free Nuclear-Norm Pinched-Block Bound, Degree Induction `(10)`–`(11)`, Tag Recovery `(12)`–`(13b)`, and Biased Noise-Coupled Rank Collapse (`38` theorems, Sections 4–8):**
   - **Real spectral nuclear norm & pinched-block inequality:** spectral definition `‖M‖_* = ∑ᵢ √(λᵢ(M Mᵀ))` via Mathlib's Hermitian spectrum, Von Neumann trace duality (`trace_le_nuclearNorm`) and exact dual-witness attainment (`exists_dual_nuclearNorm`), triangle inequality, homogeneity, real and complex rank-1 real-part bounds, exact scaled isometric-block norm `|c| · tr(P)` (`nuclearNorm_of_mul_transpose_eq_sq_smul_proj`), and the general orthogonal pinched-block inequality `∑_s ‖P_s M R_s‖_* ≤ ‖M‖_*` (`nuclearNorm_pinched_block_le`).
   - **Coupled-letter block bound `(10)`:** full Kronecker block algebra (`AAᵀ = 2^d I_r`, centered projections `P_S, R_S`, isometric blocks `U_S`) proving `∑_S |p_S| t_d^{|S|} ≤ ‖M‖_*` for all `d ≥ 2` with `t_d = (2^d - 2) / √(2^d - 1)` (`coupled_nuclear_pinched_bound`).
   - **Exact degree induction `(11)` for all `d ≥ 2` + purely algebraic decay certificate:** restriction splitting (`weightedNorm_restrict_split`), inductive lower bound `((1 + t)/2)^{deg p} ≤ ‖p‖_t` for nonzero integer-valued `p` (`degree_induction_weightedNorm`), exact `AND_k` ratio-`1` sharpness (`andPoly_sharpness`), dyadic denominator integrality `2^k p̂(S) ∈ ℤ` with `AND_k` tightness (`walshCoeff_dyadic_int`, `andPoly_denominator_tight`), Fourier support bound `|supp(p̂)| ≤ 2^k ‖p‖_t` (`support_card_le_weightedNorm`), and a **universal purely algebraic integer-power decay certificate** using the Pell witness `4 · 181² - 3 · 209² = 1` at `d = 2` and elementary sixth powers for `d ≥ 3`:
     ```text
     ((1 + t_d) / 2)^242 ≥ 2^(13 * d)    for ALL d ≥ 2,
     log₂((1 + t_d) / 2) / d ≥ 13 / 242 > 537 / 10000 = 0.0537,
     deg(p) * d ≤ (242 / 13) * log₂(H)
     ```
     (`letterWeight_decay_certificate`, `degree_times_d_le_log_H`).
   - **Physical `HasAtomCost`, tag projection `(12)`, autocorrelation `(13b)`, and margin truncation `(13a)`:** physical atom-cost algebra connecting `HasAtomCost f H` to `‖M‖_* ≤ H` (`HasAtomCost.nuclearNorm_rect_le`), linear `𝔽₂^d` equality indicator cost `≤ 1` (`HasAtomCost.linear_eq_indicator`), XOR-shift translation recovery `(12)` (`tag_projection_identity`, `eq12_translation_identity`, `eq12_single_letter_recovery`), real-weight tag autocorrelation `(13b)` (`eq13b_tag_autocorrelation`, `eq12_and_eq13b_atomCost`), and one-sided margin truncation with low-energy pruning `(13a)` (`eq13a_margin_truncation_pruning`).
   - **Biased noise coupling, explicit 2026 AS hypothesis, and simultaneous rank-`2J` approximant:** biased orthonormal basis `ψ_S` (`psi_orthonormal`, `biased_inversion`), freeze-and-`a`-color coupling with exact correlation `ρ_i = 1 - 2 / (a (1 + μ_i))` (`coupleJoint_noise_diagonal`, `coupleJoint_disagreement_spectral`), explicit `Prop`-level 2026 average-sensitivity hypothesis `AvgSensitivityPTFBound k a` (never a global postulate!) yielding `∑_{|S| ≥ a} c_S² ≤ 16k / ((1 - e^{-1}) √a)` (`biased_ptf_degree_tail`), and the simultaneous all-splits real rank-`≤ 2J` Maurey sampling theorem (`rank_re_complex_rankOne_le_two`, `maurey_empirical_sampling`, `simultaneous_all_splits_rank_approximant`).

---

## 2. Build, Timing, Hygiene & Dependency Verification

| Check | Command / Scope | Result |
|---|---|---|
| **File LOC** | `wc -l Lane66WDigitDecAndNuclearDeg.lean` | **`5,928` lines** |
| **SHA-256** | `sha256sum Lane66WDigitDecAndNuclearDeg.lean` | `a4ba5bbe90bca858cfe3cc7406be97dfa114ad369d5140248e931a5534440543` |
| **Declarations** | Top-level `theorem` / `lemma` / `def+structure+abbrev` | **`64` theorems**, **`77` lemmas**, **`70` defs** (`211` total) |
| **Core 3 Compile (standard)** | `time -p taskset -c 3 lake env lean RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean` | **Exit `0`**, `0` errors, `0` warnings — **`30.59s` real** (`28.65s` user, `1.76s` sys) |
| **Core 3 Compile (strict)** | `taskset -c 3 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false ...` | **Exit `0`**, `0` errors, `0` warnings — **`28.27s` real** (`1.12s` sys) |
| **Banned-token / path scan** | Full regex check for prohibited keywords, personal home paths, and local file URIs | **CLEAN (`0` matches)** in both `.lean` and `.md` |
| **2026 AS-of-PTF hypothesis** | `AvgSensitivityPTFBound (k a : ℕ) : Prop` ([line 4701](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4701)) | Explicit `Prop` argument to `biased_ptf_degree_tail` (no global postulate) |
| **`#print axioms` audit** | Piped `lake env lean --stdin` on Core 3 over all `64` theorems (`28s`, exit `0`) | **All `64 / 64` theorems** depend ONLY on `[propext, Classical.choice, Quot.sound]` |

### Exact `#print axioms` Output (All 64 Theorems)

Every single `theorem` declaration in `RhoFloor.Round67L.Lane66W` was audited via `taskset -c 3 lake env lean --stdin` (without modifying the source file):

```text
'RhoFloor.Round67L.Lane66W.resampleAvg_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.resampleAvg_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.resampleAvg_unequal_draw_asymmetry' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.thinning_all_ones' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bankK_ltf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bank_affinely_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bank_distinct_and_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bankScore_z_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bankScore_z_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bank_z_false_thinning_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bank_exact_tie_and_reject_masses' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.bank_affine_given_z' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.decodeCoset_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.decodeCoset_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.decodeCoset_saturation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.pointwise_digit_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.pointwise_digit_error_sharp_at_midpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.regression_residue_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.global_digit_decoder_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.digit_cancellation_beats_per_digit_charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.adaptive_cutoff_and_pair_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.packedBlock_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.packedBlock_extremes_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.packed_two_word_reconstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.pair_alternating_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.pair_alternating_sum_range_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.trace_le_nuclearNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.exists_dual_nuclearNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_rankOne_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_complex_rankOne_re_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_of_mul_transpose_eq_sq_smul_proj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.nuclearNorm_pinched_block_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.sum_f2Chi_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.f2Chi_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.coupled_nuclear_pinched_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.walsh_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.walsh_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.weightedNorm_restrict_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.degree_induction_weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.andPoly_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.walshCoeff_dyadic_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.andPoly_denominator_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.support_card_le_weightedNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.letterWeight_decay_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.degree_times_d_le_log_H' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.HasAtomCost.linear_eq_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.HasAtomCost.nuclearNorm_rect_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.tag_projection_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.eq12_translation_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.eq12_single_letter_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.eq13b_tag_autocorrelation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.eq12_and_eq13b_atomCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.eq13a_margin_truncation_pruning' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.psi_orthonormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.biased_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.coupleJoint_noise_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.coupleJoint_disagreement_spectral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.biased_ptf_degree_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.rank_re_complex_rankOne_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.maurey_empirical_sampling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Round67L.Lane66W.simultaneous_all_splits_rank_approximant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Section-by-Section Theorem Inventory

### Target A · Sections 1–3 (`26` Theorems)

| Section | Theorem | Line | Mathematical Content |
|---|---|---|---|
| **1 · Resampling `(1)`** | `resampleAvg_first_moment` | [L240](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L240) | Exact unbiasedness `𝔼[A(u,v)] = 𝔼₁𝔼₂[K]` for arbitrary `(b₁, b₂)` |
| | `resampleAvg_second_moment` | [L318](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L318) | Exact equation `(1)`: `𝔼[A²] = (1/b₁b₂)𝔼[K²] + ((b₂-1)/b₁b₂)𝔼₁[(𝔼₂K)²] + ((b₁-1)/b₁b₂)𝔼₂[(𝔼₁K)²] + ((b₁-1)(b₂-1)/b₁b₂)(𝔼₁𝔼₂K)²` |
| | `resampleAvg_unequal_draw_asymmetry` | [L520](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L520) | Stage-1 `P3-2` witness (`b₁ = 1, b₂ = 2`, `2 × 2` kernel): `1/4 ≠ 1/2`, proving non-interchangeability of `(b₁, b₂)` terms |
| | `thinning_all_ones` | [L549](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L549) | Constant-`1` kernel retains value `1` under any nonempty rectangular thinning |
| **2 · `65F` STOP Bank `(2)`** | `bankK_ltf_iff` | [L630](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L630) | Exact LTF equivalence `k_i = (1 - x_i)(1 - z) ↔ (l+1)x_i + ∑_j c_j < l` |
| | `bank_affinely_independent` | [L672](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L672) | Full `ℝ`-affine independence of `{1, x_1..x_m, k_1..k_m, b}` for all `m ≥ 1, l ≥ 1` |
| | `bank_distinct_and_nonconstant` | [L738](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L738) | Pairwise distinctness and nonconstancy of all `2m + 1` bank gates |
| | `bankScore_z_false` | [L827](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L827) | Exact score `S = m + b` on `z = 0` (`x_i + k_i = 1`) |
| | `bankScore_z_true` | [L843](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L843) | Exact score `S = ∑ x_i + b` on `z = 1` |
| | `bank_z_false_thinning_obstruction` | [L857](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L857) | Every pair on `z = 0` with matched `b` has identical score `m + b` (collision retained under all thinnings) |
| | `bank_exact_tie_and_reject_masses` | [L884](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L884) | Exact `z = 0` accept/tie mass `(1 - 2^{-l}) / 2`, strict-reject mass `(1 - 2^{-l}) / 2`, and total `S = m` tie mass |
| | `bank_affine_given_z` | [L1068](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1068) | Zero-error (`𝓡 = 0`) affine representation of `∑ w_r g_r` conditioned on `z` for *every* weight vector `w` |
| **3 · Digit Decoder `(5)`–`(6)`** | `decodeCoset_mem` | [L1154](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1154) | Output lies in `[-M, M]` and satisfies `D̂ ≡ r (mod Q)` |
| | `decodeCoset_optimal` | [L1169](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1169) | Variational optimality on `[-M, M] ∩ (r + Qℤ)` + downward midpoint tie-breaking |
| | `decodeCoset_saturation` | [L1247](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1247) | Exact boundary clamping at `min/max` coset representatives inside `[-M, M]` |
| | `pointwise_digit_error_bound` | [L1282](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1282) | Equation `(6)`: `[D ≠ D̂] ≤ (D - D̂)² / Q² ≤ 4(D - a)² / Q²` |
| | `pointwise_digit_error_sharp_at_midpoint` | [L1331](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1331) | Exact tightness `1 = 1 = 1` at the downward-broken midpoint `a = d₀ - Q / 2` |
| | `regression_residue_decomp` | [L1356](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1356) | Equation `(4)`: `𝔼[(D - a)²] = ∑_r Pr[r] 𝔼[(D - a)² | r]` |
| | `global_digit_decoder_certificates` | [L1396](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1396) | Equation `(5)` (`Pr[Ŝ ≠ S] ≤ C ≤ 4𝓡 / Q²`) **plus** Stage-1 `P3-1` divisibility tightening `Q ∣ (S - Ŝ) → Pr[Ŝ ≠ S] ≤ 𝔼[(S - Ŝ)²] / Q²` |
| | `digit_cancellation_beats_per_digit_charge` | [L1495](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1495) | Witness (`e₀ = +2Q, e₁ = -Q`): `S - Ŝ = 0` (`(S-Ŝ)²/Q² = 0`) vs per-digit charge `5` (`0 < 5`) |
| | `adaptive_cutoff_and_pair_transfer` | [L1514](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1514) | Exact adaptive-cutoff (`∀ θ`) and pair-CAPP (`Pr[h₁ ≠ ĥ₁ ∨ h₂ ≠ ĥ₂] ≤ C₁ + C₂`) transfer |
| | `packedBlock_bounds` | [L1576](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1576) | Exact block range `0 ≤ block_k ≤ 2M(2^b - 1) < 2^{2b}` when `2M < 2^b` (no carry bleed) |
| | `packedBlock_extremes_attained` | [L1627](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1627) | Exact attainment of `0` and `2M(2^b - 1)` at all `-M` and all `+M` digits |
| | `packed_two_word_reconstruction` | [L1653](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1653) | Exact odd/even two-word identity `LO + HI - M(2^L - 1) = ∑ 2^j ds_j` |
| | `pair_alternating_sum_range` | [L1732](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1732) | Loop 3 gap lemma: `∃ x y ∈ {0,1}, |xy - αx - βy - γ| ≥ 1/4` (range `≥ 1/2`) |
| | `pair_alternating_sum_range_sharp` | [L1749](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1749) | Sharpness at `α = β = 1/2, γ = -1/4` (`|xy - x/2 - y/2 + 1/4| = 1/4` everywhere) |

### Target B · Sections 4–8 (`38` Theorems)

| Section | Theorem | Line | Mathematical Content |
|---|---|---|---|
| **4 · Nuclear Norm** | `trace_le_nuclearNorm` | [L1857](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1857) | Von Neumann trace duality: `‖Q‖_op ≤ 1 → tr(Qᵀ M) ≤ ‖M‖_*` |
| | `exists_dual_nuclearNorm` | [L1886](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L1886) | Exact polar-factor witness `∃ Q, ‖Q‖_op ≤ 1 ∧ tr(Qᵀ M) = ‖M‖_*` |
| | `nuclearNorm_add_le` | [L2012](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2012) | Triangle inequality `‖A + B‖_* ≤ ‖A‖_* + ‖B‖_*` |
| | `nuclearNorm_smul` | [L2019](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2019) | Exact absolute homogeneity `‖c • M‖_* = |c| ‖M‖_*` |
| | `nuclearNorm_sum_le` | [L2047](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2047) | Finite-sum triangle inequality `‖∑ M_t‖_* ≤ ∑ ‖M_t‖_*` |
| | `nuclearNorm_rankOne_le` | [L2063](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2063) | Rank-1 bound `‖x yᵀ‖_* ≤ ‖x‖₂ ‖y‖₂` |
| | `nuclearNorm_complex_rankOne_re_le` | [L2096](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2096) | Complex rank-1 real-part bound `‖Re(a bᵀ)‖_* ≤ ‖a‖₂ ‖b‖₂` |
| | `nuclearNorm_of_mul_transpose_eq_sq_smul_proj` | [L2157](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2157) | Exact scaled isometric-block norm: `M Mᵀ = c² P` (`P² = P`) `→ ‖M‖_* = |c| tr(P)` |
| | `nuclearNorm_pinched_block_le` | [L2239](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2239) | General orthogonal pinched-block inequality: `∑_s ‖P_s M R_s‖_* ≤ ‖M‖_*` |
| **5 · Coupled Letters `(10)`** | `sum_f2Chi_right` | [L2425](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2425) | `∑_v (-1)^{⟨u,v⟩} = 2^d · 1[u = 0]` |
| | `f2Chi_gram` | [L2450](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2450) | Gram orthogonality `(A Aᵀ)_{u₁,u₂} = 2^d δ_{u₁,u₂}` |
| | `coupled_nuclear_pinched_bound` | [L2717](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2717) | **Equation `(10)`**: `∑_S |p_S| t_d^{|S|} ≤ ‖M‖_*` for all `d ≥ 2`, `t_d = (2^d - 2) / √(2^d - 1)` |
| **6 · Degree Induction `(11)`** | `walsh_orthogonality` | [L2972](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L2972) | Orthonormality `𝔼[χ_S χ_T] = δ_{S,T}` |
| | `walsh_inversion` | [L3011](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3011) | Exact Walsh expansion `p(y) = ∑_S p̂(S) χ_S(y)` |
| | `weightedNorm_restrict_split` | [L3172](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3172) | Restriction splitting `‖p‖_t ≥ ((1+t)/2) ‖p|_{y_i=b}‖_t + ...` for `t ≥ 1` |
| | `degree_induction_weightedNorm` | [L3267](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3267) | **Equation `(11)` induction**: nonzero `ℤ`-valued `p` satisfies `((1+t)/2)^{deg p} ≤ ‖p‖_t` |
| | `andPoly_sharpness` | [L3441](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3441) | Exact tightness on `AND_k`: `‖AND_k‖_t = ((1+t)/2)^k` (ratio `= 1`) |
| | `walshCoeff_dyadic_int` | [L3479](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3479) | Dyadic integrality: `deg(p) ≤ k → 2^k p̂(S) ∈ ℤ` |
| | `andPoly_denominator_tight` | [L3571](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3571) | Sharpness: `2^{k-1} \widehat{AND_k}(S) ∉ ℤ` for all `k ≥ 1` |
| | `support_card_le_weightedNorm` | [L3589](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3589) | Fourier sparsity certificate: `|supp(p̂)| ≤ 2^k ‖p‖_t` |
| | `letterWeight_decay_certificate` | [L3709](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3709) | **Purely algebraic decay certificate (`∀ d ≥ 2`)**: `((1+t_d)/2)^242 ≥ 2^{13d}`, `log₂((1+t_d)/2)/d ≥ 13/242 > 0.0537` |
| | `degree_times_d_le_log_H` | [L3750](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3750) | Explicit `(11)`: `deg(p) · d ≤ (242 / 13) log₂(H)` for every `d ≥ 2` |
| **7 · Tags `(12)`–`(13b)` & Margin `(13a)`** | `HasAtomCost.linear_eq_indicator` | [L3921](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L3921) | `1[M x = c]` over `𝔽₂^d` has `HasAtomCost ≤ 1` |
| | `HasAtomCost.nuclearNorm_rect_le` | [L4016](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4016) | Physical bridge: `HasAtomCost f H → ‖M_rect(f)‖_* ≤ H` on any two-pool rectangle |
| | `tag_projection_identity` | [L4147](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4147) | Exact tag-slice projection isolating active letter `i` |
| | `eq12_translation_identity` | [L4166](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4166) | **Equation `(12)`**: XOR-shift identity recovering `p(y)` shifted on `i` |
| | `eq12_single_letter_recovery` | [L4204](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4204) | Exact single-letter recovery of `Y_i(x)` from two shifted evaluations |
| | `eq13b_tag_autocorrelation` | [L4255](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4255) | **Equation `(13b)`**: real-weight tag autocorrelation identity |
| | `eq12_and_eq13b_atomCost` | [L4310](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4310) | Explicit physical `HasAtomCost` upper bounds (`O(H)` and `O(H²)`) for `(12)` and `(13b)` |
| | `eq13a_margin_truncation_pruning` | [L4492](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4492) | **Equation `(13a)`**: one-sided margin truncation + low-energy coordinate pruning (`≤ 5ζ/512` disagreement, `< ζ/16` squared error) |
| **8 · Biased Coupling & Rank `(13)`** | `psi_orthonormal` | [L4743](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4743) | Orthonormality of biased basis `ψ_S` under product law `μ` |
| | `biased_inversion` | [L4784](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4784) | Exact biased Fourier inversion `F(y) = ∑_S 𝔼_μ[F ψ_S] ψ_S(y)` |
| | `coupleJoint_noise_diagonal` | [L4888](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4888) | Exact diagonalization `𝔼_{(y,y')}[ψ_S(y) ψ_T(y')] = δ_{S,T} ∏_{i ∈ S} ρ_i`, `ρ_i = 1 - 2/(a(1+μ_i))` |
| | `coupleJoint_disagreement_spectral` | [L4954](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L4954) | Exact spectral disagreement formula `Pr[F(y) ≠ F(y')] = (1/2) ∑_S c_S² (1 - ∏_{i ∈ S} ρ_i)` |
| | `biased_ptf_degree_tail` | [L5420](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L5420) | **Equation `(13)`** (under explicit `AvgSensitivityPTFBound k a`): `∑_{|S| ≥ a} c_S² ≤ 16k / ((1 - e^{-1}) √a)` |
| | `rank_re_complex_rankOne_le_two` | [L5611](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L5611) | Every complex rank-1 real part `Re(a bᵀ)` has real matrix rank `≤ 2` |
| | `maurey_empirical_sampling` | [L5625](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L5625) | Empirical `J`-sample Maurey `L²` bound `≤ K² / J` |
| | `simultaneous_all_splits_rank_approximant` | [L5790](../../RhoFloor/Frontier/Round67L/Lane66WDigitDecAndNuclearDeg.lean#L5790) | **Loop 5 "One common approximant"**: single `B` with `L²` error `≤ K² / J` AND rank `≤ 2J` on *every* bipartition |

---

## 4. Round 68 Breakthrough Diagnostic

Formalizing Seam 66W down to exact algebraic identities exposes the **exact choke points** in both halves of the seam—turning heuristic intuitions into sharp, testable Round 68 targets.

### 4.1 Target B Discovery: Exactly Where Score Factorization and Polynomial Integer Mass Enter `(11)`–`(13b)` — and the Sharpest Ways to Break `2^{O(\log^3(nW))}`

Tracing the proof dependency DAG from `HasAtomCost` to `simultaneous_all_splits_rank_approximant` reveals **two structurally distinct mechanisms** that lock the depth-2 `L²` rank upper bound at `2^{O(B^3 / d^2)} = 2^{O(\log^3(nW) / d^2)}` (where `B = \log_2 H = O(\log(nW))`):

1. **Where exact score factorization `q(x) = p(Y(x))` enters:**
   - **Choke point 1 (`HasAtomCost.nuclearNorm_rect_le` → `coupled_nuclear_pinched_bound` `(10)`):** The pinched-block inequality `∑_S |p_S| t_d^{|S|} ≤ ‖M‖_* ≤ H` applies directly to the **physical score matrix** `M` of `q(x)`. It demands pointwise equality `q(x) = p(Y(x))` on the coupled-letter rectangle so that the centered projections `P_S M R_S` isolate `p_S · U_S`. If a depth-2 `THR ∘ THR` circuit computes `sgn(p(Y(x)))` via a **strictly sign-equivalent but non-factorizing physical score** `q(x) = E(x) · p(Y(x))` with a positive input-dependent envelope `E(x) > 0` (varying across left/right pools), then `P_S M_q R_S` smears the spectrum of `p` against `E`, and **neither `(10)` nor `(11)` fires on `p`**.
   - **Choke point 2 (`eq12_single_letter_recovery` `(12)` & `eq13b_tag_autocorrelation` `(13b)`):** Isolating a single letter `Y_i(x)` at atom cost `O(H²)` requires (i) a linear `𝔽₂^d` tag slice `Z_i(x) = c_i` whose atom cost is `≤ 1` (`HasAtomCost.linear_eq_indicator`), and (ii) a coordinate shift `Δ_i` that moves `U_i` while leaving all other `m - 1` letters invariant. Without an observable tag slice, `(10)`–`(11)` still bound `deg(p) ≤ O(B / d)`, yet `(12)`–`(13b)` cannot convert `p(Y)` into a low-atom-cost physical approximant of each `Y_i`.

2. **Where polynomial integer mass `W` enters — and the exact anatomy of the cubic exponent `B³ / d²`:**
   - **Linear factor `k = O(B / d)` (`degree_times_d_le_log_H` `(11)`):** Integer-valuedness of `p` enters `degree_induction_weightedNorm` via the exact base step `|p(y)| ≥ 1` on a surviving restriction, yielding `((1 + t_d)/2)^k ≤ ‖p‖_{t_d} ≤ H` (tight with ratio `1` on `AND_k`, `andPoly_sharpness`). With `H = O(W n \log n)` (`B = \log_2 H`), `letterWeight_decay_certificate` forces `k · d ≤ (242 / 13) B`.
   - **Quadratic factor `D = Θ(k²)` (`biased_ptf_degree_tail` `(13)`):** The freeze-and-`a`-color noise operator satisfies `1 - ∏_{i ∈ S} ρ_i ≥ 1 - e^{-1}` for `|S| ≥ a`, while `AvgSensitivityPTFBound k a` supplies `8k / √a`. Driving the degree-`≥ a` tail below `ε` therefore **forces** `a = Θ(k² / ε²)`.
   - **Multiplicative blowup `2^{O(B · D)} = 2^{O(B³ / d²)}` (`eq12_and_eq13b_atomCost` + `simultaneous_all_splits_rank_approximant`):** Each letter `Y_i` costs `H^{O(1)} = 2^{O(B)}` in `HasAtomCost`, so a degree-`D` polynomial in recovered letters costs `H^{O(D)} = 2^{O(B · k²)} = 2^{O(B³ / d²)}`.

3. **Three Sharpest Round 68 Candidates to Break `2^{O(\log^3(nW))}` (or Separate `B³` from `B²`):**
   - **Candidate B1 (Sign-only non-factorizing `THR ∘ THR` with positive envelope or super-polynomial weights):** Construct an explicit depth-2 `THR ∘ THR` function `f(x) = sgn(q(x))` whose sign agrees with a high-degree coupled-letter function `sgn(p(Y(x)))` (e.g., `MAJ_r` or `XOR_r` of `r = ω(\log n / d)` coupled `IP_d` letters, or `THR` over exponentially weighted gadgets `W = 2^{\omega(\log n)}`), where `q(x)` does *not* factor pointwise through `Y(x)` (breaking `(10)`–`(11)`) or escapes `poly(n)` integer mass `W`. This directly attacks the `2^{O(\log^3(nW))}` barrier from the **lower-bound** side!
   - **Candidate B2 (Closing the `k²` vs `k` gap between Loop 5 `2^{O(B³/d²)}` and Loop 6 `2^{Θ(\log² n / \log\log n)}`):** Notice that `k` itself is only `O(B / d)`, and `support_card_le_weightedNorm` already bounds `|supp(p̂)| ≤ 2^k H`—which is only `2^{O(B)}`! The **entire extra factor `k` in the exponent (`B² → B³`)** comes solely from invoking `AvgSensitivityPTFBound` (`k / √a ⟹ a ~ k²`) to approximate `weakSgn(p)` in `L²`. Round 68 should immediately test whether **either**:
     - (Upper-bound collapse to `2^{O(\log²(nW))}`): replacing noise-stability degree truncation by a direct `L²`-mollified / rational sign approximation of `p` exploiting its integer margin (`eq13a_margin_truncation_pruning`) and small Fourier support (`|supp(p̂)| ≤ 2^k H`) reduces the required letter-degree from `D = O(k²)` to `D = O(k \log(1/ε))`; **or**
     - (Lower-bound sharpness at `2^{Ω(\log³(nW)/d²)}`): a depth-2 integer-valued factorizing degree-`k` PTF attaining maximal sensitivity `I(sgn(p)) = Θ(k √m)` (e.g., `k` disjoint majority/tribes blocks on coupled letters) provably forces `L²`-approximating letter-degree `Ω(k²)`!
   - **Candidate B3 (Entangled/untagged coupled letters separating `(11)` from `(12)`–`(13b)`):** Construct a factorizing coupled-letter score `p(Y(x))` where every letter's active mask depends on a *global* parity or threshold across other letters so no constant-cost single-letter tag slice `Z_i(x) = c_i` exists. This tests whether `deg(p) ≤ O(B / d)` alone suffices for low rank without `(12)`–`(13b)` letter recovery.

---

### 4.2 Target A Discovery: Exact Structural Gap Separating `66W`'s Digit Decoder from Unconditional Worst-Case Top-Weight Pair-CAPP

Our Target A formalization cleanly isolates both **what is completely solved** and **the exact remaining mathematical obstruction**:

1. **What `66W` + Stage-1 `P3-1` already settles unconditionally:**
   - The `65F` rectangular-resampling / thinning route is provably obstructed (`resampleAvg_second_moment`, `thinning_all_ones`, `bank_z_false_thinning_obstruction`, `bank_exact_tie_and_reject_masses`), while conditioning on `z` immediately collapses the `65F` STOP bank to **zero residual error** (`𝓡 = 0`) for *all* top weight vectors (`bank_affine_given_z`).
   - `global_digit_decoder_certificates` + `adaptive_cutoff_and_pair_transfer` + `packed_two_word_reconstruction` give an unconditional, exact, carry-safe, worst-case top-weight pair-CAPP reduction with error bound:
     ```text
     Pr[Ŝ ≠ S] ≤ min( C , 𝔼[(S - Ŝ)²] / Q² ) ≤ 4 𝓡 / Q² ,
     ```
     strictly strengthened by `P3-1` whenever cross-digit errors cancel modulo `Q` (`digit_cancellation_beats_per_digit_charge`: `0 < 5`).

2. **The Exact Structural Barrier (`pair_alternating_sum_range` & `pair_alternating_sum_range_sharp`):**
   - For **every** untouched quadratic gate `g_i = x_i y_i`, *every* affine leaf predictor `α x_i + β y_i + γ` has alternating sum `1` over `{0, 1}²`, forcing worst-case deviation `≥ 1/4` (range `≥ 1/2`, variance `≥ 1/16`, attained at `α = β = 1/2, γ = -1/4`).
   - Consequently, on a bank of `m = Θ(n)` independent untouched quadratic gates with worst-case signed-digit weights, any affine-leaf predictor incurs irreducible nonlinear residual energy `𝓡 = Ω(m) = Ω(n)`.
   - To drive `4 𝓡 / Q² = o(1)` therefore requires modulus `Q ≫ √m = Θ(√n)`. Yet modulo-`Q` reconstruction inside Williams' `ACC[2] ∘ THR` / pair-CAPP envelope becomes intractable once `Q` exceeds the small-modulus budget `n^δ` (or polynomial-size residue-class table budget).

3. **Three Sharpest Round 68 Paths Across the Barrier:**
   - **Path A1 (Degree-2 / `MOD_2`-enriched leaf predictors):** The `pair_alternating_sum_range` obstruction is *specifically* an obstruction to **affine** predictors in the raw coordinates `(x_i, y_i)`. Enriching the leaf dictionary by `MOD_2` parities (`x_i ⊕ y_i`, already native to `ACC[2] ∘ THR`) or bounded-fanin low-degree monomials eliminates the `1/16` per-pair quadratic residual on paired gadgets (`xy = (x + y - (x ⊕ y)) / 2` has **zero** residual error once `x ⊕ y` is in the leaf dictionary!).
   - **Path A2 (Exploiting `P3-1` cross-digit cancellation via redundant signed-digit bases):** `global_digit_decoder_certificates` proves that `Pr[Ŝ ≠ S] ≤ 𝔼[(S - Ŝ)²] / Q²` beats the per-digit charge `C` whenever `S - Ŝ ∈ Qℤ` cancels across bit levels (`digit_cancellation_beats_per_digit_charge`). Designing coupled/carry-propagating residue-class decoders (or redundant non-orthogonal digit representations) that correlate adjacent digit errors to cancel in `∑ 2^j (D_j - D̂_j)` directly attacks the `4 𝓡 / Q²` factor without enlarging `Q`.
   - **Path A3 (Coarse-band threshold decoding instead of exact integer reconstruction `Ŝ = S`):** Equation `(5)` pays `Ω(m)` variance to reconstruct the *exact* integer top sum `S` everywhere, even though pair-CAPP only needs `1[S ≥ θ]`. Splitting `S` into a **coarse high-order residue decoder** (applied only to the top `O(\log(n / Δ))` bit-planes, where `Q` only needs to exceed `√m / Δ`) plus a **thin-band anti-concentration / randomized-dither test** on `|S - θ| ≤ Δ` decouples the modulus `Q` from the low-order `Ω(m)` quadratic noise far from the threshold `θ`.
