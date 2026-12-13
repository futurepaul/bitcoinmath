module

public import RhoFloor.PTFSensitivityFloor
public import RhoFloor.MAJ3SlabPush
public import RhoFloor.GoldreichLevin

/-!
# Depth-2 `TC⁰` Spectral/Sensitivity Width Floors (`Ω(√n)`), Dimension-Free Walsh–Hadamard Tail Bounds, Concrete 256-Bit `secp256k1` `x`-Flip Sensitivity, and All-256-Bit Unit-`y_par` `MAJ_3 ∘ LTF` Impossibility

Answering the `hypercube_vertex_not_in_convex_hull` and `parallel_slab_deg2_lagrangian_collapse`
meta-obstructions from `RhoFloor.MAJ3SlabPush`, this module pushes past fixed-point convex-hull
certificates in **three directions**:

1. **Part 1 — Unconditional `Ω(√n)` Hidden-Gate Width Lower Bounds for Unrestricted Depth-2 `TC⁰`
   (Arbitrary Boolean Combiner `g ∘ (L₁, ..., L_k)` and `g ∘ (PTF_d)^k`):**
   * Proves exact average-sensitivity and noise-sensitivity union bounds for ANY Boolean combiner
     `g : (Fin k → Bool) → Bool` composed with `k` arbitrary unbounded-weight degree-`≤ d` `PTF`s
     or `LTF`s (`combiner_ptf_averageSensitivity_le`, `combiner_ltf_averageSensitivity_le`,
     `combiner_ptf_noiseSensitivity_le`, `combiner_ltf_noiseSensitivity_le`):
     `I(g ∘ PTF_d^k) ≤ 8 k d √n` and `NS_η(g ∘ PTF_d^k) ≤ 8√2 k d √η`.
   * Bridges every layered-DAG depth-2 threshold circuit `C : RangeAvoidance.TC0Circuit n 2`
     (with arbitrary unbounded weights and hidden layer width `tc0Depth2HiddenWidth C = C.size - 1`)
     into `g ∘ LTF^k` (`tc0_depth2_eq_combiner_LTF`, `tc0_depth2_averageSensitivity_le`,
     `tc0_depth2_noiseSensitivity_le`).
   * Extracts unconditional super-constant `Ω(√n)` width lower bounds even with an ARBITRARY
     Boolean top gate `g`:
     - `parity_combiner_ltf_width_ge_sqrt_div_eight` & `parity_tc0_depth2_width_ge_sqrt_div_eight`:
       `√n / 8 ≤ k` (contrasting directly with `RangeAvoidance.parity_in_TC0`'s upper bound `n`).
     - `secp256k1_iterAdd_combiner_ltf_width_ge_sqrt_div_eight`,
       `secp256k1_compressed_iterAdd_combiner_ltf_width_ge_sqrt_div_eight`,
       `secp256k1_iterAdd_combiner_ptf_width_deg_tradeoff`,
       `secp256k1_compressed_iterAdd_combiner_ptf_width_deg_tradeoff`, and
       `secp256k1_compressed_iterAdd_tc0_depth2_width_ge_sqrt_div_eight`:
       multi-point `m`-point `secp256k1` summation + `dlog % 2` readout requires `√m / 8 ≤ k * d`
       (and `√m / 8 ≤ k` for `LTF`s / depth-2 `TC⁰`).
     - `secp256k1_iterAdd_not_in_MAJ3_LTF` & `secp256k1_compressed_iterAdd_not_in_MAJ3_LTF`:
       for all `577 ≤ m < Secp256k1.n`, NO `MAJ_3 ∘ LTF` (nor any 3-LTF combiner `g(L₁, L₂, L₃)`,
       even with ALL three gates having arbitrary nonzero `w_y`!) computes `m`-point `secp256k1`
       summation + `dlog % 2`.

2. **Part 2 — Dimension-Free High-Degree Fourier Tail Bounds & `GoldreichLevin` Walsh–Hadamard
   High-Frequency Obstruction:**
   * Proves exact Fourier Parseval (`parseval_real`) and the exact total-influence identity
     `averageSensitivity_eq_fourier` (`I(f) = ∑_S |S| f̂(S)²`), yielding the Markov Fourier tail
     bound `∑_{|S| ≥ t} f̂(S)² ≤ I(f) / t` (`combiner_ltf_high_degree_fourier_weight_markov_le`,
     `combiner_ptf_high_degree_fourier_weight_markov_le`).
   * Using an elementary Bernoulli inequality `(1 - 1 / t)^t ≤ 1 / 2` (`t ≥ 1`) inside
     `PTFSensitivityFloor.noiseSensitivity_eq_fourier` at `η = 1 / (2 t)`, proves the **completely
     dimension-free (`n`-independent!)** high-degree Fourier tail bound:
     `∑_{|S| ≥ t} f̂(S)² ≤ 32 k d / √t` (`combiner_ptf_high_degree_fourier_weight_le`),
     `∑_{|S| ≥ t} f̂(S)² ≤ 32 k / √t` (`combiner_ltf_high_degree_fourier_weight_le`), and
     `∑_{|S| ≥ t} f̂(S)² ≤ 32 · hiddenWidth / √t` (`tc0_depth2_high_degree_fourier_weight_le`).
   * Bridges `PTFSensitivityFloor.fourierCoeff` directly to `GoldreichLevin.walshCoeff`
     (`walshCoeff_boolSign_sq_eq_fourierCoeff_sq`), proving that NO `g(L₁, ..., L_k)` (and in
     particular NO `MAJ_3 ∘ LTF`) can correlate with ANY parity `χ_S` of weight `|S| ≥ t` beyond
     `√(32 k / √t)` (`combiner_ltf_high_weight_parity_corr_le`,
     `maj3_ltf_high_weight_parity_corr_le`, `goldreich_levin_combiner_ltf_walsh_bound`,
     `goldreich_levin_combiner_ltf_heavy_list_weight_bound`).

3. **Part 3 — Concrete Bitcoin `secp256k1` Results:**
   * **Part 3A — All-256-Bit `x`-Flip Sensitivity & `LTF` Impossibility for `secp256k1` Curve
     Membership (`isValidSecpX`, `isValidSecpXBool`):**
     - Proves `isValidSecpXBool` (Euler criterion via `powModFuel 256 _ ((p - 1) / 2) p`) is
       equivalent BOTH to `x < p ∧ ∃ y, y² = x³ + 7 (mod p)` (`isValidSecpXBool_eq_true_iff`) AND
       (via `HasseProof` cofactor `1`) to being the `x`-coordinate of an actual Bitcoin public key
       `k • G` (`isValidSecpX_iff_exists_compressedXBits`).
     - Kernel-verifies ONLY `7` tiny invalid field elements `[0, 5, 7, 9, 10, 11, 15]` plus `256`
       explicit square roots `y_j` certifying Hamming-1 `x`-bit flips on **ALL `256` coordinates
       `j : Fin 256`** (`secp256k1_isValidSecpX_all_256_coords_sensitive`,
       `secp256k1_isValidSecpX_depends_on_all_256_bits`): every `x`-bit has nonzero influence and
       both endpoints lie strictly inside `𝔽_p`.
     - Kernel-verifies **point sensitivity `≥ 152`** at the single invalid field element `x = 1985`
       (`secp256k1_isValidSecpX_point_sensitivity_ge_152`).
     - Refutes EVERY arbitrary unbounded-weight 256-bit `LTF` and `TC0Circuit 256 1` for
       `isValidSecpXBool` via the 4-point XOR square `{0, 1, 4, 5}`
       (`secp256k1_isValidSecpX_not_in_LTF`, `secp256k1_isValidSecpX_not_in_TC0_depth1`).
   * **Part 3B — All-256-Bit `MAJ_3 ∘ LTF` / `TH_t^3 ∘ LTF` Unit-`y_par` Impossibility With ZERO
     `x`-Only Gate Assumption (Via `GF(2)` 2-Adic Descent Full-Affine-Rank Certificates):**
     - Kernel-verifies a `176`-point affine `+G` chain and two `257 × 257` `GF(2)`-invertible
       matrices inside `S_+` (`signFlipLabel = true`) and `S_-` (`signFlipLabel = false`), proving
       via elementary 2-adic descent (`secp256k1_signFlipLabel_pos_affine_span`,
       `secp256k1_signFlipLabel_neg_affine_span`) that NO nontrivial affine hyperplane can contain
       either `S_+` or `S_-`!
     - Deduces WITHOUT ANY `x`-only gate assumption that in ANY exact `MAJ_3 ∘ LTF` computing
       `secp256k1` `lsb(k)` across all `256` bits:
       - If the lone-sign gate has `|w_lone 256| = 1`, it collapses identically to the bare wire
         `±y_par` and forces BOTH remaining `y_par`-weights to satisfy `|w_j 256| ≥ 2`
         (`secp256k1_lsb_MAJ3_LTF_lone_pos_unit_collapses`,
         `secp256k1_lsb_MAJ3_LTF_lone_neg_unit_collapses`).
       - NO two gates can have opposing unit `y_par`-weights `+1` and `-1` regardless of the third
         gate's weights (`secp256k1_lsb_MAJ3_LTF_no_opposing_unit_wy`).
       - Every exact `MAJ_3 ∘ LTF` MUST have at least one gate with `|w_j 256| ≥ 2`
         (`secp256k1_lsb_MAJ3_LTF_forces_wy_abs_ge_2`), refuting ALL unit-`y_par`-weight
         `MAJ_3 ∘ LTF` and `TH_t^3 ∘ LTF` (`t ∈ {1, 2, 3}`: `OR_3`, `MAJ_3`, `AND_3`) across all
         `256` bits with arbitrary unbounded `x`-weights (`secp256k1_lsb_MAJ3_LTF_unit_wy_impossible`,
         `secp256k1_lsb_not_in_TH3_LTF_unit_wy`).

## Honest Scope Notes
* The `Ω(√m)` depth-2 `TC⁰` width lower bounds and `MAJ_3 ∘ LTF` impossibility for `m ≥ 577` apply
  to **multi-point `m`-point `secp256k1` summation + `dlog % 2` readout** (`secpIterAdd`), NOT
  single-point (`m = 1`) `ECDLP`.
* The dimension-free Fourier tail bound `32 k / √t` gives non-trivial correlation bounds `< 1`
  once `t > (32 k)^2` (asymptotic in parity weight `t`, independent of ambient dimension `n`); at
  fixed single-key `n = 256` (`t ≤ 256`), `32 k / √t ≥ 2 k > 1`, so fixed-256-bit single-key
  obstructions come from the algebraic/kernel certificates in Part 3B and `MAJ3SlabPush`.
* In Part 3B, unrestricted `MAJ_3 ∘ LTF` on single-key `secp256k1` `lsb(k)` remains open ONLY
  when the lone-sign gate has `|w_lone 256| ≥ 2` (or when `|w_lone 256| = 1`, collapsing to `y_par`,
  and BOTH opposing gates have `|w_j 256| ≥ 2`).
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 20000

namespace RhoFloor.MAJ3SpectralPush

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.Primality
open RhoFloor.CircuitDefs
open RhoFloor.NaturalProofs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.RangeAvoidance
open RhoFloor.PTFFloor
open RhoFloor.PTFBit1AndDepth2
open RhoFloor.PTFDepth2AndDeg3
open RhoFloor.MAJ3SlabPush
open RhoFloor.PTFSensitivityFloor

/-! ## Part 1: Unconditional `Ω(√n)` Width Lower Bounds for Unrestricted Depth-2 `TC⁰` -/

noncomputable section

private theorem totalDegree_finset_sum_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) (B : ℕ) (h : ∀ a ∈ S, (f a).totalDegree ≤ B) :
    (∑ a ∈ S, f a).totalDegree ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact h a (Finset.mem_insert_self a s)
      · exact ih fun x hx => h x (Finset.mem_insert_of_mem hx)

private theorem totalDegree_finset_prod_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℤ) :
    (∏ a ∈ S, f a).totalDegree ≤ ∑ a ∈ S, (f a).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem totalDegree_eval₂_le_of_deg_le_one' {N m : ℕ}
    (sub : Fin N → MvPolynomial (Fin m) ℤ)
    (hsub : ∀ j : Fin N, (sub j).totalDegree ≤ 1)
    (P : MvPolynomial (Fin N) ℤ) :
    (MvPolynomial.eval₂ MvPolynomial.C sub P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.eval₂_eq']
  refine totalDegree_finset_sum_le P.support _ P.totalDegree fun s hs => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le Finset.univ _).trans ?_
  have hpow : ∀ j : Fin N, ((sub j) ^ s j).totalDegree ≤ s j := by
    intro j
    have h1 := MvPolynomial.totalDegree_pow (sub j) (s j)
    have h2 := hsub j
    exact h1.trans (by nlinarith)
  have hsum : (∑ j : Fin N, ((sub j) ^ s j).totalDegree) ≤ ∑ j : Fin N, s j :=
    Finset.sum_le_sum fun j _ => hpow j
  have hs_eq : (∑ j : Fin N, s j) = s.sum (fun _ k => k) :=
    (Finsupp.sum_fintype s (fun _ k => k) (fun _ => rfl)).symm
  rw [hs_eq] at hsum
  exact hsum.trans (MvPolynomial.le_totalDegree hs)

/-- Linear integer polynomial `∑ i, w_i X_i : MvPolynomial (Fin n) ℤ` associated to `w`. -/
private def linPoly {n : ℕ} (w : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, MvPolynomial.C (w i) * MvPolynomial.X i

private theorem linPoly_totalDegree_le_one {n : ℕ} (w : Fin n → ℤ) :
    (linPoly w).totalDegree ≤ 1 := by
  unfold linPoly
  refine totalDegree_finset_sum_le Finset.univ _ 1 fun i _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private theorem evalPTF_linPoly {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) (x : Cube n) :
    evalPTF (linPoly w) θ x = evalLTF w θ x := by
  unfold evalPTF evalLTF linPoly
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine decide_eq_decide.mpr (iff_of_eq (congrArg (θ ≤ ·) ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> simp [boolToInt]

/-- **Gotsman–Linial Average Sensitivity Bound for Arbitrary-Weight `LTF`s:**
`I(evalLTF w θ) ≤ 8 √n`. -/
theorem evalLTF_averageSensitivity_le {n : ℕ} (w : Fin n → ℤ) (θ : ℤ) :
    averageSensitivity (fun x => boolSign (evalLTF w θ x)) ≤ 8 * Real.sqrt (n : ℝ) := by
  rw [averageSensitivity_congr fun x => congrArg boolSign (evalPTF_linPoly w θ x).symm]
  have h := evalPTF_averageSensitivity_le_eight_mul_deg_sqrt (linPoly w) θ
  have hd : ((linPoly w).totalDegree : ℝ) ≤ 1 := by exact_mod_cast linPoly_totalDegree_le_one w
  have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  nlinarith

/-- **Boolean Noise Sensitivity Bound for Arbitrary-Weight `LTF`s:**
`NS_η(evalLTF w θ) ≤ 8√2 √η` for `0 < η ≤ 1/2`. -/
theorem evalLTF_noiseSensitivity_le {n : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (w : Fin n → ℤ) (θ : ℤ) :
    noiseSensitivity n η (fun x => boolSign (evalLTF w θ x)) ≤
      8 * Real.sqrt 2 * Real.sqrt η := by
  have hcongr : (fun x => boolSign (evalLTF w θ x)) =
      fun x => boolSign (evalPTF (linPoly w) θ x) :=
    funext fun x => congrArg boolSign (evalPTF_linPoly w θ x).symm
  rw [hcongr]
  have h := evalPTF_noiseSensitivity_le hη0 hη1 (linPoly w) θ
  have hd : ((linPoly w).totalDegree : ℝ) ≤ 1 := by exact_mod_cast linPoly_totalDegree_le_one w
  have hpos : 0 ≤ 8 * Real.sqrt 2 * Real.sqrt η := by positivity
  calc
    noiseSensitivity n η (fun x => boolSign (evalPTF (linPoly w) θ x))
        ≤ 8 * Real.sqrt 2 * ((linPoly w).totalDegree : ℝ) * Real.sqrt η := h
    _ = ((linPoly w).totalDegree : ℝ) * (8 * Real.sqrt 2 * Real.sqrt η) := by ring
    _ ≤ 1 * (8 * Real.sqrt 2 * Real.sqrt η) := mul_le_mul_of_nonneg_right hd hpos
    _ = 8 * Real.sqrt 2 * Real.sqrt η := one_mul _

/-- **Coordinate-Influence Union Bound for Arbitrary Boolean Combiners `g`:**
`Inf_i(g ∘ (h₁, ..., h_k)) ≤ ∑_j Inf_i(h_j)`. -/
theorem combiner_influence_le {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (h : Fin k → Cube n → Bool) (i : Fin n) :
    influence (fun x => boolSign (g (fun j => h j x))) i ≤
      ∑ j : Fin k, influence (fun x => boolSign (h j x)) i := by
  classical
  unfold influence
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg (by norm_num) n)
  have hsub : sensitiveVertices (fun x => boolSign (g (fun j => h j x))) i ⊆
      Finset.univ.biUnion fun j : Fin k => sensitiveVertices (fun x => boolSign (h j x)) i := by
    intro x hx
    rw [mem_sensitiveVertices, boolSign_ne_iff] at hx
    rw [Finset.mem_biUnion]
    by_contra hno
    push Not at hno
    apply hx
    congr 1
    funext j
    have hj := hno j (Finset.mem_univ j)
    rw [mem_sensitiveVertices, boolSign_ne_iff, not_ne_iff] at hj
    exact hj
  have hcard :
      (sensitiveVertices (fun x => boolSign (g (fun j => h j x))) i).card ≤
        ∑ j : Fin k, (sensitiveVertices (fun x => boolSign (h j x)) i).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

/-- **Average-Sensitivity Union Bound for Arbitrary Boolean Combiners `g`:**
`I(g ∘ (h₁, ..., h_k)) ≤ ∑_j I(h_j)`. -/
theorem combiner_averageSensitivity_le {n k : ℕ} (g : (Fin k → Bool) → Bool)
    (h : Fin k → Cube n → Bool) :
    averageSensitivity (fun x => boolSign (g (fun j => h j x))) ≤
      ∑ j : Fin k, averageSensitivity (fun x => boolSign (h j x)) := by
  simp_rw [averageSensitivity_eq_sum_influence]
  calc
    (∑ i : Fin n, influence (fun x => boolSign (g (fun j => h j x))) i)
        ≤ ∑ i : Fin n, ∑ j : Fin k, influence (fun x => boolSign (h j x)) i :=
          Finset.sum_le_sum fun i _ => combiner_influence_le g h i
    _ = ∑ j : Fin k, ∑ i : Fin n, influence (fun x => boolSign (h j x)) i := Finset.sum_comm

private theorem noiseKernel_nonneg {n : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (x y : Cube n) : 0 ≤ noiseKernel n η x y := by
  unfold noiseKernel
  exact mul_nonneg (pow_nonneg hη0 _) (pow_nonneg (by linarith) _)

/-- **Noise-Sensitivity Union Bound for Arbitrary Boolean Combiners `g`:**
For `0 ≤ η ≤ 1`, `NS_η(g ∘ (h₁, ..., h_k)) ≤ ∑_j NS_η(h_j)`. -/
theorem combiner_noiseSensitivity_le {n k : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (g : (Fin k → Bool) → Bool) (h : Fin k → Cube n → Bool) :
    noiseSensitivity n η (fun x => boolSign (g (fun j => h j x))) ≤
      ∑ j : Fin k, noiseSensitivity n η (fun x => boolSign (h j x)) := by
  classical
  unfold noiseSensitivity
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hswap :
      (∑ j : Fin k, ∑ x : Cube n, ∑ y : Cube n,
          if boolSign (h j x) ≠ boolSign (h j y) then noiseKernel n η x y else 0) =
        ∑ x : Cube n, ∑ y : Cube n, ∑ j : Fin k,
          if boolSign (h j x) ≠ boolSign (h j y) then noiseKernel n η x y else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  have hk_nn : 0 ≤ noiseKernel n η x y := noiseKernel_nonneg hη0 hη1 x y
  split_ifs with hne
  · have hex : ∃ j : Fin k, boolSign (h j x) ≠ boolSign (h j y) := by
      by_contra hno
      push Not at hno
      apply hne
      exact congrArg (fun v => boolSign (g v)) (funext fun j => boolSign_injective (hno j))
    rcases hex with ⟨j₀, hj₀⟩
    have hsingle := Finset.single_le_sum
      (f := fun j : Fin k =>
        if boolSign (h j x) ≠ boolSign (h j y) then noiseKernel n η x y else 0)
      (fun j _ => by split_ifs <;> [exact hk_nn; exact le_refl 0])
      (Finset.mem_univ j₀)
    split_ifs at hsingle
    exact hsingle
  · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hk_nn; exact le_refl 0]

/-- **Average-Sensitivity Bound for Arbitrary Boolean Combiners of `k` Degree-`≤ d` `PTF`s:**
`I(g ∘ (PTF₁, ..., PTF_k)) ≤ 8 * k * d * √n`. -/
theorem combiner_ptf_averageSensitivity_le {n k d : ℕ}
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin n) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d) :
    averageSensitivity (fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x))) ≤
      8 * (k : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) := by
  have h1 := combiner_averageSensitivity_le g (fun j x => evalPTF (P j) (θ j) x)
  have h2 :
      (∑ j : Fin k, averageSensitivity (fun x => boolSign (evalPTF (P j) (θ j) x))) ≤
        ∑ _j : Fin k, (8 * (d : ℝ) * Real.sqrt (n : ℝ)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hptf := evalPTF_averageSensitivity_le_eight_mul_deg_sqrt (P j) (θ j)
    have hdj : ((P j).totalDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd j)
    have hsqrt : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  refine h1.trans (h2.trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- **Average-Sensitivity Bound for Arbitrary Boolean Combiners of `k` Unbounded-Weight `LTF`s:**
`I(g ∘ (L₁, ..., L_k)) ≤ 8 * k * √n`. -/
theorem combiner_ltf_averageSensitivity_le {n k : ℕ}
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ) :
    averageSensitivity (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) ≤
      8 * (k : ℝ) * Real.sqrt (n : ℝ) := by
  have hcongr :
      (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) =
        fun x => boolSign (g (fun j => evalPTF (linPoly (w j)) (θ j) x)) :=
    funext fun x => congrArg boolSign (congrArg g (funext fun j => (evalPTF_linPoly (w j) (θ j) x).symm))
  rw [hcongr]
  simpa using combiner_ptf_averageSensitivity_le g (fun j => linPoly (w j)) θ
    (fun j => linPoly_totalDegree_le_one (w j))

/-- **Noise-Sensitivity Bound for Arbitrary Boolean Combiners of `k` Degree-`≤ d` `PTF`s:**
`NS_η(g ∘ (PTF₁, ..., PTF_k)) ≤ 8√2 * k * d * √η` for `0 < η ≤ 1/2`. -/
theorem combiner_ptf_noiseSensitivity_le {n k d : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin n) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d) :
    noiseSensitivity n η (fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x))) ≤
      8 * Real.sqrt 2 * (k : ℝ) * (d : ℝ) * Real.sqrt η := by
  have h1 := combiner_noiseSensitivity_le hη0.le (by linarith) g (fun j x => evalPTF (P j) (θ j) x)
  have h2 :
      (∑ j : Fin k, noiseSensitivity n η (fun x => boolSign (evalPTF (P j) (θ j) x))) ≤
        ∑ _j : Fin k, (8 * Real.sqrt 2 * (d : ℝ) * Real.sqrt η) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hptf := evalPTF_noiseSensitivity_le hη0 hη1 (P j) (θ j)
    have hdj : ((P j).totalDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hd j)
    have hpos : 0 ≤ 8 * Real.sqrt 2 * Real.sqrt η := by positivity
    calc
      noiseSensitivity n η (fun x => boolSign (evalPTF (P j) (θ j) x))
          ≤ ((P j).totalDegree : ℝ) * (8 * Real.sqrt 2 * Real.sqrt η) := by linarith
      _ ≤ (d : ℝ) * (8 * Real.sqrt 2 * Real.sqrt η) := mul_le_mul_of_nonneg_right hdj hpos
      _ = 8 * Real.sqrt 2 * (d : ℝ) * Real.sqrt η := by ring
  refine h1.trans (h2.trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- **Noise-Sensitivity Bound for Arbitrary Boolean Combiners of `k` Unbounded-Weight `LTF`s:**
`NS_η(g ∘ (L₁, ..., L_k)) ≤ 8√2 * k * √η` for `0 < η ≤ 1/2`. -/
theorem combiner_ltf_noiseSensitivity_le {n k : ℕ} {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ) :
    noiseSensitivity n η (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) ≤
      8 * Real.sqrt 2 * (k : ℝ) * Real.sqrt η := by
  have hcongr :
      (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) =
        fun x => boolSign (g (fun j => evalPTF (linPoly (w j)) (θ j) x)) :=
    funext fun x => congrArg boolSign (congrArg g (funext fun j => (evalPTF_linPoly (w j) (θ j) x).symm))
  rw [hcongr]
  simpa using combiner_ptf_noiseSensitivity_le hη0 hη1 g (fun j => linPoly (w j)) θ
    (fun j => linPoly_totalDegree_le_one (w j))

/-! ### Bridge to `RangeAvoidance.TC0Circuit n 2` (Unrestricted-Weight Depth-2 `TC⁰`) -/

/-- Hidden-layer width (number of layer-1 threshold gates) of a depth-2 `TC⁰` circuit `C`:
equals `C.size - 1`. -/
def tc0Depth2HiddenWidth {n : ℕ} (C : TC0Circuit n 2) : ℕ :=
  C.size - 1

theorem tc0_depth2_size_eq_hiddenWidth_add_one {n : ℕ} (C : TC0Circuit n 2) :
    C.size = tc0Depth2HiddenWidth C + 1 := by
  cases C with
  | @layer _ w₁ _ prev L₂ =>
      cases prev with
      | @layer _ w₀ _ base' L₁ =>
          cases base' with
          | base =>
              simp only [tc0Depth2HiddenWidth, TC0DAG.size]
              omega

/-- **Exact Decomposition of Depth-2 `TC⁰` into `g ∘ LTF^k`:**
Every depth-2 `TC⁰` circuit `C : TC0Circuit n 2` (arbitrary unbounded integer weights!) is
functionally identical to `g (evalLTF (w 0) (θ 0) x, ..., evalLTF (w (k-1)) (θ (k-1)) x)` where
`k = tc0Depth2HiddenWidth C = C.size - 1`. -/
theorem tc0_depth2_eq_combiner_LTF {n : ℕ} (C : TC0Circuit n 2) :
    ∃ (g : (Fin (tc0Depth2HiddenWidth C) → Bool) → Bool)
      (w : Fin (tc0Depth2HiddenWidth C) → Fin n → ℤ)
      (θ : Fin (tc0Depth2HiddenWidth C) → ℤ),
      ∀ x : Cube n, C.eval x = g (fun j => evalLTF (w j) (θ j) x) := by
  cases C with
  | @layer _ k _ prev L₂ =>
      cases prev with
      | @layer _ w₀ _ base' L₁ =>
          cases base' with
          | base =>
              have hwidth : tc0Depth2HiddenWidth (.layer (.layer .base L₁) L₂ : TC0Circuit n 2) = k := by
                simp [tc0Depth2HiddenWidth, TC0DAG.size]
              have hgate : ∀ j : Fin k, ∃ p : (Fin n → ℤ) × ℤ,
                  ∀ x : Cube n, L₁.eval (TC0DAG.base.evalWire x) j = evalLTF p.1 p.2 x := by
                intro j
                let Cj : TC0Circuit n 1 :=
                  .layer .base ⟨fun _ => L₁.inputs j, fun _ => L₁.threshold j⟩
                obtain ⟨wj, θj, hj⟩ := tc0_depth1_eq_LTF Cj
                exact ⟨(wj, θj), hj⟩
              let w : Fin k → Fin n → ℤ := fun j => (Classical.choose (hgate j)).1
              let θ : Fin k → ℤ := fun j => (Classical.choose (hgate j)).2
              let g : (Fin k → Bool) → Bool := fun v => L₂.eval v 0
              have hev : ∀ x : Cube n,
                  TC0Circuit.eval (TC0DAG.layer (TC0DAG.layer TC0DAG.base L₁) L₂) x =
                    g (fun j => evalLTF (w j) (θ j) x) := by
                intro x
                change L₂.eval (L₁.eval (TC0DAG.base.evalWire x)) 0 =
                  L₂.eval (fun j => evalLTF (w j) (θ j) x) 0
                congr 1
                funext j
                exact Classical.choose_spec (hgate j) x
              rw [hwidth]
              exact ⟨g, w, θ, hev⟩

/-- **Average-Sensitivity Bound for Depth-2 `TC⁰` (`tc0_depth2_averageSensitivity_le`):**
`I(C) ≤ 8 * (tc0Depth2HiddenWidth C) * √n` for EVERY unbounded-weight `C : TC0Circuit n 2`. -/
theorem tc0_depth2_averageSensitivity_le {n : ℕ} (C : TC0Circuit n 2) :
    averageSensitivity (fun x => boolSign (C.eval x)) ≤
      8 * (tc0Depth2HiddenWidth C : ℝ) * Real.sqrt (n : ℝ) := by
  obtain ⟨g, w, θ, hC⟩ := tc0_depth2_eq_combiner_LTF C
  rw [averageSensitivity_congr fun x => congrArg boolSign (hC x)]
  exact combiner_ltf_averageSensitivity_le g w θ

/-- **Noise-Sensitivity Bound for Depth-2 `TC⁰` (`tc0_depth2_noiseSensitivity_le`):**
`NS_η(C) ≤ 8√2 * (tc0Depth2HiddenWidth C) * √η` for `0 < η ≤ 1/2`. -/
theorem tc0_depth2_noiseSensitivity_le {n : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (C : TC0Circuit n 2) :
    noiseSensitivity n η (fun x => boolSign (C.eval x)) ≤
      8 * Real.sqrt 2 * (tc0Depth2HiddenWidth C : ℝ) * Real.sqrt η := by
  obtain ⟨g, w, θ, hC⟩ := tc0_depth2_eq_combiner_LTF C
  have hfun : (fun x => boolSign (C.eval x)) =
      fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x)) :=
    funext fun x => congrArg boolSign (hC x)
  rw [hfun]
  exact combiner_ltf_noiseSensitivity_le hη0 hη1 g w θ

/-! ### Unconditional `Ω(√n)` Width Lower Bounds for `Parity` & Multi-Point `secp256k1` Summation -/

/-- General width-degree tradeoff from average sensitivity for `g ∘ (PTF_d)^k`. -/
theorem combiner_ptf_width_deg_ge_of_averageSensitivity {n k d : ℕ} (hn : 0 < n)
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin n) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d)
    (f : Cube n → ℝ)
    (hf : ∀ x : Cube n, f x = boolSign (g (fun j => evalPTF (P j) (θ j) x))) :
    averageSensitivity f / (8 * Real.sqrt (n : ℝ)) ≤ (k : ℝ) * (d : ℝ) := by
  have hpos : 0 < 8 * Real.sqrt (n : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
  rw [div_le_iff₀ hpos, averageSensitivity_congr hf]
  have hb := combiner_ptf_averageSensitivity_le g P θ hd
  linarith

/-- **Unconditional `Ω(√n)` Width-Degree Tradeoff for `Parity n` Under `g ∘ (PTF_d)^k`:**
Any arbitrary Boolean combiner `g` of `k` degree-`≤ d` `PTF`s computing `parityFn n` satisfies
`√n / 8 ≤ k * d`. -/
theorem parity_combiner_ptf_width_deg_ge_sqrt_div_eight {n k d : ℕ}
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin n) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d)
    (hcomp : ∀ x : Cube n, g (fun j => evalPTF (P j) (θ j) x) = parityFn n x) :
    Real.sqrt (n : ℝ) / 8 ≤ (k : ℝ) * (d : ℝ) := by
  cases n with
  | zero =>
      simp only [Nat.cast_zero, Real.sqrt_zero, zero_div]
      positivity
  | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hlb := combiner_ptf_width_deg_ge_of_averageSensitivity hn g P θ hd
        (fun x => boolSign (parityFn (m + 1) x))
        (fun x => congrArg boolSign (hcomp x).symm)
      rw [parity_averageSensitivity_eq] at hlb
      have hsqrt_ne : Real.sqrt ((m + 1 : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
      have heq : ((m + 1 : ℕ) : ℝ) / (8 * Real.sqrt ((m + 1 : ℕ) : ℝ)) =
          Real.sqrt ((m + 1 : ℕ) : ℝ) / 8 := by
        rw [div_eq_div_iff (mul_ne_zero (by norm_num) hsqrt_ne) (by norm_num)]
        have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
          Real.mul_self_sqrt (Nat.cast_nonneg _)
        linarith
      rwa [heq] at hlb

/-- **Unconditional `Ω(√n)` Hidden-Gate Width Lower Bound for `Parity n` Under ANY `g ∘ LTF^k`:**
Even with an ARBITRARY Boolean top gate `g` and arbitrary unbounded integer weights, computing
`Parity n` requires `√n / 8 ≤ k` hidden `LTF` gates! -/
theorem parity_combiner_ltf_width_ge_sqrt_div_eight {n k : ℕ}
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ)
    (hcomp : ∀ x : Cube n, g (fun j => evalLTF (w j) (θ j) x) = parityFn n x) :
    Real.sqrt (n : ℝ) / 8 ≤ (k : ℝ) := by
  have h := parity_combiner_ptf_width_deg_ge_sqrt_div_eight (d := 1) g
    (fun j => linPoly (w j)) θ (fun j => linPoly_totalDegree_le_one (w j))
    (fun x => by
      have heq : (fun j => evalPTF (linPoly (w j)) (θ j) x) = fun j => evalLTF (w j) (θ j) x :=
        funext fun j => evalPTF_linPoly (w j) (θ j) x
      rw [heq, hcomp x])
  simpa using h

/-- **Unconditional `Ω(√n)` Hidden-Gate Width Lower Bound for `Parity n` in Depth-2 `TC⁰`:**
Every unrestricted-weight `C : TC0Circuit n 2` computing `parityFn n` requires
`√n / 8 ≤ tc0Depth2HiddenWidth C` (contrasting with `RangeAvoidance.parity_in_TC0`'s `size = n + 1`). -/
theorem parity_tc0_depth2_width_ge_sqrt_div_eight {n : ℕ}
    (C : TC0Circuit n 2)
    (hcomp : ∀ x : Cube n, C.eval x = parityFn n x) :
    Real.sqrt (n : ℝ) / 8 ≤ (tc0Depth2HiddenWidth C : ℝ) := by
  obtain ⟨g, w, θ, hC⟩ := tc0_depth2_eq_combiner_LTF C
  exact parity_combiner_ltf_width_ge_sqrt_div_eight g w θ fun x => (hC x).symm.trans (hcomp x)

private theorem parityFn_eq_countP_mod_two'' {m : ℕ} (x : Cube m) :
    parityFn m x = decide (((List.finRange m).countP fun i => x i) % 2 = 1) := by
  unfold parityFn
  have hgo : ∀ (l : List (Fin m)) (acc : Bool),
      l.foldl (fun a i => xor a (x i)) acc =
        decide (((l.countP fun i => x i) + if acc then 1 else 0) % 2 = 1) := by
    intro l
    induction l with
    | nil => intro acc; cases acc <;> simp
    | cons a rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.countP_cons]
        have hmod := Nat.mod_two_eq_zero_or_one (rest.countP fun i => x i)
        cases acc <;> cases hx : x a <;> rcases hmod with hm | hm <;>
          simp [hm, Nat.add_mod]
  simpa using hgo (List.finRange m) false

/-- **Unconditional `Ω(√m)` Width-Degree Tradeoff for `m`-Point `secp256k1` Summation (`{0, G}^m`):**
*(Multi-point summation + `dlog % 2` readout, NOT single-point `ECDLP`.)*
Every arbitrary Boolean combiner `g` of `k` degree-`≤ d` `PTF`s computing
`dlog_G (∑ i, bitToSecp (x i)) % 2` satisfies `√m / 8 ≤ k * d`. -/
theorem secp256k1_iterAdd_combiner_ptf_width_deg_tradeoff {m k d : ℕ}
    (hm : m < Secp256k1.n)
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin m) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d)
    (hcomp : ∀ x : Cube m,
      g (fun j => evalPTF (P j) (θ j) x) =
        decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (k : ℝ) * (d : ℝ) := by
  apply parity_combiner_ptf_width_deg_ge_sqrt_div_eight g P θ hd
  intro x
  rw [hcomp x, secpIterAdd_bitToSecp]
  have hcnt_lt : ((List.finRange m).countP fun i => x i) < Secp256k1.n :=
    lt_of_le_of_lt (le_trans List.countP_le_length (by simp)) hm
  rw [secpDlog_nsmul_gen hcnt_lt, parityFn_eq_countP_mod_two'']

/-- **Unconditional `Ω(√m)` Width Floor for `m`-Point `secp256k1` Summation Under ANY `g ∘ LTF^k`:**
*(Multi-point summation + `dlog % 2` readout, NOT single-point `ECDLP`.)* -/
theorem secp256k1_iterAdd_combiner_ltf_width_ge_sqrt_div_eight {m k : ℕ}
    (hm : m < Secp256k1.n)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin m → ℤ) (θ : Fin k → ℤ)
    (hcomp : ∀ x : Cube m,
      g (fun j => evalLTF (w j) (θ j) x) =
        decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (k : ℝ) := by
  have h := secp256k1_iterAdd_combiner_ptf_width_deg_tradeoff (d := 1) hm g
    (fun j => linPoly (w j)) θ (fun j => linPoly_totalDegree_le_one (w j))
    (fun x => by
      have heq : (fun j => evalPTF (linPoly (w j)) (θ j) x) = fun j => evalLTF (w j) (θ j) x :=
        funext fun j => evalPTF_linPoly (w j) (θ j) x
      rw [heq, hcomp x])
  simpa using h

/-- **Unconditional `Ω(√m)` Width-Degree Tradeoff for Compressed `m`-Point `secp256k1` Summation:**
*(Multi-point summation on `m * 257`-bit compressed public-key tuples + `dlog % 2` readout.)* -/
theorem secp256k1_compressed_iterAdd_combiner_ptf_width_deg_tradeoff {m k d : ℕ}
    (hm : m < Secp256k1.n)
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin (m * 257)) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      g (fun j => evalPTF (P j) (θ j) (encodeCompressedSecpTuple Ps)) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (k : ℝ) * (d : ℝ) := by
  let sub : Fin (m * 257) → MvPolynomial (Fin m) ℤ := fun j =>
    if encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ then
      MvPolynomial.X ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩
    else 0
  let P' : Fin k → MvPolynomial (Fin m) ℤ := fun r => MvPolynomial.eval₂ MvPolynomial.C sub (P r)
  have hdeg' : ∀ r : Fin k, (P' r).totalDegree ≤ d := fun r =>
    (totalDegree_eval₂_le_of_deg_le_one' sub (fun j => by dsimp only [sub]; split_ifs <;> simp)
      (P r)).trans (hd r)
  apply secp256k1_iterAdd_combiner_ptf_width_deg_tradeoff hm g P' θ hdeg'
  intro x
  have heval_each : ∀ r : Fin k,
      evalPTF (P' r) (θ r) x =
        evalPTF (P r) (θ r) (encodeCompressedSecpTuple (fun i => bitToSecp (x i))) := by
    intro r
    unfold evalPTF P'
    refine decide_eq_decide.mpr (iff_of_eq (congrArg (θ r ≤ ·) ?_))
    rw [MvPolynomial.eval_eval₂]
    have hcomp_id : (MvPolynomial.eval fun i => boolToInt (x i)).comp MvPolynomial.C =
        RingHom.id ℤ := by ext; simp
    rw [hcomp_id]
    change MvPolynomial.eval _ (P r) = MvPolynomial.eval _ (P r)
    refine congrArg (fun v => MvPolynomial.eval v (P r)) (funext fun j => ?_)
    unfold encodeCompressedSecpTuple bitToSecp encodeCompressedSecpPoint
    dsimp only [sub]
    by_cases hx : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = true
    · simp only [hx, ↓reduceIte, Secp256k1.gen_ne_zero, secpDlog_gen]
      by_cases hbit : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = true
      · simp [hbit, hx, boolToInt]
      · have hbitf : encodeCompressedSecp 1 ⟨j.val % 257, Nat.mod_lt _ (by decide)⟩ = false :=
          Bool.eq_false_iff.mpr hbit
        simp [hbitf, boolToInt]
    · have hxf : x ⟨j.val / 257, Nat.div_lt_of_lt_mul (by omega)⟩ = false :=
        Bool.eq_false_iff.mpr hx
      simp only [hxf, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [boolToInt, hxf]
  have hfun : (fun r => evalPTF (P' r) (θ r) x) =
      fun r => evalPTF (P r) (θ r) (encodeCompressedSecpTuple (fun i => bitToSecp (x i))) :=
    funext heval_each
  rw [hfun]
  exact hcomp (fun i => bitToSecp (x i))

/-- **Unconditional `Ω(√m)` Width Floor for Compressed `m`-Point `secp256k1` Summation Under `g ∘ LTF^k`:**
*(Multi-point summation on `m * 257`-bit compressed public-key tuples + `dlog % 2` readout.)* -/
theorem secp256k1_compressed_iterAdd_combiner_ltf_width_ge_sqrt_div_eight {m k : ℕ}
    (hm : m < Secp256k1.n)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin (m * 257) → ℤ) (θ : Fin k → ℤ)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      g (fun j => evalLTF (w j) (θ j) (encodeCompressedSecpTuple Ps)) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (k : ℝ) := by
  have h := secp256k1_compressed_iterAdd_combiner_ptf_width_deg_tradeoff (d := 1) hm g
    (fun j => linPoly (w j)) θ (fun j => linPoly_totalDegree_le_one (w j))
    (fun Ps => by
      have heq : (fun j => evalPTF (linPoly (w j)) (θ j) (encodeCompressedSecpTuple Ps)) =
          fun j => evalLTF (w j) (θ j) (encodeCompressedSecpTuple Ps) :=
        funext fun j => evalPTF_linPoly (w j) (θ j) (encodeCompressedSecpTuple Ps)
      rw [heq, hcomp Ps])
  simpa using h

/-- **Unconditional `Ω(√m)` Depth-2 `TC⁰` Hidden-Width Floor for Compressed `m`-Point `secp256k1` Summation:** -/
theorem secp256k1_compressed_iterAdd_tc0_depth2_width_ge_sqrt_div_eight {m : ℕ}
    (hm : m < Secp256k1.n)
    (C : TC0Circuit (m * 257) 2)
    (hcomp : ∀ Ps : Fin m → Secp256k1.Subgroup,
      C.eval (encodeCompressedSecpTuple Ps) = decide (secpDlog (secpIterAdd m Ps) % 2 = 1)) :
    Real.sqrt (m : ℝ) / 8 ≤ (tc0Depth2HiddenWidth C : ℝ) := by
  obtain ⟨g, w, θ, hC⟩ := tc0_depth2_eq_combiner_LTF C
  exact secp256k1_compressed_iterAdd_combiner_ltf_width_ge_sqrt_div_eight hm g w θ
    fun Ps => (hC (encodeCompressedSecpTuple Ps)).symm.trans (hcomp Ps)

/-- **Immediate `k`-Gate Combiner Impossibility for `m > 64 k²`:** -/
theorem secp256k1_iterAdd_not_in_combiner_ltf_of_gt {m k : ℕ}
    (hm_lo : 64 * k ^ 2 < m) (hm_hi : m < Secp256k1.n)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin m → ℤ) (θ : Fin k → ℤ) :
    ¬ ∀ x : Cube m,
      g (fun j => evalLTF (w j) (θ j) x) =
        decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) := by
  intro hcomp
  have hlb := secp256k1_iterAdd_combiner_ltf_width_ge_sqrt_div_eight hm_hi g w θ hcomp
  have hsq : Real.sqrt (m : ℝ) ≤ 8 * (k : ℝ) := by linarith
  have hsq2 : (m : ℝ) ≤ (8 * (k : ℝ)) ^ 2 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
    rwa [Real.mul_self_sqrt hm0, ← sq] at hmul
  have hlt : (64 * k ^ 2 : ℝ) < (m : ℝ) := by exact_mod_cast hm_lo
  nlinarith

/-- **Unconditional `MAJ_3 ∘ LTF` Impossibility for `m`-Point `secp256k1` Summation (`m ≥ 577`):**
*(Multi-point summation + `dlog % 2` readout, NOT single-point `ECDLP`.)*
For EVERY `577 ≤ m < Secp256k1.n`, NO `evalMaj3LTF` (arbitrary unbounded weights, ALL THREE gates
completely unrestricted!) computes `m`-point `secp256k1` summation + `dlog % 2`. -/
theorem secp256k1_iterAdd_not_in_MAJ3_LTF {m : ℕ}
    (hm_lo : 577 ≤ m) (hm_hi : m < Secp256k1.n)
    (w₁ w₂ w₃ : Fin m → ℤ) (θ₁ θ₂ θ₃ : ℤ) :
    ¬ ∀ x : Cube m,
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ x =
        decide (secpDlog (secpIterAdd m (fun i => bitToSecp (x i))) % 2 = 1) := by
  let g : (Fin 3 → Bool) → Bool := fun v => (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)
  let ws : Fin 3 → Fin m → ℤ := ![w₁, w₂, w₃]
  let θs : Fin 3 → ℤ := ![θ₁, θ₂, θ₃]
  refine secp256k1_iterAdd_not_in_combiner_ltf_of_gt (k := 3) (by omega) hm_hi g ws θs

/-- **Unconditional Compressed `m`-Point `secp256k1` `MAJ_3 ∘ LTF` Impossibility (`m ≥ 577`):**
For EVERY `577 ≤ m < Secp256k1.n`, NO `evalMaj3LTF` on `m * 257`-bit compressed public-key tuples
computes `dlog_G (P₁ + ... + P_m) % 2`. -/
theorem secp256k1_compressed_iterAdd_not_in_MAJ3_LTF {m : ℕ}
    (hm_lo : 577 ≤ m) (hm_hi : m < Secp256k1.n)
    (w₁ w₂ w₃ : Fin (m * 257) → ℤ) (θ₁ θ₂ θ₃ : ℤ) :
    ¬ ∀ Ps : Fin m → Secp256k1.Subgroup,
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecpTuple Ps) =
        decide (secpDlog (secpIterAdd m Ps) % 2 = 1) := by
  intro hcomp
  let g : (Fin 3 → Bool) → Bool := fun v => (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)
  let ws : Fin 3 → Fin (m * 257) → ℤ := ![w₁, w₂, w₃]
  let θs : Fin 3 → ℤ := ![θ₁, θ₂, θ₃]
  have hlb := secp256k1_compressed_iterAdd_combiner_ltf_width_ge_sqrt_div_eight hm_hi g ws θs hcomp
  have hsq : Real.sqrt (m : ℝ) ≤ 24 := by linarith
  have hsq2 : (m : ℝ) ≤ 24 ^ 2 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
    rwa [Real.mul_self_sqrt hm0, ← sq] at hmul
  have h577 : (577 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  nlinarith

/-! ## Part 2: Dimension-Free High-Degree Fourier Tail Bounds & `GoldreichLevin` Bridge -/

private theorem two_pow_ne_zero_real (n : ℕ) : (2 : ℝ) ^ n ≠ 0 :=
  ne_of_gt (pow_pos (by norm_num) n)

private theorem noiseKernel_zero' (n : ℕ) (x y : Cube n) :
    noiseKernel n 0 x y = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst y; simp [noiseKernel]
  · have hne : hammingDist x y ≠ 0 := hammingDist_ne_zero.mpr hxy
    simp [noiseKernel, hxy, zero_pow hne]

/-- **General Real Parseval Identity on the Boolean Cube (`parseval_real`):**
For EVERY real-valued `h : Cube n → ℝ`,
`(1 / 2^n) * ∑ x, (h x)^2 = ∑ S, (fourierCoeff h S)^2`. -/
theorem parseval_real {n : ℕ} (h : Cube n → ℝ) :
    (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, (h x) ^ 2 =
      ∑ S : Finset (Fin n), (fourierCoeff h S) ^ 2 := by
  have hdiag :
      (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, (h x) ^ 2 =
        (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n 0 x y * (h x * h y) := by
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [noiseKernel_zero', ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq Finset.univ x]
    simp [sq]
  rw [hdiag]
  calc
    (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, ∑ y : Cube n, noiseKernel n 0 x y * (h x * h y)
        = (1 / (2 : ℝ) ^ n) * (1 / (2 : ℝ) ^ n) *
            ∑ x : Cube n, ∑ y : Cube n, ∑ S : Finset (Fin n),
              (h x * realWalsh S x) * (h y * realWalsh S y) := by
          rw [mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [noiseKernel_eq_fourier]
          simp only [mul_zero, sub_zero, one_pow, one_mul]
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ S : Finset (Fin n),
          ((1 / (2 : ℝ) ^ n) * ∑ x : Cube n, h x * realWalsh S x) *
          ((1 / (2 : ℝ) ^ n) * ∑ y : Cube n, h y * realWalsh S y) := by
          have hswap :
              (∑ x : Cube n, ∑ y : Cube n, ∑ S : Finset (Fin n),
                  (h x * realWalsh S x) * (h y * realWalsh S y)) =
                ∑ S : Finset (Fin n), ∑ x : Cube n, ∑ y : Cube n,
                  (h x * realWalsh S x) * (h y * realWalsh S y) := by
            calc
              _ = ∑ x : Cube n, ∑ S : Finset (Fin n), ∑ y : Cube n,
                    (h x * realWalsh S x) * (h y * realWalsh S y) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          have hfact :
              (∑ x : Cube n, ∑ y : Cube n, (h x * realWalsh S x) * (h y * realWalsh S y)) =
                (∑ x : Cube n, h x * realWalsh S x) * (∑ y : Cube n, h y * realWalsh S y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          rw [hfact]; ring
    _ = ∑ S : Finset (Fin n), (fourierCoeff h S) ^ 2 := by
          refine Finset.sum_congr rfl fun S _ => by unfold fourierCoeff; ring

private theorem realWalsh_flip {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (x : Cube n) :
    realWalsh S (flip i x) = if i ∈ S then -realWalsh S x else realWalsh S x := by
  classical
  unfold realWalsh
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.mul_prod_erase S (fun j => cubeCoord (flip i x) j) hi,
      ← Finset.mul_prod_erase S (fun j => cubeCoord x j) hi, cubeCoord_flip_same]
    have hrest : (∏ j ∈ S.erase i, cubeCoord (flip i x) j) = ∏ j ∈ S.erase i, cubeCoord x j :=
      Finset.prod_congr rfl fun j hj => cubeCoord_flip_ne x i j (Finset.ne_of_mem_erase hj)
    rw [hrest]; ring
  · simp only [hi, ↓reduceIte]
    exact Finset.prod_congr rfl fun j hj => cubeCoord_flip_ne x i j (fun h => hi (h ▸ hj))

private theorem fourierCoeff_flip {n : ℕ} (f : Cube n → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f (flip i x)) S =
      if i ∈ S then -fourierCoeff f S else fourierCoeff f S := by
  unfold fourierCoeff
  have hinv : Function.Involutive (flip i : Cube n → Cube n) := fun x =>
    PTFSensitivityFloor.flip_flip i x
  have hcomp := Equiv.sum_comp hinv.toPerm (fun x : Cube n => f x * realWalsh S (flip i x))
  have hlhs : (∑ x : Cube n, f (flip i x) * realWalsh S x) =
      ∑ x : Cube n, f x * realWalsh S (flip i x) := by
    rw [← hcomp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [Function.Involutive.toPerm, PTFSensitivityFloor.flip_flip]
  rw [hlhs]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hsum : (∑ x : Cube n, f x * realWalsh S (flip i x)) =
        -(∑ x : Cube n, f x * realWalsh S x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        rw [realWalsh_flip]; simp only [hi, ↓reduceIte]; ring
    rw [hsum]; ring
  · simp only [hi, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by
      rw [realWalsh_flip]; simp only [hi, ↓reduceIte]

/-- **Exact Fourier Formula for Coordinate Influence (`influence_eq_fourier`):**
For every `±1`-valued `f : Cube n → ℝ`, `Inf_i(f) = ∑_{S ∋ i} f̂(S)²`. -/
theorem influence_eq_fourier {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    (i : Fin n) :
    influence f i = ∑ S : Finset (Fin n), if i ∈ S then (fourierCoeff f S) ^ 2 else 0 := by
  classical
  let df : Cube n → ℝ := fun x => (f x - f (flip i x)) / 2
  have hderiv_coeff : ∀ S : Finset (Fin n),
      fourierCoeff df S = if i ∈ S then fourierCoeff f S else 0 := by
    intro S
    have hlin : fourierCoeff df S =
        (fourierCoeff f S - fourierCoeff (fun x => f (flip i x)) S) / 2 := by
      unfold fourierCoeff df
      rw [← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hlin, fourierCoeff_flip]
    split_ifs <;> ring
  have hparseval := parseval_real df
  have hlhs : (1 / (2 : ℝ) ^ n) * ∑ x : Cube n, (df x) ^ 2 = influence f i := by
    unfold influence sensitiveVertices df
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_one,
      one_div, inv_mul_eq_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases hf x with hx | hx <;> rcases hf (flip i x) with hfx | hfx <;>
      simp [hx, hfx] <;> norm_num
  rw [← hlhs, hparseval]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hderiv_coeff S]
  split_ifs <;> simp

/-- **Exact Fourier Formula for Total Influence / Average Sensitivity (`averageSensitivity_eq_fourier`):**
For every `±1`-valued `f : Cube n → ℝ`, `I(f) = ∑_S |S| · f̂(S)²`. -/
theorem averageSensitivity_eq_fourier {n : ℕ} {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    averageSensitivity f = ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
  classical
  rw [averageSensitivity_eq_sum_influence]
  simp_rw [influence_eq_fourier hf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hfilt : (Finset.univ.filter fun i : Fin n => i ∈ S) = S := by ext i; simp
  rw [hfilt]

/-- **Markov High-Degree Fourier Tail Bound from Average Sensitivity:**
For every `±1`-valued `f : Cube n → ℝ` and every `t ≥ 1`,
`∑_{|S| ≥ t} f̂(S)² ≤ I(f) / t`. -/
theorem high_degree_fourier_weight_le_averageSensitivity_div {n t : ℕ} (ht : 1 ≤ t)
    {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card), (fourierCoeff f S) ^ 2) ≤
      averageSensitivity f / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ ht_pos, averageSensitivity_eq_fourier hf, Finset.sum_mul]
  calc
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
        (fourierCoeff f S) ^ 2 * (t : ℝ))
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
            (S.card : ℝ) * (fourierCoeff f S) ^ 2 := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hle : (t : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hS).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) * (fourierCoeff f S) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => by positivity

private theorem one_sub_inv_pow_le_half {t : ℕ} (ht : 1 ≤ t) :
    (1 - 1 / (t : ℝ)) ^ t ≤ 1 / 2 := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · norm_num
  · have ht2' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
    have htm1_pos : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
    set x : ℝ := 1 / ((t : ℝ) - 1)
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Nat.cast_add, Nat.cast_one]
          have hmul := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + x)
          nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]
    have hge2 : (2 : ℝ) ≤ (1 + x) ^ t := by
      have hb := hbern t
      have htx : (1 : ℝ) ≤ (t : ℝ) * x := by
        dsimp only [x]
        rw [mul_one_div, le_div_iff₀ htm1_pos]
        linarith
      linarith
    have hprod : (1 - 1 / (t : ℝ)) * (1 + x) = 1 := by
      dsimp only [x]
      field_simp [ne_of_gt ht_pos, ne_of_gt htm1_pos]
      ring
    have hpow_prod : (1 - 1 / (t : ℝ)) ^ t * (1 + x) ^ t = 1 := by
      rw [← mul_pow, hprod, one_pow]
    have hnonneg : 0 ≤ (1 - 1 / (t : ℝ)) ^ t := by
      apply pow_nonneg
      rw [sub_nonneg, div_le_one ht_pos]
      linarith
    nlinarith

/-- **Dimension-Free High-Degree Fourier Tail Bound via Boolean Noise Sensitivity:**
For EVERY `±1`-valued `f : Cube n → ℝ` and EVERY `t ≥ 1`,
`∑_{|S| ≥ t} f̂(S)² ≤ 4 · NS_{1 / (2 t)}(f)`. -/
theorem high_degree_fourier_weight_le_four_mul_noiseSensitivity {n t : ℕ} (ht : 1 ≤ t)
    {f : Cube n → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card), (fourierCoeff f S) ^ 2) ≤
      4 * noiseSensitivity n (1 / (2 * (t : ℝ))) f := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h12η : 1 - 2 * (1 / (2 * (t : ℝ))) = 1 - 1 / (t : ℝ) := by
    field_simp [ne_of_gt ht_pos]
  have hbase_nn : 0 ≤ 1 - 1 / (t : ℝ) := by
    rw [sub_nonneg, div_le_one ht_pos]; exact ht_ge1
  have hbase_le1 : 1 - 1 / (t : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (t : ℝ) := by positivity
    linarith
  rw [noiseSensitivity_eq_fourier (1 / (2 * (t : ℝ))) hf]
  simp_rw [h12η]
  have hstep :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
          (1 / 2 : ℝ) * (fourierCoeff f S) ^ 2) ≤
        ∑ S : Finset (Fin n), (1 - (1 - 1 / (t : ℝ)) ^ S.card) * (fourierCoeff f S) ^ 2 := by
    calc
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
          (1 / 2 : ℝ) * (fourierCoeff f S) ^ 2)
          ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
              (1 - (1 - 1 / (t : ℝ)) ^ S.card) * (fourierCoeff f S) ^ 2 := by
            refine Finset.sum_le_sum fun S hS => ?_
            have htS : t ≤ S.card := (Finset.mem_filter.mp hS).2
            have hpow_le : (1 - 1 / (t : ℝ)) ^ S.card ≤ (1 - 1 / (t : ℝ)) ^ t :=
              pow_le_pow_of_le_one hbase_nn hbase_le1 htS
            have hhalf := one_sub_inv_pow_le_half ht
            exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ ∑ S : Finset (Fin n), (1 - (1 - 1 / (t : ℝ)) ^ S.card) * (fourierCoeff f S) ^ 2 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun S => ?_
            have hle1 : (1 - 1 / (t : ℝ)) ^ S.card ≤ 1 := pow_le_one₀ hbase_nn hbase_le1
            exact mul_nonneg (by linarith) (sq_nonneg _)
  rw [← Finset.mul_sum] at hstep
  linarith

/-- **Markov High-Degree Fourier Tail Bound for `g ∘ (PTF_d)^k`:**
`∑_{|S| ≥ t} f̂(S)² ≤ 8 * k * d * √n / t` for `t ≥ 1`. -/
theorem combiner_ptf_high_degree_fourier_weight_markov_le {n k d t : ℕ} (ht : 1 ≤ t)
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin n) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
      (fourierCoeff (fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x))) S) ^ 2) ≤
      8 * (k : ℝ) * (d : ℝ) * Real.sqrt (n : ℝ) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (high_degree_fourier_weight_le_averageSensitivity_div ht
    (fun x => boolSign_cases _)).trans ?_
  exact div_le_div_of_nonneg_right (combiner_ptf_averageSensitivity_le g P θ hd) ht_pos.le

/-- **Markov High-Degree Fourier Tail Bound for `g ∘ LTF^k`:**
`∑_{|S| ≥ t} f̂(S)² ≤ 8 * k * √n / t` for `t ≥ 1`. -/
theorem combiner_ltf_high_degree_fourier_weight_markov_le {n k t : ℕ} (ht : 1 ≤ t)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
      (fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S) ^ 2) ≤
      8 * (k : ℝ) * Real.sqrt (n : ℝ) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (high_degree_fourier_weight_le_averageSensitivity_div ht
    (fun x => boolSign_cases _)).trans ?_
  exact div_le_div_of_nonneg_right (combiner_ltf_averageSensitivity_le g w θ) ht_pos.le

/-- **Dimension-Free High-Degree Fourier Tail Theorem for `g ∘ (PTF_d)^k`:**
COMPLETELY INDEPENDENT OF AMBIENT DIMENSION `n`: for every `t ≥ 1`,
`∑_{|S| ≥ t} f̂(S)² ≤ 32 * k * d / √t`. -/
theorem combiner_ptf_high_degree_fourier_weight_le {n k d t : ℕ} (ht : 1 ≤ t)
    (g : (Fin k → Bool) → Bool)
    (P : Fin k → MvPolynomial (Fin n) ℤ) (θ : Fin k → ℤ)
    (hd : ∀ j : Fin k, (P j).totalDegree ≤ d) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
      (fourierCoeff (fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x))) S) ^ 2) ≤
      32 * (k : ℝ) * (d : ℝ) / Real.sqrt (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hη0 : 0 < 1 / (2 * (t : ℝ)) := by positivity
  have hη1 : 1 / (2 * (t : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htail := high_degree_fourier_weight_le_four_mul_noiseSensitivity ht
    (f := fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x)))
    (fun x => boolSign_cases _)
  have hns := combiner_ptf_noiseSensitivity_le hη0 hη1 g P θ hd
  have hsqrt_cancel : Real.sqrt 2 * Real.sqrt (1 / (2 * (t : ℝ))) = 1 / Real.sqrt (t : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num), show 2 * (1 / (2 * (t : ℝ))) = 1 / (t : ℝ) by
      field_simp [ne_of_gt ht_pos], Real.sqrt_div zero_le_one, Real.sqrt_one]
  calc
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
        (fourierCoeff (fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x))) S) ^ 2)
        ≤ 4 * noiseSensitivity n (1 / (2 * (t : ℝ)))
            (fun x => boolSign (g (fun j => evalPTF (P j) (θ j) x))) := htail
    _ ≤ 4 * (8 * Real.sqrt 2 * (k : ℝ) * (d : ℝ) * Real.sqrt (1 / (2 * (t : ℝ)))) :=
          mul_le_mul_of_nonneg_left hns (by norm_num)
    _ = 32 * (k : ℝ) * (d : ℝ) * (Real.sqrt 2 * Real.sqrt (1 / (2 * (t : ℝ)))) := by ring
    _ = 32 * (k : ℝ) * (d : ℝ) * (1 / Real.sqrt (t : ℝ)) := by rw [hsqrt_cancel]
    _ = 32 * (k : ℝ) * (d : ℝ) / Real.sqrt (t : ℝ) := by ring

/-- **Dimension-Free High-Degree Fourier Tail Theorem for `g ∘ LTF^k`:**
COMPLETELY INDEPENDENT OF AMBIENT DIMENSION `n`: for every `t ≥ 1`,
`∑_{|S| ≥ t} f̂(S)² ≤ 32 * k / √t`. -/
theorem combiner_ltf_high_degree_fourier_weight_le {n k t : ℕ} (ht : 1 ≤ t)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
      (fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S) ^ 2) ≤
      32 * (k : ℝ) / Real.sqrt (t : ℝ) := by
  have hcongr :
      (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) =
        fun x => boolSign (g (fun j => evalPTF (linPoly (w j)) (θ j) x)) :=
    funext fun x => congrArg boolSign (congrArg g (funext fun j => (evalPTF_linPoly (w j) (θ j) x).symm))
  rw [hcongr]
  simpa using combiner_ptf_high_degree_fourier_weight_le (d := 1) ht g
    (fun j => linPoly (w j)) θ (fun j => linPoly_totalDegree_le_one (w j))

/-- **Dimension-Free High-Degree Fourier Tail Theorem for Depth-2 `TC⁰`:**
`∑_{|S| ≥ t} f̂(S)² ≤ 32 * (tc0Depth2HiddenWidth C) / √t` for every `C : TC0Circuit n 2` and `t ≥ 1`. -/
theorem tc0_depth2_high_degree_fourier_weight_le {n t : ℕ} (ht : 1 ≤ t) (C : TC0Circuit n 2) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => t ≤ S.card),
      (fourierCoeff (fun x => boolSign (C.eval x)) S) ^ 2) ≤
      32 * (tc0Depth2HiddenWidth C : ℝ) / Real.sqrt (t : ℝ) := by
  obtain ⟨g, w, θ, hC⟩ := tc0_depth2_eq_combiner_LTF C
  have hfun : (fun x => boolSign (C.eval x)) =
      fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x)) :=
    funext fun x => congrArg boolSign (hC x)
  rw [hfun]
  exact combiner_ltf_high_degree_fourier_weight_le ht g w θ

/-- **High-Weight Parity Correlation Obstruction for `g ∘ LTF^k`:**
NO arbitrary combiner `g(L₁, ..., L_k)` can correlate with ANY parity `χ_S` (`|S| ≥ t ≥ 1`)
beyond `√(32 k / √t)`. -/
theorem combiner_ltf_high_weight_parity_corr_le {n k t : ℕ} (ht : 1 ≤ t)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ)
    (S : Finset (Fin n)) (hS : t ≤ S.card) :
    |fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S| ≤
      Real.sqrt (32 * (k : ℝ) / Real.sqrt (t : ℝ)) := by
  have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin n) => t ≤ T.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
  have hsingle :
      (fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S) ^ 2 ≤
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => t ≤ T.card),
          (fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) T) ^ 2 :=
    Finset.single_le_sum (fun T _ => sq_nonneg _) hmem
  have hsq :
      (fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S) ^ 2 ≤
        32 * (k : ℝ) / Real.sqrt (t : ℝ) :=
    hsingle.trans (combiner_ltf_high_degree_fourier_weight_le ht g w θ)
  calc
    |fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S|
        = Real.sqrt ((fourierCoeff (fun x => boolSign (g (fun j => evalLTF (w j) (θ j) x))) S) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (32 * (k : ℝ) / Real.sqrt (t : ℝ)) := Real.sqrt_le_sqrt hsq

/-- **Specialized `MAJ_3 ∘ LTF` High-Weight Parity Correlation Obstruction:**
NO `MAJ_3 ∘ LTF` correlates with any parity `χ_S` (`|S| ≥ t ≥ 1`) beyond `√(96 / √t)`. -/
theorem maj3_ltf_high_weight_parity_corr_le {n t : ℕ} (ht : 1 ≤ t)
    (w₁ w₂ w₃ : Fin n → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (S : Finset (Fin n)) (hS : t ≤ S.card) :
    |fourierCoeff (fun x => boolSign (evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ x)) S| ≤
      Real.sqrt (96 / Real.sqrt (t : ℝ)) := by
  let g : (Fin 3 → Bool) → Bool := fun v => (v 0 && v 1) || (v 0 && v 2) || (v 1 && v 2)
  let ws : Fin 3 → Fin n → ℤ := ![w₁, w₂, w₃]
  let θs : Fin 3 → ℤ := ![θ₁, θ₂, θ₃]
  have h := combiner_ltf_high_weight_parity_corr_le ht g ws θs S hS
  have h96 : 32 * ((3 : ℕ) : ℝ) = 96 := by norm_num
  rw [h96] at h
  exact h

/-! ### Exact Bridge to `RhoFloor.GoldreichLevin` Integer Walsh–Hadamard Transform -/

/-- Support `Finset` of a Boolean frequency vector `a : Fin n → Bool`. -/
def supportFinset {n : ℕ} (a : Cube n) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

private theorem walshChar_cast_eq_realWalsh {n : ℕ} (a r : Cube n) :
    ((GoldreichLevin.walshChar a r : ℤ) : ℝ) =
      (-1 : ℝ) ^ (supportFinset a).card * realWalsh (supportFinset a) r := by
  rw [GoldreichLevin.walshChar_eq_prod, Int.cast_prod]
  unfold realWalsh
  have hsplit :
      (∏ i : Fin n, ((if a i && r i then (-1 : ℤ) else 1 : ℤ) : ℝ)) =
        ∏ i ∈ supportFinset a, ((if a i && r i then (-1 : ℤ) else 1 : ℤ) : ℝ) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    have haf : a i = false := by
      rw [supportFinset, Finset.mem_filter] at hi
      cases ha : a i
      · rfl
      · exact absurd ⟨Finset.mem_univ i, ha⟩ hi
    simp [haf]
  rw [hsplit]
  have hneg :
      (∏ i ∈ supportFinset a, ((if a i && r i then (-1 : ℤ) else 1 : ℤ) : ℝ)) =
        ∏ i ∈ supportFinset a, ((-1 : ℝ) * cubeCoord r i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hat : a i = true := (Finset.mem_filter.mp hi).2
    cases hr : r i <;> simp [hat, hr, cubeCoord]
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]

/-- **Exact Bridge Between `GoldreichLevin.walshCoeff` and `PTFSensitivityFloor.fourierCoeff`:**
Accounting for the opposite sign conventions (`GoldreichLevin.boolSign true = -1` vs
`PTFSensitivityFloor.boolSign true = +1` and `(-1)^{⟨a, r⟩}` vs `∏_{i ∈ S} cubeCoord r i`),
the squared normalized Walsh–Hadamard coefficients agree **identically**! -/
theorem walshCoeff_boolSign_sq_eq_fourierCoeff_sq {n : ℕ} (f : Cube n → Bool) (a : Cube n) :
    (((GoldreichLevin.walshCoeff (fun r => GoldreichLevin.boolSign (f r)) a : ℤ) : ℝ) /
        (2 : ℝ) ^ n) ^ 2 =
      (fourierCoeff (fun r => boolSign (f r)) (supportFinset a)) ^ 2 := by
  have hsign : ∀ b : Bool, ((GoldreichLevin.boolSign b : ℤ) : ℝ) = -(boolSign b) := fun b => by
    cases b <;> simp [GoldreichLevin.boolSign, boolSign]
  have hcoeff :
      ((GoldreichLevin.walshCoeff (fun r => GoldreichLevin.boolSign (f r)) a : ℤ) : ℝ) =
        -((-1 : ℝ) ^ (supportFinset a).card) * (2 : ℝ) ^ n *
          fourierCoeff (fun r => boolSign (f r)) (supportFinset a) := by
    unfold GoldreichLevin.walshCoeff fourierCoeff
    push_cast
    have hsum :
        (∑ r : Cube n,
            ((GoldreichLevin.boolSign (f r) : ℤ) : ℝ) * ((GoldreichLevin.walshChar a r : ℤ) : ℝ)) =
          -((-1 : ℝ) ^ (supportFinset a).card) *
            ∑ r : Cube n, boolSign (f r) * realWalsh (supportFinset a) r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsign (f r), walshChar_cast_eq_realWalsh]
      ring
    rw [hsum]
    field_simp [two_pow_ne_zero_real n]
  rw [hcoeff]
  have hpow2 : (-((-1 : ℝ) ^ (supportFinset a).card)) ^ 2 = 1 := by
    rw [neg_sq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have hne := two_pow_ne_zero_real n
  calc
    (-((-1 : ℝ) ^ (supportFinset a).card) * (2 : ℝ) ^ n *
        fourierCoeff (fun r => boolSign (f r)) (supportFinset a) / (2 : ℝ) ^ n) ^ 2
        = (-((-1 : ℝ) ^ (supportFinset a).card)) ^ 2 *
            (fourierCoeff (fun r => boolSign (f r)) (supportFinset a)) ^ 2 := by
          field_simp [hne]
    _ = (fourierCoeff (fun r => boolSign (f r)) (supportFinset a)) ^ 2 := by rw [hpow2, one_mul]

/-- **Direct `GoldreichLevin` Walsh–Hadamard Bound for `g ∘ LTF^k`:**
For any frequency vector `a : Cube n` of Hamming weight `|(supportFinset a)| ≥ t ≥ 1`,
every `f = g ∘ (L₁, ..., L_k)` satisfies `(|walshCoeff (boolSign ∘ f) a| / 2^n)² ≤ 32 k / √t`. -/
theorem goldreich_levin_combiner_ltf_walsh_bound {n k t : ℕ} (ht : 1 ≤ t)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ)
    (a : Cube n) (ha : t ≤ (supportFinset a).card) :
    (((GoldreichLevin.walshCoeff
        (fun r => GoldreichLevin.boolSign (g (fun j => evalLTF (w j) (θ j) r))) a : ℤ) : ℝ) /
        (2 : ℝ) ^ n) ^ 2 ≤
      32 * (k : ℝ) / Real.sqrt (t : ℝ) := by
  rw [walshCoeff_boolSign_sq_eq_fourierCoeff_sq]
  have hmem : supportFinset a ∈ Finset.univ.filter (fun T : Finset (Fin n) => t ≤ T.card) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  exact (Finset.single_le_sum (fun T _ => sq_nonneg _) hmem).trans
    (combiner_ltf_high_degree_fourier_weight_le ht g w θ)

/-- **`GoldreichLevin.heavyFourierList` High-Weight Obstruction for `g ∘ LTF^k`:**
If `a ∈ GoldreichLevin.heavyFourierList (g ∘ LTF^k) epsNum epsDen` (i.e., `g ∘ LTF^k` predicts
the inner product `⟨a, r⟩` with advantage `≥ epsNum / epsDen`) and `1 ≤ t ≤ (supportFinset a).card`,
then `(2 * epsNum / epsDen)² ≤ 32 * k / √t`! -/
theorem goldreich_levin_combiner_ltf_heavy_list_weight_bound {n k t epsNum epsDen : ℕ}
    (ht : 1 ≤ t) (hden : 0 < epsDen)
    (g : (Fin k → Bool) → Bool)
    (w : Fin k → Fin n → ℤ) (θ : Fin k → ℤ)
    (a : Cube n) (ha : t ≤ (supportFinset a).card)
    (hmem : a ∈ GoldreichLevin.heavyFourierList
      (fun r => g (fun j => evalLTF (w j) (θ j) r)) epsNum epsDen) :
    (2 * (epsNum : ℝ) / (epsDen : ℝ)) ^ 2 ≤ 32 * (k : ℝ) / Real.sqrt (t : ℝ) := by
  rw [GoldreichLevin.heavyFourierList_eq_filter, Finset.mem_filter] at hmem
  have hnat : 2 * epsNum * 2 ^ n ≤
      epsDen * Int.natAbs (GoldreichLevin.walshCoeff
        (fun r => GoldreichLevin.boolSign (g (fun j => evalLTF (w j) (θ j) r))) a) := hmem.2
  have hreal : (2 * (epsNum : ℝ)) * (2 : ℝ) ^ n ≤
      (epsDen : ℝ) * |((GoldreichLevin.walshCoeff
        (fun r => GoldreichLevin.boolSign (g (fun j => evalLTF (w j) (θ j) r))) a : ℤ) : ℝ)| := by
    have h1 : ((2 * epsNum * 2 ^ n : ℕ) : ℝ) ≤
        ((epsDen * Int.natAbs (GoldreichLevin.walshCoeff
          (fun r => GoldreichLevin.boolSign (g (fun j => evalLTF (w j) (θ j) r))) a) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    have habs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    push_cast at h1
    rwa [habs] at h1
  have hden_pos : (0 : ℝ) < (epsDen : ℝ) := Nat.cast_pos.mpr hden
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hdiv : 2 * (epsNum : ℝ) / (epsDen : ℝ) ≤
      |((GoldreichLevin.walshCoeff
        (fun r => GoldreichLevin.boolSign (g (fun j => evalLTF (w j) (θ j) r))) a : ℤ) : ℝ)| /
        (2 : ℝ) ^ n := by
    rw [div_le_div_iff₀ hden_pos h2n_pos]
    linarith
  have hsq : (2 * (epsNum : ℝ) / (epsDen : ℝ)) ^ 2 ≤
      (((GoldreichLevin.walshCoeff
        (fun r => GoldreichLevin.boolSign (g (fun j => evalLTF (w j) (θ j) r))) a : ℤ) : ℝ) /
        (2 : ℝ) ^ n) ^ 2 := by
    have hmul := mul_self_le_mul_self (by positivity) hdiv
    rw [← sq, ← sq] at hmul
    refine hmul.trans_eq ?_
    rw [div_pow, sq_abs, ← div_pow]
  exact hsq.trans (goldreich_levin_combiner_ltf_walsh_bound ht g w θ a ha)

end

/-! ## Part 3: Concrete `secp256k1` `x`-Flip Sensitivity & All-256-Bit Unit-`y_par` `MAJ_3 ∘ LTF` Impossibility -/

/-! ### Part 3A: All-256-Bit Valid-Key Curve-Membership Predicate `isValidSecpX` -/

/-- Exact curve-membership predicate on 256-bit `x`-coordinates for Bitcoin's `secp256k1`
(`y² = x³ + 7` over `𝔽_p`): `decodeNat xb < p` and `∃ y : ZMod p, y² = x³ + 7`. -/
def isValidSecpX (xb : Cube 256) : Prop :=
  decodeNat xb < Secp256k1.p ∧
    ∃ y : ZMod Secp256k1.p, Secp256k1.affCurve.Equation (decodeNat xb : ZMod Secp256k1.p) y

/-- Kernel-computable Euler-criterion test for `x < p ∧ ∃ y, y² = x³ + 7 (mod p)` on `secp256k1`. -/
def isValidSecpXNat (x : ℕ) : Bool :=
  if x < Secp256k1.p then
    let r := (x * x % Secp256k1.p * x + 7) % Secp256k1.p
    decide (r = 0) || decide (powModFuel 256 r ((Secp256k1.p - 1) / 2) Secp256k1.p = 1)
  else false

/-- Computable Boolean curve-membership predicate on `Cube 256`. -/
def isValidSecpXBool (xb : Cube 256) : Bool :=
  isValidSecpXNat (decodeNat xb)

private theorem secp_aff_equation_iff (x y : ZMod Secp256k1.p) :
    Secp256k1.affCurve.Equation x y ↔ y ^ 2 = x ^ 3 + 7 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + 7 ↔ y ^ 2 = x ^ 3 + 7
  simp

private theorem secp_rhs_cast (x : ℕ) :
    ((((x * x % Secp256k1.p * x + 7) % Secp256k1.p : ℕ) : ZMod Secp256k1.p)) =
      (x : ZMod Secp256k1.p) ^ 3 + 7 := by
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- **Exact Euler-Criterion Soundness & Completeness on `secp256k1` (`p ≡ 3 (mod 4)`):**
`isValidSecpXNat x = true ↔ x < p ∧ ∃ y : ZMod p, affCurve.Equation x y`. -/
theorem isValidSecpXNat_eq_true_iff (x : ℕ) :
    isValidSecpXNat x = true ↔
      x < Secp256k1.p ∧ ∃ y : ZMod Secp256k1.p, Secp256k1.affCurve.Equation (x : ZMod Secp256k1.p) y := by
  unfold isValidSecpXNat
  by_cases hxp : x < Secp256k1.p
  · simp only [hxp, ↓reduceIte, true_and, Bool.or_eq_true, decide_eq_true_eq]
    set r : ℕ := (x * x % Secp256k1.p * x + 7) % Secp256k1.p
    have hr_cast : (r : ZMod Secp256k1.p) = (x : ZMod Secp256k1.p) ^ 3 + 7 := secp_rhs_cast x
    have hfuel : (Secp256k1.p - 1) / 2 < 2 ^ 256 := by decide
    have hpow_cast : ((powModFuel 256 r ((Secp256k1.p - 1) / 2) Secp256k1.p : ℕ) : ZMod Secp256k1.p) =
        (r : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 2) :=
      powModFuel_cast_zmod hfuel (dvd_refl Secp256k1.p)
    constructor
    · rintro (hr0 | hleg1)
      · refine ⟨0, (secp_aff_equation_iff _ _).mpr ?_⟩
        rw [← hr_cast, hr0]; simp
      · refine ⟨(r : ZMod Secp256k1.p) ^ ((Secp256k1.p + 1) / 4),
          (secp_aff_equation_iff _ _).mpr ?_⟩
        rw [← hr_cast, ← pow_mul]
        have hexp : ((Secp256k1.p + 1) / 4) * 2 = (Secp256k1.p - 1) / 2 + 1 := by decide
        rw [hexp, pow_succ, ← hpow_cast, hleg1, Nat.cast_one, one_mul]
    · rintro ⟨y, hy⟩
      rw [secp_aff_equation_iff, ← hr_cast] at hy
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · right
        have hr_lt : r < Secp256k1.p := Nat.mod_lt _ Secp256k1.p_prime.pos
        have hr_ne : (r : ZMod Secp256k1.p) ≠ 0 := by
          intro h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_zero] at hv
          exact hr0 hv
        have hy_ne : y ≠ 0 := by
          intro hy0
          rw [hy0, zero_pow (by decide : 2 ≠ 0)] at hy
          exact hr_ne hy.symm
        have hfermat : (r : ZMod Secp256k1.p) ^ ((Secp256k1.p - 1) / 2) = 1 := by
          rw [← hy, ← pow_mul]
          have hexp : 2 * ((Secp256k1.p - 1) / 2) = Secp256k1.p - 1 := by decide
          rw [hexp]
          exact ZMod.pow_card_sub_one_eq_one hy_ne
        rw [← hpow_cast] at hfermat
        have hv := congrArg ZMod.val hfermat
        have hlt_pow : powModFuel 256 r ((Secp256k1.p - 1) / 2) Secp256k1.p < Secp256k1.p := by
          rw [powModFuel_eq 256 r ((Secp256k1.p - 1) / 2) Secp256k1.p hfuel]
          exact Nat.mod_lt _ Secp256k1.p_prime.pos
        rw [ZMod.val_natCast_of_lt hlt_pow, ZMod.val_one] at hv
        exact hv
  · simp [hxp]

/-- Exact equivalence `isValidSecpXBool xb = true ↔ isValidSecpX xb`. -/
theorem isValidSecpXBool_eq_true_iff (xb : Cube 256) :
    isValidSecpXBool xb = true ↔ isValidSecpX xb :=
  isValidSecpXNat_eq_true_iff (decodeNat xb)

/-- **Cofactor-1 Public-Key Equivalence (`isValidSecpX_iff_exists_compressedXBits`):**
Because Bitcoin's `secp256k1` has cofactor `1` (`AC0ECBridge.secp256k1_compressed_key_bij_all_affine`),
`isValidSecpX xb` holds IF AND ONLY IF `xb` is the `x`-coordinate bit vector of a genuine Bitcoin
public key `k • G` (`k ∈ Icc 1 (n - 1)`)! -/
theorem isValidSecpX_iff_exists_compressedXBits (xb : Cube 256) :
    isValidSecpX xb ↔ ∃ k ∈ Finset.Icc 1 (Secp256k1.n - 1), compressedXBits k = xb := by
  constructor
  · rintro ⟨hxp, y, heq⟩
    have hns : Secp256k1.affCurve.Nonsingular (decodeNat xb : ZMod Secp256k1.p) y :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
        Secp256k1.curve_Δ_ne_zero).mp heq
    let P : Secp256k1.affCurve.Point := .some (decodeNat xb : ZMod Secp256k1.p) y hns
    have hP_ne : P ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hns
    obtain ⟨k, hk, hkP⟩ := secp256k1_compressed_key_bij_all_affine.2.2 hP_ne
    have hk_mem : k ∈ Finset.Icc 1 (Secp256k1.n - 1) := hk
    refine ⟨k, hk_mem, ?_⟩
    have hki := Finset.mem_Icc.mp hk_mem
    have hn1 : 1 < Secp256k1.n := by decide
    obtain ⟨_, hPk, _, _⟩ := pt_spec hki.1 (by omega)
    have hsome : WeierstrassCurve.Affine.Point.some (ptX k) (ptY k) _ = P := hPk.symm.trans hkP
    have hx_zmod : ptX k = (decodeNat xb : ZMod Secp256k1.p) :=
      ((WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsome).1
    have hx_val : (ptX k).val = decodeNat xb := by
      rw [hx_zmod, ZMod.val_natCast_of_lt hxp]
    funext i
    unfold compressedXBits encodeCompressedSecp
    simp only [Fin.val_castSucc, i.isLt, ↓reduceIte, hx_val]
    exact congrFun (GoldreichLevin.encodeNat_decodeNat xb) i
  · rintro ⟨k, hk, rfl⟩
    have hki := Finset.mem_Icc.mp hk
    have hn1 : 1 < Secp256k1.n := by decide
    obtain ⟨hns, _, _, _⟩ := pt_spec hki.1 (by omega)
    have hdec : decodeNat (compressedXBits k) = (ptX k).val := by
      have henc : compressedXBits k = encodeNat 256 (ptX k).val := by
        funext i
        unfold compressedXBits encodeCompressedSecp encodeNat
        simp only [Fin.val_castSucc, i.isLt, ↓reduceIte]
      rw [henc]
      exact decodeNat_encodeNat 256 (ptX k).val
        (lt_trans (ZMod.val_lt (ptX k)) Secp256k1.p_bit_bounds.2)
    unfold isValidSecpX
    rw [hdec]
    refine ⟨ZMod.val_lt (ptX k), ptY k, ?_⟩
    rw [ZMod.natCast_zmod_val]
    exact hns.1

private theorem isValidSecpXNat_of_sqRoot {x y : ℕ}
    (hxp : x < Secp256k1.p)
    (hsq : (y * y) % Secp256k1.p = (x * x % Secp256k1.p * x + 7) % Secp256k1.p) :
    isValidSecpXNat x = true := by
  rw [isValidSecpXNat_eq_true_iff]
  refine ⟨hxp, (y : ZMod Secp256k1.p), (secp_aff_equation_iff _ _).mpr ?_⟩
  have hcast := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hsq
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast
  calc
    (y : ZMod Secp256k1.p) ^ 2 = (y : ZMod Secp256k1.p) * (y : ZMod Secp256k1.p) := sq _
    _ = (x : ZMod Secp256k1.p) * (x : ZMod Secp256k1.p) * (x : ZMod Secp256k1.p) + 7 := hcast
    _ = (x : ZMod Secp256k1.p) ^ 3 + 7 := by ring

private theorem flip_encodeNat {w : ℕ} (j : Fin w) (x : ℕ) :
    flip j (encodeNat w x) = encodeNat w (x ^^^ (1 <<< j.val)) := by
  funext i
  unfold encodeNat
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hij : i = j
  · subst hij
    rw [flip_apply_same]
    simp
  · rw [flip_apply_ne j _ i hij]
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hle : j.val ≤ i.val
    · have h1 : (1 : ℕ).testBit (i.val - j.val) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hle, h1]
    · simp [hle]

private theorem xor_shiftLeft_lt_two_pow {w x j : ℕ} (hx : x < 2 ^ w) (hj : j < w) :
    x ^^^ (1 <<< j) < 2 ^ w := by
  apply Nat.xor_lt_two_pow hx
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by decide) hj

/-! ### Kernel-Verified Tables for Part 3A & Part 3B -/
private def sqRoot1 : ℕ := 0x4218F20AE6C646B363DB68605822FB14264CA8D2587FDD6FBC750D587E76A7EE
private def sqRoot4 : ℕ := 0x598EC453728E0FFE0AE2F5E174243CF58F2A3F2C83D2457B43036DB568B11093

private def validXFlipTable : List (ℕ × ℕ) := [
  (0, 0x4218F20AE6C646B363DB68605822FB14264CA8D2587FDD6FBC750D587E76A7EE),
  (0, 0x990418D84D45F61F60A56728F5A10317BDB3A05BDA4425E3AEE079F8A847A8D1),
  (0, 0x598EC453728E0FFE0AE2F5E174243CF58F2A3F2C83D2457B43036DB568B11093),
  (0, 0xCAD0D0112833C87BDB1FF9472F0F1EB5AED3118E35BACAA6465E79761176F3DE),
  (0, 0xD74EC70FF4377777092FE3E7622FD0B12C9E23CF9F8268732822C9C7757F357),
  (0, 0x38375C2B8764EBAB2CC8C3D86737D81EA7D15C0F682A0D5391BCA3DC36B606DC),
  (0, 0xA4C62CE46ABE5F938C3F09744B0FBD463F30FA864117645CBA4055DF671E20D1),
  (5, 0x7F28501EAD0C270CB61A9E2596A5F27AA2F2D35E6850B629B771DFD1586C4C5C),
  (7, 0x1807249CB18B61C98C0BFA7BD4C49DB83BC1D3C9A38373FB9D90CFF26B2C225A),
  (5, 0x61F150103EDF651414CDCF45CA3AD9190C09E00DABDDE6633A8E8227E8B81E47),
  (0, 0x6FBBA4721AA1BDD9B3F7451CCB98F9C7A4C303B8E35B081DDEE8E44F3B59905B),
  (0, 0xA272359EAAE279C49612104379997CD5EBF61418A1569E1F2CB39B837D86D870),
  (5, 0x3DE0B216139DA2394A977AE19BBF0908B63F4789ED6EEFD85A092EED48A5661C),
  (0, 0xFDC562912B090CBA702F263D86C2B565E2B7863623A3B9FE7D119B418CE92D52),
  (7, 0xFB4015B0C9559BFF496533740068E84D80094FE011C3492D3702323D3C83C8EA),
  (9, 0xBFEE1282FB998E532A410F0FF6A5F5D3B5AE677AB0923735C1DC76C7BE79CB27),
  (0, 0x3C81E87241D9451D286DDBE65B14D47234307B80CE74B8921AF7D4935707549D),
  (9, 0x79976F25068FC66FEB25493972F35F398D96DE063BFC1C462C579150655BB2BC),
  (7, 0x3E38230E231F6EB5B4D4A604A8BE213916395C1D62A4D32F6248C9800648969B),
  (5, 0x594F4C8226766CA0A6228A352C90404CA8FD973CE1B70C3FC45025554A9F6354),
  (10, 0x5E8A944AD1DC82D322FA5F30D3CE150452CBECC258C63159C223913492B2C59D),
  (9, 0xAEAEE61BB8B1D4EF5D8AD03314E53D1A2E1CE9DB705735822753E694DB20196E),
  (0, 0x6A7E614CDBE67EA41DAD2CF9547ADB3E90CEEE64A8BFB53594C55FA966814871),
  (0, 0xC2A35969DA91E49612D70E32A2028053EB4AA9778C22E52A0131E1AAD60E16B1),
  (5, 0x12B818788FDD75A4F915805797B653A7AE4D1D035C1AD816383A002657CAF654),
  (5, 0x979C4C497F9F9221615ABFDE6ED6DFFF8194BA961F787FA395AB83C2C174687),
  (0, 0x8AE8AD47E9E2812D4655693DB6E215F86AF092DB542120331C4E0B04D09DF0E7),
  (5, 0xA8FE8FCAF69142FF681AF1A68C42208FEF6C6A3C9A80683CFD442ECDC2FA6C3E),
  (0, 0x7A06D40443E815CBB9A81C0276E043E7F5183AA6181C1C7881F3F9FB6EA3CD78),
  (15, 0x86349F455EAEC4833E027C3061AEE51F1C48C10838ABCBB312C3BBDDB9DF48EF),
  (0, 0x7CA06182FE8DAF4D4104EC5B6C0D090242B6B9D08B9ADBE055C8BD71D392EA2C),
  (0, 0x670355B776B659446D7AFE1CCE5261517C87B5871D7C43D3F8E7E8A5B8FC9B98),
  (7, 0x15098598DC12CF294EA5AC1EB5EEAE9139F5CFD3D0FFDCFA7297A01DCE1EE9DF),
  (5, 0x7496E4E6FB73600C995AB52714406E75445005A3139275658CF64B6569A48F29),
  (0, 0x5122B0CDD5272833AE436C892B04549632D1AEED377F54B0288BFE7BDFC595C2),
  (0, 0x6941F27C6634EDE920FFD33DD4B3E4BD2777DEE36C262E533E4DEB40C8FF7D93),
  (0, 0x2E43B9C9FC48DD8F1118D261D8DA6788ECF1858D3E33D842AA0F8B0F81A76CE2),
  (0, 0x7463EEC7893CC4DDE7AEA81C9062842D2CD318447AA863BB9B5765B5E91E2819),
  (5, 0x5D8706BB83801645E7CEA932F0E23519B2438531F168DB0187512ADFDAE09978),
  (0, 0xEFE92D051F4FAB92649AA1540F459427CB68EBB9914BF586AE95BFCB920ECC87),
  (7, 0xB5DDDB5F66A779E59FDAE22D90AFD0048F9A36F2E0F8B686C3385E93083B3382),
  (0, 0x134AE4D1B78D340E1A895CAF7F33B5AEBD341AD01443128D38DB22096888D936),
  (5, 0x55C5B8D60547D9B19C737A247EFFABED32659900971565E22804B4A441BC45C8),
  (0, 0xD6EFC0C4558BC2E994D62BAE25035F76135A368174AC7BD79E51E6E6FA024E8D),
  (7, 0x1BEF906FF604F5AE353B718EBF722EED55F79F39A4F13A13394E00B4657A2DA3),
  (0, 0x4ED3BF9C699CBC4831E718632C4F81538F40A9722547D96A802ECAB697C973D5),
  (0, 0x1E1F3A8D7D43997A640868A79B303AECD8095644A89F387D1992DB08D5E7C109),
  (0, 0x18FE20CA7F8840AB4DD17506FBF31215A695882B9B6DC4A5C5ED1F44C66E83F7),
  (0, 0x5EE3979DC9CF329E9257AAC73FCA0D1812DF52AAE163B5F893259CD908AC18FC),
  (0, 0x51C3AACBA55ECA73F87AA76D1875C95CC1E0253D5AFD9D9CFDAD8A54A5D0004B),
  (0, 0x351BDD3656F2BF0CD933DC56AE633D8664E9927A7B13E90E0FB2786D779FAA81),
  (5, 0x9916B1461B0B80FBCC880186A1A961AEC57AFE86ED84313B3E40023477EA4031),
  (5, 0x3159DF47DADF35D818AA28D0EBBD80E0044E2F08C12B3DBA023D39DC12A8DE0D),
  (0, 0x5B57A79FE04DAD44D59D8D347C3CF2B9E1C6728807FF67F24D82AD0F84157D09),
  (0, 0x9F67A93FF861913088763675D679B1A69A5DA39B6EA52FC71CEBFC7F711509D8),
  (0, 0x422D7284ACDF160B4FE865931936FC9639F36CDF41E5CAAA1D075AE6AA6C1934),
  (0, 0xA5FF6BAAF61B5E800CA8C8A8DF431DDE0495E7FF10C71E0EB601774F9E57C747),
  (9, 0xAECD3522E8591716CEE93F5B8ACCF2D7BF18887A5AFF116A6545C3AC0563C908),
  (15, 0xE1553555665EB0E25148F91495DE4C62C363E94263DE4EDE7384359AF720BC5),
  (9, 0xA135F605E347DAE1F83A1E2BC453EFEA2C48C06AD5B0B2D929869D858C90F7C2),
  (0, 0xFBF6B959FAFCBE405FDD74E460ECA38192F2DFF1FE64EE62A525E5B3C90F4D47),
  (5, 0x2CA0AF2257BF33D164153785532EB509F2FD0F3BEB57C564EA49D525AA7B6197),
  (9, 0x63A9CF4FCA8E0A9EA8BEDEC4AA922B3879882103839F4DC434787DAF578DF870),
  (7, 0x7A72F92038329B84E885526773E2F10EE991B2CB87C3BF9826C4BB9A87B9D1F1),
  (7, 0xB95FAD1254FFAB9401FA136652B52251D40053BF1646F9E9AF59CA460E5B11C2),
  (0, 0x1B90B996B22E3824C3BE2C45C8486B654CBF1C072EB02A389F2D57CAF127960C),
  (7, 0x3187F4F0F1C3C1F639AB12021B8ED162EDDC287DEBCADB12D69C300FA01A9244),
  (0, 0xB01AC7E0D2A6F792E23D98F95A77C87AA70EED2B33B968D69DFBE6C6C7B61DF1),
  (10, 0x774BA036AD33A4535836D6C7D43FC35E0E7246CBBBEB71FD9B8C5FD8C5BF9B5A),
  (0, 0xB76D9ABB1A8FEC4D706FD6EDB53D1C28BBE0B20D5865410D9CDFDF0A75C920CF),
  (7, 0x7DF0457986AEB4DE56A0C9985148C301B16BB184F506766858D4EEDAB039EE33),
  (7, 0xDDA925FCB69902F4C2FC94404714EFEFCF4D733D2E255836435866BB6D091A13),
  (9, 0x96D8942A7428AA4B1CB2C855E3DD00D0505D0B32567162CA22D265E96345D165),
  (5, 0xF41EA51138401DF7183BC679127BB9CDB488ADE35548645C7016150DCE23D814),
  (0, 0x19D0AA80C69441CCFCBF2651872457F8256A98E734B3ABA4402056CD81371586),
  (5, 0x72456C35E90696C674FD48BEC20CC3C6BB25E31656C9BF45D71A360E5E2F83C0),
  (0, 0xDCC44B5A7E7873FBF24AFEC505E4F5AD9F2ADA36B244842C306A65B64B75DBBD),
  (0, 0x805D9639FDC7FF139B4E3CEE56C20435410E8033A131DF4904359D97284DD5F8),
  (5, 0x3340824DCD5BA831A561B33353CCB6BA9F84435C1AE8D0AB78F744D22C16D191),
  (5, 0xD238AC3E26C1F37A6B8CB372B2D09B3F0BFCA8005EF8FE6A57B1035263017677),
  (0, 0x9DD058B329719960402A43AAD1FE04CEFAF010D3AA4A4D76506B85510AD82D17),
  (0, 0x6AFD1E53E262EC4A177EEF05B6C85D84040E8C30B2EF9710F88F83975D87B20B),
  (7, 0xB29280DD60FC3FAA6691C533E1DDEEA20D5FBE7D0960FCD1A1D4BF15EC0B8C06),
  (5, 0x55FD48EFE91FF11B61081255C59C2C2668953B3D2FEAA28072D832B7B8207CA8),
  (0, 0xD1B5261FE9DECDF1C4C364FFA23E8AA3FA34CEA78F572FE5DDE72793C4613D1F),
  (0, 0x590A42847E5EE446274EDE0AFF97D4BC444399858E4896A9DD5313FC39C39A6B),
  (7, 0x85921C09A4873A33E7427CDD60ABFF401460065B0B1B3FD15EE953A94276BFBE),
  (0, 0x6DE388B6DD2E2FF1FD795B7B543925464214E09D7CEDB429ABC57358B5E04A3C),
  (5, 0x2ECC09747B069533C8FE583157E2A1B91112867DBC3E6FEDC1393AC8B254360E),
  (0, 0xA2BA7036514E0AD6D63BA79A33C3CF258C1A6669334B5B30B368F7B311AD0951),
  (5, 0x3A5AEDE4F88A15AA56732F325EB630822AD650EC6A86915F612B569EB3C4A73E),
  (5, 0x25CFB9777BC633F0EB5847AEFA879B7D4B9FFAC65063D8F4DEAB182899FED38B),
  (0, 0xCC9FFCCD2C8CCE7133D0DED5CF5A8AF2D1537D8495CD4CC2CD9330C864ED4A71),
  (0, 0xCACFAF401CC48DB19F5F39FF045A9A5649DDE84E42CA4067B70D547A83A670FF),
  (5, 0xED00185CE5941E0730AC0E004F70B403AD4808B284C46954E343049C8C1B89C5),
  (0, 0xA63073578AE67473B0DBB22076867B5BE7941220A0E9FA2348152AE5218B3398),
  (5, 0xC5CA494D56EE771BA40A5F61EC8360EFCBB351E02A491406AB7F3F1D0BA607D1),
  (0, 0xDF7555B73C65B5EA6D194CA62F09E3E2CA7F17FC29E2A34B061C24FA7A038CD8),
  (7, 0x1BD78E7069DE05A707D0EC0C4BE86065B957ADD188C2F3B49FFB252F41DDD14A),
  (0, 0xA48BBC2E53171493F1FAC740F0855D66C799A10394DABEAF556C609778ACEA53),
  (0, 0x608B2FCD5575E2BBF9FB1781F99E049E382F6B798AF7232330E0A76806B9D30),
  (9, 0x527B0728F562EFAAA48DF7030FB27074BF76752E68C7E358ECD34A10E77D1C6C),
  (0, 0x93E8AAC695B08C76773B73595D28BAD92E2234CBF12A980D5658A18A4B483BF3),
  (15, 0x70D46D36F30C4FF173D93A96F584C252316CB5E59EFC6EB616CD04238735554C),
  (0, 0x50833BF308118354BD75CC1166E49F0BDB97A23EAB8799B9B0F1C204CC7A6A77),
  (10, 0xBA8BC49ACCE70BA0AADFD818DEDF2CA6767B22DDEBDAE49D97CD86739384ACA5),
  (9, 0xC3CA527016D9253197B5406C986D73F9B543DC36CBB89DDD8532219A16589844),
  (9, 0x4EB258D989226A8D4711EC557BADB7C66F9E45E471A49926FB93BDB367056BBA),
  (5, 0x50CE01F029DD537469A4F2D485BA31004C0FAC8C89BFF997425BE0542B5E8E2E),
  (9, 0x43E2A64D71DE474E7856B0D75A50BFC0E8CDA30712D04C23BB100A8BD841785C),
  (0, 0x32D54CE9CD185C93396570B9AA6EAF6B7857388D77419F855E2858D0CFA5305E),
  (0, 0x50CD5839171FD2400C270C4EB9D6863739D3BBC1FD06CDC67EF2C1FF9EB57FE9),
  (5, 0x1620AC9C2AEE2ED91DB83F25464E2EF1DA7A64743A15014AFD825D7A851A0B5),
  (0, 0x6B483093ED6193D26E62F8E5C66BD7C3655F59D9294FD32CE6288798D8892039),
  (0, 0x68492760C0365419D74CD3E8A7EB48F218DAFD3BAF3017A5E1AB015EBE183097),
  (5, 0xD039D6FA73C79D6E1F9B862BDB3E356B218B74CA94EDA11A50563FC77F6BBFAF),
  (5, 0x63ECF1741A08A751A05B3E49EA025C3A9866868B92BF41980919F6C82FDBC5A5),
  (0, 0xB211684DF0A4C0535CA8A929A3485D5C290213E85B5610E3674A78C8E1062DB),
  (0, 0x93DF358040B2861F957CAC9D3A803148D2A3C194DADF89AC1A087A81ED09AFA5),
  (9, 0xC89DE34CC1BDF6E7EDC88561EBC810DB5C08D5C78525DD3E7E26D6E0E48A3975),
  (0, 0x1D6050E9E1A1F46954E37833F88C55940C45B16DFF8AE3A6B185B43BE49E48F4),
  (0, 0xCA27C6D9535A281EFB99954958DBF68D10412A3313593DD580B7B5C41DDA657),
  (7, 0xC21DEA0FC05C696B6353D4AB57CBEC43C98EA6D18668F325352170FA90B845E1),
  (0, 0xA17B367F94FA123B69D9E711526D2B293110DE9DA7AE317D5F03006735083EED),
  (5, 0xE7B9A51A6B46AAB0146B8479D6008930C063D9BF292718D2AC2DE12F6C44CE55),
  (5, 0xAFFF1AB4F4099B173F8C284151B7DFEC52168ED9B50248E56A9244369FD93333),
  (0, 0x27F4E2E5F9E58897ADF9C12879099888495B22161DD36C2E49E9818CA13DB714),
  (5, 0xDED4A49CA51318420CB4173B3CA923C50DD2195CCA4F7627BAE05EB0E5B6582F),
  (5, 0x2BE32635C15252DDF76CE0425F9DE2CD210D0C1884461DEFF7FC101E7FE7EEB0),
  (0, 0x75BF87A4ADD5839BF0CAE4891714E6BDD496E8BC565D835204C8152BC9D8907A),
  (0, 0x39DC1A8362E96E18AC6B25E54C8AD2D3C1F291CF58ECA66DE17FB413EC4E8D5F),
  (15, 0xA88858A8FF72EF0481977AAD8A38DE9C56D2786CB5AC90234E68252F5F3A863F),
  (0, 0x2B98FC710E00DBBA351BF73B7C2A7D54AF26551E659E3408CA4EF54C4636CAA1),
  (9, 0xE36ECDDC518796E1D156288A6500DD289A28EBC78260F575EDFD9F7305B4935F),
  (5, 0xEA8BA775F82E64C5643DE6A4B6E12E0833E5FBE2D9D3A7289DEDCF42F91163E9),
  (7, 0x971D9E4B80E83FF5A2F4215C782A359BAFAFC69BE958A076D85C172984285F2E),
  (0, 0x619551E9BDB81771A47BC7AEA6E06E12C8D4A725C1BB643C80760B2D1413E3B4),
  (0, 0x45AEC69C2ECF00449F9FC122F2C16E02D4692B50A98A70CCD17A1FDA60948CD),
  (0, 0x932E7AF4B602E19D5DCA44D1F90D0EB791438854E8C6D523D38758E05CFC9F29),
  (5, 0x88F336CD9D5DDE517F93759260A3C8EE5E1C573C4B84599E9E9BA1AD9E735917),
  (0, 0x90CD774A99DD5B833F094BFF2F9E2CDB48A219CBF558B5DD1891B29FF045224D),
  (5, 0xC2282C38CAA7EF721758DFD34CBA51C121CABE1AEEF2BA0817173E33018CE3C5),
  (9, 0xBDA0A7DFA4DE82D31399453F077E3F6C75FECAA6C5B25FA1E825EFDD6AAFB8C7),
  (7, 0x8880445096CAE3412806479D618B019F02262FF0D92178187FB497CE08D23C99),
  (5, 0xB4528CD4C4BED7FFBA61AF9E427206BA2E584841C3135F2230B0AA5B6AFE8427),
  (5, 0x9FBD16B37A4770E064C2A900B6C068479E9A9711965A53911F18B21B131146AC),
  (9, 0xA3B6209A03DC608094F9DC6245D0395175302AC184AC4443679BCC79E925C815),
  (0, 0x4B9FCD4724C3E0266A01EE557FDE64DC09F4B5C1C002B3808790B205DF256438),
  (0, 0xCB2B3F8A3AEC764DE10D7FCA2EB47C65DCF3F66A4461B3C62FCA8C6BE60912AD),
  (9, 0xAD5156E7B70E486DCB16B41FB1D65EF4AB05EA92B151B91D37A5ECD044E01E57),
  (0, 0x3C9487E723ADF364A05F67BEE62581D1B52D46C89CF57C8BBFD82A9E9ABDE679),
  (5, 0x99B7B2EC04DDFAB893F9B4F3B7ED6821AFC31656F783919EFFC0A0537B933B8D),
  (7, 0x7FB9393F7900BCBC7918901059758E8DC67DCDFED1EDA7EAF108C447F2C25CA0),
  (0, 0xA485B6EBF668CF9F705FF11DAA3BC16BAD357CA4B2F30E44D8A3449C35117AE5),
  (0, 0x68D7C04E54865E105E429A5F2EE264442998F5B2FF435143BF492157CB4CBB0C),
  (0, 0xDAE1EBEA4AF9C3F3F777E5CA2E168544B3AE65CEBF46ACCF7379FE7F1DCB0944),
  (7, 0x479BA4281FE8BFC6D566C43066F8D9D5E37A9C9EE3FF52D5774282A28D95135D),
  (5, 0x9125336B15DF1875486B4387F8EAAB23F841C4DDFB9A53251C6A2A1541E44CA3),
  (0, 0xAE7ECA846B9A28DAFD241A98A1CAEF5FA3798372127699853E30972B7AA1A544),
  (0, 0xC8C2724483BBE6B550F1808AAD79D93727E0EDE9F04E97C2CEFAF37E7A6402DE),
  (9, 0xFA1FD3D946F9AA09E98C51E26E7BFA83A4E6E44A18CD96636BBEAF98A9334C32),
  (0, 0xB58CF7BC73F465DA42E355892078679C771D797EC6CC354662223CB4CAE32B47),
  (10, 0x90121A68C068CD8B5100329710F9A8EC4F03E4A5F5F2363457E52643C8837622),
  (5, 0x311917CF5A24A02B7B971E24889A87201E41D3DF3857959C918F2D10C8F42692),
  (15, 0xB011BC9FA7C7F43DF05C64B9A0F1FF5ED7DF34E911ED93C86278EB864F80433C),
  (7, 0x52B9B57D47CEAC3B860AAC89501A08568AE10B1C86FDC1EC8ABD1DA5BC89CB4A),
  (9, 0x90DE28529C8C213BA4BB8A008D8FD60944152EA9D1CAEC52B4A4C16E3B09C799),
  (0, 0xA1A7E42A0B078B7BABD6D47DAD9ED74AE404CDD819D88CB6D9B54EEA75717D6E),
  (0, 0x93A8C05B73B38AA7BEA1B3C2B77033D854F9F4E5AB6713539C740976E29D550B),
  (0, 0x1433837543357A5DE3A8E9144EC419095135473E37E038D97D91EBEDDF093C15),
  (0, 0x817226A7E1F6B7E0EDAE219C69955F4DC3B5D2E4372FACB3419F2C589C13E4E9),
  (7, 0x2E77A1450B59429069E2698629EA0AB4AF91E9D07CCE71E3DB0B50742BEB8B43),
  (5, 0x317B22306A7016EB5505910227E3CBF736FB5C00C7D5AB77828B022138CE49D8),
  (0, 0x838702193A63BF1BBE18ABED84821CB9FE5194C0BE7B6923A87547FBACB5CD82),
  (7, 0x46CBAF211E3688674EA9733FB3F1FFE68E9B1513C77D9794BBE3510E5C8D61A1),
  (0, 0x3BF5ED39A2E2A5D34B9412B5B25B7552A5589441F21F3A3C3E5ECDA3BD9FEF48),
  (5, 0x9C62628DCFD6594615C41E2D2F3493BD1AAB0E97027BA938EF3CD0ED462EA0B8),
  (0, 0x443F9E0C7C2CB9232169B7514F5B8BC12963AC581C6A60620999DE2FE0AAB313),
  (0, 0x37876528F69D225712B6A47A91B635A26AED1C171BC9B9A8F61B0E1471940597),
  (11, 0x9AD44D49CFE17EFB027F6D4A717DDF04BF265B2CB72B2AD9C85FB79AD19C5CEA),
  (9, 0x2EE2E6A70263D65AD234688032465FC2A46A6019DA50F19DEE6C9B4E6036DD85),
  (0, 0xDCB1F889F7C63451B3B9A2A14025A80FF7F49951A57BB3E4E65F058B203ECBAB),
  (7, 0x2DDED9F3D4B37C113F8E8E23D4B99CE2453C04ABB746DF50EB3297929B059AD5),
  (0, 0xFC98B2B8BD5F5296D0D1EEB5430865CFAC50A203EA313B0A14437B257B691970),
  (7, 0x2B253411C84E059BBAD1557E0C46934EB9B9E168C5C64BFDD30E0D323F62C2B3),
  (0, 0xB13E05583A9610C9357093F72BA0C8BDD3791655183B990DE9D14859612593F3),
  (0, 0x7CD1A886E87B9216AB3D0CBE0127E62F08DD2A5CC1F590E143948B3BA51F8208),
  (0, 0x9EC64C8DD3357957CAD09A7012B72AA6C6CB8EBCABEC514309B3147841F2057F),
  (5, 0xFA810D3E0C17B8D6A3B30C12CEDFD5C2395038970D2B9EA1F490FC411A68DB5E),
  (5, 0x4BA32B581061BAB3A9C4F1CC03C692FE6F8275CD07727E3803AA69BC78D4B510),
  (5, 0xF86924E9FCA85AC1763B8A23B503FCE3A2BC3709093DA13B6F09C6A7068B364C),
  (0, 0x44EBF2E76FE287651E3702E35EBD0AAD6E557ECC7D32475B835DF19490608FD8),
  (0, 0xE7A28508EF9552CBB235AC534F72D4B70C4D19B29F589D33C03C00AB367DD5A3),
  (0, 0x5128B6BE02F81CB40A75E02A351F310C8E56BC9DF394D4CE97E21D748EB6AD46),
  (5, 0xCB4009E08D2ADC613722894CC2287052FC96A895C4EEC8A2276C939000AB62FB),
  (5, 0x841CE8372B6A2826A66A70C2BA5540D803BB972794A4A239E0B3AC627CA0C8A0),
  (11, 0x1D4DE5D063383B473818414BDEE3E0E6A3DE37F4FAB1FFD585127557101DB7E3),
  (0, 0x26237C133ADE08420D39EE155295CB0B9CD8169FB058D856B1B7B940F53AA967),
  (5, 0x2C22E05421477BF847705BB5DDB589DCB333CAF67CDA23B371D4D6AB74703A86),
  (0, 0x871376D30B6D73ADBAA7199C7E605ECFB59BDAD4349473E382CF4DB1AF1EC486),
  (0, 0xFB4201469EB8DE46071C312920BA8159D93AE6B0D08276A5741AF5EF62094E8),
  (0, 0x5669AE7748EA839DAC595696F4D488CD01307AD3D66E448639DFBAA074DFB058),
  (7, 0x719F5154DE2F812A9A3979BA68D4F7567A7AEBE580AE772FD7F54AD99E64953B),
  (7, 0x1AD48EE1EA75C9786C31E2B80F7CFDA39DCF6F8A3456A9767002881992299212),
  (9, 0x5572C55E2A20F4785FF1B19CCD7C1315F86CF0FF29211A9DDF6503FC8D3FFA1A),
  (0, 0x97CB50DB0D1FE24DB0A6F05E0837E2BED0B90D56BAC431323C911BE6A3B06077),
  (10, 0xD24FB144817568A38042B916571636F43B79DE38B22B57BB240306303DD3C045),
  (7, 0xE2F59C545518E5B67E12390925575DE92835A46E45AD52C304BFA0C94DFBC03D),
  (0, 0xDD5887FB968266AD093D5160FF935A0BC03B37A815E528B65252049D13C72EDC),
  (0, 0xABBBF3BF3F9DFC85087EA860AB43C5B203FCE1A1E73CA7251755CA058347EB3),
  (0, 0x70B220C07FB7BBACAAB703C7F1957A0FA8116A74E2ABA4AB6B7F7B2CBFD6AF0D),
  (5, 0x84FEA3834DACA65B3E172131D51D308B587C7D0B8A60EEC7306B26B38029A6D4),
  (5, 0xDDA34B47CE70ED14C949299591EC97E69DA7402BAABC9A05D1703C848C455D7E),
  (7, 0xFB5F383443DEBD639BCA5C38B3490D0413298BABAA35E654FF15BBE7687A9C66),
  (0, 0xD8E24D5FC34362447A369608079AA94412D014E99FAEE831C256454F5E3FE52D),
  (0, 0xED9DE36795EC8FDE43723CD31B43286F6DD1B3810616312DC55694D060FA832D),
  (0, 0x327721187E2C2C7CF1E87AB904E9DD0B652E5147120EE2A7797A7ACB4D5DDF54),
  (0, 0x60D4681DA9F53ADEDC4339672C6E4A94120D0D14959B7D43A7903EC079EA2614),
  (0, 0xF3A4F6B8973793D2806BF42860D2E21604184B99BE302E9855F9B871B51098E5),
  (0, 0xD01A2479ECAA38E3E385AACFBC91273F6F4F8ADEA7B5ECBDF7C49EB74C59EBF0),
  (0, 0xE7479CBD915679C2F722DBF31C1D8D61CEC48ADEC3FC69F3DDA7A2C100550DBC),
  (5, 0xF8CE0AB9BAA824215EE9E3097B8651DEC904D2144CFFF3C15FEF8E18D8EAEFE7),
  (0, 0x4E8382F27CF6BF6E28B18359394AE8A98E74CDC8B1E825986FFAEB0342EEC735),
  (0, 0x2A2599F6E8E7F9C53BA721E8E58CFE468555C5C30507612E2C7891F01A1893EB),
  (0, 0x466479E1FA74C98685DC27622186509B67A490432386A8AE79D30DC2A37191F6),
  (0, 0x45AF9028B4A474479791892C74BCE2244DBDDFE4BF5B59921B34A1EBBD5D140C),
  (10, 0x8A146DE4B0B156D3B4B2F1E5502CBEEBD4232CE857365D1E86B40E285FD5C84B),
  (5, 0x1CCB2B25633B34DE9FE17FEA4340CB3B9505411D56428552AF80D2C6F564D538),
  (0, 0x8884737D37B46DCB087FCF13B59AD051FABE757EB8A46A5BCC7548D6A98DC727),
  (5, 0x207E4689240BD2075254D0786F96E2D5F919F80F4B5E967979A09C7852FC12AF),
  (0, 0xAF7F5704543D149BAD65EF0CA9885D8E83B6951518A40CE794EADA051E6DB2E5),
  (9, 0x2A69B0F1134BF267B122DACB868F5DD239988AAE70282643ADCAF97CC20C6704),
  (0, 0x1BC00D00C47B8E3DEC2435A0AD6C3BB2A716B148A923B5A2AC0E16B32D3435E2),
  (0, 0x1B6F3DDED7CA619167F3105D0C0B5D861B038D0D3AE2527EDE200F53D29D4240),
  (7, 0xA4C566DFADB243CE0FA05C17AE42BD8D05C0ADCB43BA9255E2BFAAE6E76EA6B7),
  (0, 0x2ECBEE8466EA060597310BF476C400B30A81357DDCD7536646CD0CA4797EA793),
  (5, 0xAEC00A46AEC666C8AD02DEBD15977B15248F863F0FAC5D23AE0AD920FFA06980),
  (5, 0x72FC003938E5DD43688975267B5E2C547838ACAC6D806FC094863B401BFABAD4),
  (7, 0xE91547FE111AFF6867DA73A6E3E22B3220B1306959148FBABAE239FE4F4BA581),
  (0, 0xE4D1B5E3334B2A95E6997A81510F7DC68BACC89A471F63B935D62D22C65A127C),
  (0, 0x1E26F8C7E0154E25D273F1E50F291F4C999F1634866CD16CC00EB09FF6C2C7),
  (5, 0x3A7B972D54929070487B1E4433DC6502763BB9A08865C58F200A3DF0954FC628),
  (0, 0xC7A6A432C19562C747B1C85E8C0D9B52F463B0E12447BE3DE636DCA66117E6C7),
  (5, 0xC451F740EFE320F4A41A1A0AEB58DC2F344EEC4E1965B29FB8458E5356602AE0),
  (7, 0xB098E46DD586FB51F2412B314D9B3A6FB4958F2709087AFC61719DD56E71F852),
  (0, 0xA9A01C7D07C4143CC6B4F6354737074D7C9BB82290F8E1C8C8C16ECC5C2DFDC3),
  (7, 0x39465CB3AE0C8EF2061433B8F83250E001B988AB5B5699F353335B4B18C92BFF),
  (0, 0xEB46F561412A61658178674620E2D7EBB53ACFB96A2C8471BF7BCEFDEBD9E09F),
  (5, 0x6D3C5D007055DF93014A8A5EA9B1CC9F1D4886437790A8A08B34D7727D744261),
  (5, 0x99F6CB1FF5B445296E30579EBD9CB698ED914E30082598577A27BD6DF83F6625),
  (5, 0x94BABB17B4EC8F6E35570EECCB5D13B081DCD4951C1E43DEFB1FDDF8B94B1E79),
  (0, 0x83CE93B7D733FF57C22384B514618CEF3A443822FBB093D1A1063434B3872712),
  (9, 0x20F01AF8AEEE86FD8CAA46DC9E65B56AD7B4D4CF860965014C4719DB9230AF98),
  (0, 0x8D4538590F1DF34DA709C8FC677FC83FA601A1F0D4E5B8CEC47AC1B787E585E),
  (0, 0x66C51D0E39A90D06896AAE38BD703D3882DF9D56BBBD7E3B2F2C07E668644344),
  (0, 0x962C32F38F0EB7B2B4C444297F98610B885DD5F820F7A9CB0EE83BE2F740E9FF)
]

private def sens1985Table : List (ℕ × ℕ) := [
  (0, 0x3CD634115157DBF96BF688771B8263039535E3FE2BC313319E3F01A9D7FE3337),
  (2, 0x81AE2488F8716DF989F4A65EA2FA8AAE193A1CA0A43A6342BACE90292C72A480),
  (3, 0xC2F1643B85F632E4457D7C2E07A8141074CD3F3DAC2DD283BEB871F99920260F),
  (4, 0xDEF22A3A5A417AA257C8DED55EB2674EC3B0FB22414ED6E98B917BB79640AC0D),
  (7, 0x38C30A6F52D4780E26EC2318D1FC214CD9AA67F79FD6222D88C9167FAD810933),
  (8, 0xE333B6577990D46CD87461ACBB1A7C782BEB2DD455C6D38AF596729DB0AC55D5),
  (9, 0x38DB384D11362310FFC49049E93AA275C918BBFC7B2925B32D9F0B84BE87F48B),
  (11, 0x4E6552CD7BF24E57901DB31BE4093CD29D3BBBDE198924460E9B7821DCA571C8),
  (12, 0xEDA732B46006A9D61932D2ABFFFC2419152E87BB32F86F274084DF4A78873242),
  (14, 0x7D7FF7532CC8F2C87383223B7FE22E9A313ECE45F27AA7B835D2112F82EE3A2E),
  (17, 0x8F8880486C85CD7C6E32CE376D90CB1EBB01F36D338C9062C0C7DA6EBA141E2E),
  (18, 0xCBFD34593C720D93703ED0D06A8FF93ACF57DCDFDA9013A17B200A83F8D0CEE0),
  (19, 0x141A71DA6F2F7849F8AB43D3E25552CF531FE178E97423E885AB006699B155),
  (22, 0x72FE87B2EC7C7731A36BD4C200C276B01C6EB74F0072B7AEA8A5CF1F8212B131),
  (23, 0xDCDFFD6CCC6731C7103CA94C65536B8CD269A76FA5C563E727E19D8F14FF2149),
  (25, 0x3A2F3A28365FD491D009B0800BB537B7D46B70FA325D78EBA60E2DB81706E4F1),
  (26, 0xA134925DC707618E59285650D22B893922C3BC58E719B10958EE34DFA1BF1263),
  (28, 0xDF1EFF3431F0B3A142C7A4AD51C3826714E9329167C25B8409AE070CB103D05A),
  (29, 0xCFE7D0A6B173765C6C51834A70990EF90450ACCF9DB0DFBC22C89ABBCABBFEF9),
  (30, 0x908816E569C5798254926721C2AD37D562B0FA44C4A494FE0FBD331B601949A0),
  (32, 0x1C08C4AD436EA8E55F5C49D1F50058B2682818E4007A51700626DC75A48301CA),
  (35, 0x980F97F878BFC2F9A0D2394ED848DE5CFB2883D6315CAC81B199411871B42FE5),
  (36, 0x982B1521189D71F5D6FF9851B98361AED299F1DCF195579C6EB74F0993643CA7),
  (40, 0x94EB67B5C1989542A800C2918291A5AC03C1EB1254D8EB2214890EB41B6AC57E),
  (41, 0x29B69B65778B888B9984336AC234DBEBD6B1B408B38E33DE9EB4A69108089CCC),
  (43, 0x4CC0BF2157B3BDFA4B790E4F8ACEDB03367EDD4D94545659164FFCE0F6E65EDA),
  (44, 0xF8F17428EFE0936D998D101C8DC697CA9A36145C633B3862570EA6FC60950E9E),
  (47, 0xE5480D855393608DAFE442C8ED78683B3B5BFE35A9B629B4EEABA4336A095803),
  (49, 0xB49F4C6E93DB1626EC59D02B3FDDF5DF6B3CAFDF84C3964D6528EBD43D10E3CC),
  (50, 0x6340B29C171D16E031909EDD72132A3C8AFD5EF4CCB2E9ED734CB453445C2453),
  (53, 0xB2874922F6AE33E6472F053D63BCC7F43586D09E65644F1AD7A28AA7F56F61F5),
  (54, 0x1633371F8A936CA07D62E73097C4CC63F5A0C5046529C29FFF769073159CD642),
  (55, 0xA22ED7814D201CD1F7F62AC44063EB8E2A30FEB772FDA8D5121E6BB8C79C5976),
  (56, 0x6E24E5F40B29919A6DDF947212F83B8EEF3751D361E5FAD629833FC87CD808D4),
  (57, 0x3368CD28F881F8543C262381B3E2B0F5C3B642B379B7F49DF32158F6AEA042CA),
  (58, 0xFC0FFC45047D67514EDEB11176EF7D49262B55092A04246DD5CAEFBD1A97C74F),
  (59, 0xE46636E2625C2EE039326E4DFA602B5CA8079BD0F7CC1F7A7BE1E6EFA4D5AE05),
  (62, 0x5545303703B8A71D5B6383A2240257988D9048898989F800B3BE332E0A2BECB8),
  (64, 0xDBA3A6E66D1D1276EA390C6121F975DC8396B7AAB3079586971999F6491815AF),
  (65, 0x153BD0DF0EB364BC6F3EA350BF9ED518A56391C9088CEFB142C5451F93C80D9E),
  (66, 0x6600EDE6970A46591D7BE96F8FB94971263C2E4ECD9B2A7C60F8BCED9DBDE3A3),
  (67, 0x4FAD5959EDFEBB2E421ADF025F4DA450D7435006641E19D8535CD964901FAB2F),
  (69, 0x55D853D316CF08024ED8BFDA9D3B5F920344F98A67719B1FC3BB9D799CB5C825),
  (70, 0xCB3A334BED5AD3DB59BF8AE922BD461CA4A750810974F66C9C9FEE429B5E1C1A),
  (71, 0xF7A59447522296888DBC4E02483318EBCBA4CAAA6FDB6A5A86C569A754A7B6E7),
  (73, 0xA95B2BF1A6C3DADEB58BC40B9D46C3678E894C7F3DB688422D51064326669909),
  (74, 0x1C407117D627E5EA71F3EE3ABDFA33668D08D474EF74E55280C1D80044E12FBF),
  (76, 0x38A2B253332398AC7C7B4AA8B9A126315C5FB3856879BA4261409EC0A17422C8),
  (78, 0x40C1F96832CEAE38AEABDDF1FDB9CE3AD69200B723878B935D823188B0F154E5),
  (80, 0xF01EE0ED9C86BF2BFA90DE6771EBEF085F317F949EB2C1722FF2B96BBD71FBD7),
  (81, 0xF408E3C77E603568D6357B64B01EB126AA0FCB7A117017C622E392DD0A8FBB22),
  (82, 0x85C50C570F523698AA04AD830F9AF0BB98E648548FF8DEE367685AEBA1A560C4),
  (84, 0x5CD23E665B7139A7D33800F76C7B625550C4D2397A28D37D826CE0836585E0FB),
  (85, 0x56EF0F6BD9A156DBC7B07FC4F6FAE03D7332610E41665D54F67C1D0FED0DD99A),
  (86, 0x4BA0424AA6FD2A3D4DF576A21B3A170A0CF02E7738FF2386928AE5988BE3D237),
  (87, 0x88A40C91EF60467DC6063EA3129C04010AE346851D508B62BEE6AA0D473E691E),
  (88, 0xA7F321FA3FEE504C7A4B86ED6F3C1F2349354D9E9FE9E95A769417A9F1F1AFE0),
  (91, 0xE5BB254193702A754DA81A6B3F0CAF6DE8EF69A2D4FF6E24D24427755EEFCC98),
  (92, 0x60D65ABEB4F72990E4170A46F3A5B1B7CBA6D5B38B50C93E1C6BFF81445F9D12),
  (93, 0xB38498492BC588F922606EC5AD942EC91BA6DD925601A76173C3CF5598EA4C3A),
  (96, 0x9978035B74D4329FE60C8720CCE8E38B8F84F1A43DFF5761F622787D41D907DD),
  (98, 0x5E97AD3BDB3F93A8B8EF4F11DB7883F005B80A2D2A8B2435C0932DD78E11B9FE),
  (99, 0x838255FA60F07970039D4941B3EBFAACCA60F1080C9F7A1C05491268D46E4F8A),
  (100, 0x216991701500268DFE770DCFB35856D284A801B9AE2E277EDFC13B729B9130CA),
  (105, 0xA4AA6951125F957AF1DD9702068D0A15E3B96C840C1E42CEAB0FE05542083D02),
  (107, 0x7F0651DB809A0F697EB169A4F080B2F3093FCE73450B031AA56744EEB96797BE),
  (109, 0x7FB9FFC907D2EEDBD0C594C659FD6DF4EDC1F4693C4528DD1A8F6792BC06F5F),
  (110, 0x458AC0F52C8E43D0FA8BB1B84C628DCC00775DA82DAB767844ABF230CA1ADDBB),
  (112, 0xAABDA841A59A082EB87ECC6D2C56AA2092FD32CE568C55E068AE8140742BB77D),
  (113, 0xD24BBD5FBDF87F30B6950054059BD9BA20671F88F5B66B9E0897B5749F6012D7),
  (115, 0x74DF2ECD405172B9E0C5C57C1B04676BC9A6E924760CD0E80FA86B02A001AAB9),
  (116, 0xA808DBA6B2C5D8C0DE65157DB8B54A135EF523171229B69D18CAA6CC4B49608C),
  (117, 0xE1832B5D7010DCB7127B8AECCF63CFBC1B47AC833A3CA7928EFF67F8DAF3625D),
  (118, 0xB4F2A723BEC597FF0FA64AFE3F324E390788F5518CE4542DFC19141D766D29D1),
  (120, 0x508FA3CA02ABC468F53642322D8579689BBDACABF52DFDFEAF0C5E2172C28979),
  (121, 0x98D8AD8ADEF23EDB92F1E5E64678053A9D10BE19E9494A3DFCF109577E9B081F),
  (122, 0x301AE2EA8A6397DE954FD7B1FE01105E251E87D1168EE9422A3E6A582160276D),
  (123, 0x645ADF24E717885785BAA4716A4C8E75050320C350E8D52FBD8CD427A66E0AE7),
  (128, 0x6AEE59B0881FDB45C7244E9C399E9EF8275E95D6AC4C9E42F5D3F3DB1320CC4E),
  (129, 0x8C4763B41145A12EE64744F61C22A1D79F93A7CF4A67C96C10AE0E3EE642AB87),
  (131, 0x254D8B5BB9CA583B6EE24AB740FB3597C9084EEE2B00F187A7DB14AFD2250C9A),
  (132, 0xD42D02850DAA2C5AC62A368A132B216A0D18BC5452996AEA04E5455E9096E807),
  (133, 0x16B118CA63B48890E65739F0517E5D44704F5317A865506154D2C41DA429FDB3),
  (138, 0x2FCE5E4D61DBCF72AB6DDB22BEA75581FF642E9E66C4D9A61FDF589D76E4EB43),
  (139, 0x78AD098267C9ABEA19F4A7EE2F9C54DE8AFEA2917428208C14E93081DC5CFD4),
  (141, 0x74206F0307EA9C825C6DE90B56965C08730D0994D30195B80E84C4E82AD823CC),
  (144, 0x502A202B26AC5DA1E10B136E30B2883B767B6327136D0DEDECEA0F3E0CAA4A99),
  (146, 0x9363B416E5205096384AD08766D8EFCE5EBD278B6F4C18897B94792C63653E9A),
  (147, 0xB093D1E828ECF6E85B727FF8A33CF331997C3EA517725A319761CF02567ECA1C),
  (148, 0x9C2EC3751595B1D020C1B855BBF74486D1E405C9BFDB54914E78A265ACF00300),
  (150, 0xA6EDEBF596BBA1D3EEC2F3B4A5139E026B7D31F380B5E3B1950BFECD438A8170),
  (151, 0x79BCE2B61D2BC8A4D3990BF738C31AB5D10AD42DC794CCAC21DB75811ED2606A),
  (154, 0xCFE5E50E6FF7D9DECC9DF632D22E77C13C2CDA4DE56E0376EA9DF28E5BE1A000),
  (155, 0x86A90A73AE8E112CB358282C4686C8018AD3F46403B18FDD0A2A72C2B147854),
  (157, 0xB041C2695BEC1FC760D7BBC8D3C9C289072BBCA9219E5375B2190583CBDE7927),
  (158, 0xE6450FB367703BF7169151F644C6B1078CD9873EE17450D3A8266ED821EF300F),
  (159, 0x9E962530BCDF5EDABEBA584416740203F263BC7330984171ECD9DC3CE4DA0C52),
  (160, 0xD7E13E8D7D49EA50ED27E8E2E1E8B6384AE57075F885FF78A104F18CC6A97DB0),
  (161, 0x32AAE232E81CF422DF076A3017ED8A5F1AD87989481C628EC8984B8409D6FEA6),
  (162, 0x1DE11D4C713667D20A2456BAF78CD493B5FADFF689BD4A2DDB3D9D413478CC56),
  (163, 0x9B52D1F75F38529C2FED437F904599E9DCCE72BB5F899C3644B3425CDAA9E2D7),
  (164, 0x1E43572128134DA23D7785FE3EBF65C0AB16BF4E6180C719687B29DF7192FF54),
  (165, 0xEFF51604474A9ECD0CA797E6E2F5E7816BFAF0A2992F9DFE7A8316EBB888C92C),
  (166, 0x102429D4D42FC03C71D6B38AC82270E288374B8012E7B9572E1FB9B8943AC7EC),
  (168, 0x7ACEA7C975FE64AC4982DE4BE881A83AAFA3673F9FD1325985F943136D856D4E),
  (170, 0x399E855D5B8E516AEC956F154BAF2775E40F52D2CDC407297EEBAC06CBE80393),
  (173, 0xE4B599E3CF882CE3B2F48AA4B881EE6FA4E4A88F8B6833B5DC1472C26590358C),
  (176, 0x790638149D04C66F3F76272D8AAC26E8722F6A6BF032A3E03E497AD1D7189DF),
  (178, 0xFC9FEC79B6359BCD354CCB7A8A7FD3490F3745EC61252E8FC546B5197DD1CA46),
  (180, 0x4EEE32F6EBD68534D3FD8552134971EA5BE7537E7DDD920F5CBCD65AC1737FEA),
  (182, 0xB7388F97B58A5BE7EDE9A66F35B092035F1453132A56EC8DA4B61BB0138CCF33),
  (184, 0xEB13D2C059D27C8C1C6778C8F369DE25855AF5BAB10F710D438371B8798A8460),
  (187, 0xD0A3B0B54F5BE7845CB15497598768448F70F964A19EDC915BC5A7529874B021),
  (189, 0x21B2D4D048F051FFC5F4BF5AC7D12145D8206B951985422E7D6DA1AE3D799A51),
  (192, 0xA877394AB992EE8F7B24FF598BD795203BA77109506A39AF9A103A2C1A3FE395),
  (194, 0x77DF74F69D8C7125AAFE4B84AF11ED905418A75E3B908B7A0A3FD7427186CC0E),
  (195, 0xD6ED7FDB59243B01CEEB51E74CD5824A3CEF6C598F45B09A325C9E89CCC7839E),
  (196, 0x32A7447E7AEFFA5F21844DD888F3C472B66E27EDCCEEF730C622CD63ECE92444),
  (199, 0x89EC3C98ED5F810F5E52C244FBDCA67889D24090964D4D3704E0410028055B20),
  (201, 0x6226B5F9A1A3FEF3234C1140D8D3776D66DE36BA96B34CF015AA02BCD6E83AF6),
  (202, 0xE7FE4A847C8242ADD877D6D130001988D298AF51CF5C44F20DBEF67D6D16780C),
  (204, 0xB1C14D04DB9DBAE4932AF79E0511CA49C1827B945E9896019E9E6A16E4E5024F),
  (206, 0x667E126165DBE417C477FB7B7FD05C599F43F5D4D7C8B45AA54CC0E8E936A3B7),
  (207, 0xA7656F6955BAC26183854277BD9E121B966917A8850CD6406D084A6D4A9DEECD),
  (208, 0x6B3F7D23B32A146AB5D51FBD3B44B15E52A38FC156C8E6525A8B59C3F8818C80),
  (209, 0x6153E1A49195AEFDF86489039DEAFA8F1362EEAC68A878615CF065720C393AD4),
  (210, 0x5C0DB169AE391EBE5100C698CEB12EC2BCE94E5EEBF35A7BF714907A6E4E13B),
  (211, 0x610D79519D12ABAF862CA9DF8216F3AC25D9E1F4E50416B9C8D76AC70EF829C8),
  (212, 0x67E071D40A056C44E640E58536B8D59F48FF30F0C46B6A2B5C260960A7F42E3E),
  (216, 0x56D9C95098B9DDC275CA43E940C6AAFACB38C886CDA65C44AD26B101698C66FF),
  (217, 0xAE3F0987CC288FF23CA233D5BA90B489CEEBBD340E40B2C8F71C77E892C53D59),
  (219, 0x5CEE4FE1A542962EA471997AA49148392E1F1A618335C2B7A4C0D77838D1D55A),
  (220, 0x94985E178E52B9B43C1687020166F449D7B9379AF95001323DDF73CC2296132A),
  (222, 0x744E13686B66572D7C69CF87FA46B4A1A9D0DDCD7529F17B1E60CB96AB6672B8),
  (223, 0x7369B14013077270DB159499DB5DB126BD08E7E87FFF252F35FC4E67E391DD76),
  (224, 0x70DF313FFC2D775FF0CBA295984E718C5D6E35AD4532CB33866C021870AC46D3),
  (226, 0xC435C9ABE4653727B70A7C3F7AF2E828D4B136381515505A66AC099D459EFE40),
  (228, 0xAF4C91C59C0E45C8D51AF8E3A159A952CADDC2637B03660234063AFE83C2581A),
  (232, 0x88851AAA5FEBE8E2689CE47F882247DB19093B09CBEA1897814533C37DC1AF93),
  (237, 0x9836D99F010EBDD1A52AE6269836CAC2E7CA80466791A37A49AF93CE48D6F0B5),
  (238, 0x91AB48DC2B3CA0F7EB6AC10B2DF1B9DB6FEE8E1552EB364773C484B614B060D4),
  (239, 0xA3E0F5943DFC3D726AC4B990566E2F6DEBEA806EDB9C425C7B2B2B5BA35F46F7),
  (243, 0xF1592B1B07EA1B70DA9551F43167FBC0EB941D5B772B4E8BD62C8780B89B880F),
  (244, 0x2A4A0119CF9EF9E605FDFED8A2481D3BF6AB17D358B0F256A1DC559F8D16318B),
  (245, 0x317D9DC51732DA691CF5BCC4EAE10175C57E5C4D9D5A682BE785A881AAF1FB60),
  (246, 0xDDD16789E40E176F5824DF41FA31F77C2314B44D337AFE321B1EFDDEC8E897AD),
  (248, 0x9C29DF1FE487A77ADEA82186F4FF29FFA3EB03CE9965BC2D01DCA97FFDEE6EDD),
  (249, 0xD8910C8B1838A4DEFE2CD7FFF1D5A973AFA8380B1189CDF93215C31BF36302FD),
  (252, 0xCEB67246FEEA985F4BEEFBA511A9210FB71EDECC6DE819E60F0F4B70E5C946D7),
  (253, 0x8922B0E74ADD48630753A2F1B905F9D52294F7A16A8EED84C7C8F4A3B2A5892A),
  (254, 0x49FA2AA8A905B01307204D3D16A6353E018F6F2742560A6A6539F95902D0591B),
  (255, 0x3035A5AA79D2DB2FAB26F377468E35D2362E10863F465FBB76980AB42274D6DD)
]

private def chain176 : List (ℕ × ℕ) := [
  (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8),
  (0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5, 0x1AE168FEA63DC339A3C58419466CEAEEF7F632653266D0E1236431A950CFE52A),
  (0xF9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9, 0x388F7B0F632DE8140FE337E62A37F3566500A99934C2231B6CB9FD7584B8E672),
  (0xE493DBF1C10D80F3581E4904930B1404CC6C13900EE0758474FA94ABE8C4CD13, 0x51ED993EA0D455B75642E2098EA51448D967AE33BFBDFE40CFE97BDC47739922),
  (0x2F8BDE4D1A07209355B4A7250A5C5128E88B84BDDC619AB7CBA8D569B240EFE4, 0xD8AC222636E5E3D6D4DBA9DDA6C9C426F788271BAB0D6840DCA87D3AA6AC62D6),
  (0xFFF97BD5755EEEA420453A14355235D382F6472F8568A18B2F057A1460297556, 0xAE12777AACFBB620F3BE96017F45C560DE80F0F6518FE4A03C870C36B075F297),
  (0x5CBDF0646E5DB4EAA398F365F2EA7A0E3D419B7E0330E39CE92BDDEDCAC4F9BC, 0x6AEBCA40BA255960A3178D6D861A54DBA813D0B813FDE7B5A5082628087264DA),
  (0x2F01E5E15CCA351DAFF3843FB70F3C2F0A1BDD05E5AF888A67784EF3E10A2A01, 0x5C4DA8A741539949293D082A132D13B4C2E213D6BA5B7617B5DA2CB76CBDE904),
  (0xACD484E2F0C7F65309AD178A9F559ABDE09796974C57E714C35F110DFC27CCBE, 0xCC338921B0A7D9FD64380971763B61E9ADD888A4375F8E0F05CC262AC64F9C37),
  (0xA0434D9E47F3C86235477C7B1AE6AE5D3442D49B1943C2B752A68E2A47E247C7, 0x893ABA425419BC27A3B6C7E693A24C696F794C2ED877A1593CBEE53B037368D7),
  (0x774AE7F858A9411E5EF4246B70C65AAC5649980BE5C17891BBEC17895DA008CB, 0xD984A032EB6B5E190243DD56D7B7B365372DB1E2DFF9D6A8301D74C9C953C61B),
  (0xD01115D548E7561B15C38F004D734633687CF4419620095BC5B0F47070AFE85A, 0xA9F34FFDC815E0D7A8B64537E17BD81579238C5DD9A86D526B051B13F4062327),
  (0xF28773C2D975288BC7D1D205C3748651B075FBC6610E58CDDEEDDF8F19405AA8, 0xAB0902E8D880A89758212EB65CDAF473A1A06DA521FA91F29B5CB52DB03ED81),
  (0x499FDF9E895E719CFD64E67F07D38E3226AA7B63678949E6E49B241A60E823E4, 0xCAC2F6C4B54E855190F044E4A7B3D464464279C27A3F95BCC65F40D403A13F5B),
  (0xD7924D4F7D43EA965A465AE3095FF41131E5946F3C85F79E44ADBCF8E27E080E, 0x581E2872A86C72A683842EC228CC6DEFEA40AF2BD896D3A5C504DC9FF6A26B58),
  (0xE60FCE93B59E9EC53011AABC21C23E97B2A31369B87A5AE9C44EE89E2A6DEC0A, 0xF7E3507399E595929DB99F34F57937101296891E44D23F0BE1F32CCE69616821),
  (0xDEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34, 0x4211AB0694635168E997B0EAD2A93DAECED1F4A04A95C0F6CFB199F69E56EB77),
  (0x5601570CB47F238D2B0286DB4A990FA0F3BA28D1A319F5E7CF55C2A2444DA7CC, 0xC136C1DC0CBEB930E9E298043589351D81D8E0BC736AE2A1F5192E5E8B061D58),
  (0x2B4EA0A797A443D293EF5CFF444F4979F06ACFEBD7E86D277475656138385B6C, 0x85E89BC037945D93B343083B5A1C86131A01F60C50269763B570C854E5C09B7A),
  (0x4CE119C96E2FA357200B559B2F7DD5A5F02D5290AFF74B03F3E471B273211C97, 0x12BA26DCB10EC1625DA61FA10A844C676162948271D96967450288EE9233DC3A),
  (0x352BBF4A4CDD12564F93FA332CE333301D9AD40271F8107181340AEF25BE59D5, 0x321EB4075348F534D59C18259DDA3E1F4A1B3B2E71B1039C67BD3D8BCF81998C),
  (0x421F5FC9A21065445C96FDB91C0C1E2F2431741C72713B4B99DDCB316F31E9FC, 0x2B90F16D11DABDB616F6DB7E225D1E14743034B37B223115DB20717AD1CD6781),
  (0x2FA2104D6B38D11B0230010559879124E42AB8DFEFF5FF29DC9CDADD4ECACC3F, 0x2DE1068295DD865B64569335BD5DD80181D70ECFC882648423BA76B532B7D67),
  (0xFE72C435413D33D48AC09C9161BA8B09683215439D62B7940502BDA8B202E6CE, 0x6851DE067FF24A68D3AB47E09D72998101DC88E36B4A9D22978ED2FBCF58C5BF),
  (0x9248279B09B4D68DAB21A9B066EDDA83263C3D84E09572E269CA0CD7F5453714, 0x73016F7BF234AADE5D1AA71BDEA2B1FF3FC0DE2A887912FFE54A32CE97CB3402),
  (0x6687CDB5B650D558F40CBDEFC8E40997C03FE1B2ABB840885E5CAD81710C4C8A, 0x3FD502B3111178B11A1FA873825C72000EF8E529F033F272B32E83B25C83AD64),
  (0xDAED4F2BE3A8BF278E70132FB0BEB7522F570E144BF615C07E996D443DEE8729, 0xA69DCE4A7D6C98E8D4A1ACA87EF8D7003F83C230F3AFA726AB40E52290BE1C55),
  (0x55EB67D7B7238A70A7FA6F64D5DC3C826B31536DA6EB344DC39A66F904F97968, 0x7D916A47B2B581400B1E718BF404258540973BCE1C95052DD0689F2F493BE3C8),
  (0xC44D12C7065D812E8ACF28D7CBB19F9011ECD9E9FDF281B0E6A3B5E87D22E7DB, 0x2119A460CE326CDC76C45926C982FDAC0E106E861EDF61C5A039063F0E0E6482),
  (0x6D2B085E9E382ED10B69FC311A03F8641CCFFF21574DE0927513A49D9A688A00, 0xACB82EB93309AD1CC739DDFA33604A83776238AA0BD5FF248DBAC47A17F388FB),
  (0x6A245BF6DC698504C89A20CFDED60853152B695336C28063B61C65CBD269E6B4, 0xE022CF42C2BD4A708B3F5126F16A24AD8B33BA48D0423B6EFD5E6348100D8A82),
  (0xD30199D74FB5A22D47B6E054E2F378CEDACFFCB89904A61D75D0DBD407143E65, 0x95038D9D0AE3D5C3B3D6DEC9E98380651F760CC364ED819605B3FF1F24106AB9),
  (0x1697FFA6FD9DE627C077E3D2FE541084CE13300B0BEC1146F95AE57F0D0BD6A5, 0xB9C398F186806F5D27561506E4557433A2CF15009E498AE7ADEE9D63D01B2396),
  (0x1BE68A5A028F2601D0E80D468C344BA331D611B96C358B6032E8B4DA0547FC11, 0xBEBC47511ADE7308B3CA6265F9400779C076329C75146BC6FF1822F5D1F30E79),
  (0x605BDB019981718B986D0F07E834CB0D9DEB8360FFB7F61DF982345EF27A7479, 0x2972D2DE4F8D20681A78D93EC96FE23C26BFAE84FB14DB43B01E1E9056B8C49),
  (0xE0392CFA338AAF2F0B56C563E3E5E67A5D5FEFE3388F85D90C899DA20F0198F9, 0x76D458642A2C93ADEE7A347A5E4681F9BB5B10F4BD8AA51EDFD6E3F50E7DA3AC),
  (0x62D14DAB4150BF497402FDC45A215E10DCB01C354959B10CFE31C7E9D87FF33D, 0x80FC06BD8CC5B01098088A1950EED0DB01AA132967AB472235F5642483B25EAF),
  (0xB699A30E6E184CDFA88AC16C7D80BFFD38E2E1FC705821EA69CD5FDF1691FFF7, 0xD505700C51D860CE5A096EE637EBED3BD9D7268126C76A16B745BC318A51AB04),
  (0x80C60AD0040F27DADE5B4B06C408E56B2C50E9F56B9B8B425E555C2F86308B6F, 0x1C38303F1CC5C30F26E66BAD7FE72F70A65EED4CBE7024EB1AA01F56430BD57A),
  (0x91DE2F6BB67B11139F0E21203041BF080EACF59A33D99CD9F1929141BB0B4D0B, 0xEB9EF6C031EED31DE34E7A1009F8725155B03158202A9D3E9A9A2E83124A7899),
  (0x7A9375AD6167AD54AA74C6348CC54D344CC5DC9487D847049D5EABB0FA03C8FB, 0xD0E3FA9ECA8726909559E0D79269046BDC59EA10C70CE2B02D499EC224DC7F7),
  (0xFE8D1EB1BCB3432B1DB5833FF5F2226D9CB5E65CEE430558C18ED3A3C86CE1AF, 0x7B158F244CD0DE2134AC7C1D371CFFBFAE4DB40801A2572E531C573CDA9B5B4),
  (0xD528ECD9B696B54C907A9ED045447A79BB408EC39B68DF504BB51F459BC3FFC9, 0xEECF41253136E5F99966F21881FD656EBC4345405C520DBC063465B521409933),
  (0x5D045857332D5B9E541514731622AF8D60C180165D971A61E06B70A9B3834765, 0xDB2BA972802D45FD2DECBAB8D098A8C2A1D1F34761C6CF261879A7CABF06FB68),
  (0x49370A4B5F43412EA25F514E8ECDAD05266115E4A7ECB1387231808F8B45963, 0x758F3F41AFD6ED428B3081B0512FD62A54C3F3AFBB5B6764B653052A12949C9A),
  (0xF8B0B03D44112259F903B3D100E3950D980FDDE9C7E85701C16BAEDC90235717, 0xBD8E9DC301D9ADC96BE1883B362F123BD0A986928AC79972517AB5C246242203),
  (0x77F230936EE88CBBD73DF930D64702EF881D811E0E1498E2F1C13EB1FC345D74, 0x958EF42A7886B6400A08266E9BA1B37896C95330D97077CBBE8EB3C7671C60D6),
  (0x6ECA335D9645307DB441656EF4E65B4BFC579B27452BEBC19BD870AA1118E5C3, 0xD50123B57A7A0710592F579074B875A03A496A3A3BF8EC34498A2F7805A08668),
  (0xF2DAC991CC4CE4B9EA44887E5C7C0BCE58C80074AB9D4DBAEB28531B7739F530, 0xE0DEDC9B3B2F8DAD4DA1F32DEC2531DF9EB5FBEB0598E4FD1A117DBA703A3C37),
  (0x29757774CC6F3BE1D5F1774AEFA8F02E50BC64404230E7A67E8FDE79BD559A9A, 0xC39D07337DDC9268A0EBA45A7A41876D151B423EAC4033B550BD28C17C470134),
  (0x463B3D9F662621FB1B4BE8FBBE2520125A216CDFC9DAE3DEBCBA4850C690D45B, 0x5ED430D78C296C3543114306DD8622D7C622E27C970A1DE31CB377B01AF7307E),
  (0x2B22EFDA32491A9E0294339CA3DA761F7D36CFC8814C1B29CA731921025FF695, 0x7ED520327080A9FA4C16662FC134FADCC7048846D46ADE0030B83FD19ADC87CD),
  (0xF16F804244E46E2A09232D4AFF3B59976B98FAC14328A2D1A32496B49998F247, 0xCEDABD9B82203F7E13D206FCDF4E33D92A6C53C26E5CCE26D6579962C4E31DF6),
  (0x4FDCB8FA639CEE441C8331FD47A2E5FF3447BE24500CA7A5249971067C1D506B, 0x25A5208B674BFD4CAE4D91EB555010AA422CC82409D5079690F3743D00FDAEFB),
  (0xCAF754272DC84563B0352B7A14311AF55D245315ACE27C65369E15F7151D41D1, 0xCB474660EF35F5F2A41B643FA5E460575F4FA9B7962232A5C32F908318A04476),
  (0xBCE74DE6D5F98DC027740C2BBFF05B6AAFE5FD8D103F827E48894A2BD3460117, 0x5BEA1FA17A41B115525A3E7DBF0D8D5A4F7CE5C6FC73A6F4F216512417C9F6B4),
  (0x2600CA4B282CB986F85D0F1709979D8B44A09C07CB86D7C124497BC86F082120, 0x4119B88753C15BD6A693B03FCDDBB45D5AC6BE74AB5F0EF44B0BE9475A7E4B40),
  (0x45562F033698FACA1540CBC9BF962CF4764C1EF4094EE4B6742B761C49B46D3B, 0x9403D11A2B419EDAACF931BFBD9C32A264558508362BC5FC99025EC62B034E02),
  (0x7635CA72D7E8432C338EC53CD12220BC01C48685E24F7DC8C602A7746998E435, 0x91B649609489D613D1D5E590F78E6D74ECFC061D57048BAD9E76F302C5B9C61),
  (0x1257E93A78A5B7D8FE0CF28FF1D8822350C778AC8A30E57D2ACFC4D5FB8C192, 0x1124EC11C77D356E042DAD154E1116EDA7CC69244F295166B54E3D341904A1A7),
  (0x754E3239F325570CDBBF4A87DEEE8A66B7F2B33479D468FBC1A50743BF56CC18, 0x673FB86E5BDA30FB3CD0ED304EA49A023EE33D0197A695D0C5D98093C536683),
  (0x108443B948D1553584A271333F7FBD043C4D66A91706EDECBF07F6894C04F299, 0x4E7B5DABA34FBCF9F055520D4DB8C49FD60282D32ADFCA555B04403DB9581A9F),
  (0xE3E6BD1071A1E96AFF57859C82D570F0330800661D1C952F9FE2694691D9B9E8, 0x59C9E0BBA394E76F40C0AA58379A3CB6A5A2283993E90C4167002AF4920E37F5),
  (0xBF23C1542D16EAB70B1051EAF832823CFC4C6F1DCDBAFD81E37918E6F874EF8B, 0x5CB3866FC33003737AD928A0BA5392E4C522FC54811E2F784DC37EFE66831D9F),
  (0x186B483D056A033826AE73D88F732985C4CCB1F32BA35F4B4CC47FDCF04AA6EB, 0x3B952D32C67CF77E2E17446E204180AB21FB8090895138B4A4A797F86E80888B),
  (0x79264C4B4BFCD7FE3A7B7B92B6C439F3A5B3ABCD29189BF7B54D781FF03D722, 0x6F6F0E0784EADA9F92999EE9C438D47EAA2C8068F1845197E3071C74B063C5E1),
  (0xDF9D70A6B9876CE544C98561F4BE4F725442E6D2B737D9C91A8321724CE0963F, 0x55EB2DAFD84D6CCD5F862B785DC39D4AB157222720EF9DA217B8C45CF2BA2417),
  (0x70E6B44A2AC6083AB673BACB5CB7CA554B795B416E702C1C980BB7B87C78B8E9, 0x49BA3203048E06D84173867AB5324BE40A0D0E6436DA16754FF98B2AAE170CF8),
  (0x5EDD5CC23C51E87A497CA815D5DCE0F8AB52554F849ED8995DE64C5F34CE7143, 0xEFAE9C8DBC14130661E8CEC030C89AD0C13C66C0D17A2905CDC706AB7399A868),
  (0xC00BE8830995D1E44F1420DD3B90D3441FB66F6861C84A35F959C495A3BE5440, 0xECF9665E6EBA45720DE652A340600C7356EFE24D228BFE6EA2043E7791C51BB7),
  (0x290798C2B6476830DA12FE02287E9E777AA3FBA1C355B17A722D362F84614FBA, 0xE38DA76DCD440621988D00BCF79AF25D5B29C094DB2A23146D003AFD41943E7A),
  (0xA8F2C94E19D9D829ECB4B17F84F42D8C1E988D693DF4A1FB659032865FF5154C, 0x3F1D72D253A01DFC462E21F336A8971DFAD3DA15D691EFA4F9DDC14E86BE1EBF),
  (0xAF3C423A95D9F5B3054754EFA150AC39CD29552FE360257362DFDECEF4053B45, 0xF98A3FD831EB2B749A93B0E6F35CFB40C8CD5AA667A15581BC2FEDED498FD9C6),
  (0x2773840FCF4E9E459C052CEBBFBB7E9DFD6B072C4FBB8D476E37B93C5C478840, 0xCC26479830E1037074EAA876AA416CF59AFD48BBC2A2CFB49D3A95324E543C49),
  (0x766DBB24D134E745CCCAA28C99BF274906BB66B26DCF98DF8D2FED50D884249A, 0x744B1152EACBE5E38DCC887980DA38B897584A65FA06CEDD2C924F97CBAC5996),
  (0x96516A8F65774275278D0D7420A88DF0AC44BD64C7BAE07C3FE397C5B3300B23, 0xBDACD9A05FB9FB73108C0A99D567FBA9B2F75AB36207E1557F6BF255F1337FF0),
  (0x59DBF46F8C94759BA21277C33784F41645F7B44F6C596A58CE92E666191ABE3E, 0xC534AD44175FBC300F4EA6CE648309A042CE739A7919798CD85E216C4A307F6E),
  (0x2DDF7BBCFE114E807EFE354DB9F95FE70E7E555BD9114950BB3D3D987058C8AE, 0xEC93E49C88FC85652E754603B426BC0D90F3408491C470B4EB13F199399F4EC9),
  (0xF13ADA95103C4537305E691E74E9A4A8DD647E711A95E73CB62DC6018CFD87B8, 0xE13817B44EE14DE663BF4BC808341F326949E21A6A75C2570778419BDAF5733D),
  (0xE9623BBEF1BF90EC0D7C744ED34659F010E6E638637161270ECD31E14F87F62E, 0x38A9743B4BC299E9E0FE953A8EDAA929FE6043C9DD68844E53013EAFA44EE737),
  (0x7754B4FA0E8ACED06D4167A2C59CCA4CDA1869C06EBADFB6488550015A88522C, 0x30E93E864E669D82224B967C3020B8FA8D1E4E350B6CBCC537A48B57841163A2),
  (0xE35BC6BB1B05B2130A37C28E771C6CB4BE89B397B454C8B59E594FECC13B59DF, 0x21868874CC2CB5A79C4D07D56A198DEC358EB4E66A331B76C128B757CDD92ACB),
  (0x948DCADF5990E048AA3874D46ABEF9D701858F95DE8041D2A6828C99E2262519, 0xE491A42537F6E597D5D28A3224B1BC25DF9154EFBD2EF1D2CBBA2CAE5347D57E),
  (0x87C01E27D84DA2DBD3330A7F05A58614A1ECDBABDCFCCD39E5626BAAF6812379, 0x90E9991A7304206A64EF68644823BE8A420E76859E59E54E0E5EC95EE2A1ECEE),
  (0x7962414450C76C1689C7B48F8202EC37FB224CF5AC0BFA1570328A8A3D7C77AB, 0x100B610EC4FFB4760D5C1FC133EF6F6B12507A051F04AC5760AFA5B29DB83437),
  (0x497C83C39C76E56D070FB906BCED44099DE2D0E222575F22E4749682DE46EEAC, 0x9807DA341A297EE84653A557449FF8B27AE69493FDA866F8A7ED795B923B9722),
  (0x3514087834964B54B15B160644D915485A16977225B8847BB0DD085137EC47CA, 0xEF0AFBB2056205448E1652C48E8127FC6039E77C15C2378B7E7D15A0DE293311),
  (0xA8AF384E794930E63D81D3E1EF66CDAB16D1CFDA1B054DA5F7086353A80C44FE, 0xA24D6D07EDE1CEDECB32648C493AF7DEAF9915F0377906F1E3AB823D6581CC28),
  (0xD3CC30AD6B483E4BC79CE2C9DD8BC54993E947EB8DF787B442943D3F7B527EAF, 0x8B378A22D827278D89C5E9BE8F9508AE3C2AD46290358630AFB34DB04EEDE0A4),
  (0xEB49FD9F510469F4FE540E4B0664410F216CBBC90D97AED62AF2E606110CC919, 0x6E638DF7A9105BBC34DB14F93706891D5D6406CBFCD76E174C481324A6C8912B),
  (0x1624D84780732860CE1C78FCBFEFE08B2B29823DB913F6493975BA0FF4847610, 0x68651CF9B6DA903E0914448C6CD9D4CA896878F5282BE4C8CC06E2A404078575),
  (0xDE1D35CBC6308CC5B435DB84A21605A7D3A6172D6511C68BF6639D49C8704818, 0xD03CE0B8EF7AA8AA2AAF43C6B4E4EBF1823AC662E052FA2775D5E1F0201F1DED),
  (0x733CE80DA955A8A26902C95633E62A985192474B5AF207DA6DF7B4FD5FC61CD4, 0xF5435A2BD2BADF7D485A4D8B8DB9FCCE3E1EF8E0201E4578C54673BC1DC5EA1D),
  (0x84DF2E6E5E84CDFF24120CA18648961AC134BCD7D6F35919BF6DCD5710E682F2, 0x1D1D201C7C29525CC5339C7D978E3B748935E6D57F30002A79B16D545167625E),
  (0x15D9441254945064CF1A1C33BBD3B49F8966C5092171E699EF258DFAB81C045C, 0xD56EB30B69463E7234F5137B73B84177434800BACEBFC685FC37BBE9EFE4070D),
  (0x3F0E80E574456D8F8FA64E044B2EB72EA22EB53FE1EFE3A443933ACA7F8CB0E3, 0xCB66D7D7296CBC91E90B9C08485D01B39501253AA65B53A4CB0289E2EA5F404F),
  (0xA1D0FCF2EC9DE675B612136E5CE70D271C21417C9D2B8AAAAC138599D0717940, 0xEDD77F50BCB5A3CAB2E90737309667F2641462A54070F3D519212D39C197A629),
  (0x4752F8548620831139BF1C39D65F194D191110FD2E9122ABD637AB63EF91E5B4, 0xC80F1D852659B4186EC19E9CE26AE4BDB6F36B14FBF54AD1654F3EE5C9E6C1C2),
  (0xE22FBE15C0AF8CCC5780C0735F84DBE9A790BADEE8245C06C7CA37331CB36980, 0xA855BABAD5CD60C88B430A69F53A1A7A38289154964799BE43D06D77D31DA06),
  (0xED3BACE23C5E17652E174C835FB72BF53EE306B3406A26890221B4CEF7500F88, 0xE57A6F571288CCFFDCDA5E8A7A1F87BF97BD17BE084895D0FCE17AD5E335286E),
  (0x311091DD9860E8E20EE13473C1155F5F69635E394704EAA74009452246CFA9B3, 0x66DB656F87D1F04FFFD1F04788C06830871EC5A64FEEE685BD80F0B1286D8374),
  (0x3049F7FFC71D744BD9BED6F42DC6A28974E3A1B9D30671F800E5D46389103C7E, 0xFAE7BC16185FC1A67F86709D01D2B66EDFEFDEFD1262BCA4C7032F99470BEF44),
  (0x34C1FD04D301BE89B31C0442D3E6AC24883928B45A9340781867D4232EC2DBDF, 0x9414685E97B1B5954BD46F730174136D57F1CEEB487443DC5321857BA73ABEE),
  (0x1880C9AD32FBB07E1FB52A688D9D6FE6DB0DF90ECD4C9483203F636EE00926DC, 0xA20C096CF36367BF0B7F1C9750E28AFE99AC0B24E3A90C270E6DB815548473CC),
  (0xF219EA5D6B54701C1C14DE5B557EB42A8D13F3ABBCD08AFFCC2A5E6B049B8D63, 0x4CB95957E83D40B0F73AF4544CCCF6B1F4B08D3C07B27FB8D8C2962A400766D1),
  (0x1FC757D383E4250772310DB34C1E79F3888043B17BCBE91490C7F04F8ACCB725, 0xB4D0E7EF521C1C819297FF08E74DF0BD9A859739BEA9B37E2F80FD5DC15E76BD),
  (0xD7B8740F74A8FBAAB1F683DB8F45DE26543A5490BCA627087236912469A0B448, 0xFA77968128D9C92EE1010F337AD4717EFF15DB5ED3C049B3411E0315EAA4593B),
  (0x7E660BEDA020E9CC20391CEF85374576853B0F22B8925D5D81C5845BB834C21E, 0x2D114A5EDB320CC9806527D1DAF1BBB96A8FEDC6F9E8EAD421EAEF2C7208E409),
  (0x32D31C222F8F6F0EF86F7C98D3A3335EAD5BCD32ABDD94289FE4D3091AA824BF, 0x5F3032F5892156E39CCD3D7915B9E1DA2E6DAC9E6F26E961118D14B8462E1661),
  (0x3BB9AEC1F1EB9EC7FA735FC4FCD0AB7C7B00F024A9728087F745DDAA42583D11, 0x9AE0247B2342180C6AF5B9DD4A6600D7CD14D9DD764D472621EE1BAEF2BB04CD),
  (0x7461F371914AB32671045A155D9831EA8793D77CD59592C4340F86CBC18347B5, 0x8EC0BA238B96BEC0CBDDDCAE0AA442542EEE1FF50C986EA6B39847B3CC092FF6),
  (0xBC82DD73E5161DBA0884A36F2080D682FFC274BF62FCA8F9EB0AADF82A8D733C, 0xE5F28C3A044B1CAC54A9B4BF719F02DFAE93A0BAE73897301E786104F47797F0),
  (0xEE079ADB1DF1860074356A25AA38206A6D716B2C3E67453D287698BAD7B2B2D6, 0x8DC2412AAFE3BE5C4C5F37E0ECC5F9F6A446989AF04C4E25EBAAC479EC1C8C1E),
  (0xB74F0C165B4A943593CC339096D66AD588D6B130B16695E5BD95EC557A93EAB5, 0x646FA5B5FCDAD2D3BC306C9B6C15494A90AB454E65E5EC9E3B98E9611F5DC208),
  (0x16EC93E447EC83F0467B18302EE620F7E65DE331874C9DC72BFD8616BA9DA6B5, 0x5E4631150E62FB40D0E8C2A7CA5804A39D58186A50E497139626778E25B0674D),
  (0xFC6040FE245682CDF81EEE193A3AF355EF6CC374CE1438469306FE7F8957F489, 0x28312A55765D0435F656A354B9C92684ED8BD517407373FD5D4E075E32808785),
  (0xEAA5F980C245F6F038978290AFA70B6BD8855897F98B6AA485B96065D537BD99, 0xF65F5D3E292C2E0819A528391C994624D784869D7E6EA67FB18041024EDC07DC),
  (0xA7C0EA7395D8785253DE84833CCFFDB31DC81F9C32BB84A53EC1775D0FADAE00, 0xA26BECC5EA1819D33F876FF45961A83C19E16B89CE982871F58513F8FB152BCE),
  (0x78C9407544AC132692EE1910A02439958AE04877151342EA96C4B6B35A49F51, 0xF3E0319169EB9B85D5404795539A5E68FA1FBD583C064D2462B675F194A3DDB4),
  (0xDD5BA67CFB807824BD3FF25E9D1667FA89E7020E8E0BECB79CAA00F574ADC826, 0xD6B837116FA89FA1D0D6E193AAAF5A5642425D84290545F294A0753A915B644C),
  (0x494F4BE219A1A77016DCD838431AEA0001CDC8AE7A6FC688726578D9702857A5, 0x42242A969283A5F339BA7F075E36BA2AF925CE30D767ED6E55F4B031880D562C),
  (0x139AE46A1133F1F9D23F25EFBA0F6DD87BF7DDAF568A5FB9E0A3BFDA73176237, 0x995E555C8AABD263FD238833A12188B8A5FFBEB480BA0E3E6EC481A8991472),
  (0xA598A8030DA6D86C6BC7F2F5144EA549D28211EA58FAA70EBF4C1E665C1FE9B5, 0x204B5D6F84822C307E4B4A7140737AEC23FC63B65B35F86A10026DBD2D864E6B),
  (0xF90B89D53BDC724A685BB8C12419BBF5B8FFEA50EC08422A9A7B09B1029471E3, 0x672BD987C7E383BA1AAA132D75F7515F1A652CB086EE45D57048C13FEB4785F6),
  (0xC41916365ABB2B5D09192F5F2DBEAFEC208F020F12570A184DBADC3E58595997, 0x4F14351D0087EFA49D245B328984989D5CAF9450F34BFC0ED16E96B58FA9913),
  (0x6DF7B5A7A126A6112E1E0BA01AD1A0F89F055DD3C1C7E5336938AD32C494B319, 0x9E2599B420982535B290CF45325AF0B4A81EFA6B414A583EEB09520A981FDF32),
  (0x841D6063A586FA475A724604DA03BC5B92A2E0D2E0A36ACFE4C73A5514742881, 0x73867F59C0659E81904F9A1C7543698E62562D6744C169CE7A36DE01A8D6154),
  (0x34FF3BE4033F7A06696C3D09F7D1671CBCF55CD700535655647077456769A24E, 0x5D9D11623A236C553F6619D89832098C55DF16C3E8F8B6818491067A73CC2F1A),
  (0x5E95BB399A6971D376026947F89BDE2F282B33810928BE4DED112AC4D70E20D5, 0x39F23F366809085BEEBFC71181313775A99C9AED7D8BA38B161384C746012865),
  (0x9DDA94404337DB1474E67F1D7052F398A0E70ED205C5E94D6E731B06C6F51CD8, 0x65A58128F755AFAE6FAE38ED6D2EC4306A0A11FDD22B0D7D5FA49229D31669),
  (0x36E4641A53948FD476C39F8A99FD974E5EC07564B5315D8BF99471BCA0EF2F66, 0xD2424B1B1ABE4EB8164227B085C9AA9456EA13493FD563E06FD51CF5694C78FC),
  (0x8A93046D22897B40361BCD154301FF4B7ED3C170C45E44D445D2AE2AE38947D7, 0xB227F7D021263C6F29CA19B9110C315B43DDF472FBB16491E9002DCCB1AF50CE),
  (0x336581EA7BFBBB290C191A2F507A41CF5643842170E914FAEAB27C2C579F726, 0xEAD12168595FE1BE99252129B6E56B3391F7AB1410CD1E0EF3DCDCABD2FDA224),
  (0xD5F66020BDD383A875E8B46DC5A91925F17D3F1F5EEAFB4E2B1F39BEC59B9618, 0x8F8C3EEC190DF3D111263A75D9328A1C879B9AB8E9B75D4A17C5DE9E6F3AA216),
  (0x8AB89816DADFD6B6A1F2634FCF00EC8403781025ED6890C4849742706BD43EDE, 0x6FDCEF09F2F6D0A044E654AEF624136F503D459C3E89845858A47A9129CDD24E),
  (0xF25F6E271E231DFD5F5F8D2AAF30FC6DAFE835FECA1575E93F667F69D0D97018, 0xBAB2192B75324599D2946AF2A8737BB68BE2FF17F252CEBD369EE69A35B4AF25),
  (0x1E33F1A746C9C5778133344D9299FCAA20B0938E8ACFF2544BB40284B8C5FB94, 0x60660257DD11B3AA9C8ED618D24EDFF2306D320F1D03010E33A7D2057F3B3B6),
  (0xF1DD626B97220199541A803535B09DC6F0328BC6EDA337B5EA937913CCF1095, 0xF46BFB389FDB7CE44286AE3F103A2074E17549340A46831AFEB77705FC25F516),
  (0x85B7C1DCB3CEC1B7EE7F30DED79DD20A0ED1F4CC18CBCFCFA410361FD8F08F31, 0x3D98A9CDD026DD43F39048F25A8847F4FCAFAD1895D7A633C6FED3C35E999511),
  (0x9358BF4E626CE79A888C0A54CE408B48FA4ACB89CD7D9487B92D2F1129289FA9, 0x5AF11032704E83D057337B85CCACBB62B34905A2087E6A255530A39D2E8D7639),
  (0x29DF9FBD8D9E46509275F4B125D6D45D7FBE9A3B878A7AF872A2800661AC5F51, 0xB4C4FE99C775A606E2D8862179139FFDA61DC861C019E55CD2876EB2A27D84B),
  (0xEF68A2C7AD33241D6ADC31B4E7830036B5E571AF914FE014C9F81B66FF472ADB, 0x202632E371066766E8842C4BFD67C46C2ABE221A176D0E2E786EF55EBE29887E),
  (0xA0B1CAE06B0A847A3FEA6E671AAF8ADFDFE58CA2F768105C8082B2E449FCE252, 0xAE434102EDDE0958EC4B19D917A6A28E6B72DA1834AFF0E650F049503A296CF2),
  (0x8E3D1248C7657211D20291CE1798F490743F1BC852858E32D7EFE2315FBC7671, 0x99A48E10ECFCB81F64480E19393E90EB9352BAAA63E144A7EF1DC6418717DEC),
  (0x4E8CEAFB9B3E9A136DC7FF67E840295B499DFB3B2133E4BA113F2E4C0E121E5, 0xCF2174118C8B6D7A4B48F6D534CE5C79422C086A63460502B827CE62A326683C),
  (0x7B732AF34077F33108A0E679D9EEA6A81CF5E707C8F3050D5DFB298429952152, 0x17C4D13C535BE360B92FD08559EE2A713E0012F6AF5C01DF8F163904BAD1C7CF),
  (0xD24A44E047E19B6F5AFB81C7CA2F69080A5076689A010919F42725C2B789A33B, 0x6FB8D5591B466F8FC63DB50F1C0F1C69013F996887B8244D2CDEC417AFEA8FA3),
  (0xECC99B0CF89EF1412718197EF17ED0876F02C24FBB10AE46DF051B79DA14B6C3, 0x4ABCDD05201E8BD598A5284FC790673E7C5F702206DC0E86D5C41A70C1E9FDB),
  (0xEA01606A7A6C9CDD249FDFCFACB99584001EDD28ABBAB77B5104E98E8E3B35D4, 0x322AF4908C7312B0CFBFE369F7A7B3CDB7D4494BC2823700CFD652188A3EA98D),
  (0x1F6014569D1203AE0C128AC00A41097609B16386BDE7F857B908EA95E5EEBBEF, 0x82B83F8D79EC4B865A75A2A70908F483AFE9F96231D1D1C291475348AC0DCE51),
  (0xAF8ADDBF2B661C8A6C6328655EB96651252007D8C5EA31BE4AD196DE8CE2131F, 0x6749E67C029B85F52A034EAFD096836B2520818680E26AC8F3DFBCDB71749700),
  (0xE19D8D416B28EEEFB603B7D5153773222F127B76FF24D7B8419EB6997DEE8D17, 0xA54B0056FBEB471B0FC534D42AECC4590E2268C7D1679757266E2D163FC83D99),
  (0xE3AE1974566CA06CC516D47E0FB165A674A3DABCFCA15E722F0E3450F45889, 0x2AEABE7E4531510116217F07BF4D07300DE97E4874F81F533420A72EEB0BD6A4),
  (0x9EA5C218B98CC990BF7257C3B588E75B4A03A9C0107E1D638E7B0A261F997190, 0xA049B1F4EEFC6732E74E6B0C79B537759FABF3E9A060BD70BD249EEB28A2FEA2),
  (0x591EE355313D99721CF6993FFED1E3E301993FF3ED258802075EA8CED397E246, 0xB0EA558A113C30BEA60FC4775460C7901FF0B053D25CA2BDEEE98F1A4BE5D196),
  (0xA8BE67D40815919C5F13C7CC84C166D55E603EB6750077ACD7A17C18F15A3699, 0x6DB068BBF5499243189B5D017F8FDB76BAB1D00DB0DBC03A65A2B31F88196C47),
  (0x11396D55FDA54C49F19AA97318D8DA61FA8584E47B084945077CF03255B52984, 0x998C74A8CD45AC01289D5833A7BEB4744FF536B01B257BE4C5767BEA93EA57A4),
  (0x915050C28C39EBFD36ECBE198E90FE71A53573822A6E94B30F734AFB0A29F390, 0x51559BE325B4D6D6DE8682090B6EC09887A558DADAE0C580C121316A8DED4293),
  (0x3C5D2A1BA39C5A1790000738C9E0C40B8DCDFD5468754B6405540157E017AA7A, 0xB2284279995A34E2F9D4DE7396FC18B80F9B8B9FDD270F6661F79CA4C81BD257),
  (0x308913A27A52D9222BC776838F73F576A4D047122A9B184B05EC32AD51B03F6C, 0xF4A5B09543FEBE5F91E3531F66C0375DA8333FEA82BD1F1260AB5EFCE8FE4C67),
  (0xCC8704B8A60A0DEFA3A99A7299F2E9C3FBC395AFB04AC078425EF8A1793CC030, 0xBDD46039FEED17881D1E0862DB347F8CF395B74FC4BCDC4E940B74E3AC1F1B13),
  (0xFBAF4EB5BDF8FE9397A3B8BC51BFA27183FF4AC34A966EB822109700780A7943, 0x36E7FF517AD79FAB6571DE2ED92BCC048209F6506FE4C0FF52C0BB205D654A9D),
  (0xC533E4F7EA8555AACD9777AC5CAD29B97DD4DEFCCC53EE7EA204119B2889B197, 0x6F0A256BC5EFDF429A2FB6242F1A43A2D9B925BB4A4B3A26BB8E0F45EB596096),
  (0xF62885CE55FF7BE291DD96717159E106B77BEEB53920DB82A218A7BDA715E7BA, 0x74EB8317416FE8FD656DF2F95983CFF252BFE6A7B0DEAB607EB8538D1DA95407),
  (0xC14F8F2CCB27D6F109F6D08D03CC96A69BA8C34EEC07BBCF566D48E33DA6593, 0xC359D6923BB398F7FD4473E16FE1C28475B740DD098075E6C0E8649113DC3A38),
  (0xA5822BD06C673E21B41F30C4EFD7C49109F00C12CDC12C5156835FE50C9D3205, 0xA3BCD62645CEBA65487708EBEB652D9F19B58FA4588CB4F5B35F4EDA136D08A8),
  (0xA6CBC3046BC6A450BAC24789FA17115A4C9739ED75F8F21CE441F72E0B90E6EF, 0x21AE7F4680E889BB130619E2C0F95A360CEB573C70603139862AFD617FA9B9F),
  (0x328BA6C70C404497A663505914704A7B695331569D729745BAA1F1CDCBF2D359, 0xC8ECC2845917B7FFA518BDC4C4E812E4287D8F897B2B1B474A6EFE1A786FCE55),
  (0x347D6D9A02C48927EBFB86C1359B1CAF130A3C0267D11CE6344B39F99D43CC38, 0x60EA7F61A353524D1C987F6ECEC92F086D565AB687870CB12689FF1E31C74448),
  (0xF9502D540CA7D5AB09EA89E83889FA4BCD0B27F7EEC5752F4FA07B1B19160F3B, 0xA10CE6DB4859D825C4BA2FBD12803A7BB6822F65E0A7A93B6B71DF5B05C81AE8),
  (0xDA6545D2181DB8D983F7DCB375EF5866D47C67B1BF31C8CF855EF7437B72656A, 0x49B96715AB6878A79E78F07CE5680C5D6673051B4935BD897FEA824B77DC208A),
  (0xC4F942EA2B52A8CEF06E95D0665A4073D9C41961F668FDB68464AB4070AB2B7A, 0xC6BD3CDF50B11F9399A77F7FEABE8213ECBDE264616C3F613592FC86703DAD66),
  (0xC40747CC9D012CB1A13B8148309C6DE7EC25D6945D657146B9D5994B8FEB1111, 0x5CA560753BE2A12FC6DE6CAF2CB489565DB936156B9514E1BB5E83037E0FA2D4),
  (0x69317694D15B16C548FC20EC98691ED6838230A85B762E92FA4F1BC1DA40F082, 0xE39A66553AC9F9D63F5624422BBC0ABCD61A7EC68024807A4DEF01604ED38E14),
  (0x4E42C8EC82C99798CCF3A610BE870E78338C7F713348BD34C8203EF4037F3502, 0x7571D74EE5E0FB92A7A8B33A07783341A5492144CC54BCC40A94473693606437),
  (0x78A891AA2234A498896A193ED088A2B68FCAE82788F506A0F3287432BEB31DB2, 0x6912A35BEB5035CBFCF5F25527302DF654379BCDD800B82D3069D623B9FA4343)
]

private def posBasis257 : List (ℕ × ℕ × ℕ) := [
  (1, 1, 0xBCACE2E99DA01887AB0102B696902325872844067F15E98DA7BBA04400B88FCB),
  (1, 2, 0xC994B69768832BCBFF5E9AB39AE8D1D3763BBF1E531BED98FE51DE5EE84F50FB),
  (2, 0, 0xC6047F9441ED7D6D3045406E95C07CD85C778E4B8CEF3CA7ABAC09B95C709EE5),
  (2, 1, 0xC360A6D0B34CE6DF4135EE7D59F87B33D2FAD8CCE43837EF3E995B6ED89250E1),
  (3, 1, 0xDF6EDF03731F9B4B8DCD8DCF2A28FA2F8AF1E022C6DC8E1CF7F0728C77206B2F),
  (3, 2, 0x276096FAFA87A1A428FE22AADD39B3A6BFDC5797B5B3D832820D9C5DCBFF5636),
  (4, 0, 0xE493DBF1C10D80F3581E4904930B1404CC6C13900EE0758474FA94ABE8C4CD13),
  (4, 2, 0xFFF491EF31BA56054B9BBC02B3E6B9AFC247BBBA45D719542F27101EDC0ACA4B),
  (6, 1, 0xE63BCDD9AA535FC65E3AA731E3E8BED786649D3E56A15A6847AAF28078F38045),
  (7, 1, 0x13F26E754BEA0B77A4FEC4D1C095C06E0D3B20E20FAF7AAA3BC4686E4E53BC94),
  (7, 2, 0x8F4FA12645B83F9DB76847C84C7FC583B583439FED1FA1B8DB0FB9A2E6E745DF),
  (8, 0, 0x2F01E5E15CCA351DAFF3843FB70F3C2F0A1BDD05E5AF888A67784EF3E10A2A01),
  (8, 1, 0x47AB650342D401A7AA77840F29E24892B4FF77152425765703E947742446CC73),
  (9, 0, 0xACD484E2F0C7F65309AD178A9F559ABDE09796974C57E714C35F110DFC27CCBE),
  (10, 1, 0x26CE269BF7A397B1A136EBB246813990C1938D8E083762E4BDB3E957741AFE29),
  (11, 0, 0x774AE7F858A9411E5EF4246B70C65AAC5649980BE5C17891BBEC17895DA008CB),
  (11, 1, 0x51F4D3D1171DAC1D8D897C41BEBF1A2679859BB70B5FF620C5FF4334BB209CE7),
  (11, 2, 0x36C04436903912C413825F52D07A8B2D3030CC3D0EDE914D7E14A540E73F567D),
  (12, 1, 0x88591BFD953AAC41AC1548422EAC82ADF9482837C95353554A3EB52C042295E5),
  (13, 0, 0xF28773C2D975288BC7D1D205C3748651B075FBC6610E58CDDEEDDF8F19405AA8),
  (14, 2, 0x3B4DCE49FE9189D8ED5228A47068FE49814F2DF670B18C230CFA23F67E7723F3),
  (15, 1, 0x805F1105F5F9454A0E1B4825512B694805CC3BC9C1C0A6393AC0A40C71B1B3B4),
  (15, 2, 0xA80EA1AA8CC2D01F979E5CF7A574A2A6C84E2FC701B9622880919EF8ABD03C9C),
  (16, 1, 0x607E770FA13D013B1B917CDF15574EED7C60C2693B0E9D061D7FBAF3A64DC849),
  (17, 0, 0xDEFDEA4CDB677750A420FEE807EACF21EB9898AE79B9768766E4FAA04A2D4A34),
  (17, 1, 0xC2E95843A1F110E2DD08754CC89868675CD58547A6754102C640B26AF6433CC9),
  (17, 2, 0x5E18BD6F82A777CC7ED68BCB2F7CC876B791E209DFD14875D2DA52F2BF8F7161),
  (18, 0, 0x5601570CB47F238D2B0286DB4A990FA0F3BA28D1A319F5E7CF55C2A2444DA7CC),
  (18, 2, 0x6B79F471352D809B1408DD38B2BEB1C3A46995E748F7A5E043A3FDF751EDDD19),
  (19, 1, 0x54F51A8F5A6BB0F63272082DBFC45CC557BAFB25D78EEB1C5D2EB9142ED76769),
  (19, 2, 0x7FBC44C90DF00B37399E9AD2FBEC59C0B7DA34EE5088A7BC2E5BE18998F0395A),
  (20, 0, 0x4CE119C96E2FA357200B559B2F7DD5A5F02D5290AFF74B03F3E471B273211C97),
  (20, 1, 0xBEB8B8B7D96E4DDCDC4B998B1C70E55CEFC3535B1C0BA9BC5CDE256FC7309D28),
  (21, 1, 0x680EB70F9B7E452EA63D667A0A204325592BC884809F29692FDEAAB069CBBC35),
  (21, 2, 0x62C589A617A4A87B0A2E9F52C8FC89AA893963790D68C6254EED4A5F7075E625),
  (22, 1, 0x82C7C10843E354BBF64796BB7B07C41FA194D6F7B49E9DDCE4AABDC42AB67DD6),
  (23, 0, 0x2FA2104D6B38D11B0230010559879124E42AB8DFEFF5FF29DC9CDADD4ECACC3F),
  (23, 1, 0xBAE0440B1659BC6ECFE162A03AED4DA447C5360F34A09B26B6704DCE788930FC),
  (23, 2, 0x157DABA77E6D72762DEE9C5A6B8B2136D4101110DB6965AF6CF2D75338ABFEF4),
  (24, 1, 0xECA8B8B9C13B549823DA86D370213FFB7AE3CC31AD2173009632345A835283F5),
  (25, 1, 0xF7554ECE5468C8311F7497E0301D395FE15B71F68400AA858D758E87EF3195BE),
  (25, 2, 0x76628996A1E261413569BE6F68F4EC1CF86850849B69E29808C0649E1B892B8C),
  (26, 0, 0x6687CDB5B650D558F40CBDEFC8E40997C03FE1B2ABB840885E5CAD81710C4C8A),
  (26, 1, 0xD715CF9441CA292E4837D260AC5CC16AD18E27C673C26B75E964660534C894B0),
  (27, 0, 0xDAED4F2BE3A8BF278E70132FB0BEB7522F570E144BF615C07E996D443DEE8729),
  (28, 0, 0x55EB67D7B7238A70A7FA6F64D5DC3C826B31536DA6EB344DC39A66F904F97968),
  (28, 2, 0xC2A338AA3DA69FBD4D5C56A1CAA65A8802E22551D791864370133B45DC6A3FEB),
  (30, 1, 0x4D782780EC936B336A994D633E9B51E451E2FD7ABE43889F7DFBA248CB52BF9A),
  (31, 1, 0xE6034C74DAE527C2E84D275183B19A3A20BA50015945EB468F8022A6AFAC1B9B),
  (31, 2, 0xAFD8579448B153384F18B7DE9D785D72CA1A46AB6FF79455BA63778B7DE9F60F),
  (32, 2, 0xED64FC733A8DDFD07C2EB3530BC85B6896A8650F4DC2E0816162D75EDFAFDE7B),
  (33, 1, 0xD3EA40607DAAB59973175272408C8FA11FA0E628E06743254457DB1DAE44E551),
  (33, 2, 0x157DBFF884B7643ECC70C9BAC11F5FDA124BE9CC13ACAB93C24D3F6244AF4039),
  (34, 1, 0x71F8D5F186988F84DC212BD1151FD5A8E74C1586F9E452390C4532D0F9A2F937),
  (35, 0, 0x605BDB019981718B986D0F07E834CB0D9DEB8360FFB7F61DF982345EF27A7479),
  (35, 1, 0x7FF6966B4F8F79E96851DCDF234E9878A473AA2F5494174BB5888B9A7429B03F),
  (35, 2, 0x1FAD8E9316EF148AFF411418F47C9C79BDA0D26FABB3F29650F54005995BD777),
  (36, 0, 0xE0392CFA338AAF2F0B56C563E3E5E67A5D5FEFE3388F85D90C899DA20F0198F9),
  (36, 2, 0xB849C8CAEEB6BFD6764DF700B4597BC7D6FBBD72E799AFA1483A39A088366E80),
  (37, 0, 0x62D14DAB4150BF497402FDC45A215E10DCB01C354959B10CFE31C7E9D87FF33D),
  (38, 0, 0xB699A30E6E184CDFA88AC16C7D80BFFD38E2E1FC705821EA69CD5FDF1691FFF7),
  (38, 1, 0x747ABADC53F17AF0204408B027C43B1B2995CC515689AB650CA5615126D63181),
  (39, 1, 0x148D9EEE8FA96DBDFAA581FBA9FCCFDF3AA695AC94AF5F75EF4EADD83E1F51A1),
  (39, 2, 0x6AAC56416C476A6726FF32FD91FA4AB59908805DFFB51547B25BF5F73BB01F1F),
  (40, 1, 0x2B581899734671A0DD7904063652492697BACB47E40CF273D7C3859C6846046F),
  (41, 0, 0x7A9375AD6167AD54AA74C6348CC54D344CC5DC9487D847049D5EABB0FA03C8FB),
  (41, 1, 0xC5011EACB87691936BC8823EFDBA68BAC7B2DEF83C35304C30E6211E6A19F543),
  (41, 2, 0xC06B6BA5E621C117E9C2B78C75804A10EB8744733BF288AF31BB332E9BE23A20),
  (42, 0, 0xFE8D1EB1BCB3432B1DB5833FF5F2226D9CB5E65CEE430558C18ED3A3C86CE1AF),
  (42, 2, 0xD68B972F4D6B643B4FB461A529624B0DC867DE443C0AFD6D9A18D507B484C06F),
  (43, 0, 0xD528ECD9B696B54C907A9ED045447A79BB408EC39B68DF504BB51F459BC3FFC9),
  (44, 0, 0x5D045857332D5B9E541514731622AF8D60C180165D971A61E06B70A9B3834765),
  (44, 1, 0x710B7545C36C19AC35B6E101629CB478A143554410F1B1D08815A924E9708E2F),
  (45, 1, 0x5E51873A71EB0AA74ABE8C119F6C352EB9AF414EEEB1662D06BA66DB4351973D),
  (45, 2, 0x9D1B0820D820C145CB1B7ED977A6F000F3EAAD52C6CFCEBF7222811AC3FA0B8F),
  (46, 2, 0x633094EC1573CF23BB5FA7B39E5950621FCA8619FF617AE206103F0935A6F8CE),
  (48, 0, 0x6ECA335D9645307DB441656EF4E65B4BFC579B27452BEBC19BD870AA1118E5C3),
  (48, 2, 0x194BA05A704FD3A3138FA479E34079EE346E5084116D82BC62821522A1D2FEFF),
  (49, 0, 0xF2DAC991CC4CE4B9EA44887E5C7C0BCE58C80074AB9D4DBAEB28531B7739F530),
  (49, 1, 0x88BF82907965EFF58CCE3FF1A1C0BA81D68631E918EC3D0DA9B4C1E66D0865EE),
  (49, 2, 0x8465B3DDBA4D2B5088ED379001C339AFD0B1CDA23B7675376B22EAFC1BBD9D40),
  (50, 0, 0x29757774CC6F3BE1D5F1774AEFA8F02E50BC64404230E7A67E8FDE79BD559A9A),
  (50, 1, 0x8FCFF52BA0A108E23FCB8C330A15C911D9F50A207B6CEA5D00C064F102130639),
  (51, 1, 0xD3D898009F38F50EA273C509461C8F852EE49DC8F4120947DB2EB2C6A6151CCD),
  (51, 2, 0xE5EC2A5FFAA0E8F6424051FAFBBE506876F9F557421312D9681704E6935A0736),
  (52, 2, 0x6E5039A38B4104D3210F54456B18108517365B4892E76FC1623B4BE3141FD446),
  (54, 1, 0xB2978BF6260851DA2E5702A339C4B7F3B21A1277045D444E5D8A17344CB5E0C7),
  (56, 0, 0xBCE74DE6D5F98DC027740C2BBFF05B6AAFE5FD8D103F827E48894A2BD3460117),
  (56, 1, 0x69CFB0748CEE3CC91DC67724FF65F1A3DC1269BD6D04B242F0A50F01CB07EE73),
  (57, 1, 0x6C89C3391CFCFF6077DF55E43B922921E3D8D7924D3F70F90ABD22060CB65103),
  (57, 2, 0x6D75727BBAD647188FC39B04BAD63952D7868C65E739B745D0F9623084418A0C),
  (58, 0, 0x45562F033698FACA1540CBC9BF962CF4764C1EF4094EE4B6742B761C49B46D3B),
  (58, 1, 0x989C7A69486829DF3A1A4EC30BE3E34C092D7D5C4652D0FC4A1727FEC3A502F1),
  (59, 0, 0x7635CA72D7E8432C338EC53CD12220BC01C48685E24F7DC8C602A7746998E435),
  (59, 1, 0xFB81BEC00632EC3A361BAF7AA5CF654AC139C7AB67D378FA7B55A11ED0E6C1CF),
  (59, 2, 0x8E4876CD21E4D09996558B48890E79F93D01B1CEB5DD093CBEA7B76AC580525A),
  (60, 1, 0x69BFD4CDBA960ACDDCB4771B320DD0BC6A3E1F65F43B3E1E2679C56EA465458B),
  (61, 0, 0x754E3239F325570CDBBF4A87DEEE8A66B7F2B33479D468FBC1A50743BF56CC18),
  (61, 1, 0xBE02DB9626DDC9F56228149AD347DB19F6CDFF78FD8B3E680D769207101C2518),
  (61, 2, 0xCCAEF22FE5FCDEFDC218A0DD4DC99A7F513F4D5288A0589C30E466B3308D072E),
  (62, 2, 0xA40E4B841DEC2B579D4009EF9415781CA68825FCA297B9EA9D630A301BCB0246),
  (63, 0, 0xE3E6BD1071A1E96AFF57859C82D570F0330800661D1C952F9FE2694691D9B9E8),
  (64, 2, 0x806594217B2C72D99D52A0D41501D130C77F9B437727CF2047E7CE7D166BAB00),
  (65, 0, 0x186B483D056A033826AE73D88F732985C4CCB1F32BA35F4B4CC47FDCF04AA6EB),
  (65, 1, 0x2B6A73604E57F39E82602C3C002F9697FAA0DDDBB9624747A728031158D30E3F),
  (65, 2, 0xBC2A4462AC3E092956F15FEB705D3FE2409270311AFA596D0C137D10B6E24705),
  (66, 1, 0xE2B2950BA3669B7D6136E3A88AF40B39BFCE73169268D6C2A555B5AF02744BEF),
  (67, 0, 0xDF9D70A6B9876CE544C98561F4BE4F725442E6D2B737D9C91A8321724CE0963F),
  (67, 1, 0x689FF442F8586658EADCE5AC6C7931327C28977D64893824591932131C6074DB),
  (67, 2, 0xB7C29B164E202CC1D05994F19EC87F5B2F9481AFE43EEE128C63AC7896BEED44),
  (68, 0, 0x70E6B44A2AC6083AB673BACB5CB7CA554B795B416E702C1C980BB7B87C78B8E9),
  (68, 1, 0xEFD9D4E957325EAACC17E756739536B9526AF5027526B0EC02EA3CA38F08E6CE),
  (69, 1, 0x3C431AE2642BC76579FBE4C3892900C389D9B6DE36A3C416D5E63C7C5ADD7B20),
  (69, 2, 0x64DF885B5F8250203C877326A0FA1E43CAD3F3D244BD634FCC33772370540FCC),
  (70, 2, 0x663402A27F953D7F356F59778847857B922C1264FB2C758E48BD4CAB9AFD180),
  (72, 1, 0xEE62D1265F9987C5E557DA91B2B99E1D9385D07C02BA8FAEF3AC46832D942BD9),
  (74, 2, 0x8A01438D3B5A0E546620578671E86E8472DC425D5DCE5976455AC81C67D1F3C8),
  (75, 1, 0x3CFF41CA67DE3FDD70DC5BA76F2903F841290BDF6AC298BEEB258F4DB2E63CF9),
  (75, 2, 0x4C930310C6ECD8DCC25901CBF717D4BEB81B8D6E276DCE6187AA836074959A9C),
  (76, 0, 0x96516A8F65774275278D0D7420A88DF0AC44BD64C7BAE07C3FE397C5B3300B23),
  (76, 1, 0x8A0F0D2E92F0F3E5426EE00F6A80D127DCA6120DF7E27D25BC1252800703AFF4),
  (78, 1, 0x2C5A81897EFFCE0DE8C6E8B2B527C27FF036F97F6319FFD385ED0FAD82836852),
  (79, 0, 0xF13ADA95103C4537305E691E74E9A4A8DD647E711A95E73CB62DC6018CFD87B8),
  (79, 1, 0x86C9895737BB67063070FDBA90063187B1E99C3030DB955F7998212E095052C4),
  (79, 2, 0x87FB9C13B80853C29F309926FB1029CF70B1E55EB48E8363D03A18CE69B21DE2),
  (80, 2, 0x5A87B8BF4F05F08A1F2CFE46F600D7CBC2BA6287205D1745C38D511A6F0CAADF),
  (81, 1, 0x8F4C4A008E5CEC564DAC8FDCB60AF4672990A5AA1CC01DF6D7C4E0C12BE7DBA3),
  (81, 2, 0xF95F0105631844D9451208808458414BFC56F09574850252DFB5CF3B798FCA8F),
  (82, 2, 0x19B4F0ECE4547A8FA383A2D48BA66FF17DF41776253E9A2398DA015AC0025C92),
  (84, 0, 0x87C01E27D84DA2DBD3330A7F05A58614A1ECDBABDCFCCD39E5626BAAF6812379),
  (84, 2, 0x3E5ECE83813481F37D2B5BC33309582CE715D53FA1DAA7EFB24CD297D6DD6F3C),
  (85, 0, 0x7962414450C76C1689C7B48F8202EC37FB224CF5AC0BFA1570328A8A3D7C77AB),
  (85, 1, 0x8E5CCF4E7EA43DB6C611B701B641D0C1A1BC0CF2B751F987BAC23033100B5D72),
  (85, 2, 0xF840EF6D30945632B026946EC7BB43066321A6179CA20C62D50B4540B2782341),
  (86, 0, 0x497C83C39C76E56D070FB906BCED44099DE2D0E222575F22E4749682DE46EEAC),
  (86, 1, 0xE32B9474E28BFDD1305127AF262CE04E5DD454D34425826FC1DE75183AD7E2FF),
  (87, 0, 0x3514087834964B54B15B160644D915485A16977225B8847BB0DD085137EC47CA),
  (88, 0, 0xA8AF384E794930E63D81D3E1EF66CDAB16D1CFDA1B054DA5F7086353A80C44FE),
  (88, 1, 0xB5D45E1B1B17FBF2E8D0FCC373D53F8F7DC96DED63DF68A85A345C9FCEC8FF47),
  (89, 1, 0xB524F8A331B07052BA0AE6B3814BE9330E6158465DB7E19FB6D5CEC8B7B44E89),
  (89, 2, 0x770ED6AF630751617E583682A12851835DB55FCE145096AC0695F3F5CCF92B26),
  (90, 1, 0xA44E14E2BF9CDAA60B5F7C9777FF9E9426A79AC533297E23A6DB0F5133857B66),
  (91, 0, 0x1624D84780732860CE1C78FCBFEFE08B2B29823DB913F6493975BA0FF4847610),
  (91, 1, 0xCF04550093816AE0D1CED61C15BC3C2AA1179A0DE44CC5A2689D7429559F7BB4),
  (91, 2, 0x1AD6D2B7EC0B6CBE6014B0E72A53E34A33BEE3B4629F44145DECD1C5B5DC0A6B),
  (92, 1, 0xCAA57CC143B90BBA4508B3E4E603AFD317FA96FCB1902BC3814FE5758570741D),
  (93, 0, 0x733CE80DA955A8A26902C95633E62A985192474B5AF207DA6DF7B4FD5FC61CD4),
  (94, 0, 0x84DF2E6E5E84CDFF24120CA18648961AC134BCD7D6F35919BF6DCD5710E682F2),
  (94, 1, 0x2547DFE20A6E154E55B2C0A4157C833EE9B0EE2A3C3B9E6E562E2C729842BE33),
  (95, 0, 0x15D9441254945064CF1A1C33BBD3B49F8966C5092171E699EF258DFAB81C045C),
  (96, 1, 0x2A3665E707F3BF2EFABB77916B661C73F985C3D225B9AA72EFCA0BDE88CBB1B1),
  (97, 0, 0xA1D0FCF2EC9DE675B612136E5CE70D271C21417C9D2B8AAAAC138599D0717940),
  (97, 1, 0xD3231073A5A886C577CBB3BAF8635B1E19C4A96A3A6EA12594BB79217DE9A019),
  (97, 2, 0x8B0BF2996DB992C4D22238D6AAB597BACA1A15192865D42FBF310142B1A4DF05),
  (98, 0, 0x4752F8548620831139BF1C39D65F194D191110FD2E9122ABD637AB63EF91E5B4),
  (98, 2, 0x2425EDEFC9E8D36D13B40F7B8761E6CC8BEC84BEE76393A1EC2689A01860755F),
  (99, 1, 0x55987956C1020A095605537FBA6E8944AE79AE57129D49DCE3ED90C700B8DBB6),
  (99, 2, 0xC837C8937E4E692A5279EC0CE60C9AD1A9F596CA053E5A1C54483803E293B328),
  (100, 0, 0xED3BACE23C5E17652E174C835FB72BF53EE306B3406A26890221B4CEF7500F88),
  (100, 1, 0x4291CD818C73896C20B7ACE49AB175E579F02EF89F6FE6CB48FEC40A69735F02),
  (101, 1, 0x92889FA7F164BBE63633E5B458D8D905457399AA9853E177F2CA639E978D98BE),
  (101, 2, 0x3C66CE7A763A5B37BAEAE5D7E611C79B5129081C20A733E0CD2C573E21A2B9BE),
  (102, 0, 0x3049F7FFC71D744BD9BED6F42DC6A28974E3A1B9D30671F800E5D46389103C7E),
  (102, 2, 0xA18ECE3B38FAE653AE665DC1390C149954890F341A89E23699BFDAF0F8F2BA51),
  (104, 0, 0x1880C9AD32FBB07E1FB52A688D9D6FE6DB0DF90ECD4C9483203F636EE00926DC),
  (104, 2, 0xE5D2296197F0B85AC8BB680C80DA6FD14C844439C1656D9B6C7AE6B15E9C7C14),
  (105, 0, 0xF219EA5D6B54701C1C14DE5B557EB42A8D13F3ABBCD08AFFCC2A5E6B049B8D63),
  (106, 2, 0xFCE0D33A3AD16D36E3EF5D8AFA1B6834007FD23C9BF77199B9E300CF2FCB9F41),
  (107, 0, 0xD7B8740F74A8FBAAB1F683DB8F45DE26543A5490BCA627087236912469A0B448),
  (108, 1, 0x3621097E17D693F7600B82C09660526EABC4C80741813B84A045E20F469A2BB3),
  (109, 0, 0x32D31C222F8F6F0EF86F7C98D3A3335EAD5BCD32ABDD94289FE4D3091AA824BF),
  (109, 1, 0x8F264368F04301D9B167513853F5D4331479376C2905D4BA890D88CE2C84596B),
  (109, 2, 0x3E06A074E02D8F175629322ED866F86E3E2AFB612B1C971CD70DA427B8D37E05),
  (110, 1, 0x4E125DA46CF5FBE0B3829946E99EA54C751462DAE490F2192C6560709A55BA1C),
  (111, 1, 0x309D096507710D6CF9D9BF0476FED7941E0554114AB0BE7F9AB88E9BAC307F42),
  (111, 2, 0x5B01032967443F6C9521E6E62B68F6815A66D471DFB9AEBC3137EA97924C3538),
  (112, 0, 0xBC82DD73E5161DBA0884A36F2080D682FFC274BF62FCA8F9EB0AADF82A8D733C),
  (112, 1, 0x58191B8F93FFD3C25069A281750D1D6BC04ABE6AA0013132AC14FDBC5138EC66),
  (113, 1, 0x8292903799C9E044D81C5D76967A81D579E054F13A2F60EF291F70F8DE1E873B),
  (113, 2, 0x8F65D4ED484499BAB3AE3863BF4D5DC018AE3FE2876959D3AE69F64A4A2EBE4D),
  (114, 0, 0xB74F0C165B4A943593CC339096D66AD588D6B130B16695E5BD95EC557A93EAB5),
  (114, 2, 0x136563E71E0162FB433F9CE8D65EA417024ABA1A02DF75CD5DA74FAEB0B65033),
  (115, 0, 0x16EC93E447EC83F0467B18302EE620F7E65DE331874C9DC72BFD8616BA9DA6B5),
  (115, 1, 0xAAD8F0B2BD30ABDEF0C2EF7A6F7838E50C9196C4D333FCF6D6372271F3F309BB),
  (115, 2, 0x3E3A7B68FAE2D030C8C1F85561A1A6230D108609A57F6541FDCB5776516F4BBF),
  (116, 1, 0x1229D72F515F94DEAF69FED4F56AADC3B6C3F0C755F8D9514FB5E108F2B05205),
  (117, 1, 0x28EABE22CEE183DDA4D06222622D9D3284BDDB39F4ACBB5058A60B22526C24DE),
  (117, 2, 0xEC6F485C6ED8853222981B4CEE2B5761A2BCCC2E11C7DA0B21A09475D85C15E7),
  (118, 0, 0xA7C0EA7395D8785253DE84833CCFFDB31DC81F9C32BB84A53EC1775D0FADAE00),
  (118, 1, 0xE98294C0E7DA5D7CBB6FCD1ED55DB1A22D67B7B9E2AAD6C39F989EFFC83EE7F0),
  (119, 1, 0xAECDEFD0C3358ECD533A9DD7EF7788907F7F90B086CCFD73B5F7D474ACEB43F3),
  (119, 2, 0x49A57C27E87FB00043968097068633D627D26AC807E1CE5DA09BE01F1D7018EB),
  (120, 0, 0xDD5BA67CFB807824BD3FF25E9D1667FA89E7020E8E0BECB79CAA00F574ADC826),
  (120, 2, 0xF027DED47A12307C74B67E3032A0675A3B432467581973B05941A9847B98E574),
  (122, 0, 0x139AE46A1133F1F9D23F25EFBA0F6DD87BF7DDAF568A5FB9E0A3BFDA73176237),
  (122, 2, 0xB61E83560935AADAE40B3C6E5BDB8F499A4937C04870E2FCA69B9FD5B0F08162),
  (123, 0, 0xA598A8030DA6D86C6BC7F2F5144EA549D28211EA58FAA70EBF4C1E665C1FE9B5),
  (124, 0, 0xF90B89D53BDC724A685BB8C12419BBF5B8FFEA50EC08422A9A7B09B1029471E3),
  (124, 1, 0xF5EF00B44574D37A210B055E07C4B849AC8934B7BC549DB1CD8CF4C43E2DAD04),
  (125, 0, 0xC41916365ABB2B5D09192F5F2DBEAFEC208F020F12570A184DBADC3E58595997),
  (126, 0, 0x6DF7B5A7A126A6112E1E0BA01AD1A0F89F055DD3C1C7E5336938AD32C494B319),
  (126, 2, 0x2CE39741EE6D9C5F6FFD5DF7222777645F513CDCA791A90BAD983575913E1BCB),
  (128, 0, 0x34FF3BE4033F7A06696C3D09F7D1671CBCF55CD700535655647077456769A24E),
  (128, 2, 0xDAF1DE2FE3C9920BF3F5920C150BEDA404500008B24C42B0D852228AFE338E68),
  (129, 0, 0x5E95BB399A6971D376026947F89BDE2F282B33810928BE4DED112AC4D70E20D5),
  (130, 2, 0x860E622C0E809B83C31D0D8ADE0365789F97E23263FDB69945BE5A59BB0F016),
  (131, 1, 0x6F4FE34494B2B7C04A4E2007D760958EB8B8EB8282E9B1136E002BAC6C256BA7),
  (131, 2, 0x59CBB8A117B8B86B3EEE406D8EA1D322E8869F18C7E4F160986B6295F2EB6122),
  (132, 0, 0x8A93046D22897B40361BCD154301FF4B7ED3C170C45E44D445D2AE2AE38947D7),
  (132, 1, 0xA7AAEFC5718BF664844AD042A0D8D7050723B9E0360FEF6B49B72D35C3D99F9F),
  (134, 0, 0xD5F66020BDD383A875E8B46DC5A91925F17D3F1F5EEAFB4E2B1F39BEC59B9618),
  (134, 2, 0x57D52C93C5EBA7AEE9E2EB9D33F152944BC025A58EAF1C9C768904869AF1611A),
  (136, 2, 0xAD8A53763868E859910F92C8303DC15D5E5332859AE6F7668502E86ED1F8A1BC),
  (137, 1, 0x8EC52AAF717D6866EEB3C41EC4BFBE6542F00C51242CB42572D4B9631A940EC6),
  (137, 2, 0x5306E3A947B8D22190190793A8A644F09C5F602051035986417744172CA5F1D5),
  (138, 0, 0xF1DD626B97220199541A803535B09DC6F0328BC6EDA337B5EA937913CCF1095),
  (138, 1, 0x881089586C22EBA489BB2387E52000F13CA5A31B20D9D5E9229F76624FF7E30A),
  (139, 0, 0x85B7C1DCB3CEC1B7EE7F30DED79DD20A0ED1F4CC18CBCFCFA410361FD8F08F31),
  (139, 1, 0x204B0FA2723B8976D414404BB9449E9AFB31F982BD7B80998F68964473AFC731),
  (139, 2, 0x59FD2E80D9F5B4D13D6C8ED56F1D8F5AF5FC11B129B8AF96CC87339AB35FA5CD),
  (140, 1, 0xBCC40CCDA0025586E6DB676294E826417169F78366CCB2EB3ADBB8286E477995),
  (141, 0, 0x29DF9FBD8D9E46509275F4B125D6D45D7FBE9A3B878A7AF872A2800661AC5F51),
  (141, 1, 0xF1D4B5A63341E09CBED78BC4A505D5AA078D4CA79C7A0F195A33F3E1E9C7A564),
  (141, 2, 0xE44BAA9C3F1FD912AEB27F8A352355F878B4191CDBFB75EE33298C15B48BF3A9),
  (142, 0, 0xEF68A2C7AD33241D6ADC31B4E7830036B5E571AF914FE014C9F81B66FF472ADB),
  (142, 1, 0x33EC7305E9BE1AC8E754B9516409AA66C2D92D783C01E3CDF82EF806EBA277EA),
  (143, 1, 0x1652E6BFC7B988B07F5C455B7A5D0D8EA366B992C3CA63746E1A714A556A746A),
  (143, 2, 0x48FB4E5FCD3BF2D540B94C3D6AF367917CB3B9CA44CD8C2F1162DBD06098A573),
  (144, 0, 0x8E3D1248C7657211D20291CE1798F490743F1BC852858E32D7EFE2315FBC7671),
  (144, 1, 0xD0E294519B212B99D3BA5C653C17E07CF4A14F4DCB6517AFC210AFB18AFEB31C),
  (146, 1, 0x90155863E16AEB16CBFD2EF0E33A223BEB6BD207D72C10AECC9B6DB5F38CF73D),
  (147, 0, 0xD24A44E047E19B6F5AFB81C7CA2F69080A5076689A010919F42725C2B789A33B),
  (147, 1, 0x4A3866F5A0ACFA06E71730EA5256FB1F3F3CFDCF9D86FD98DF980E4A9E3377FD),
  (147, 2, 0xE37D542A17716A89BDED4D4DE3799BD8B6728BC7C877F94D2C40CBF0AA42DD26),
  (148, 2, 0xEC877CC75784F801A20E79E1F7B6F94833757F72D725F4CF8161846FE9082834),
  (149, 0, 0xEA01606A7A6C9CDD249FDFCFACB99584001EDD28ABBAB77B5104E98E8E3B35D4),
  (150, 2, 0x9845A3795DC4A283D3863DC4A76D5A621A0BC239800CB1745C74EC023D5027BB),
  (152, 1, 0xA4A411C40C612C22E2C1E86AA1679E973569E89CD8A34087E7B29C3874538611),
  (154, 0, 0x9EA5C218B98CC990BF7257C3B588E75B4A03A9C0107E1D638E7B0A261F997190),
  (154, 1, 0x16ED1FEE2B8A32DDA3EBEF840403D2E0B7577F7760A205AE08220D539C2FF238),
  (155, 1, 0x23B85466B363EAC3813007654D051ECE31BE05B606AACD9E24D6B1681BCB4AB3),
  (155, 2, 0x8328C8441B5E7BCA61D95F5AB428FD4ECCA8BA560C2FAA5FD3CAA5C8109CCF36),
  (156, 2, 0x97180306FB3C27A16DB5703910EC95A06C62E5D2C4AAF347178479087597C55D),
  (158, 1, 0x6E54E991CFA96090E77676301F1639E8E74F7B067AF7E5860C8A62ED797A449),
  (159, 0, 0x3C5D2A1BA39C5A1790000738C9E0C40B8DCDFD5468754B6405540157E017AA7A),
  (159, 1, 0x92263F48379818101CD81D47D5102D5580E5AD0CA277C90AB5241C4E4B64F063),
  (159, 2, 0x317C969C24CB8DD85327DB7F610F0E9EF14C559EF512EB914587E258D4836152),
  (160, 2, 0x74C8C65E89D4C03C6FCAD40D8874D0B7B994ED4E34A23663B92622DB6E1E95C),
  (161, 0, 0xCC8704B8A60A0DEFA3A99A7299F2E9C3FBC395AFB04AC078425EF8A1793CC030),
  (162, 2, 0x577CCB1F0A554E0CBA7FE87BF62CB55BD284DFB49549ACA0EDF3CBD1CE249EDE),
  (164, 1, 0x69302D695CC462AA0927944D86DA531505451A7768937F692C14B961CFF7F4E6),
  (166, 0, 0xA5822BD06C673E21B41F30C4EFD7C49109F00C12CDC12C5156835FE50C9D3205),
  (167, 0, 0xA6CBC3046BC6A450BAC24789FA17115A4C9739ED75F8F21CE441F72E0B90E6EF),
  (168, 2, 0x87AC8ACECFB84F466FB476C9432C250C0536FD8C9CA0CD31C8D7A7DFDF6D5F16),
  (170, 2, 0x1590CF9612760EE9B446DC1FD22F5730CF5B5C5612BB687B8847F1A9F2BAD975),
  (172, 1, 0x1F93F1383BB55FB5299D6A541B41E46EDD67BC875799501079A1DF10353E052),
  (174, 0, 0x69317694D15B16C548FC20EC98691ED6838230A85B762E92FA4F1BC1DA40F082)
]

private def posInvB257 : List ℕ := [
  0x170E93442E30ABA3FD81408CB2A77C2325A3031D40F7ADB1B057D0BC510706B43,
  0x17AF6DA821EE8E3D264D14F9D4884610CE632E9562D5A3E06F4C9C21937B944B0,
  0x1459B1A1D0EAD6FB94833865CC22AC27F7580A2D36E5624618163553CC1DF6423,
  0x454F50D41B9FF57427DA221564B5FD86B9E67C02EEF376870EA5C1DD2D8084D1,
  0x19DC980B3A21C411980C61B66AEB5444E9516216D63F3031C7AF1DBDDB77382E4,
  0x947C8D9BC68AAC3EEAEECE8D6DF65AFAEBDE459514F7BE4E8E2284123563AF53,
  0xF928F05D99AE8CE1D0F017B2AA5988D27A10488B59FB56F6B697D18E55400F6A,
  0x15D6D8BBA07D64E30787B549D310835CB12C05A540331C9F3BDB69247AC3F6D24,
  0x18FC513B9C1E2B34188427FE3EE110A3042C042ED43F61ABC02979A49A731CD54,
  0x1DF00A1EEDFAD302B4A2A06A3ECC5744AA0540905659643E70C38CE2063392B0A,
  0x993F3396A3412E62CF042D73D5BD25C27C9B43414D620AE9D92A32264BAADE5D,
  0x431CE3264877D81CC5D2E3DC7A10A1F660125C962504D3B69354879C23CBE72,
  0x592AF3A2FA534BCB67E7B81D7B456F0059761B35806F1A51CC010AF0B3DEBDE0,
  0x8833938E1E0906A2298BEBD57F095AAAE15CB500D9B560A548B93643F682CCBC,
  0x194F493374EDCA8D9C3443F88B47A5757D8A5E8E9CA964F506A0804CC2C6E6B45,
  0x19D2AC91A82E68A38DDBB66198E070CC282E015B4BC52B7082948071CD9A21032,
  0x19382398E7F589D7BB815E3810A615B92EC663B6506E9594E70D010832AE6D12D,
  0xC204AD62A123A09B6B2EEDF183343B8D8499581CC434A4B64A7A745C931CEFC,
  0xDFF731702BD55ADFBC140A39E2ED959DC8BE744C82E03F2ADA98654646CCBB65,
  0x3B737CB5DAF7AFB3BE4629899A86DC54A1E7B86F74FEDC0236BF8F90E6769B28,
  0x1D416CFC4AC1399326495F1A3FAFF8898E5E811BF554B1738EBFB5D7D85DCAC98,
  0x1CD05A04EAFF67C98C97DA1749430898CB83FEF6842D4715365F1060B0BC0AD39,
  0x16E5248E6B0690881E5FC4C53558EC1A33180A42BE4E95EE84EAC082FA58E95F5,
  0x73F7CF463C317721487F1CCF3542252AEC2E5C977570A981E86370A36D6A5660,
  0x2D49296A23792C34B62A159B8E9C661C3B1E79D14FC1F66FB40891BA1FC2A88F,
  0x15949E656F77DCE30BA4C8C07D37F9F7B5A8266750BDA08DDC43DA2EF8774571D,
  0x1C3A72974F6C7E4CC62FF01C8CBCED2A5CE622FD244768DFDB7821315E2D467F7,
  0x6CB2996A22F7EEBEBDFFC60B42C70CD9A60BD2EE4DB3BB0C392347C7B0D835A7,
  0x17005190418C34B146AA38ECEEC0B7770FE1B12258EBC55114DF817D8A611ED1B,
  0x778EFC515C51B1DA11B9E8A550C2916436527CC0E85111D7F8F6121D7F5B184A,
  0x17A0CF55D5AC4EB2861B5069920A802E02E2234461E5C13C70C2A0532D620EAB3,
  0x18D23AF6E1F8FBD5B1BBE116DF9AEC6758366748E23C67127FBE541CBCFEEBB78,
  0x1B42A2C69E35FD80A5036B57F49C45E0AD147A11F61E954D70FF4C5909C4F93CF,
  0x16430490B62253D7937B5ED371891D5C94099613447B80DF46EB2D2F2D3E95536,
  0x1B2B4E8F82E999AFF16C78EE88F6E9777AACE1D6F6F54CF18C89697BE58B229A8,
  0x6F9A6B7BCA1A02D386A26D0709D070A342F8DCC624D53F419A3F065641782F9,
  0x1CB1B7769F5B4F08DA3F1460EB8E2CD893AE45A466FBE910070EF9FCA059A04F9,
  0x7548344774D836238677D13F3ABF7650F21E9D702CB01EC980EC3A3B15FF07CA,
  0x13D34F2E00B9485A29C4CFCF03F3B9F06A9298D7DC7BD0259B4B9CE497C1BF78,
  0xFB09B79BCDAE5ED3BEE1C484FD99AC70071EFB66EFC79FDA3F2C2EB864F23FF1,
  0x159A0764E86B1EF6B84D1014B22878A2FB4B65E93B3119B2B4DBF4AA4605A8512,
  0x11D6BDAC1DA0224E61E5F5C2354E8D1E03D27A4A05889303BB9984FA52D84E01A,
  0x3464835AFC9FB7CB454B7383F949B0B56D5556D35F59F8192B0EA4E135A828EC,
  0x1B24DFC3528E25012AA60198F3BD861A292631655D064D7C8D8A2A80165EC5A9B,
  0x9AABFD93CF18B085457A7BC50C1E3E064CF34CEF65845433BE8DEEE828F2DB4B,
  0x1CE133228A816CDD82CAA33304FC60B3E0DFB422D194C3569CDF7938028945502,
  0x1F58A1320D4F031FB83800335B88721FBEAE82F3A6142AD4277BF98187DEBA502,
  0x2C99DB7592CF57D12B12ABABC5E5CF261D17989F29A14BDD07CFA5F12AE02FB1,
  0xF1DF34395A453A425062807DD788187C371E9A9A1520146727709E6B9ADCD53F,
  0x193633D9FE393F51680AA8B592926862973E6055485CC111464CEE7435846ECFB,
  0xB84EBCA391436CA249C403605238658D7A53E1DBAB76928675949EA18A96DD72,
  0x105C0712CDC10353975755503C899C9B0AE6F5BAF8A6194E0AC5C07EA7CC19704,
  0x1AFC0982491D723487CE5584C5D48F9CAB7CD522F6F983B471C4EE0C196D94711,
  0x980E1829B5206106F300DECEFF949C4C03DBC1F8D4AA9CADB6632FAE89833156,
  0x7C976698898482FDB990F1021BEFB4EAC3F107B99B2A8FA7B320552A25588957,
  0x4EB76655363E4CF583FD6F9528A308B7DB9C4D96EC6E739035F46140F94DC07C,
  0x13181F223821B742985181820687869874770E8DF70CDF1BC6E7CF27A186B6FA1,
  0x15318FCED2EB791DEB2B1A655999AE9FC2F558C16B2FADD6F4A561B02B3EBBF65,
  0xF9170DB8F6FF6577D4EBA660F77AF457204751F7BC96FFAA97CE4494EFACB642,
  0xADB5C278A9758D5DECC6EB34DF1E0A6E2BA9F6C7356EDBE3F4D5B121E19A314,
  0x8FE988CCF4011A84E51D9B4BF5A75C81415AA422A7DCB1EA2E4038DDD2C3059A,
  0x1723A3FD0AA7261564F4451C4F475FCC37738CDEFD2328D1C7E216ECE6507733E,
  0xDB56F2F9D91B905D51A3956B811CC6C3E4AEDF392E11000E2D196ECCDC557D5,
  0x128F02F8099592263B81865FCB339723FFAA4859597E48E6C5051ED3DD5D6AD93,
  0x1B6CC7FACBCA34F35BF2E97996665966F75F6D74FB951D9B8E300A538701FDD36,
  0xADF500DC66F6DFF4CD28C12497B0D476F067A7A8153A09349A4794F5E49C1449,
  0xCAC45A041B9D9116EBEC4D67E2A311BAC6FDC10B95B768507F2C9B0B04D1E68B,
  0x88A74B3A3E3FB3C4327E48D9FEAA6729E60499BAB318A0CD6498BEEA9FC31446,
  0x19A0E090F8247D482C2EBF0F00F08A003495E00355FF6EC58E8D936DEB22F79DC,
  0x1EC271A98E003E783082C8850E61E4F98C0F2A79C9792F8779DF392D49BB7773D,
  0x6E74D1EA4330F3FD721E3CBAFF0AFAF33C7EF3786A68C2515D77A8DF3A0D203D,
  0x8B7236EA754150DB3249C608A39A9CB91E5C7518EABF87877527356BD2CF07A9,
  0x1155819421A4DBC5F862E954D94D219C494804492AA1192377D8ED0E35F9F3B47,
  0x1EF9BEEC13761A6C8727D21CF6D6763E8D8961674C8D16EE9B6F8D7BBD7CFBB57,
  0xBC77C1BD82BE0B01CEBF4E4E2248F1D530B0A2BE97C628ED93A820D92EAE1C09,
  0x78A3F14480C17157098830D171D26630394301C3519F445704AB282894AECB7C,
  0x16233B5FB85A620DB4C0A83C881643145D623FC2C4E7FD4225A520EF9546F591F,
  0xB69B4114BB6055715468215E47FD2A428DBE2F23F922F2ED9EC17E11F5850282,
  0x13B1AE9B2448101B3890BE425D67BD2F0E97FC4304D218B71710F76554D5AB9DA,
  0x2FFA7CC38A35C96B6C80AE26AFBBD9D0D96F8947FB0E9ABB55242A19B4829D11,
  0xE9D82D4C43732CDFCC53E3D66FFEEEFDB3716B2D0430362FA7A448485F145F71,
  0xEC955FC10C5D92DB95A9D17691603891653398CA7B99E9583FBEB62A5B0DB1B5,
  0x1AAB7F6FE83EC5D4465697075477B35E28F30B0ED4CC8A6A886B52FBB22B56708,
  0x4EFDD0F6D556E04C5FC212DD0DF638D98953D30FA4E06A44AC687ACA9F546E29,
  0x6C5EF66FB0F12591685E580C3B49BFB9ED294A41DFE5633B2DE68041E216D139,
  0x89836D7AEA1DDF9B96ED3C2107830A804AFBCD1780DAA6350E2A9535F4EE5AF9,
  0x17636229046F1E30D4082B3547A11915CDC88ED785907692ADC20D93E63948F50,
  0x7912F6F57E30AD4213B87D4AF11B944AEA369DBBEDE4C19B8058412523D12D52,
  0x83F49746441E4C1A70D9C366A83BD18E1045390C52CC90A6B75C3ED40A0D2953,
  0x1D84ADEA3606325341ECA0C9995E7D92DA6773723B2E75C2F5930288703F5AFFA,
  0x199F976D56CC2A9ABF935465162E99B75C2E6BF19EA436FA24ABE5F5166D27155,
  0x19510499238F233673115D342CB7078E4B8F765112C85C8F81C934D05FFA89676,
  0x12901A379D718A9800777D991D84E7C3B15D684ED8FB638D5101BEE4C2725AB5C,
  0x1B69E25CFC276A4082A8DFC8FA2B46209069166DFABD1A492C9700DCC31A588B4,
  0x95261B84447DB7D3B2F67D01FC47B5CB692F465982C440AC028B342C79CE33F3,
  0x100D11C30D0CE637C31F1AAF17AA26AC51181AF110043DE056A35606F38FD56B3,
  0x3AD33460F9526747573E27CFC583FF86E4893B06E022CE187C46A0AAE9C8564E,
  0x1D00B5333365016FCE04B928A23C8A5F395E9967D7CC1667D163759C91B4736AC,
  0xB203E58957BD07A0FEB1B3082C14A4E5EE9A7E5CC5FBB6BE53B8DE711D571ADB,
  0x896351E72FA5396C14706E7EB5C3DC5DA3D8A0F60A766F048899B7A2F76B8C96,
  0xADD1A1ED474BAFFDBA714122F54A4D206814C3A0A2C4D84C20417A471234A6E5,
  0x8C59CA7ACDD8311EBF7D6AA9C4887F4DACB6AD533F7C9AA3DE460CED99EE326F,
  0xB1E3EB04B519997C9D738C50AA15BE1C03E3580C9C9F0684B0914E9C4562E6E0,
  0x7558EB31F25FDDB4D444010F649D1060070A116A3B5A6F06D1C17AFF392E5C8B,
  0x1D8A555B3FC0E7F37BAB1C46A4902A1D1852BD27D2A9C2DD91D5ED839B89BA8B4,
  0xED6A81DF4F76CEDC82B620EEE1536F1C2B0A1966A321D21E802095696B72138F,
  0x57F54B9BFB6997802C273ACA0336E0F9DB72B1E6F2DDE47D349B37FEC5DCB49A,
  0x19FC9A1C5D1F25F4B1D473C80397746D57EE2C9394D8889FABE1CC32F3301545E,
  0x1B2A5BD79E96EB80C0C5FFCCB7C7AE9CAEC1218D8DFEB5C70FA4729162B133B8C,
  0x124D85EE80619854C5B8AFCFFD2EDF4334F54A703D6DD9CAC53A8B01872E4E908,
  0x1D9CB10100C9D9F546CDF4B48FD38806BACA27E9BA95DF5A5F19A08AD481AF24D,
  0x75D46B2AA516FB12B819D1BAB9EB9ED4AE964AF95A44D0F7E061DCC53B00EB85,
  0x1FA66117C912C9754A280A641D16FEDA1E738A54EDD053E1B121206B2F587F976,
  0x1BBE1C9DB0A1A29A0626D04C12C86E560620451BF8DD5008856842FBD4F1DE713,
  0xE6296F607489353EF97A07CDFA71948E40D2C2FB583CDC47639560245A1D9409,
  0x1D64326E302444C88AF80D745C99220660A111278DCEF0E33342CEC9B2CD69404,
  0x130A05CC14DDD5347CFBC6F22E27F859BB93BECCFA0C365F0DABEF031DF531549,
  0x1FE24639622E955DADBD4DE79C5416D671297C5AA56513CBEDADA0805E8BFF4DD,
  0xC83C14511C6707A3A0378D48F067F0254F74807E326E09E17FDC7F00E4E1FCDF,
  0x12D1F5826311C9A2DA77CC0519660A6EEE4D72937B130096687C6621EFDC61B4A,
  0x34C0C4D0248A0C71A5FA60A4FE3F751E2BA105ADBF158059D0600CA6746098C5,
  0xC3EB67C390719A34E433CC306C8558C6DEC1B77AD7C4E6BE3246D043B466B71D,
  0x22DB195D0098355132D8BFC9BC34378E064ACD5107C115BF3A7720E41E89E8FF,
  0x6A73FF9E18351BEDEF83F8B2691C6A50A39962459A9FF3E99B1736186BA8F3FA,
  0xD9975E923554C2A4BF8001BC9373E3E24227AB3874FF35BE4E2362296F87472B,
  0x7DEB5F22B76E427D882C3725D4A05A549E536D1A3AD273341EB15EC9C7D55B48,
  0xB01413A3420171B63AA8DD0F5AAFE5E036DE08E79124A2D8186699B7574E4365,
  0x101770C4812E0090318B4DFC8244A61ED457D8EEB78A51C08D5092B806BC22B84,
  0x5448FF413EBCDB3C6BC21A7EA2FADE1076F49B7638836E69195454EA40A830E9,
  0x7D1C29B5B2B65A93FC9CCA00EC811C181C797D07937D7CBE3CA27A9422FBCAEE,
  0x132C6CFC3557B93185B0DFCD451935A6B4D8D9DA83AF486C03A7B89C83E369BF5,
  0x194B36E3B976097F78CC5C38D4258868862631D784642AE0E64C397C3AF20B638,
  0x72CA5047BCB78C4CE32D184BEA61284CAA4376453D6186B8A231C00C3DC3596C,
  0x1D2D98E15FF3914ACD7222AB18E5410DB71E4A6A4B6DC0BC7EBB9554E7B63565C,
  0x11646CC9E6C962B8864485B05AA9CBC23CBEA472A046ABD3C9467F660D6B3C2D0,
  0x126E42996229AD0D6ADF369B10C6E5418E578212B3A65FA34ADF14D5DA6E1EAE2,
  0xC76CB9CD1AF05F8295D2F54E144F7B2E130EAA92D2626FEC989ECC50BC486436,
  0x1A0F04F2D4BBE542139A7B0BD725A456D7A10A61CC615F0E3FBC70B35AA71D15D,
  0xBABBC29C2FF30E41B9F01B9017C8760F85D0A7D83658F2E194D3BD1870316276,
  0xB57F0F5D7CD477E4FE9763481CABFF4ACC7F7B255E14436A2C163DACAEA08FF9,
  0x11B6BECF4BB3E66E57E13D176E51CB279068813022FF9096F1E3435B295D18A,
  0xD97978D1E0D63D1F9C6AA6222CF1EE404CD8A63C78A1CDFCA75B52FFB6882923,
  0xFF9569EF5DAE6446FC25391A4E5F35505C29C6EA08EC9D71850931B398E78626,
  0xEFAD136F39DAB6043288FCD1A0FAC49F7AEF607F5029C42EE05666EA17D828DC,
  0x15ACE0D23285E329ACB1B448B3425D09ABFC0BE4A2B09DF7A00AAEDEA15C62B60,
  0xA954F5ABD41CC17E1BFA511DCF51A172331E3F73603688ABEAA36C1126A19DB6,
  0x3B253BE286720D13F56477177058F458CD87B40B6B2BC1A385A1EB351FED6EF4,
  0xF461967A8E8B55B4C4927E03F24895F7EF7CE4BF9568BAEB90B71E3C324C3BD6,
  0x41C5F1B587233FF0ECAC7B3ED7227043D3AF3FBCC0AD445D198F1AB7F01CE70D,
  0x1C1584A07980526AEDDA266D9AFE6A1A9D7815535D30F9CC5FC1776BC269276B1,
  0x15127BABBDFE302C8ACF45B9D4E28FDD0CD0336996BF1BE966F9F07E97DF4DDB2,
  0x5B457684958FFEF1D927D529F565E8B470D5F8A65957CB225810A9914296EA06,
  0x12FC23CBD20342B1F2F799642F6E354D41C2E109EB18E28007BA97AB8CD8C8054,
  0x113FF091E08845A05EA7759903D841E90F014B9186172FAAE9F4569F4F1BE2BEF,
  0xBF8AE1C98E624A595906EA3C4F40C67EDC76C2683EC314E430502D6DCD1A477,
  0xA4ECE794B05D952A1096357D8DF93877E0A2C66C91C133B0DAB55C75C0A55B01,
  0x1C9C5783C008C413A7FB805437309572C7D423217CCC62865F42D8C7CFE3BA6F4,
  0x1C10A85A908098802AFA9AE2741FF8F2E74C86E0250BF1D8B1CC6A8E062B8C5F7,
  0x31BA9469B41420BBC8754493C7C3FD026D7C6AB8A124A7B974A7C7E99619BD0,
  0x10715235013F015F983E1CEFD885F03F758CC3478D58C0ACDB5466827E3E3ECE,
  0x8D4BA7EF66CF76F96B13E82EC2B095A032D8DDA227551247B4D31C73C5552281,
  0x127881D436BD06278CDDC174987CD96BA89EA8214ABD92C064D1229A21412D79B,
  0x18355EEEA634E0909807DA8CBCAFAA242ED1E6316769BD40E0426362F8A6763FA,
  0xD2015F2D1215E6F0B6BBF42C5CC3EA32CE8E0FEA1CEA16CF66C6EC8C7A832164,
  0x1E85EDBEC90D18DDA2C2E8E43260B65CB10D0E278B000D7E260309E405FD5EF93,
  0x17EBF6843555673F3551A0BEC1B1387BB101182AEBAF5E0ACEF3483F740C1C902,
  0x828902602AB9F8FEA7F72690E78468BB0D46B8844EA7C37EB678BAD4890E3859,
  0x545B7D9CB02C7EE20185AF615087D3DF74E41A2D93989FE98D6066516A696A15,
  0xCE178A24029DE00AB47962E3615A7B13C076F727162C22158F306A251FEADCC,
  0x11AF88F78B262803771FEC0F64B27DBCCA80FC6A9D497E595C4DDC42172920C6,
  0xF3A7DC8C3A85282E647F5A29345E825AE81CFA5D6B869AA5BA8114ABC2DB27F0,
  0x1E379F5BE690ED275AB26F1017197815366EEACAFB58CB8957CF2B5B60548F851,
  0x1A5C5CE8D6BBAE3D4A7F1871EC775E437342B9FC8D8365ED1D2A9CC75067CE066,
  0x114A512532FE6D8D30305896B75F8F0F8C05488ED18172075D593795476F33262,
  0x1A823605DD62886066CA485091CCF04C980898F8DDBCA17B2AE1B184A4588D567,
  0xA8FF705E391CC8839FA09EFF9D0786CAEB3E382A87131D3CA0DCE72A5E282F82,
  0x19B5A2A9B2348E645C19ADF31ED2DA49F7CEFCE546A41FC7C69236A0EAC63F000,
  0x168218B833CEDEB8E89DCA8F7C91FCB2D5D168F51AE1F5DBB6863E892316B8EE8,
  0x176A03CB37BADAEEACCD21AD0F2477450E2E5A95A77590BA8885A200C59DF6179,
  0x1B64938F5AFA36F6A883ED0AD16FE4AE62C79B5E2625E1376E2A3D0B774C39778,
  0x1B0458569A6AEB3CB23A07A9CF2D32556C07FD60B935ACD00FF2D87E47E0373D5,
  0x1D3F9E06985889F67024903E5F4A1CF38B348240A6DC04A694F20CA9B46122A7C,
  0x1A47977D07D63F744D55B00BEE5606979741C3AF1061647DAF234B8F248C18264,
  0x18135988D155C015E00AE765FCD2A1C48F7C1A30D1785A149A4B973690221C8F2,
  0x106F6E5C8B7CB538DC7811E2544EB9B16CDD687CC6519BC3E463348FA259A2476,
  0x15A079CCAE02D9C164E952C0DAE5E7F309F44D3075BE7234407D1CCA77D32199E,
  0x887137528993FAEE1CEE2C3E1ACFD15D21F22423EF7152989D352040463BEE1D,
  0xEE91745435F05077BDE1C332CB89F1FB8FADC9CA8C467714C605E97F8CD35736,
  0x19679104CF3F528C9955444FD95F72A5BC980EA4F080EA25C5214898DF91BAF37,
  0x194BE59A40026C210771E4A0CAB0CF17AD32E882E5906F9E85BE40FF1C28A725D,
  0xB71083CC3CD48CDFEFF480C3801B62D6200D44B3F856CF81E541FA6867D23D12,
  0x52F2AC46BF04810AE4B534F70FDCBBC41947DAF4C48F0F11D9AF0EC96AA5C1F,
  0x8CC0630578374AEA82404E83AE5C70AA3E88E9E38FD332C66DC10D1010A331C6,
  0xF2B3E2078BE2244445321FECAC93604631D0A27B05ED8860449254CB954B198,
  0x1E09ED900297802E298896D793397840C030D0FB0417D110B12566C7F00CA0EEE,
  0x1679440E5FBD0C54E97A7DD46E030DD9FBA653C202834B5561078DDE2CCCBF1C,
  0x17F142831A3F4D20EFAEB9B560DD4F212370A429838C854F7A1350D1242C3A7D5,
  0x13AA002F90B2AC249B6F3E1CD17CA4C04506FA061BC8343B7828467E36CC1FA4,
  0xF52BEE16E10461B21CDEBADECFF1C073DD24DA894266AE85C5937732CDBA8C7F,
  0x772D7F54AA1769C54B47C70311CC5AF1F3324922F9993BFEB3BA04334DF1A978,
  0x77F3F6294F8E0B8F75C89610D3E03707961646F18B3D9AC4D2F86D22672365A9,
  0x1B36326B452E7637087905E3C2556B339D45F9164284AB1BFDD33857EC4FCDB6C,
  0x797EA333C2E23F697B1E036CE1A4D13B664F8CE40574BBF3966FA75F063B4640,
  0x8314FF93BA278962DEB71EB682D4D3C94D04C34F1904D7DFEDDB401104CA5188,
  0x1032690BBB8826CC50A1ED310B4481E5092061D6BDE620B0C74CDF262948F2EAD,
  0x1D694861C2F64A81F1BEEF7C934E328740EB8F7FAC927EB41E6B2582CEEF3663D,
  0x60E7797D3434892A46E3D670147236463DC1949F94B8A45FCFF2EB50AE370737,
  0x1CDC693800D0A157B5F8FCC9D07B590BE9A006D78870838A370A9A96D814D9240,
  0x1702C472E276F93CD313671C36A78E137364B07F9380EA0A477D559787E2E4210,
  0x141B8BCC23F7645F19FDB1629C9CDFBB2E8B0DCE2B9E9198BA9ACF591C6125095,
  0xE7F307EA9260E12CA187F5A19223B39E2D3449442ECBD599AAD82288E5BC0AED,
  0x120F2877D2D27B89993AC443A49DE9CB4C26A6FD5A6B2AB1B6ECF754360761C14,
  0x1807F9F0AEE04B5531EC15C7DC8CCAE88E079490BDD25F48B75B7207B48D2F443,
  0x37185AB5FA21A1271D587A470B3EF83A4B3220EEB7C15811D4AD9CA305FC8A87,
  0x167AFA40F5B358BBBA68D11255A4117DE9810AE74AE86E50402C51B3DBB166BD8,
  0xAFCAAF3CB8CA093D484FDC9BBF4DB78958F73FD26E0B6D3D0167D743286058AF,
  0x29F8237D1EF7DD1835F5449B82E885EF9874F0BFDE43D9E39BD672D9AABFC355,
  0x1C2AB30B0E028860EFAE671134087990DCB61EBD1E041C9EA6DA12EBFBC2A396A,
  0x1306B40C5FB60BE260B3C715DFF6D37FB400F998368AC44950C677F3F820C4F71,
  0xF2FE8C74BEC9EE7795E69CF25BF67633EC0803E7157732731A54EF88B65C260E,
  0x1443CB36A9538E37C863DCA60D100A499BB72BE47AFBFF7A5A0212D3219AEC7E8,
  0x1CAC0280C39A03B0F910D73A8D26B51DD53C80A967CDA251098D5B8C9CC38756B,
  0x1FADCA2693E94B2D136F8F4CA934DC216559373320EE195EF66DC63B531BDA6C6,
  0xAC37FEBC5C902F5666602B785D692557F5B623FC462C40C8998F750B71E732E9,
  0x2A52C41D469E98F9B37AFB43A2D74A41BD257AF1945AC8C24B262F0BB3A385B5,
  0x1649ACC14F02CB598C1E09B3C3005A24854E1029C31111E968AB6B751ECD96C3D,
  0x998E04FA22FCC3E6E342EEA6536A6645D2E5DF2E72BC399DAFA59D2E2CBB62DA,
  0x1CE164850FBB42AA358572C38C0A002CC5CD749F54CAB3EB5C91C5AE72440B3A6,
  0x1131E7B17CE5573424342585DD42AE97D5E9C318FBE109906289BD63812A63A06,
  0x81211CC6609A436AFA7379421742C64D0E8E02E748F60CCEEC1B22E0EA519C46,
  0x6674F6065E2CDF828AE8B8DBE1A8CE4FFC8B9CD58A1891769F63526D3484F4F7,
  0x347BF6E113779A178B5787195BF36AA696B25DCFDC09BA671AAC9001734C8A21,
  0x1DD3BD2CC45E5E0662BCADF99A82A6D7E0531818F2488AD8EB7109C1C287B09DD,
  0xB2064021F84A171192A799FB4BE1D09AC24EBA0999DA2B27324E3CDD7CB77F86,
  0x505FE27A4B2EE0D7E0256E0109507CFF4EA5E33A1DD60BBF8824BF87AFF89FEC,
  0x1B0AB09062C27E07C8BA4F4192B31907AE1E00CEEC7F0173B16A0E93B3F2584CA,
  0x114BE0945C2C858D8D0A4B0F5BB98A921179F86FAF91BDDD7F0935FB0A1E27F34,
  0x462B4F84FC4C984DC3F3E29901D61541CA28CC143D11300E966923E623420F66,
  0x752F2EBB5C0365B46223165B5CA80DDD913370AD96A6C579C83964DAEEC56130,
  0x12F80B7E9E2A815339525DF01D8EA8D388ECE65A70E74352CD2949131FC688DFD,
  0x158049212072F6787CA3175675D9027350EB709B5C29BA4656910FFC4F2DDE321,
  0x199935A8716BFAEA0478CCA742B5DBD3558C0CCA0302C005BE79151D600E86CA0,
  0x5967B28069ABEE655907624439EAC93A39242A29D2353081D35620A68C5C422A,
  0x16FFC6D6776239188C562E9BCF82782C20FD08F1C7D912FAFD8B9EBF8FBC19ED5,
  0x121576F3238FBD0FB88E561EA1A25CD5E06CB691317BCE47FBDCA97AFB0E49F06,
  0x15E1431BCC42F0049D98D803057AFD08435C10E8B6D728805F570D37DDDE2BFF7,
  0x322259A2506D1603897E2CF7F87E9BE89603ABDEBFD9E23455D8CA33D0082042,
  0xFE28D8E8E68CCA809E3405551DDC90B92F39D05182EFBD924E5A884B5E00C123,
  0x656C0AA5BB669F9F25D076F6F4C4FD878366528A692AD2CBB4C9C6B419EBB331,
  0x153DD201B78ED055CF6E62D1401EACF592859EA14A1A60ABA667B480C52C0C2ED,
  0x13C7D104D2B6217859B30A9651D9FC49B0220E1CB2719DC71CF355AD76203F0B,
  0x1201A890F0F6FDF7EE96293C0BAF2A5048611DA502578FE6C332DF49B3F3F6E4,
  0xF71440770F276FD76C3D5B30A3920BECE7C198B9D503DAA21797491547152BB6,
  0xFACB2CD5F17F86782FA65589A35736AF8C35CA918DD9AE1A04CB59EA15038DC5,
  0x13DEB7BDD9EC97A24ECF1E89589AE628C1FBAA0526C8554A1B8FB8C25F33FE9F0,
  0x534AF59F14668AC493CEF2C96BDDB950C880A61141B544CD16CA35F366EBC384,
  0xE5BB281F7A1547E4E3F42EEC0CA3CE22C7C025535FAB14150BEEF947D0EEDB32
]

private def negBasis257 : List (ℕ × ℕ × ℕ) := [
  (1, 0, 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798),
  (2, 2, 0x769AD99B0AC59BB38E84D114104707F3D08D98E78ED88B6915BA9AD5CAFD0898),
  (3, 0, 0xF9308A019258C31049344F85F89D5229B531C845836F99B08601F113BCE036F9),
  (4, 1, 0x1B77921F0D3829075C45FAF8B90E324B714C30B5AB4871275BDE5B333B306100),
  (5, 0, 0x2F8BDE4D1A07209355B4A7250A5C5128E88B84BDDC619AB7CBA8D569B240EFE4),
  (5, 1, 0x337B52E3ACDA49DFF79F54FBCCB94671A045693EE0D097CC138C694695A83668),
  (5, 2, 0x9CF8CECF391E958CB2AC03DF28EA6865772F120342CDCD7C20CAC14EB816D5E3),
  (6, 0, 0xFFF97BD5755EEEA420453A14355235D382F6472F8568A18B2F057A1460297556),
  (6, 2, 0x19CAB650E04DB19581801EB9E6C50B54F6A51B9223F6040C894F936926E302C3),
  (7, 0, 0x5CBDF0646E5DB4EAA398F365F2EA7A0E3D419B7E0330E39CE92BDDEDCAC4F9BC),
  (8, 2, 0x8952B51B6061C93AA594F7B11F0E7B3E40E4ABE4F62B011E949E6996FAAF05BB),
  (9, 1, 0x87B404037E44E8197B6558AFEC58AB20B565CDF5EF6D44E120CD912E65953A52),
  (9, 2, 0xCB77771990F321937AED8FC57451BA216A029B72C43AD40A1BD35DC19E42F14E),
  (10, 0, 0xA0434D9E47F3C86235477C7B1AE6AE5D3442D49B1943C2B752A68E2A47E247C7),
  (10, 2, 0x38EE8BC5C0689FEC298197D29E9818120A299DD6DE84DA63EFA5887D4402B63F),
  (12, 0, 0xD01115D548E7561B15C38F004D734633687CF4419620095BC5B0F47070AFE85A),
  (12, 2, 0xA795CE2D21DDFDA33E2728BD83E0371E9E3AE386A08CA34EF01056618B2D7A1F),
  (13, 1, 0xF14D58374BB890A207046C4578FC783B32907ED74A3D056260AAEE6A475FB678),
  (13, 2, 0x1C2B3405DAD246D23129C1B4C38F01731CF9856254B4A1CFC06732049F5FE73E),
  (14, 0, 0x499FDF9E895E719CFD64E67F07D38E3226AA7B63678949E6E49B241A60E823E4),
  (14, 1, 0x7B1252177810048A1548F0DC87C37384580656A627C529F60E6AB7EE20A0B458),
  (15, 0, 0xD7924D4F7D43EA965A465AE3095FF41131E5946F3C85F79E44ADBCF8E27E080E),
  (16, 0, 0xE60FCE93B59E9EC53011AABC21C23E97B2A31369B87A5AE9C44EE89E2A6DEC0A),
  (16, 2, 0xB971BA5CA9245FFFB45CD864C8E6727AD0FC2A2D0C7708101E315C6C2F44440B),
  (18, 1, 0x3E84B48216535BD7C0F49BEC02A83E9B67DC414713EE6437ED063F6569C4774A),
  (19, 0, 0x2B4EA0A797A443D293EF5CFF444F4979F06ACFEBD7E86D277475656138385B6C),
  (20, 2, 0xF4662D7EB8620ECC03A910D9B41144FD200F5A1433FD0B3FAF3D68DBC5AE3E9F),
  (21, 0, 0x352BBF4A4CDD12564F93FA332CE333301D9AD40271F8107181340AEF25BE59D5),
  (22, 0, 0x421F5FC9A21065445C96FDB91C0C1E2F2431741C72713B4B99DDCB316F31E9FC),
  (22, 2, 0x3B18DF2E1A0C45FFAD216B8B68EC1DB13A39B4EBD8F026D7817777096617945D),
  (24, 0, 0xFE72C435413D33D48AC09C9161BA8B09683215439D62B7940502BDA8B202E6CE),
  (24, 2, 0x14E48310FD8777935164DC9B2E2434FB1CEA1E8AB57BD56B64CB0DFACAAA8D9B),
  (25, 0, 0x9248279B09B4D68DAB21A9B066EDDA83263C3D84E09572E269CA0CD7F5453714),
  (26, 2, 0xC26262B607E50178C3BB6FAF8ABF34FD6E31F686E0855401B83EEC775A2B1724),
  (27, 1, 0x8CA980CFE497BE981D6D435F1AC76911546322C61318A794837A2DFEF61B7229),
  (27, 2, 0x9869300437BF82405422A9713479DF9C7C45CF25A0F142AAFDEC64BACBF5FF0C),
  (28, 1, 0xE7715F7E0B35D5D20AA939F95F7D68F591EC87408183456ECC525DBF1E9C3F0B),
  (29, 0, 0xC44D12C7065D812E8ACF28D7CBB19F9011ECD9E9FDF281B0E6A3B5E87D22E7DB),
  (29, 1, 0xE48590B373B31775188C807E0658F9EB1B9C0525119BD70CC5C56571D53BA020),
  (29, 2, 0x572D5C8585EF675C5CA456AA2DF56684D27720F0F071A7425396E4A3ADA17063),
  (30, 0, 0x6D2B085E9E382ED10B69FC311A03F8641CCFFF21574DE0927513A49D9A688A00),
  (30, 2, 0x455CD020753465FB89FCB66BA760B5B7914D0363EA6E96CE0CF0B9189A44B295),
  (31, 0, 0x6A245BF6DC698504C89A20CFDED60853152B695336C28063B61C65CBD269E6B4),
  (32, 0, 0xD30199D74FB5A22D47B6E054E2F378CEDACFFCB89904A61D75D0DBD407143E65),
  (32, 1, 0x3F9969B575BC7E023C1A6C5811442BC88E879E381938796128CC4CCB193BDB7E),
  (33, 0, 0x1697FFA6FD9DE627C077E3D2FE541084CE13300B0BEC1146F95AE57F0D0BD6A5),
  (34, 0, 0x1BE68A5A028F2601D0E80D468C344BA331D611B96C358B6032E8B4DA0547FC11),
  (34, 2, 0x72209FB476D84A7952F6C6E85EABDEB3E6DDD8BF99E62266C0D21854011506E7),
  (36, 1, 0x677D0A3ADDBE90FA7E5B439B67C09DBDCBA452A9DFD6CA85AB3C28BB68C7F0E5),
  (37, 1, 0xAB880849ED4C54AF554CE32C94E4EC59D1ACC036018D2AADEB070EF4045CFCB3),
  (37, 2, 0xF1A6AA0AD162EC0736B01F0F10F9B59551A32394B519244516C729202323086E),
  (38, 2, 0xD4EBA2153DF63830373135E35ABB04E79D8751B2391E32B0898D3ECDC297C6E6),
  (39, 0, 0x80C60AD0040F27DADE5B4B06C408E56B2C50E9F56B9B8B425E555C2F86308B6F),
  (40, 0, 0x91DE2F6BB67B11139F0E21203041BF080EACF59A33D99CD9F1929141BB0B4D0B),
  (40, 2, 0x42C9B7FAD63E7D4B8378DAD9996BF7D159983F1DE81970B236A9E920DCAEAAB5),
  (42, 1, 0x2AE74A1EF5E1589992961B1AE0AB92849AE23B5ED5B1FD39A4585752830E5640),
  (43, 1, 0xE9C9D489F658169B89EB86D54A9BD8523FA22DF8EC823EA960BB6FA33B5E25E7),
  (43, 2, 0x410D3E9C53113417E599DA5A701FAD34051D43437814E206538F711528DDD2AE),
  (44, 2, 0x31F0326309668AB576340A8B87409BF9FDFB2AA5917733CD977EE630630C269B),
  (45, 0, 0x49370A4B5F43412EA25F514E8ECDAD05266115E4A7ECB1387231808F8B45963),
  (46, 0, 0xF8B0B03D44112259F903B3D100E3950D980FDDE9C7E85701C16BAEDC90235717),
  (46, 1, 0xA41EBAD6A67B0E824B9CA47B60C31A9048259BFC38B62E1C388412183A35A879),
  (47, 0, 0x77F230936EE88CBBD73DF930D64702EF881D811E0E1498E2F1C13EB1FC345D74),
  (47, 1, 0xA0A5DF60C8A81C440CF2D3EA4DCE1C4FE26F62CD10A2ED1D575E312130323CAC),
  (47, 2, 0xE767F00BC86F57001BCF32E4DBEAE0C095731C14E14879FFB6E0902AD3995E3E),
  (48, 1, 0x77EA2C47F96AFBDF382EF61727D92AC5CF3A1454A966918201A57A324D14176D),
  (50, 2, 0x46BA935F92EFBB3BEA42FC82064146BFD54E919F42622DFC80AFBC9440975B5C),
  (51, 0, 0x463B3D9F662621FB1B4BE8FBBE2520125A216CDFC9DAE3DEBCBA4850C690D45B),
  (52, 0, 0x2B22EFDA32491A9E0294339CA3DA761F7D36CFC8814C1B29CA731921025FF695),
  (52, 1, 0x668CD6824275E08EDC5C781DF10D795B6B92D4EEEBCC7514D3519AFAE9803154),
  (53, 0, 0xF16F804244E46E2A09232D4AFF3B59976B98FAC14328A2D1A32496B49998F247),
  (53, 1, 0xAAAA6EA8422EAD4AE68C6222C186E54DE618BD708C9CDDA6F8E4228DBB643650),
  (53, 2, 0x63E6111578ECE48B105070923F3DC11AAE4E47CE303A7F8763F746BBAB02CFC7),
  (54, 0, 0x4FDCB8FA639CEE441C8331FD47A2E5FF3447BE24500CA7A5249971067C1D506B),
  (54, 2, 0xFD8BBB0F765ABFE1B525CB5F7E98620D199E2F64AB96140C7DDC77C3372CC72C),
  (55, 0, 0xCAF754272DC84563B0352B7A14311AF55D245315ACE27C65369E15F7151D41D1),
  (55, 1, 0x9BDF1191C50B7CF2783F1D5BE329E931B7F55B5495505FA9D41882A114A4F300),
  (55, 2, 0x99299A470D2C3DA9D78BB72A08A4FBD8EAE65195BDCD23F0F5496765D63DC38D),
  (56, 2, 0xD94901A49D183576BAC57CAF40A9B2F1740798B582BBCB3EC6D1A6D061B208D4),
  (57, 0, 0x2600CA4B282CB986F85D0F1709979D8B44A09C07CB86D7C124497BC86F082120),
  (58, 2, 0x220D569380FEDB56B0A4E5733485EFBF808663AFB05E4A4D41BD61E3F2A68C03),
  (60, 0, 0x1257E93A78A5B7D8FE0CF28FF1D8822350C778AC8A30E57D2ACFC4D5FB8C192),
  (60, 2, 0x951AAC9E9DDF99B4936AB9BBCED4A72160B5690F4321B38A06D93E42FBE1F512),
  (62, 0, 0x108443B948D1553584A271333F7FBD043C4D66A91706EDECBF07F6894C04F299),
  (62, 1, 0x4B6D70C299427F72DE1D84DD2C6ACADF1D2A735A46615828A394FF4598300750),
  (63, 1, 0x87BD9A8F1C28C565175635870889D21DAF721AA9A550463EC17B586F6BAEEF76),
  (63, 2, 0x945BA8607235512FE95244DC74A0BCF21D85E4F03D9324919EA23E4802774F00),
  (64, 0, 0xBF23C1542D16EAB70B1051EAF832823CFC4C6F1DCDBAFD81E37918E6F874EF8B),
  (64, 1, 0xC076AA8A57BCA26F579D0D40F2CBAC923C33F59EBB1D335DD49F1899F11F5DD3),
  (66, 0, 0x79264C4B4BFCD7FE3A7B7B92B6C439F3A5B3ABCD29189BF7B54D781FF03D722),
  (66, 2, 0x15BB062FA7D99702BB21649E499FB12705D6522C9B059F7DDF5572CDFE87D91E),
  (68, 2, 0x9F3F76CC7E07991A7D745DDE2FB2FEF1621BAFBC1C6922F7650A0BA1F47E58A7),
  (69, 0, 0x5EDD5CC23C51E87A497CA815D5DCE0F8AB52554F849ED8995DE64C5F34CE7143),
  (70, 0, 0xC00BE8830995D1E44F1420DD3B90D3441FB66F6861C84A35F959C495A3BE5440),
  (70, 1, 0x3990D752CE70DA43BD94E98B4BEAB4642726CF714E84EE71221A669EA291D66F),
  (71, 0, 0x290798C2B6476830DA12FE02287E9E777AA3FBA1C355B17A722D362F84614FBA),
  (71, 1, 0x30571001B9F78798F9AEFB9126C20244CCE185AD8CCD0198DFB858419BFE323B),
  (71, 2, 0xA6A1573B8FC110362C3E066CB0BF5F43B87A7EB0AFDD4CECAE1A718DDFA07A3A),
  (72, 0, 0xA8F2C94E19D9D829ECB4B17F84F42D8C1E988D693DF4A1FB659032865FF5154C),
  (72, 2, 0x68AA658B868CA0102DF373EEC85234564DE1A21ABF50CE55A6C386F47276B739),
  (73, 0, 0xAF3C423A95D9F5B3054754EFA150AC39CD29552FE360257362DFDECEF4053B45),
  (73, 1, 0xD263AD8326F2B85EDAB57A183E8DCB9AD442008BA9CED586E92A72E701991A),
  (73, 2, 0x4FF15A17E6FF17949BDDF5964670C5FA980268CF90F60BB71636F6BD24F927D0),
  (74, 0, 0x2773840FCF4E9E459C052CEBBFBB7E9DFD6B072C4FBB8D476E37B93C5C478840),
  (74, 1, 0x4E8B3862F5575365FDDA7B8DCE5C12DD8FB8B676527619424C6D7EA63BE68027),
  (75, 0, 0x766DBB24D134E745CCCAA28C99BF274906BB66B26DCF98DF8D2FED50D884249A),
  (76, 2, 0xDF9F88420797C9A59604127C74D6A0E77715308D4062A25E040A15B845CC3D47),
  (77, 0, 0x59DBF46F8C94759BA21277C33784F41645F7B44F6C596A58CE92E666191ABE3E),
  (77, 1, 0x4C5C14383B1BF521FB0E230E64EFD81B65CB88558A6076B4BF07A876C079EF2),
  (77, 2, 0xA15E4A4CEFB9CB123E3CA60BE22C0E6803AB932B3B008E3BE57C9F117ADD9EFF),
  (78, 0, 0x2DDF7BBCFE114E807EFE354DB9F95FE70E7E555BD9114950BB3D3D987058C8AE),
  (78, 2, 0xA5C602B982EEE371983AE1FF90DEDD99014AB124C3D4B6DBBED5B2B90D23CB2F),
  (80, 0, 0xE9623BBEF1BF90EC0D7C744ED34659F010E6E638637161270ECD31E14F87F62E),
  (80, 1, 0xBC160B81BF3A7E89D3568D6A36B8CE442C5EB7407C3187932DA57D02416B5751),
  (81, 0, 0x7754B4FA0E8ACED06D4167A2C59CCA4CDA1869C06EBADFB6488550015A88522C),
  (82, 0, 0xE35BC6BB1B05B2130A37C28E771C6CB4BE89B397B454C8B59E594FECC13B59DF),
  (82, 1, 0x2EF485800A5D35D52449A9CFD3D2359C38234F2266C9D26C8CCAEB77EC245BE),
  (83, 0, 0x948DCADF5990E048AA3874D46ABEF9D701858F95DE8041D2A6828C99E2262519),
  (83, 1, 0x9CD292290E9E770845332A0368BBD810CE7F2D98202526A155B863ADD20C3970),
  (83, 2, 0xCE9FA2F797D0A8AF109461282C852E182FFB42D2015A978C03C50FB64BCD99D5),
  (84, 1, 0x39E11354A67DDB30AFA199BDC75121BE76FD4F1481288AD66850C1BC32A1697A),
  (86, 2, 0xD357E7C780FD1CC1C89F1F4A1CE5DBA80448DA4A99831E6D59ACF462E6E126B3),
  (87, 1, 0x8036894BB4D6902113A5F96FA79A40AC5A885C86698C6AFB9F0ACA6C5498D815),
  (87, 2, 0x4AB56E3C1693248A3AFEF08A138CAA0B4B610C0770BB1088B0182D41737ADC50),
  (88, 2, 0xA17C69966B9ED326D9AD2F5A9CC3F2C56B64C238811B49B1AEC3400A892AB419),
  (89, 0, 0xD3CC30AD6B483E4BC79CE2C9DD8BC54993E947EB8DF787B442943D3F7B527EAF),
  (90, 0, 0xEB49FD9F510469F4FE540E4B0664410F216CBBC90D97AED62AF2E606110CC919),
  (90, 2, 0x7067ED7DEF5EBB64F64C751D819C205CB7EBA971BF3ED3062E320AA6BB6DB3DF),
  (92, 0, 0xDE1D35CBC6308CC5B435DB84A21605A7D3A6172D6511C68BF6639D49C8704818),
  (92, 2, 0x573D4D72F616678006C1709677E64A85145F51D5E95E0DB0884C7D3EB21F3C29),
  (93, 1, 0xCCBD8BA298A597337B2E3DC35025697F4A4F9E34F51067F05AC50187CA9BCE6),
  (93, 2, 0x7FF73F382D1FFDEA5F4A52CD97177ECFB9C8BED155BCF1A68C5BFAE923902275),
  (94, 2, 0x55D8F1AF970D1CB2863B32BA643AE6A6551A54FDECD10877EA64063556D6BB0A),
  (95, 1, 0x65384C59E84EA37AB696C0E3FEEFA7D9F1A04744376BABAE2EEF9D7FE11A2857),
  (95, 2, 0x84EE6F93C31D0C207A4F22E8453CA38684F8F3B2A7226DB7E1EAD48466C9CF7C),
  (96, 0, 0x3F0E80E574456D8F8FA64E044B2EB72EA22EB53FE1EFE3A443933ACA7F8CB0E3),
  (96, 2, 0x96BB193383C6D341759E3A6A496B2C5D644B86EDF85671E8CCA2B955F7A7999B),
  (98, 1, 0x948719BBAFF6A981B28CD44AA23EFFE65B026A43EA0B49B23DA1CAFAF80DA11C),
  (99, 0, 0xE22FBE15C0AF8CCC5780C0735F84DBE9A790BADEE8245C06C7CA37331CB36980),
  (100, 2, 0xD032859C372E5F2EB131069805975E25472CCA542025F2ABB4DF87249F3C89D4),
  (101, 0, 0x311091DD9860E8E20EE13473C1155F5F69635E394704EAA74009452246CFA9B3),
  (102, 1, 0x2E2739C4FFE7A56077DACB4A992D48DD36934F12126FABD1655A50AA7DFD0560),
  (103, 0, 0x34C1FD04D301BE89B31C0442D3E6AC24883928B45A9340781867D4232EC2DBDF),
  (103, 1, 0x723284D28F50AEA2FCC6B989F5D1A0FBBACE2A8A273D519C44FF7627F6B22BB8),
  (103, 2, 0x590B7E289DAD92D3501D42333647B2DFBCF8ACC17E2F6DEBA298B5B3DA8AF498),
  (104, 1, 0x1AD0CF135139727178F6D8AF1882047D86DC2B7714DFDE17345B5DEC15A593F),
  (105, 1, 0x330D232FA1CF7D21DF057D63DBB17512FADF69E1ABB760F26795505BF4F97B56),
  (105, 2, 0xDAD8F272F2DC12C204E5A440CECFD6C2780CA2729778140DCC405137066AEFA5),
  (106, 0, 0x1FC757D383E4250772310DB34C1E79F3888043B17BCBE91490C7F04F8ACCB725),
  (106, 1, 0xE357D4F2414A6DC1A9DF94C1B9C61DD876FFEA11E83CA551B5550EDF4567A1F8),
  (107, 1, 0x90A8B67ED2E6D15499CB563CE7ABB401CB65335BB7CAF16A57F696886D76DFBF),
  (107, 2, 0x979ED571B8703300B43E25E7890E6DD7E06078138B8EE78D35D2D85128E86457),
  (108, 0, 0x7E660BEDA020E9CC20391CEF85374576853B0F22B8925D5D81C5845BB834C21E),
  (108, 2, 0x4B78EA944808823C7FBB604FE468681ACF0028D605EC671DDDF4999401310E5E),
  (110, 0, 0x3BB9AEC1F1EB9EC7FA735FC4FCD0AB7C7B00F024A9728087F745DDAA42583D11),
  (110, 2, 0x7633F399A11E6557520A06F41990AF370FEAAD0071FC8D5EDC54C1E423520502),
  (111, 0, 0x7461F371914AB32671045A155D9831EA8793D77CD59592C4340F86CBC18347B5),
  (112, 2, 0xEB6406FC86EA0E83A711BA0F6A720C113FF2CCD5FD0225D368E05449843998BC),
  (113, 0, 0xEE079ADB1DF1860074356A25AA38206A6D716B2C3E67453D287698BAD7B2B2D6),
  (114, 1, 0x354B900286B408CF28F42F8692CAF11374DE94B54BB9F44CE4C2C3FAD4B5C147),
  (116, 0, 0xFC6040FE245682CDF81EEE193A3AF355EF6CC374CE1438469306FE7F8957F489),
  (116, 2, 0xF175E7D28A49E85358771311D05A5EE659CF4BC3DBF2EE681D43207583F7B1D0),
  (117, 0, 0xEAA5F980C245F6F038978290AFA70B6BD8855897F98B6AA485B96065D537BD99),
  (118, 2, 0x6EBC80CB824D2A30F0B1AE5DEDD250AAB4D028A9EA99A49721A5E9A12813626E),
  (119, 0, 0x78C9407544AC132692EE1910A02439958AE04877151342EA96C4B6B35A49F51),
  (120, 1, 0x327C7AAE8A6D575ECE098F71304930AB3AD5D98A19DA9F980A1455840FB94AC4),
  (121, 0, 0x494F4BE219A1A77016DCD838431AEA0001CDC8AE7A6FC688726578D9702857A5),
  (121, 1, 0x4DB9267BB76C2C02CAEEAC7AFF3C2D67BFCA43EB42C7F9F11FEB25A8FE399D2D),
  (121, 2, 0x68F78DA22EF22C8D1E347B4CBDA8E8983E67F36642C83F866DAF617C919E075D),
  (122, 1, 0x3646983FE596632B49B59DA1EA1502DDE9BEEA906104BD4978C0A04EDBF81896),
  (123, 1, 0x4A23F26EB70F60AAD12CA4FD8A8D1E86DF5DAED4C77E1B62631E0D8332FAE1EF),
  (123, 2, 0x1043658E3B49C6E8C30B680D61243C2F4E203F40DF873D8EDD95D41570E5308B),
  (124, 2, 0x110575767EAEBA3B769941E0D4218BC09A76E0F757A3202397F80188BF3DD977),
  (125, 1, 0xE378CA57B07EB88CFD6D55FBBED899BD82F1E9A3CCF762F15A8ADD0FB9A43852),
  (125, 2, 0x586E1F71F4C61C15F9797AA51368B6565C7F144D20B192F657BA46AFEE026675),
  (126, 1, 0x6524B316706BBD8F61E49668C306E7A301A9654F96A671C0E92F1D56AA2D2D4B),
  (127, 0, 0x841D6063A586FA475A724604DA03BC5B92A2E0D2E0A36ACFE4C73A5514742881),
  (127, 1, 0xCF1F4919C237FF97EEABB561A27043DD6645A5EA00B6172BE6B55F70B1038E42),
  (127, 2, 0xACC3568298410620B6E20499838BFFC7071779431EA67E04348366383A88419B),
  (128, 1, 0xF00EE5EC18F6F3EDA29E30E9F322AB3F3EBAA3204D6066F9C33D662D9A62C7A8),
  (129, 1, 0xAE603051B2F4B86CEC40EB1108F83D57A9483F70013258A698466755B50611B8),
  (129, 2, 0xF30A1474B2A1D5BF9DBCABA6FE6BE4792E8C8D0EF5A4E90B7AA86DE373EBC5D1),
  (130, 0, 0x9DDA94404337DB1474E67F1D7052F398A0E70ED205C5E94D6E731B06C6F51CD8),
  (130, 1, 0x59C4859CFBE01B334EE7B009E1CCD60FD51F730AD3FA3B48FD30FF529D59EF41),
  (131, 0, 0x36E4641A53948FD476C39F8A99FD974E5EC07564B5315D8BF99471BCA0EF2F66),
  (132, 2, 0xCDC20BCD6BEA8E5B459962A81C2529AF7A0884AF0591CBC07076249D589D10E8),
  (133, 0, 0x336581EA7BFBBB290C191A2F507A41CF5643842170E914FAEAB27C2C579F726),
  (133, 1, 0xD993D5634EB2FE6B2A14DFD2049919E9F71F4D9467BD8CC08DADD6564F8BDB24),
  (133, 2, 0x2335D27E098D45E245298E8B065F41F9137C7A298133E1EFC3A701E5EAFA29E5),
  (134, 1, 0xD234734B7C40D4A8A0345FF506659445C2C29B3B1265E8155E57C1B89F73012C),
  (135, 0, 0x8AB89816DADFD6B6A1F2634FCF00EC8403781025ED6890C4849742706BD43EDE),
  (135, 1, 0x5912D201398FF7AA92B147FC90BD78D58762FE8C443EDE72A7A81C5215820AB3),
  (135, 2, 0x1C3495E7EB90319ECB5C54B3A0419AA67524F14DCE5890C8D3C0A13C7EA9B29E),
  (136, 0, 0xF25F6E271E231DFD5F5F8D2AAF30FC6DAFE835FECA1575E93F667F69D0D97018),
  (136, 1, 0x60163E62A973F9A90F90E00D20914234F1C4977B9B0392B03B9698255D2DE68A),
  (137, 0, 0x1E33F1A746C9C5778133344D9299FCAA20B0938E8ACFF2544BB40284B8C5FB94),
  (138, 2, 0x68D1A080DA6AF441E1033474C784F53254573428704BF69B7EB7520B73390890),
  (140, 0, 0x9358BF4E626CE79A888C0A54CE408B48FA4ACB89CD7D9487B92D2F1129289FA9),
  (140, 2, 0xAFE333E3FD90C2DE90988E489CD74E75944B3CF2CBB5B88D0BF718C4688FDF20),
  (142, 2, 0xDCAAEA32690EC119ADCF14F9B4735562874160D832AE3C1D3DD8EC9015165599),
  (143, 0, 0xA0B1CAE06B0A847A3FEA6E671AAF8ADFDFE58CA2F768105C8082B2E449FCE252),
  (144, 2, 0xA0E059659D7962545A4311CCAC4F2AF2971F94E9E2155A1D65FF6E1B1544CED1),
  (145, 0, 0x4E8CEAFB9B3E9A136DC7FF67E840295B499DFB3B2133E4BA113F2E4C0E121E5),
  (145, 1, 0xBC1897C132FAC0EA01EED3D57DA19C4164B482A4D1478DC3BF20E9DBFDE99F32),
  (145, 2, 0x3EFE998F13515574C734AC3403DA6128E6B19DA77CA533F09FCB233E41353B18),
  (146, 0, 0x7B732AF34077F33108A0E679D9EEA6A81CF5E707C8F3050D5DFB298429952152),
  (146, 2, 0xF4777CA8DE1D21B82B61EA9542D7371BF79E46F05FE0EA43D56968C3E2DDDFCF),
  (148, 0, 0xECC99B0CF89EF1412718197EF17ED0876F02C24FBB10AE46DF051B79DA14B6C3),
  (148, 1, 0x26AEE82BAFDC16BD36D96C9F16CA36305D87BE3D6DC95CE99F9960143CE31967),
  (149, 1, 0xFD30A5A0F49EB6B9A784C4C2FCD92DC8C6B54E59EA758A7C505772456795E4FB),
  (149, 2, 0x18CDF9F490F4AC6933DB5B6D566D3CB3392BD47D69CFBE085EA3A42A0A2EDD8F),
  (150, 0, 0x1F6014569D1203AE0C128AC00A41097609B16386BDE7F857B908EA95E5EEBBEF),
  (150, 1, 0x485A4830052959CE2067377B4E519C27DC42DA3FC20B5633EA822966DCC11885),
  (151, 0, 0xAF8ADDBF2B661C8A6C6328655EB96651252007D8C5EA31BE4AD196DE8CE2131F),
  (151, 1, 0xA3E6042E8453358D32939D42B1F6DC9F94C4A202C67791DCE2A5A46CE018A10F),
  (151, 2, 0xAC8F1E125046ADE861093A57EF4FBD0F461B5624739E3C64D288C4B293054430),
  (152, 0, 0xE19D8D416B28EEEFB603B7D5153773222F127B76FF24D7B8419EB6997DEE8D17),
  (152, 2, 0x79BE60FA8875E4ED673A5FC04960EE469B839BEC2837E7BFD6AEAD2C0DBDE536),
  (153, 0, 0xE3AE1974566CA06CC516D47E0FB165A674A3DABCFCA15E722F0E3450F45889),
  (153, 1, 0xF52E9F158BB99393A1A374F724D1A0E16F23971BC4EE70013A99332E41BC1E6C),
  (153, 2, 0x9EDB2D0FFEFFFCBF19774345D1EADB8EA67C5097E14EEA05337BE9C6D4F853A),
  (154, 2, 0x4A6D1DF91AE903919CA1B8B8467345C3FEA4D6C88EDFDCEE6962E88544369867),
  (155, 0, 0x591EE355313D99721CF6993FFED1E3E301993FF3ED258802075EA8CED397E246),
  (156, 0, 0xA8BE67D40815919C5F13C7CC84C166D55E603EB6750077ACD7A17C18F15A3699),
  (156, 1, 0xC0299524FCAE46C23336C7FA6A52038A353CDB76C654950C10DA0ADC990DFC68),
  (157, 0, 0x11396D55FDA54C49F19AA97318D8DA61FA8584E47B084945077CF03255B52984),
  (157, 1, 0x4EFB7B91CC7824BD7AF4013B68B15E9DB19A755D33C56AAFC9F3684BB171D322),
  (157, 2, 0x9FCB171835E28EF8937155517E75C70053E005BE51324C0B2E8FA780F8D8FF89),
  (158, 0, 0x915050C28C39EBFD36ECBE198E90FE71A53573822A6E94B30F734AFB0A29F390),
  (158, 2, 0x67CA60A456CB7DF9BA9BDA836F7D9DEFCC5594CD6DE1ECF48FC40ED51E3E6456),
  (160, 0, 0x308913A27A52D9222BC776838F73F576A4D047122A9B184B05EC32AD51B03F6C),
  (160, 1, 0xC82A5FF79D0FDADA0D3BDC3B9804BD7DDF966A18F21AC44EBE816B23F76DD367),
  (161, 1, 0x86E46E3FB68C5EFC5FDC7982ADC95FF2C89BE1C3873481117891D6A3873F0555),
  (161, 2, 0xAC948D07A3699313FC79EC0AB843B6493BA0888CC880BE76450F30B8FF8432D9),
  (162, 0, 0xFBAF4EB5BDF8FE9397A3B8BC51BFA27183FF4AC34A966EB822109700780A7943),
  (162, 1, 0xACD3E62B37B1B35FADDC5EC7B813A832A97BD588201FE4A6EFFB9D2BB9D0E03D),
  (163, 0, 0xC533E4F7EA8555AACD9777AC5CAD29B97DD4DEFCCC53EE7EA204119B2889B197),
  (163, 1, 0x4E21B447ED1E98C521F685E46A86EC304BC77B65E34409119FCCBA3951745E11),
  (163, 2, 0xECAA66C0285C11901072026F38CBEA163663A59D5068086FBE2F34298601E8B6),
  (164, 0, 0xF62885CE55FF7BE291DD96717159E106B77BEEB53920DB82A218A7BDA715E7BA),
  (164, 2, 0xA0A74CC84D3C217364FAD54107CBCBE4433EF6D35E4BA51431D29EDE88F21BBE),
  (165, 0, 0xC14F8F2CCB27D6F109F6D08D03CC96A69BA8C34EEC07BBCF566D48E33DA6593),
  (165, 1, 0xEA1549AEBEDDB465440C5CC18ABC92100A81F82A835B36B2B676499AAB2D5FB4),
  (165, 2, 0x9D5BD5E746FCE2BAB543635A506A4858BC37BA08DE44D905422E1D620F836E8),
  (166, 2, 0xCD6E9481D2A97BF74FEFE6A7FF9EB87713358F1DE944847470AEBD6D081528E2),
  (167, 1, 0xDDEC0A025A9663E0413155F546F2E8B00A60132E6F43A226048DB17D60E86D0A),
  (167, 2, 0x7B4832F939A2F7CF040C6280BEF605F5A908B2E41AC36BBD173057529386A465),
  (168, 0, 0x328BA6C70C404497A663505914704A7B695331569D729745BAA1F1CDCBF2D359),
  (168, 1, 0x45C7CE6A24076C21E9E838DDA86390789175D11CC5EC9B887C866651549FC9C0),
  (169, 0, 0x347D6D9A02C48927EBFB86C1359B1CAF130A3C0267D11CE6344B39F99D43CC38),
  (169, 1, 0x716F979A224136F3106774276CFB21662B5C6D6F45A9A28734EE39BAED4B614A),
  (169, 2, 0x5A12FACBDAFA3FE5039D05175D69C1EAC199568E5285409296C68C4A7570CEAD),
  (170, 1, 0xF11F0315E0E21B6B41CE99F7F546AE8363997BB1FE7F225528179338F42F0FAE),
  (171, 0, 0xDA6545D2181DB8D983F7DCB375EF5866D47C67B1BF31C8CF855EF7437B72656A),
  (171, 1, 0xDCB55A2FFCD0D49C50EE5945043C21274C267D3A80AEB2279D49F3A2BFE65629),
  (171, 2, 0x48E55FFDEB11728A2B19CA0785D48671DF5D1B13C01F8508DD571517C4A73CCB),
  (176, 2, 0x85989FC8855B825CB7EB949424761BC17D3F3D7DE146EB0DC81E9830368CBF4E)
]

private def negInvB257 : List ℕ := [
  0x1D3AEEACBB3FEBC7CA14A4EF5FAD6D59C2294EA19C17717EEC19E8B7349DD85F0,
  0x1085D3C959603C9C998004BA835A8D4C81020ABF6B2DE05E1D5B8AF2A26BDE14C,
  0x1DA78A05354102554E92E101C889B8530317E6996ADFBECD253ADC3AA6D7DB0F9,
  0x11580A6401569497BCCE2352E0C55D7F92E205724F93D75D0A8D6C67890D5A4B5,
  0x193846CAE566294583F92F06DA793558AD5A6A743947495869025892078B23929,
  0x141A1B565D42A8CA3A297DE427A59F4FA82C5606DBDC9FCB377E432D0348E262A,
  0x38CE8F0024F342ED4BB9A1E8114C1E42573576983146BD0C643FBBEB53B7E343,
  0x165ACFAA435F5F5ADA4F7A3834B7A65C9861EBBEA45D53871A57B8654A6B2B21E,
  0x202F54667BA5EC0CCF2F5E393B6551BF48DB9793BF2D02DA90C4C46A2BEAD20A,
  0x62C1D31B0B885F963091B44027E0B3D5C1C67153AD48CE52FEFDF5A4283DFCCD,
  0xAC0433FB94E044B992AC2DE2C213DBADF7ADC5DDE92BBF432C6552DE4E933C82,
  0x5E2D447A4CD2E05C8981AB5791C09088045015D7E657F81504EA510650B6AAD1,
  0x181ED2D44C0C3EAB2E98D44B3E3C165A8E636B75603BDA8EDBD1439DB472E4921,
  0x7890DBC332D268E7FFBA739B69BE23B2C7DC37036D653148D9F59C54EC958B0F,
  0xAA25B0F194B383C1ECD0C3FC3F0AB59849EC303D47595AB306DF86E311B973AF,
  0xCF463CF368E1DAF3CE1334453BF434CAC777F762DCC5161BEAE8443F9B4FF33C,
  0x8A3B7271994603F710535BEDE17E9EA77AB6C4272662D2D2BA9599C1618F7889,
  0x67CE6289B0A7F560D918E3693B96BC6DDD9D2DE6E802AF5ACC7A368C8BE603B5,
  0x14D1B3991ED1171BBB742ED34FA063BBAD2BA90690AF6995E173D2CADA7E85BA5,
  0xE16513C804310252A9BE4BB72DCD19E21405F852D8DFAFC1B4FED94D437E68B8,
  0x55F7CCBA1ED3117622F3D758F961F4F6E906596E8E0F5C2735758E2A957324D7,
  0x92919C788332FE78B2DA32EE8708FE1A99E807F62F389AEA9795B7A55CC7CCD1,
  0x11CCA120F4DF2D5ABD994407FDD18E3406E9DF8C009C94306E8B4CA05C26F357D,
  0x140FE87829179EE32AA0954B97902C7AFFD034B903AB8747850EB88CA286E8AE7,
  0x3D9FF96BE0D19B2B5098647C8F1DF2396377E61A5F385A76C1DEA770174604E7,
  0x14269943FE19D9960132982B5C5170FEA7F54E9D66733232192517536C7F8B193,
  0x18B3D1A0026533B3E0DF1FE160FC766049393D04DD6AA29223616095ED2A930CE,
  0x131FECD63B5CC582CBAB1CDED374E116D07BB0222422221ED79309FB2DD6D2FB8,
  0x144B96E1935A98743654F57EAB8990EBE53416CA4C12355F3C35099E06A3331DB,
  0x125B6472D85633BA023A94EC6FD703007928E769D64B1733F01ED969930CE0FB8,
  0xDE1DFDA8076FEAC257CA21830860D43E3F100B2048BD61F82EC4E93FB774D16,
  0x9F30BC7369199BE02B1C219871210D3107E58E4CE4B160A664197BBF832B6A4D,
  0x109BA872BC82488A7DA24E3E391FFBA1CAE1BD26F846E3223A3BB7AE70CCF1B7,
  0x581FFB0E5077FDAD73092BC9DCCB5944A1FC4F68C448994F9250A2806118E459,
  0x1F66FD292A9A584CD4A8CD40A87059D31DFDBE15D63A67F80F541C5464E2613EE,
  0x994F26433DBB34F4F506EE1EA339992D8D7E799F17026F0332C9AC412AEF2377,
  0x8F5272B3E7FA14EE7663BC4B80039A7C622B0B4F0C421A77E98E291999C25E5A,
  0x1A935402F776DACC0C5DB3A3CC20DBE7D95327B541195ACBD938B4116E4B4A18D,
  0x14C5C041F94534E726ABDD0C2D17ECDFFA83F7897B2C2C9FA7ADF77E9F841073,
  0x31029AD5B8E79B3C50480DBC2AD991D8E7AFE2ACBE840D7F473A284008377F13,
  0x8D07F601B1977BEF61DBE60A48A4343E86151A855F38450027BDD53C67A54DFD,
  0x16B2F57F754180C7D9E54F34EB39459B8205A9003870EF18A439C27C9BDAEA42C,
  0x1D491FE35D43AE1AC20B57AC49E7EEE8AA438AAADF9694CE312E25AD04584798C,
  0x1C0D0685B09AAAC77E9A8A563A0E490F7D8E2113C9BE6F2015D33D1CBB3FAA928,
  0x14D838D0205B53C0C6FC59996821A55637C548F31A1FB37DFC9FB9ADA695ED640,
  0x667E653E18A9D257B4B1F407A218C19C99E2552470AD11F3FCE8A3B45BC4B0A7,
  0x7F58577854143A9B32D84ABA978433E8E574193144E14641541EC1322F1BE006,
  0x17ADAF83BBA3E8B25BA4C53E9076386EDE6E24CC122B713E46E2E15B3078F0FE4,
  0x101CF82005716BF19A6A0BAFE3DE541E2A6B8B186E14AF241906B642F5218F812,
  0x5FF87B30E725F4A7EF93D8D3FE96036538259C429B764286E0E3E93FA12E3F69,
  0x67F9A4AC63BB4F742B201A299C358C0B226894976868FADD50F3B41C1C9DFE23,
  0x73D7E179099408DD56F50A2042DAE899C89229E05F0A875D4D3603C9989415C6,
  0x75B968622860BCF95B9C7355F8FBF97D53B68079F16BFFBD29C1BDFEF0243EAA,
  0x1F3BDCE5E5EF35B758AE556BA0C01651E85E7A71B4C28325E2F8422247CBC498A,
  0x1429DB982A47371748918D460C380E86BF136985811AE9A7815AF3B447955D768,
  0x19CF5BD58B73D6391E16BA45B0E512E9F318504F076743DAE2A90BC12DA8FCEC0,
  0xB9864115956C84E6DF3BE3F44FA9C87D062FD70E3BC65C76938F33A216A564C,
  0x1FEE5606311A873CBF8F40485ABBD31CF2E9121797A331CEF5F2D93847912E9BA,
  0x1E700B0D67FEF317256FA08C985A81134DA4D54BA53FB5AB9863DF7577539936A,
  0xF56F0D7E7BB34754FA6FE1E06B0FB067E20D0ED0485F2797EBD068483BAA5775,
  0x107BD1E50910F14CE98F87BDAB23BB2F675C0654E676B4A477BA56588E1EF6D7B,
  0x1EDF194A302A74A178B01B5147BCAA27EEFC9430D8D2119C1CCBD3FF1FD6039DB,
  0x12B5D34AC2B4164479C41E36C5E4C640A8234C56A9DDB22377CEAF5283D4F4527,
  0x44684E5F3A5C7BBBE8A9B191556199E65AFBDCF802B216C1DB9A0250BB2D3CBA,
  0x8EFC4CFEE399F2E9E9678165EFE1A234BA4F830A9CF8579E7AEAF7F5481AA587,
  0x91B2BB22DDE0E395340B37D44935828F9F38BD1B31062392CCFF416EEB840576,
  0xDC51203B24B45E423ED2F83A623091F928AE039BA07DE5CB5414BD1B07C477DD,
  0x165576C5344C96F33546383F70B5B86663BC094B7F77C801EC2BD17AAF434DF7,
  0x1392611D224C910810A137B339E406ECECC6113F964ACBF8A74DB352A32639F20,
  0x1B797A78E151A9A9446940218AE2B61EA2851363118B0B2A5D25BD5A78A04E0AB,
  0x7DFB9F69BDE9591E79769437F777BAB5236BF49AF12DC15AF24E12347800F2B9,
  0x10758C40047E7236D4AA13CAFB03A7E0EA0DEFE55F41414DD26D1C95463DB7901,
  0x11620D619C572A478DF036EBB9E083A80A99BAE80146918F52F424BF1C53CE525,
  0x1774F8A4A2BE7564FB84E31F0E784FE9D41A4067C233A5F466B991D76456864BC,
  0x10B639AC1CE67FC9C6F08ABE1426D79097E0436501CA2E2D9FB7B0D81BA21CE62,
  0x52EBFB341AC71A02332FAB2506125967725ADDB9FBF2F134577E576B2112CB03,
  0x88905BC21F47239F1AF95688DC7050C9C68C879EC66A4B7DE49080EA167F3F68,
  0x1384AFFB4D83AA5E248FA977E2DD19CA6C8DBDE08F84258155A5F18A57EE3F461,
  0x1758CC24AF0E7400146A912E8A5547BF241D177689C0205F6C89D3CFDCD685E11,
  0x18EC4F185D2A5042F6A7CBBCA6727B976783C3213F5B1D748610904D1546C0A15,
  0xA144D38C2E691CD253913DAAB36F51EE7A27D367E7336FB7244F8C77B1915687,
  0x10860F9D478F53B22E256A91CA428E813E5B0771B3DF01EAE32576DAE5DB3F4C7,
  0x1294BF5B2E0CB272781027D4450DD877B5314617C2477BACAE54C135C8B54E235,
  0x74E3F6226F4765F466ECB5BCC87A0D8CE3823F005C47511E2F8E6783432C9BF7,
  0x404CFD8602D5E54BF4273334F39A1D78B11A2332DC37A7A890181FE0F57F239A,
  0x32CEADF8AD578E53510F0A21C7C88500B5483AC5231AC80E6E70EB7931EC2EDB,
  0xC464A7E315EB73452B58EB4D49FA0802A7CEF5D329128BC21A41D38A8FA1F456,
  0x145CC5D54A9E168BABC199A0B79DC466D8B504154628A7754775A77D3AC0E1138,
  0x7A06BC7A3192B7F9C10F234E41B850AFF860BAD8A4EF566233BF9EB5B7E0A8A1,
  0x161493D3E73259FDB9B532BF6A9B1D840242ED974C60DE4E04EA1A06F51CC6297,
  0x1213AC6D7FF0C5DA99D4B376AD18A709D942FB9CC8B5A231D92BCAD8A6DE4D1C0,
  0x151A8AAC984EF87E3710950F1397C36AEE94563EEB271A13EAC3FB68E1C0D68C0,
  0x371E4F7C5F267BD7D4E4229D5EBC757D176E116CA85C4A6D2ABE33BB73755A6E,
  0x1818AD3BAAC921B4FA7C97339B6A4C4262629EFB928BB1E3D57E616AF7A3CDA1B,
  0x1B47BD283AC388BF5BB1A52B9C5463197DF8610E0DA9567A492C3694AE6514847,
  0x8910B7C6C990EA90490A17D71984D13871DDA025085BD4DFEC03CD37CDF894BD,
  0x7BC88AC12C591781D05A6DAD887B6AC5B57E64E8D7F5374F5A00374E6018F804,
  0xFB1155778B32FF77A7EA9984D5D29B4D118CEE8EA9247A35C3EE58A4893ED61F,
  0x77D27695EBDBB94284BEA12AC9402E5CDFCE6D9251A687E4D675A5A43F9AF188,
  0x8B082C0B7213E037EF4604421783C1894A3284F108822E92E32BBF4605BB8CD6,
  0x1754E473CDB9E67F89180564D563B7EA9C564F2327D6A9B672F818A4F85AD3AB2,
  0x2C0EE58D6172D764D7D5528B98153C20CAF118BD01A023FE7E7A572FF91A12D4,
  0x6375AE74BB419505482AB190281A7CF77599890176B1B8A2D1395D2421B3CF45,
  0xE87B01358F8EAAF21F99C3BD7F0CB6CDC842D8365E120B07DAE11493FFC58549,
  0x81FBB03159D42428A5572404CDA820BB653B22CE12BA243657FC1BDED303D6AA,
  0x9F4E2E0CB3D646E72F327CF5130FB781B16E3A07566FF920A06895FEAFDA6109,
  0x1DC5F8A252A7B295D77A93411FE7A6BA6A1DF0798EE1BD18C00BE57DB9601F7DA,
  0x29EC072B97C872B69BD0052D3C1CF0AB755092129F9D82B7FD0C77F0AEC2806D,
  0x6F36C60ACF49D8C6AAA9F83154B7412E2772F86AA632A333120799578EA388D7,
  0xC7B49C52FD1D039EDCF58C7439B09ED183392811DC60BAA79C12346C8A4486B,
  0x11DFCEA30E2AC9925805CAA18292E353FDFC70ABD0A27AE5150BED9D5BCBDB552,
  0x662298D642DF9A36A6BA16B62D0029056190B9545DF18BD001D2457EBB2542F9,
  0x112F3C68F8BDF34B39177AFB16050DCA4A4F39CE35A06E2EBA32C99019134DAF7,
  0xF83F80F987425FFA035E0ED30AB86610F3B7B86B48F473D96890054A228754A8,
  0x1CE946FF740B1FB91FD4DFDFC8F4BB863C079470E386DA721B0E986952F9C63B3,
  0x8F29049E0DE8836B0D2EBD861457C6FC2DB2A4E338A339F85BA91EF1ADE6A86E,
  0x123AE258C20E91F06FF47F1A5A5C702B2187AD7057D3A94A4548106EF1B23B246,
  0x1B14D3B59F5EBFD4E1DF88166E869EAB6A111598C267D2AEEF30083333E407C69,
  0x12CAC68D90338E275F734E8B1972C2CAB5D83CADB5C1CBEFAF598CAB957726571,
  0x176F4FE2FD3E71D53E422C18D4B508B05CFC37D2FEA48A7B07010151FCD08A0C8,
  0x1244247A92E68BF92069FD73E7CD31100BF0B01BA9F06AAD8348A0ED1A0E0D99A,
  0x1E1FB3ED3BCB2760DD8F3EB5FD00B2F96D5425640E45936EED9FED5E0CF6C10CE,
  0x179951D94B2BECDBEF67CA211528CBDA0FDFDB07B5AE9DAC7B91AA775B6ECC1FB,
  0x1FE17DBAFD175BF82B759CBBEABEC4FAA42F78876B8E955D0DC9B5BF0386CD910,
  0x1EDF8053D8C5CE1DD8038D3492EB99D2725AE82E5DECCCBCC4801A78B2D68B97D,
  0x12ECD8245BB95BE20778F933D955742ECEE0BB2AA5B5DDFA58FD9F169755DEA47,
  0x4EF125DEFDEC9015ADAE1D5A7C9DF305553847BA659C23E9E8847C6A210DAB66,
  0x11B145E1C0AD561CDD80E0289034B1E5C3F2E1A98CEAD4A5F44FF5DEB2CEA2E83,
  0x285657732D419F5B86DB5F461AF5779D31CE96CC2C105838397AACAEA12CF8D4,
  0xC421B82E6E693D17F75A4C2BF9191261640834BB5DBD8915FD016C08A2B800E6,
  0x1E1C38F7798AA2AE0A5C447738943998E97F180F33755E490C326D6AA6D64D5BE,
  0x58F8663F1F92E8741520DBF1F9ED3C3D01C803F914164BF124B2A473E134F313,
  0x6C05D77826092B08F2E31EF3B28B66DED1FD08FC856CDE0440F3D1D1B742AF5D,
  0x1440F1DB9DD69ACAD31EF38352F4BA1D2AE2254C17713CA8D87D770EC50E082BF,
  0x16EFCEBAE377295958CF50F44E9B8EFEE187350B1452F4E881BF0594486A92EA7,
  0x19AEAF221197AC7559BA5C3F2A44752C61C015964F8E840C3AC9D8F4CB4586FB0,
  0xF10F00BF1DC153F828CB7F67B155899C01C8C1ACF19AEAB69A7FD6659C40962C,
  0x81B9C816F16D6BF5AC293B77B0CC51C6CCAE5DA780E79E3FDA94EFB73FA34E71,
  0x56AEF02E99F135A8758B72887622DB06F47BA2D72A9F09E6089DB1CEF29DA59A,
  0x1CF443FEC3E591DE0592D1876ADFB74683607B207BF389F44AE8F76AE43A4D5D5,
  0x166CE9AE9FE91D6C652BB8E9A476C0F417A4DF4F1E8B1B9D4753DB1C9FB1B992B,
  0x9F2CF9CD5A2628FC8F7B424CC2397766C39216FED099463D3784BCCBCC24AFBF,
  0x13A8502EB420DD8B561D55C6DD32493B9AA9AF0B54D7E69176AFDCEE0FEAF54FF,
  0x43C6EFC7C65ABEFD3652747B6DE1AA05F84AD1ED97D6A241F808D2854DF963E7,
  0x675C27784A517AC3B453C1D21842BD1103C0C4FF44BC352023BEEE857E0F6F4B,
  0xDBF5820977E90453063EC7FA6C841128F6FF59CA69F6BE079DAE499B2B8714F1,
  0x18DF5C8AADD09295FF697CA3526D709620AC99B02197AA6DFE09CF23BF6E950A8,
  0x9530FCE775818422E70F1C01B49CFB0312461D7FEDBC9668A226DDED5BED7168,
  0xB4D88CE8F36999850D9CFE31F2F473D9CF298DE734EBBE29013B497EE8C0ED79,
  0x1EEA6BCE888915457A2CF11E016EED66404EF080A4A64CC5CB765678EE2F48746,
  0x4A5CBD824A3EA0066F7AE71AB13C412BA2C8D2ACCA8E565A1B85925A6ACDA2B3,
  0x6676970B79B501AF349998ECC527FC4602871AF74DA4EA1F3149E05A2635E811,
  0x1BB36CC8338096DF4118C0BBB66B385A67F0A2EAAF39E38AD8BA1CDCF5C298D84,
  0x27E1B4E8FFFC486F8463114719A3DACF0F52410629C6C409FEB6A60503B36464,
  0x1113B03CE5043F50BE8E8943F8FBCF2646821C701355637711EC46842CE86E88E,
  0x1BCB3AA3CB48C76CF3C539AE9164E268901A66F3B517DD9D6917D78578A5A06BF,
  0x11DEC7147E0577B323D5A4D38D9E10ABE8DA99C2D2F3B94D60200F338E291712C,
  0x1F83D7F709731B68C7F84DB0C42BA23A40BBA016BD6740133D0AB8457524505B8,
  0x138AE7F4341CDEC9D8B7361A25DB84C47A3A2119DACA2F2499E2721808B971429,
  0x1002DE97E274427F80B53801002390A9F308DEEDC5B7707B4A749C3A8FDE6CCD0,
  0x161358838E30DA934C0A9FAF43667C01F3D5515231A3495945FB50FCD10911F17,
  0x1F322B35905D1496B546546BAEE735A9B41A8C64B71C2CECAEC980897628C26D5,
  0x1507A4826DC9E3DB14454E858F1E600DC7204B918344F1C37771565378B9BD380,
  0x19812FAF95AEBACEB02A7C43E160B803B05AE199635D432D634A51DFBDDCC3C6F,
  0x195329371AC93A4831BEF5C5DD999A687E0E97DE0BE2A20750DD1351454DB2A66,
  0x1A6F3B64CD14E57E9F1B750920F0A83229873F7DFA6D6F806ED39A693EA504EB3,
  0x1A50335331116B39C83E28BFBBEB549738CFDB361E360187954F38AFBF9A42D96,
  0x11E2F5C54F52FB622914BFEA165C8184CC9190B6C9C6DD4741869EC2DF2B7CC8,
  0xC8B1C9143301D10834798FAE5D1D9CCF9EBBA2E6FD9925C59F3F7BC53829B875,
  0x347963285450E97E39821F7885FECD247C361AF511A1CF2B441563F917220969,
  0x1ADA6AD22D5941454843539AF86A6020561536CA1E1A086B719BE40A69EFD07A5,
  0x1EE85B52808E71003969C34F5CE1BE20E22273BF23516FA5BF4F889DDF44C2E61,
  0x14F6247961DAE418C0946EC58844DFCB01FC006F6AC0D260339CADE16757F7AB1,
  0xA4F6032AF36FBB87ECC8E0B86BBA78E1AD634C6E37DAC5C309F5EFB45D4A2234,
  0x12428D0E6DA106E41F159A27CCF6F9DAA69923B20513394C752B01C2FADCEFC9F,
  0xA6B0BCB29B207B6BE044CFE50FA280F0ABEF10EEB931E5F8F3E9736C258CCF14,
  0x5D4BBFD420EFC3CFF0086E90A91A56304A9BB9A50D6BB6401FF71AB063443074,
  0xC21930E580AAAF1077B08218F2A4B973FFCBC4265689F45A430EE7EBB47C9BAE,
  0x6D6496F6DD38B12A9B512CB15D863AF2F56AA28A6856B068819EF144592AF0F9,
  0xE0E5846C8492F6D45912149505ED8B73A98891D9993EBFB3FABE01A4D59AAA78,
  0x781ABB2BDE973AE6025292F8650EF6FCF82BBACF2F23DEC717AA09C867D18137,
  0x3F390A3DC0685406CD179FFD53B50FE881F1C5A5FE9B7F50C5A77AB2473791FC,
  0xEB9E51500A2477B0F9B869FA0DC300E9C54BFFE5ABA795D6336FE5E16200026F,
  0xA24BE470A3FCFF445EB745B60F526BA11284D4FE7CE18CFE2CF4E627594771A2,
  0xF5A6CBAD914DC04443F7FEB4750BB1184AAFE2A925B18050E36A6AB9C4C85932,
  0x194095CA3B1BE369A9FB6C45D13DE507091300484FBFCB7E0ED3E3348C21912C,
  0xDA481870835C47977A94147CF2CA912A79CCFBA1BAA12BA9A5A9D137AA6D4173,
  0x1309DF445A71D02A6891CDB552B4776613BFF286737E5FD97BAFCEB67480EBB0D,
  0x1F2692970BBDEE48B9E13D8EFC7A36CBAA4F52D7BBC1B63C19A64231861C0AE6C,
  0x1CC4BB48B6D4C980990A3AF24863338E0572FBEC25FEA7A769A612219E39E9B74,
  0x1C6CDC18D4D48725B75D5C7D09D99ADCC2A50F4781167B57ABADF791AA695AB50,
  0xCF1BFE1E6464C85EBE7FC58EB1A6D8C96D88532D2CE5EF47136CA6FFBE8563BD,
  0xFEF795EA2C755BDCC9F4DCC21FB01C40DFE704265C5681F328D2AF8CDB405CE5,
  0x46AD141E0B86E3C181D056C919888816BE156EC1360121DF62165DC96590D68D,
  0x258861C92905CA2BBDDDA04A50C975DF746CACB30B9DC17A0A67DA6C24D64A08,
  0x2FD6991F65C4E29489B15EF3879565D5A733E755112793D17B694D2E43754EB5,
  0x1BAA83EF210980EF48837CD82D52EEE4F3F41EBE6053CFFE6E6C07D10104D395,
  0x12D189D7049175A57939E668EB447E73E37B27CFFCF8DA124F51703C3F94DE0E3,
  0x15D3A460A05103D8A050808E7D19586498A1476AAD4540F7E80B22103F6972C90,
  0xC459C97EB56E28B2AC1B3E207FDE6B4C3CCDC654BA55972CD48097E3E775BCDD,
  0x146E15C1C635EFFDEAFBF997E9D99DD4F237719128FD803906E0FCBA7B92A81CB,
  0x15EDC98E07833D7A7C4B7AFAA7143F5DC9FAE6AE9EC2DF0A5255A550A19D7FCAC,
  0x15A4E73FB6C7ACD16C375605372E442C8CE342E3F421DA1A44F735A53602E3E75,
  0x14F0A9D632C1C174F67D5D5E3761CAE6107C10A20D510665E1C824FFC286C1253,
  0xA411A2C5C1D3FF32749DDED220C1FBCC24C410701B003FAA322D2343E4ED8A0,
  0xEBF5D6A01A6F79BA0B9E53F3C3B2F039837CBB50A760FB2F4B1489C2E21EB261,
  0x4E021AFD92CB95E5F21AB10D7E71042092F3E42D2F691AAAE2A5D60ADE3C8E76,
  0x94A2DBCE5C32D8488EA4EB1988EB9BD81BB876DEA6C38036E8389681FD86C104,
  0x70795107977D65095D467D686FD79E491D4A31EEB1317B1E5CC04A3A980EDD59,
  0x1A7CBA42065B0755F03231A4C3539FC9F0AFC07B93D52F437E3CADCADE98FF7D4,
  0xFAF48856DC8FC2203CCDBD409DB2EA33A3B4028D11B850C90992F32467368F02,
  0x911344D8424DF4C65C8F7F6095E56EC24474C8834218285C7CB0024D95C1B6E,
  0x10A3C16EEFB3DDA6F0369393478E2560ED6747DFF8C09897DF95E45EF1A25DB76,
  0xBA1D99B2E8FDE5CA5FDC2785A1D7D2680BEFEE4D89AA54CBD3E3B214C0E5F13C,
  0x1E836D3E6005882BA97989E3D8138F81A0E47EC7F481C1AE1FBEDA1E1538D9D88,
  0x84B4C63FBB59E9EA1FDC038E9650E9684F1C1F444DA55A8AC3B67D73FCF4F6C2,
  0x93B453E807B8A5225DB08DC51595795BF557AE9334180810F70F58DBA65313FA,
  0xB601A6B80EF61F6646886CE809876FE16BA2D615E1FF4E6AEE45F307EEAFF0B5,
  0x41ABBDE3D381F560A2E9C9A9734246E502FA98EECFF59167805AF3872E822454,
  0x1E72E2629B4B5F2F470CB670962CB5E5B13C702BF4D5CBB96FEE53BD6488FDA23,
  0xC01C229C00A3B48DD982AE9868EAA4DAD7F6AB9E3E57A088CD818B8E4E3940D4,
  0x1EEF1811F2FC43888A46E0C7D25D79170FC10AE4F9F05336052794CD5DE6A3995,
  0x364ADBBA9A47A0B1A321643DE9D8BB092B89B7F95B5DD9BF81F193B2B667546F,
  0x1DF696891A2C75D9451AB5523F3F2ECA5659224CF3CDD072714595DD4BE1091FC,
  0xF356645C011EDC99315B0D8433DE3BB7AB59FF51532E40B74D3C53EB3ACED36F,
  0x5004B2637DC42648058515C313078E1C5FE6D6CC2E5D4497BD7B623869D3F869,
  0x9862BCB405131B0813BD9BA9E4C66A0A2F0DDF6D215550E1637241D7FE64E6AF,
  0x129E33E442ECD2565AAD3C8930056D1133B5ED8075FEB6DD6E695A05CE6B8D7ED,
  0x2306637EE97648E5F241D644E2CAB146150BC84463103A43347277BD3D9ADECA,
  0x15EF77518051DE4BC8457B76CE182EA9B2E52CDD92BF88FFD6FDC82ABB29767,
  0x58DCA02417EB52CF1E9DDEE47C31D9EC4B8FED9EB50FF8C0F811D60DF87EB3EF,
  0x1C2479C48B5C315DB35747E2875DDF874865AB0503C5A42C3E010B35C17478891,
  0x6BD66B8595A813A808223A5D48D6E558300AB65149ECE2ADB7F72429525148B9,
  0x24780E77C00AA41FEA940CB799B470B6EB429856C808DA6882E227C5523397BE,
  0x1E9194DC509ED7DA667A3F14D7CE0E81E45386042D565680668C0DA25F252C533,
  0x1D23E66D6A07953C95BA73915444938546D226402A0FF12426C7CC9FF123328CF,
  0xE879EF3C4945AACB82A98E2DAE288EE8D2E5D6646A0A903A69CEC111079E525A,
  0x1242A733E7DC7752C643AA7B219E23E98C776EA5AEFF5A6E1A99F5B686E20774E,
  0x1C00DB13871937FA766F07DEB5CAB46743BACB4DF1D4238DA7ACC0FE9DC2B1EBD,
  0x1C79D46D54EB522BA5034C10FF255293237193CB2DF1F82F96592B1D61830A005,
  0x47193687420E3AEF116576D0C8858B27F5154A88A8A903487C2B6636172A0E02,
  0xDA5348C50D859B2D613401C6BC852192195E7A44D9A2545523569B401327702F,
  0x114CCD7014EDFCAF61C1A68D620E2BBB51767C1EACDFA1856DAD2C4383BB034D9,
  0x1708B4D7330556720E76F65F7FBA285B5EF754A9C1D6BC26360ED10B567E647C4,
  0x53E13B654CF1CCF7D656D0996791B0CA9C46B0F333498406B3A30BF12EFB9749,
  0xA4300D6982E2F84B53D1DE6EF54AB4F09392823F105719F92A92240345CF9DE6,
  0x1242BA91AEF39036F62CC678510E91A5CDBCF2E31D6651E3BB3AA87ADF8E4BA0C,
  0x4293FB66BFCD765095F929BD448957BDC4C7CA1F4A563EED926D88599093E068,
  0x568816D553088A82B699F53DCD0FAD02CC62847703ED517F997CB855545C08D0,
  0xB97DB7DF74AF4AFECCAA5489B953D089B0E33B9D2B04CD3FF919831E90582D1B,
  0x6BFDFCD87EA0A30F81861C8787321D76807D2147189D5E38D65C964A0E49DC3B,
  0x10C09D5FDFC31CC8B94C9BC124AA72F81E1A0244EB2708E5D305A21D94805D93D,
  0x12046604C04701DD057798854FF3B99D6CF03F7CB74DEA21B377731B74C1DF423,
  0x3CC860384CB5CF570AF916A3D5591153CEFB4422CD8951CDF1FA67CD47CDE2E9,
  0x165C86B54301BD41DD3E7F88EBE1EEA62698EFE3ABC8257B430D4673989962E5E,
  0xC59721C7546AE0C688A6E2673689B04CDF22236EABE180DC960FD32E3F369BA,
  0x991058EF9E546F24B41E827B4976E5EDC88E34CF7D1925B2A6A8EDD6ECCDAB50
]

/-! ### Part 3A Proofs: All-256-Bit `x`-Flip Sensitivity, Point Sensitivity `≥ 152`, and `LTF` Impossibility -/

private theorem invalidBase7_spec :
    isValidSecpXNat 0 = false ∧
    isValidSecpXNat 5 = false ∧
    isValidSecpXNat 7 = false ∧
    isValidSecpXNat 9 = false ∧
    isValidSecpXNat 10 = false ∧
    isValidSecpXNat 11 = false ∧
    isValidSecpXNat 15 = false := by
  decide +kernel

private def isBase7 (x : ℕ) : Bool :=
  (x == 0) || (x == 5) || (x == 7) || (x == 9) || (x == 10) || (x == 11) || (x == 15)

private theorem isBase7_invalid {x : ℕ} (h : isBase7 x = true) :
    x < Secp256k1.p ∧ isValidSecpXNat x = false := by
  unfold isBase7 at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact ⟨by decide, invalidBase7_spec.1⟩
  · exact ⟨by decide, invalidBase7_spec.2.1⟩
  · exact ⟨by decide, invalidBase7_spec.2.2.1⟩
  · exact ⟨by decide, invalidBase7_spec.2.2.2.1⟩
  · exact ⟨by decide, invalidBase7_spec.2.2.2.2.1⟩
  · exact ⟨by decide, invalidBase7_spec.2.2.2.2.2.1⟩
  · exact ⟨by decide, invalidBase7_spec.2.2.2.2.2.2⟩

private def checkValidXFlipTable : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | j, (xb, y) :: rest =>
      let xf := Nat.xor xb (Nat.shiftLeft 1 j)
      isBase7 xb &&
      decide (xf < Secp256k1.p) &&
      decide ((y * y) % Secp256k1.p = (xf * xf % Secp256k1.p * xf + 7) % Secp256k1.p) &&
      checkValidXFlipTable (j + 1) rest

private theorem checkValidXFlipTable_sound :
    ∀ (L : List (ℕ × ℕ)) (j₀ : ℕ),
      checkValidXFlipTable j₀ L = true →
      ∀ i : Fin L.length,
        let xb := (L[i.val]).1
        let xf := xb ^^^ (1 <<< (j₀ + i.val))
        xb < Secp256k1.p ∧ isValidSecpXNat xb = false ∧
        xf < Secp256k1.p ∧ isValidSecpXNat xf = true
  | [], _, _, i => Fin.elim0 i
  | (xb, y) :: rest, j₀, hok, ⟨iv, hiv⟩ => by
      simp only [checkValidXFlipTable, Bool.and_eq_true, decide_eq_true_eq] at hok
      cases iv with
      | zero =>
          simp only [add_zero, List.getElem_cons_zero]
          obtain ⟨hxb_p, hxb_f⟩ := isBase7_invalid hok.1.1.1
          exact ⟨hxb_p, hxb_f, hok.1.1.2, isValidSecpXNat_of_sqRoot hok.1.1.2 hok.1.2⟩
      | succ k =>
          have hk : k < rest.length := by simp only [List.length_cons] at hiv; omega
          have hrec := checkValidXFlipTable_sound rest (j₀ + 1) hok.2 ⟨k, hk⟩
          have hidx : j₀ + (k + 1) = j₀ + 1 + k := by omega
          simpa only [List.getElem_cons_succ, hidx] using hrec

private theorem validXFlipTable_len : validXFlipTable.length = 256 := by decide
private theorem validXFlipTable_ok : checkValidXFlipTable 0 validXFlipTable = true := by decide +kernel

/-- **Concrete All-256-Bit `x`-Flip Sensitivity of Bitcoin's `secp256k1` Curve Membership
(`secp256k1_isValidSecpX_all_256_coords_sensitive`):**
For EVERY coordinate `j : Fin 256` (all `256` bits of the `x`-coordinate!), there exists a
concrete field element `xb : Cube 256` such that BOTH `decodeNat xb < p` and
`decodeNat (flip j xb) < p`, `xb` is NOT a valid `secp256k1` `x`-coordinate, and `flip j xb` IS a
valid `secp256k1` `x`-coordinate (`isValidSecpXBool xb ≠ isValidSecpXBool (flip j xb)`)! -/
theorem secp256k1_isValidSecpX_all_256_coords_sensitive (j : Fin 256) :
    ∃ xb : Cube 256,
      decodeNat xb < Secp256k1.p ∧
      decodeNat (flip j xb) < Secp256k1.p ∧
      ¬ isValidSecpX xb ∧
      isValidSecpX (flip j xb) ∧
      isValidSecpXBool xb ≠ isValidSecpXBool (flip j xb) := by
  have hj_len : j.val < validXFlipTable.length := by rw [validXFlipTable_len]; exact j.isLt
  have hspec := checkValidXFlipTable_sound validXFlipTable 0 validXFlipTable_ok ⟨j.val, hj_len⟩
  simp only [zero_add] at hspec
  set xbNat : ℕ := (validXFlipTable[j.val]'hj_len).1
  set xfNat : ℕ := xbNat ^^^ (1 <<< j.val)
  obtain ⟨hxb_p, hxb_f, hxf_p, hxf_t⟩ := hspec
  have hp256 : Secp256k1.p < 2 ^ 256 := Secp256k1.p_bit_bounds.2
  have hxb_lt : xbNat < 2 ^ 256 := lt_trans hxb_p hp256
  have hxf_lt : xfNat < 2 ^ 256 := lt_trans hxf_p hp256
  refine ⟨encodeNat 256 xbNat, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [decodeNat_encodeNat 256 xbNat hxb_lt]
  · rw [flip_encodeNat, decodeNat_encodeNat 256 xfNat hxf_lt]; exact hxf_p
  · rw [← isValidSecpXBool_eq_true_iff]
    unfold isValidSecpXBool
    rw [decodeNat_encodeNat 256 xbNat hxb_lt, hxb_f]
    decide
  · rw [← isValidSecpXBool_eq_true_iff]
    unfold isValidSecpXBool
    rw [flip_encodeNat, decodeNat_encodeNat 256 xfNat hxf_lt]
    exact hxf_t
  · unfold isValidSecpXBool
    rw [flip_encodeNat, decodeNat_encodeNat 256 xbNat hxb_lt,
      decodeNat_encodeNat 256 xfNat hxf_lt, hxb_f, hxf_t]
    decide

/-- **Every Coordinate Has Strictly Positive Influence on `secp256k1` Curve Membership:**
For EVERY `j : Fin 256`, `2 / 2^256 ≤ influence (boolSign ∘ isValidSecpXBool) j` (hence `> 0`). -/
theorem secp256k1_isValidSecpX_all_256_influences_pos (j : Fin 256) :
    (2 : ℝ) / (2 : ℝ) ^ 256 ≤ influence (boolSign ∘ isValidSecpXBool) j ∧
      0 < influence (boolSign ∘ isValidSecpXBool) j := by
  obtain ⟨xb, _, _, _, _, hne⟩ := secp256k1_isValidSecpX_all_256_coords_sensitive j
  have hxb_ne : xb ≠ flip j xb := fun heq => hne (congrArg isValidSecpXBool heq)
  have hmem1 : xb ∈ sensitiveVertices (boolSign ∘ isValidSecpXBool) j := by
    rw [mem_sensitiveVertices]
    simpa only [Function.comp_apply, boolSign_ne_iff] using hne
  have hmem2 : flip j xb ∈ sensitiveVertices (boolSign ∘ isValidSecpXBool) j := by
    rw [mem_sensitiveVertices, PTFSensitivityFloor.flip_flip]
    simpa only [Function.comp_apply, boolSign_ne_iff] using hne.symm
  have hsub : ({xb, flip j xb} : Finset (Cube 256)) ⊆
      sensitiveVertices (boolSign ∘ isValidSecpXBool) j := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hcard : 2 ≤ (sensitiveVertices (boolSign ∘ isValidSecpXBool) j).card := by
    have h2 : ({xb, flip j xb} : Finset (Cube 256)).card = 2 := Finset.card_pair hxb_ne
    exact h2 ▸ Finset.card_le_card hsub
  have hlb : (2 : ℝ) / (2 : ℝ) ^ 256 ≤ influence (boolSign ∘ isValidSecpXBool) j := by
    unfold influence
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (by norm_num) 256)
  exact ⟨hlb, lt_of_lt_of_le (by positivity) hlb⟩

/-- **Full 256-Bit Essential Support of `secp256k1` Curve Membership:**
NO function `f : Cube 256 → Bool` ignoring ANY single bit `j : Fin 256` can compute
`isValidSecpXBool`. -/
theorem secp256k1_isValidSecpX_depends_on_all_256_bits (j : Fin 256)
    (f : Cube 256 → Bool) (hignore : ∀ x : Cube 256, f (flip j x) = f x) :
    ¬ ∀ x : Cube 256, f x = isValidSecpXBool x := by
  intro heq
  obtain ⟨xb, _, _, _, _, hne⟩ := secp256k1_isValidSecpX_all_256_coords_sensitive j
  apply hne
  rw [← heq xb, ← heq (flip j xb), hignore xb]

private theorem invalid1985_spec : isValidSecpXNat 1985 = false := by decide +kernel

private def checkSens1985Table : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | lo, (j, y) :: rest =>
      let xf := Nat.xor 1985 (Nat.shiftLeft 1 j)
      decide (lo ≤ j) && decide (j < 256) &&
      decide (xf < Secp256k1.p) &&
      decide ((y * y) % Secp256k1.p = (xf * xf % Secp256k1.p * xf + 7) % Secp256k1.p) &&
      checkSens1985Table (j + 1) rest

private theorem checkSens1985Table_sound :
    ∀ (L : List (ℕ × ℕ)) (lo : ℕ),
      checkSens1985Table lo L = true →
      (∀ e ∈ L, lo ≤ e.1 ∧ e.1 < 256 ∧
        (1985 ^^^ (1 <<< e.1)) < Secp256k1.p ∧
        isValidSecpXNat (1985 ^^^ (1 <<< e.1)) = true) ∧
      (L.map Prod.fst).Nodup
  | [], _, _ => ⟨(fun _ h => nomatch h), List.nodup_nil⟩
  | (j, y) :: rest, lo, hok => by
      simp only [checkSens1985Table, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hrest_mem, hrest_nod⟩ := checkSens1985Table_sound rest (j + 1) hok.2
      refine ⟨fun e he => ?_, ?_⟩
      · rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.1.2, isValidSecpXNat_of_sqRoot hok.1.1.2 hok.1.2⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hrest_mem e he'
          exact ⟨by omega, h2, h3, h4⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hj_in => ?_, hrest_nod⟩
        rcases List.mem_map.mp hj_in with ⟨e, he, hje⟩
        have hle := (hrest_mem e he).1
        omega

private theorem sens1985Table_len : sens1985Table.length = 152 := by decide
private theorem sens1985Table_ok : checkSens1985Table 0 sens1985Table = true := by decide +kernel

/-- **Concrete High Point Sensitivity (`sens ≥ 152`) on `secp256k1` Curve Membership:**
At the single concrete field element `x = 1985 < Secp256k1.p` (`¬ isValidSecpX`), at least
**`152`** of its `256` Hamming-1 neighbors `flip j (encodeNat 256 1985)` are genuine Bitcoin
`secp256k1` `x`-coordinates! -/
theorem secp256k1_isValidSecpX_point_sensitivity_ge_152 :
    let xb := encodeNat 256 1985
    decodeNat xb < Secp256k1.p ∧
    isValidSecpXBool xb = false ∧
    152 ≤ (Finset.univ.filter fun j : Fin 256 =>
      isValidSecpXBool (flip j xb) ≠ isValidSecpXBool xb).card := by
  have hp256 : Secp256k1.p < 2 ^ 256 := Secp256k1.p_bit_bounds.2
  have h1985_p : 1985 < Secp256k1.p := by decide
  have h1985_lt : 1985 < 2 ^ 256 := lt_trans h1985_p hp256
  have hdec1985 : decodeNat (encodeNat 256 1985) = 1985 := decodeNat_encodeNat 256 1985 h1985_lt
  have hval1985 : isValidSecpXBool (encodeNat 256 1985) = false := by
    unfold isValidSecpXBool; rw [hdec1985]; exact invalid1985_spec
  refine ⟨by rw [hdec1985]; exact h1985_p, hval1985, ?_⟩
  obtain ⟨hmem, hnod⟩ := checkSens1985Table_sound sens1985Table 0 sens1985Table_ok
  let idxFinset : Finset ℕ := (sens1985Table.map Prod.fst).toFinset
  have hcard_idx : idxFinset.card = 152 := by
    rw [List.toFinset_card_of_nodup hnod, List.length_map, sens1985Table_len]
  have hle_card : idxFinset.card ≤
      (Finset.univ.filter fun j : Fin 256 =>
        isValidSecpXBool (flip j (encodeNat 256 1985)) ≠
          isValidSecpXBool (encodeNat 256 1985)).card := by
    refine Finset.card_le_card_of_injOn (fun n => ⟨n % 256, Nat.mod_lt _ (by decide)⟩) ?_ ?_
    · intro k hk
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hk
      rcases hk with ⟨e, he, rfl⟩
      obtain ⟨_, he_lt, hxf_p, hxf_t⟩ := hmem e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hval1985]
      unfold isValidSecpXBool
      rw [flip_encodeNat]
      have hmod : e.1 % 256 = e.1 := Nat.mod_eq_of_lt he_lt
      simp only [hmod]
      rw [decodeNat_encodeNat 256 _ (lt_trans hxf_p hp256), hxf_t]
      decide
    · intro a ha b hb hab
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at ha hb
      rcases ha with ⟨ea, hea, rfl⟩
      rcases hb with ⟨eb, heb, rfl⟩
      have ha_lt := (hmem ea hea).2.1
      have hb_lt := (hmem eb heb).2.1
      have hv := congrArg Fin.val hab
      dsimp only at hv
      rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hv
  omega

private theorem valid1_spec : isValidSecpXNat 1 = true :=
  isValidSecpXNat_of_sqRoot (y := sqRoot1) (by decide) (by decide +kernel)

private theorem valid4_spec : isValidSecpXNat 4 = true :=
  isValidSecpXNat_of_sqRoot (y := sqRoot4) (by decide) (by decide +kernel)

/-- **Unconditional `LTF` Impossibility for `secp256k1` Curve Membership (`{0, 1, 4, 5}` XOR Square):**
NO arbitrary unbounded-weight 256-bit linear threshold function `evalLTF w θ` decides Bitcoin's
`secp256k1` curve-membership predicate `isValidSecpXBool`! -/
theorem secp256k1_isValidSecpX_not_in_LTF (w : Fin 256 → ℤ) (θ : ℤ) :
    ¬ ∀ xb : Cube 256, evalLTF w θ xb = isValidSecpXBool xb := by
  intro hcomp
  have hbal : ∀ i : Fin 256,
      boolToInt (encodeNat 256 1 i) + boolToInt (encodeNat 256 4 i) =
      boolToInt (encodeNat 256 0 i) + boolToInt (encodeNat 256 5 i) := by
    intro i
    unfold encodeNat
    by_cases h0 : i.val = 0
    · rw [h0]; decide
    · by_cases h1 : i.val = 1
      · rw [h1]; decide
      · by_cases h2 : i.val = 2
        · rw [h2]; decide
        · have hge : 3 ≤ i.val := by omega
          have hpow : 8 ≤ 2 ^ i.val := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ i.val := Nat.pow_le_pow_right (by decide) hge
          have tb : ∀ m : ℕ, m < 8 → m.testBit i.val = false := fun m hm =>
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)
          rw [tb 1 (by decide), tb 4 (by decide), tb 0 (by decide), tb 5 (by decide)]
  refine switch_ptf_obstruction (fun z i => boolToInt (z i)) w θ
    (encodeNat 256 1) (encodeNat 256 0) (encodeNat 256 5) (encodeNat 256 4) hbal ?_
  have hev : ∀ m : ℕ, m < 2 ^ 256 →
      evalFeatureLTF (fun z i => boolToInt (z i)) w θ (encodeNat 256 m) = isValidSecpXNat m := by
    intro m hm
    rw [← evalLTF_eq_evalFeatureLTF, hcomp (encodeNat 256 m)]
    unfold isValidSecpXBool
    rw [decodeNat_encodeNat 256 m hm]
  exact ⟨by rw [hev 1 (by decide)]; exact valid1_spec,
         by rw [hev 0 (by decide)]; exact invalidBase7_spec.1,
         by rw [hev 5 (by decide)]; exact invalidBase7_spec.2.1,
         by rw [hev 4 (by decide)]; exact valid4_spec⟩

/-- **Unconditional Depth-1 `TC⁰` Impossibility for `secp256k1` Curve Membership:**
NO unrestricted-weight depth-1 `TC⁰` circuit `C : TC0Circuit 256 1` computes `isValidSecpXBool`. -/
theorem secp256k1_isValidSecpX_not_in_TC0_depth1 (C : TC0Circuit 256 1) :
    ¬ ∀ xb : Cube 256, C.eval xb = isValidSecpXBool xb := by
  intro hcomp
  obtain ⟨w, θ, hltf⟩ := tc0_depth1_eq_LTF C
  exact secp256k1_isValidSecpX_not_in_LTF w θ fun xb => (hltf xb).symm.trans (hcomp xb)

/-! ### Part 3B: `GF(2)` 2-Adic Descent Full-Affine-Rank Engine & All-256-Bit Unit-`y_par` `MAJ_3 ∘ LTF` Impossibility -/

private theorem msub_cast_sp (a b : ℕ) :
    ((msub a b : ℕ) : ZMod Secp256k1.p) = (a : ZMod Secp256k1.p) - (b : ZMod Secp256k1.p) := by
  unfold msub
  have hbp : b % Secp256k1.p ≤ Secp256k1.p := le_of_lt (Nat.mod_lt b Secp256k1.p_prime.pos)
  have hle : b % Secp256k1.p ≤ a % Secp256k1.p + Secp256k1.p :=
    le_trans hbp (Nat.le_add_left Secp256k1.p (a % Secp256k1.p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem secp_aff_a₁_sp : Secp256k1.affCurve.a₁ = 0 := rfl
private theorem secp_aff_a₂_sp : Secp256k1.affCurve.a₂ = 0 := rfl
private theorem secp_aff_a₃_sp : Secp256k1.affCurve.a₃ = 0 := rfl

private theorem secp_aff_negY_sp (x y : ZMod Secp256k1.p) :
    Secp256k1.affCurve.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY, secp_aff_a₁_sp, secp_aff_a₃_sp]; ring

private theorem secp_aff_addX_sp (x₁ x₂ ℓ : ZMod Secp256k1.p) :
    Secp256k1.affCurve.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  rw [WeierstrassCurve.Affine.addX, secp_aff_a₁_sp, secp_aff_a₂_sp]; ring

private theorem secp_aff_addY_sp (x₁ x₂ y₁ ℓ : ZMod Secp256k1.p) :
    Secp256k1.affCurve.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, secp_aff_negY_sp,
    secp_aff_addX_sp]

private def checkAffAddG_sp (x₁ y₁ x₂ y₂ : ℕ) : Bool :=
  let dx := msub x₁ Secp256k1.Gx
  let dy := msub y₁ Secp256k1.Gy
  let dx2 := (dx * dx) % Secp256k1.p
  decide (x₁ < Secp256k1.p) && decide (y₁ < Secp256k1.p) &&
  decide (x₂ < Secp256k1.p) && decide (y₂ < Secp256k1.p) &&
  decide (x₁ ≠ Secp256k1.Gx) &&
  decide ((dy * dy) % Secp256k1.p = ((x₁ + Secp256k1.Gx + x₂) * dx2) % Secp256k1.p) &&
  decide (((y₂ + y₁) * dx) % Secp256k1.p = (dy * msub x₁ x₂) % Secp256k1.p)

private theorem affAddG_sp_sound {k x₁ y₁ x₂ y₂ : ℕ}
    (hk1 : 1 ≤ k) (hk1n : k + 1 < Secp256k1.n)
    (hx1 : (ptX k).val = x₁) (hy1 : (ptY k).val = y₁)
    (hchk : checkAffAddG_sp x₁ y₁ x₂ y₂ = true) :
    (ptX (k + 1)).val = x₂ ∧ (ptY (k + 1)).val = y₂ := by
  unfold checkAffAddG_sp at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hx1p, hy1p⟩, hx2p⟩, hy2p⟩, hne_nat⟩, hmodX⟩, hmodY⟩
  have hGx_lt : Secp256k1.Gx < Secp256k1.p := by decide
  have hkn : k < Secp256k1.n := by omega
  obtain ⟨hns₁, hP₁, _, _⟩ := pt_spec hk1 hkn
  obtain ⟨hns₂, hP₂, _, _⟩ := pt_spec (k := k + 1) (by omega) hk1n
  have hptX1 : ptX k = (x₁ : ZMod Secp256k1.p) := by rw [← hx1, ZMod.natCast_zmod_val]
  have hptY1 : ptY k = (y₁ : ZMod Secp256k1.p) := by rw [← hy1, ZMod.natCast_zmod_val]
  have hxne : (x₁ : ZMod Secp256k1.p) ≠ (Secp256k1.Gx : ZMod Secp256k1.p) := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hx1p, ZMod.val_natCast_of_lt hGx_lt] at hval
    exact hne_nat hval
  have hptXne : ptX k ≠ (Secp256k1.Gx : ZMod Secp256k1.p) := by rw [hptX1]; exact hxne
  have hdx_ne : (x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p) ≠ 0 :=
    sub_ne_zero.mpr hxne
  have hnot_neg : ¬ (ptX k = (Secp256k1.Gx : ZMod Secp256k1.p) ∧
      ptY k = Secp256k1.affCurve.negY (Secp256k1.Gx : ZMod Secp256k1.p)
        (Secp256k1.Gy : ZMod Secp256k1.p)) := fun h => hptXne h.1
  have hsucc : (k + 1) • Secp256k1.G = k • Secp256k1.G + Secp256k1.G := succ_nsmul Secp256k1.G k
  rw [hP₂, hP₁] at hsucc
  change WeierstrassCurve.Affine.Point.some (ptX (k + 1)) (ptY (k + 1)) hns₂ =
    WeierstrassCurve.Affine.Point.some (ptX k) (ptY k) hns₁ +
      WeierstrassCurve.Affine.Point.some (Secp256k1.Gx : ZMod Secp256k1.p)
        (Secp256k1.Gy : ZMod Secp256k1.p) Secp256k1.G_nonsingular at hsucc
  rw [WeierstrassCurve.Affine.Point.add_some hnot_neg] at hsucc
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsucc
  rw [hptX1, hptY1] at hinj
  set ℓ : ZMod Secp256k1.p := Secp256k1.affCurve.slope (x₁ : ZMod Secp256k1.p)
    (Secp256k1.Gx : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (Secp256k1.Gy : ZMod Secp256k1.p)
  have hℓ : ℓ = ((y₁ : ZMod Secp256k1.p) - (Secp256k1.Gy : ZMod Secp256k1.p)) /
      ((x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p)) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hXeq_z : ((y₁ : ZMod Secp256k1.p) - (Secp256k1.Gy : ZMod Secp256k1.p)) ^ 2 =
      ((x₁ : ZMod Secp256k1.p) + (Secp256k1.Gx : ZMod Secp256k1.p) + (x₂ : ZMod Secp256k1.p)) *
        ((x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p)) ^ 2 := by
    have h1 := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hmodX
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, msub_cast_sp] at h1
    calc ((y₁ : ZMod Secp256k1.p) - (Secp256k1.Gy : ZMod Secp256k1.p)) ^ 2
        = ((y₁ : ZMod Secp256k1.p) - (Secp256k1.Gy : ZMod Secp256k1.p)) *
            ((y₁ : ZMod Secp256k1.p) - (Secp256k1.Gy : ZMod Secp256k1.p)) := sq _
      _ = ((x₁ : ZMod Secp256k1.p) + (Secp256k1.Gx : ZMod Secp256k1.p) + (x₂ : ZMod Secp256k1.p)) *
            (((x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p)) *
             ((x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p))) := h1
      _ = _ := by rw [← sq]
  have hℓ2 : ℓ ^ 2 = (x₁ : ZMod Secp256k1.p) + (Secp256k1.Gx : ZMod Secp256k1.p) +
      (x₂ : ZMod Secp256k1.p) := by
    rw [hℓ, div_pow, div_eq_iff (pow_ne_zero 2 hdx_ne)]; exact hXeq_z
  have haddX : Secp256k1.affCurve.addX (x₁ : ZMod Secp256k1.p) (Secp256k1.Gx : ZMod Secp256k1.p) ℓ =
      (x₂ : ZMod Secp256k1.p) := by rw [secp_aff_addX_sp, hℓ2]; ring
  have hYeq_z : ((y₂ : ZMod Secp256k1.p) + (y₁ : ZMod Secp256k1.p)) *
      ((x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p)) =
      ((y₁ : ZMod Secp256k1.p) - (Secp256k1.Gy : ZMod Secp256k1.p)) *
        ((x₁ : ZMod Secp256k1.p) - (x₂ : ZMod Secp256k1.p)) := by
    have h1 := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hmodY
    simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, msub_cast_sp] using h1
  have hYsum : (y₂ : ZMod Secp256k1.p) + (y₁ : ZMod Secp256k1.p) =
      ℓ * ((x₁ : ZMod Secp256k1.p) - (x₂ : ZMod Secp256k1.p)) := by
    apply mul_right_cancel₀ hdx_ne
    rw [hYeq_z, hℓ]; field_simp [hdx_ne]
  have haddY : Secp256k1.affCurve.addY (x₁ : ZMod Secp256k1.p) (Secp256k1.Gx : ZMod Secp256k1.p)
      (y₁ : ZMod Secp256k1.p) ℓ = (y₂ : ZMod Secp256k1.p) := by
    rw [secp_aff_addY_sp, hℓ2]
    have hstep : ℓ * ((x₁ : ZMod Secp256k1.p) + (Secp256k1.Gx : ZMod Secp256k1.p) +
        (x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p) - (Secp256k1.Gx : ZMod Secp256k1.p) -
        (x₁ : ZMod Secp256k1.p)) = -(ℓ * ((x₁ : ZMod Secp256k1.p) - (x₂ : ZMod Secp256k1.p))) := by
      ring
    rw [hstep, ← hYsum]; ring
  have hX_fin : ptX (k + 1) = (x₂ : ZMod Secp256k1.p) := hinj.1.trans haddX
  have hY_fin : ptY (k + 1) = (y₂ : ZMod Secp256k1.p) := hinj.2.trans haddY
  exact ⟨by rw [hX_fin, ZMod.val_natCast_of_lt hx2p],
         by rw [hY_fin, ZMod.val_natCast_of_lt hy2p]⟩

private def checkAffChainAux_sp : ℕ × ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | (x₁, y₁), (x₂, y₂) :: rest =>
      checkAffAddG_sp x₁ y₁ x₂ y₂ && checkAffChainAux_sp (x₂, y₂) rest

private theorem checkAffChainAux_sp_sound :
    ∀ (L : List (ℕ × ℕ)) (start : ℕ × ℕ) (k₀ : ℕ),
      1 ≤ k₀ → k₀ + L.length < Secp256k1.n →
      (ptX k₀).val = start.1 → (ptY k₀).val = start.2 →
      checkAffChainAux_sp start L = true →
      ∀ i : Fin L.length,
        (ptX (k₀ + 1 + i.val)).val = (L[i.val]).1 ∧
        (ptY (k₀ + 1 + i.val)).val = (L[i.val]).2
  | [], _, _, _, _, _, _, _, i => Fin.elim0 i
  | (x₂, y₂) :: rest, (x₁, y₁), k₀, hk1, hklen, hx1, hy1, hchk, ⟨iv, hiv⟩ => by
      simp only [checkAffChainAux_sp, Bool.and_eq_true] at hchk
      have hnext := affAddG_sp_sound hk1 (by simp at hklen; omega) hx1 hy1 hchk.1
      cases iv with
      | zero =>
          simp only [add_zero, List.getElem_cons_zero]
          exact hnext
      | succ j =>
          have hj : j < rest.length := by simp only [List.length_cons] at hiv; omega
          have hrec := checkAffChainAux_sp_sound rest (x₂, y₂) (k₀ + 1) (by omega)
            (by simp only [List.length_cons] at hklen; omega) hnext.1 hnext.2 hchk.2 ⟨j, hj⟩
          have hidx : k₀ + 1 + (j + 1) = k₀ + 1 + 1 + j := by omega
          rw [hidx]
          simpa only [List.getElem_cons_succ] using hrec

private def checkBasePt2_sp (x₂ y₂ : ℕ) : Bool :=
  let J := jacSMul 2 2 (Secp256k1.Gx, Secp256k1.Gy, 1)
  decide (x₂ < Secp256k1.p) && decide (y₂ < Secp256k1.p) &&
  decide (J.2.2 % Secp256k1.p ≠ 0) &&
  decide (J.1 % Secp256k1.p = (x₂ * J.2.2 ^ 2) % Secp256k1.p) &&
  decide (J.2.1 % Secp256k1.p = (y₂ * J.2.2 ^ 3) % Secp256k1.p)

private theorem chain176_length : chain176.length = 176 := by decide

private theorem chain176_pt2_ok :
    checkBasePt2_sp (chain176[1]'(by rw [chain176_length]; omega)).1
      (chain176[1]'(by rw [chain176_length]; omega)).2 = true := by decide +kernel

private theorem chain176_tail_ok :
    checkAffChainAux_sp (chain176[1]'(by rw [chain176_length]; omega))
      (chain176.drop 2) = true := by decide +kernel

private theorem chain176_pt2_spec :
    (ptX 2).val = (chain176[1]'(by rw [chain176_length]; omega)).1 ∧
    (ptY 2).val = (chain176[1]'(by rw [chain176_length]; omega)).2 := by
  have hchk := chain176_pt2_ok
  unfold checkBasePt2_sp at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hx2p, hy2p⟩, hZne_m⟩, hX_m⟩, hY_m⟩
  set J := jacSMul 2 2 (Secp256k1.Gx, Secp256k1.Gy, 1)
  have hrep := Secp256k1.jacRep_smul_G 2 2 (by decide)
  have hZne : (J.2.2 : ZMod Secp256k1.p) ≠ 0 := fun h0 =>
    hZne_m (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  rcases hrep with ⟨hZ0, _⟩ | ⟨x, y, hns, _, hpt, hX, hY⟩
  · exact absurd hZ0 hZne
  · have h2n : 2 < Secp256k1.n := by decide
    obtain ⟨_, hP2, _, _⟩ := pt_spec (k := 2) (by decide) h2n
    have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp (hP2.symm.trans hpt)
    have hXc : (J.1 : ZMod Secp256k1.p) =
        ((chain176[1]'(by rw [chain176_length]; omega)).1 : ZMod Secp256k1.p) *
          (J.2.2 : ZMod Secp256k1.p) ^ 2 := by
      have hc := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hX_m
      simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] using hc
    have hYc : (J.2.1 : ZMod Secp256k1.p) =
        ((chain176[1]'(by rw [chain176_length]; omega)).2 : ZMod Secp256k1.p) *
          (J.2.2 : ZMod Secp256k1.p) ^ 3 := by
      have hc := congrArg (fun m : ℕ => (m : ZMod Secp256k1.p)) hY_m
      simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] using hc
    have hx : ptX 2 = ((chain176[1]'(by rw [chain176_length]; omega)).1 : ZMod Secp256k1.p) :=
      hinj.1.trans (mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc))
    have hy : ptY 2 = ((chain176[1]'(by rw [chain176_length]; omega)).2 : ZMod Secp256k1.p) :=
      hinj.2.trans (mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc))
    exact ⟨by rw [hx, ZMod.val_natCast_of_lt hx2p],
           by rw [hy, ZMod.val_natCast_of_lt hy2p]⟩

private theorem chain176_spec (j : Fin chain176.length) :
    (ptX (1 + j.val)).val = (chain176[j.val]).1 ∧
    (ptY (1 + j.val)).val = (chain176[j.val]).2 := by
  rcases j with ⟨jv, hjv⟩
  have hj176 : jv < 176 := by rw [← chain176_length]; exact hjv
  match jv with
  | 0 =>
      have hx1 : (ptX 1).val = Secp256k1.Gx := by
        unfold ptX; rw [one_nsmul]
        change (Secp256k1.Gx : ZMod Secp256k1.p).val = Secp256k1.Gx
        exact ZMod.val_natCast_of_lt (by decide)
      have hy1 : (ptY 1).val = Secp256k1.Gy := by
        unfold ptY; rw [one_nsmul]
        change (Secp256k1.Gy : ZMod Secp256k1.p).val = Secp256k1.Gy
        exact ZMod.val_natCast_of_lt (by decide)
      change (ptX 1).val = (chain176[0]'(by decide)).1 ∧ (ptY 1).val = (chain176[0]'(by decide)).2
      exact ⟨hx1.trans (by decide), hy1.trans (by decide)⟩
  | 1 => exact chain176_pt2_spec
  | r + 2 =>
      have hlen_drop : (chain176.drop 2).length = 174 := by rw [List.length_drop, chain176_length]
      have hr : r < (chain176.drop 2).length := by omega
      have hrec := checkAffChainAux_sp_sound (chain176.drop 2)
        (chain176[1]'(by rw [chain176_length]; omega)) 2 (by decide)
        (by rw [hlen_drop]; decide) chain176_pt2_spec.1 chain176_pt2_spec.2
        chain176_tail_ok ⟨r, hr⟩
      have hidx : 2 + 1 + r = 1 + (r + 2) := by omega
      rw [hidx] at hrec
      simpa only [List.getElem_drop, show 2 + r = r + 2 by omega] using hrec

private def glvScalar_sp (t k : ℕ) : ℕ :=
  if t = 0 then k
  else if t = 1 then (Secp256k1.lam * k) % Secp256k1.n
  else (Secp256k1.lam * ((Secp256k1.lam * k) % Secp256k1.n)) % Secp256k1.n

private def glvOrbitX_sp (t x : ℕ) : ℕ :=
  if t = 0 then x
  else if t = 1 then (Secp256k1.beta * x) % Secp256k1.p
  else (Secp256k1.beta * ((Secp256k1.beta * x) % Secp256k1.p)) % Secp256k1.p

private def glvSgn_sp (k t by_ : ℕ) : Bool :=
  (by_ % 2 == 1) == ((glvScalar_sp t k) % 2 == 1)

private theorem glv_orbit_sp_spec {k t bx by_ : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < Secp256k1.n)
    (hx : (ptX k).val = bx) (hy : (ptY k).val = by_) :
    1 ≤ glvScalar_sp t k ∧ glvScalar_sp t k < Secp256k1.n ∧
    (∀ i : Fin 256, compressedXBits (glvScalar_sp t k) i = (glvOrbitX_sp t bx).testBit i.val) ∧
    signFlipLabel (glvScalar_sp t k) = glvSgn_sp k t by_ := by
  have hptX : ptX k = (bx : ZMod Secp256k1.p) := by rw [← hx, ZMod.natCast_zmod_val]
  have hcore : 1 ≤ glvScalar_sp t k ∧ glvScalar_sp t k < Secp256k1.n ∧
      (ptX (glvScalar_sp t k)).val = glvOrbitX_sp t bx ∧ (ptY (glvScalar_sp t k)).val = by_ := by
    by_cases ht0 : t = 0
    · simp [glvScalar_sp, glvOrbitX_sp, ht0, hk1, hkn, hx, hy]
    · obtain ⟨h1a, h1b, hX1, hY1⟩ := pt_glv hk1 hkn
      have hX1_val : (ptX ((Secp256k1.lam * k) % Secp256k1.n)).val =
          (Secp256k1.beta * bx) % Secp256k1.p := by
        rw [hX1, hptX, ← Nat.cast_mul, ZMod.val_natCast]
      have hY1_val : (ptY ((Secp256k1.lam * k) % Secp256k1.n)).val = by_ := by rw [hY1, hy]
      by_cases ht1 : t = 1
      · simp only [glvScalar_sp, glvOrbitX_sp, ht1, ↓reduceIte]
        exact ⟨h1a, h1b, hX1_val, hY1_val⟩
      · simp only [glvScalar_sp, glvOrbitX_sp, ht0, ht1, ↓reduceIte]
        obtain ⟨h2a, h2b, hX2, hY2⟩ := pt_glv h1a h1b
        have hX2_val : (ptX ((Secp256k1.lam * ((Secp256k1.lam * k) % Secp256k1.n)) %
            Secp256k1.n)).val =
            (Secp256k1.beta * ((Secp256k1.beta * bx) % Secp256k1.p)) % Secp256k1.p := by
          rw [hX2]
          have hcast : ptX ((Secp256k1.lam * k) % Secp256k1.n) =
              (((Secp256k1.beta * bx) % Secp256k1.p : ℕ) : ZMod Secp256k1.p) := by
            rw [← hX1_val, ZMod.natCast_zmod_val]
          rw [hcast, ← Nat.cast_mul, ZMod.val_natCast]
        have hY2_val : (ptY ((Secp256k1.lam * ((Secp256k1.lam * k) % Secp256k1.n)) %
            Secp256k1.n)).val = by_ := by rw [hY2, hY1_val]
        exact ⟨h2a, h2b, hX2_val, hY2_val⟩
  obtain ⟨hs1, hsn, hXs, hYs⟩ := hcore
  refine ⟨hs1, hsn, ?_, ?_⟩
  · intro i
    unfold compressedXBits encodeCompressedSecp
    simp only [Fin.val_castSucc, i.isLt, ↓reduceIte, hXs]
  · unfold signFlipLabel compressedSignBit encodeCompressedSecp glvSgn_sp
    simp only [lt_self_iff_false, ↓reduceIte, hYs]
    rfl

private def checkB3At (isPos : Bool) (curK bx by_ : ℕ) :
    List (ℕ × ℕ × ℕ) → Bool × List (ℕ × ℕ × ℕ)
  | [] => (true, [])
  | (k, t, x) :: rest =>
      if k = curK then
        if decide (t < 3) && decide (x = glvOrbitX_sp t bx) && (glvSgn_sp curK t by_ == isPos) then
          checkB3At isPos curK bx by_ rest
        else (false, [])
      else (true, (k, t, x) :: rest)

private def checkB3Stream (isPos : Bool) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ × ℕ) → Bool
  | _, _, [] => true
  | _, [], _ :: _ => false
  | curK, (bx, by_) :: restPts, L =>
      let r := checkB3At isPos curK bx by_ L
      r.1 && checkB3Stream isPos (curK + 1) restPts r.2

private def B3Valid (isPos : Bool) (e : ℕ × ℕ × ℕ) : Prop :=
  ∃ s ∈ Finset.Icc 1 (Secp256k1.n - 1),
    signFlipLabel s = isPos ∧
    ∀ i : Fin 256, compressedXBits s i = e.2.2.testBit i.val

private theorem checkB3At_sound (isPos : Bool) (curK bx by_ : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ),
      (checkB3At isPos curK bx by_ L).1 = true →
      ∀ e ∈ L, e ∈ (checkB3At isPos curK bx by_ L).2 ∨
        (e.1 = curK ∧ e.2.1 < 3 ∧ e.2.2 = glvOrbitX_sp e.2.1 bx ∧
         glvSgn_sp curK e.2.1 by_ = isPos)
  | [], _, _, he => nomatch he
  | (k, t, x) :: rest, hok, e, he => by
      by_cases hk : k = curK
      · subst hk
        simp only [checkB3At, ↓reduceIte] at hok ⊢
        by_cases hent : (decide (t < 3) && decide (x = glvOrbitX_sp t bx) &&
            (glvSgn_sp k t by_ == isPos)) = true
        · simp only [hent, ↓reduceIte] at hok ⊢
          rcases List.mem_cons.mp he with rfl | he'
          · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hent
            exact Or.inr ⟨rfl, hent.1.1, hent.1.2, hent.2⟩
          · exact checkB3At_sound isPos k bx by_ rest hok e he'
        · have hf : (decide (t < 3) && decide (x = glvOrbitX_sp t bx) &&
              (glvSgn_sp k t by_ == isPos)) = false := Bool.eq_false_iff.mpr hent
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hok
      · simp only [checkB3At, hk, ↓reduceIte]
        exact Or.inl he

private theorem checkB3Stream_sound (isPos : Bool) :
    ∀ (pts : List (ℕ × ℕ)) (curK : ℕ) (L : List (ℕ × ℕ × ℕ)),
      1 ≤ curK → curK + pts.length ≤ 177 →
      (∀ j : Fin pts.length,
        (ptX (curK + j.val)).val = (pts[j.val]).1 ∧
        (ptY (curK + j.val)).val = (pts[j.val]).2) →
      checkB3Stream isPos curK pts L = true →
      ∀ e ∈ L, B3Valid isPos e
  | _, _, [], _, _, _, _, _, he => nomatch he
  | [], _, _ :: _, _, _, _, hok, _, _ => by simp [checkB3Stream] at hok
  | (bx, by_) :: restPts, curK, a :: restL, hcur1, hcurlen, hpts, hok, e, he => by
      simp only [checkB3Stream, Bool.and_eq_true] at hok
      rcases checkB3At_sound isPos curK bx by_ (a :: restL) hok.1 e he with
        hrem | ⟨he1, _, hx_eq, hsgn⟩
      · refine checkB3Stream_sound isPos restPts (curK + 1)
          (checkB3At isPos curK bx by_ (a :: restL)).2 (by omega)
          (by simp only [List.length_cons] at hcurlen; omega) ?_ hok.2 e hrem
        intro j
        have hj' : j.val + 1 < ((bx, by_) :: restPts).length := by
          simp only [List.length_cons]; omega
        have h0 := hpts ⟨j.val + 1, hj'⟩
        have hidx : curK + (j.val + 1) = curK + 1 + j.val := by omega
        rw [hidx] at h0
        simpa only [List.getElem_cons_succ] using h0
      · have h0 := hpts ⟨0, by simp⟩
        simp only [add_zero, List.getElem_cons_zero] at h0
        have hk1 : 1 ≤ e.1 := by omega
        have hk176 : e.1 ≤ 176 := by simp only [List.length_cons] at hcurlen; omega
        have h176n : 176 < Secp256k1.n := by decide
        have hkn : e.1 < Secp256k1.n := by omega
        rw [← he1] at h0 hsgn
        obtain ⟨hs1, hsn, hxb, hsf⟩ := glv_orbit_sp_spec (t := e.2.1) hk1 hkn h0.1 h0.2
        rw [← hx_eq] at hxb
        exact ⟨glvScalar_sp e.2.1 e.1, Finset.mem_Icc.mpr ⟨hs1, Nat.le_sub_one_of_lt hsn⟩,
          by rw [hsf, hsgn], hxb⟩

/-- Fast kernel bitwise-XOR linear combination of rows selected by `mask` bits. -/
private def xorMaskList : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | mask, x :: rest, acc =>
      let acc' := if Nat.beq (Nat.mod mask 2) 1 then Nat.xor acc x else acc
      xorMaskList (Nat.div mask 2) rest acc'

private def maskBitCount : ℕ → List ℕ → ℕ → ℕ
  | _, [], _ => 0
  | mask, x :: rest, b =>
      (if mask % 2 = 1 ∧ x.testBit b = true then 1 else 0) + maskBitCount (mask / 2) rest b

private theorem xorMaskList_testBit :
    ∀ (xs : List ℕ) (mask acc b : ℕ),
      (xorMaskList mask xs acc).testBit b =
        (acc.testBit b ^^ decide (maskBitCount mask xs b % 2 = 1))
  | [], mask, acc, b => by simp [xorMaskList, maskBitCount]
  | x :: rest, mask, acc, b => by
      have hlhs : xorMaskList mask (x :: rest) acc =
          xorMaskList (mask / 2) rest
            (if Nat.beq (Nat.mod mask 2) 1 then Nat.xor acc x else acc) := rfl
      rw [hlhs, xorMaskList_testBit rest (mask / 2) _ b]
      have hbeq : Nat.beq (Nat.mod mask 2) 1 = decide (mask % 2 = 1) := by
        change Nat.beq (mask % 2) 1 = decide (mask % 2 = 1)
        rcases Nat.mod_two_eq_zero_or_one mask with hm | hm <;> rw [hm] <;> rfl
      have hbit :
          (if Nat.beq (Nat.mod mask 2) 1 then Nat.xor acc x else acc).testBit b =
            (acc.testBit b ^^ decide (mask % 2 = 1 ∧ x.testBit b = true)) := by
        rw [hbeq]
        by_cases hm : mask % 2 = 1
        · simp only [hm, decide_true, ↓reduceIte, true_and]
          change (acc ^^^ x).testBit b = (acc.testBit b ^^ x.testBit b)
          exact Nat.testBit_xor acc x b
        · simp [hm]
      rw [hbit, Bool.xor_assoc]
      congr 1
      have hdec : decide (maskBitCount mask (x :: rest) b % 2 = 1) =
          decide (((if mask % 2 = 1 ∧ x.testBit b = true then 1 else 0) +
            maskBitCount (mask / 2) rest b) % 2 = 1) :=
        decide_eq_decide.mpr (by rw [maskBitCount])
      rw [hdec]
      have hrest := Nat.mod_two_eq_zero_or_one (maskBitCount (mask / 2) rest b)
      by_cases hc : mask % 2 = 1 ∧ x.testBit b = true <;> rcases hrest with hr | hr <;>
        simp [hc, hr, Nat.add_mod]

private theorem maskBitCount_linear_sum_zero (u : Fin 257 → ℤ) :
    ∀ (xs : List ℕ) (mask : ℕ),
      (∀ x ∈ xs, (∑ b : Fin 257, if x.testBit b.val then u b else 0) = 0) →
      (∑ b : Fin 257, (maskBitCount mask xs b.val : ℤ) * u b) = 0
  | [], _, _ => by simp [maskBitCount]
  | x :: rest, mask, hall => by
      have hx0 := hall x (List.mem_cons_self ..)
      have hrest := maskBitCount_linear_sum_zero u rest (mask / 2)
        (fun y hy => hall y (List.mem_cons_of_mem x hy))
      have hsplit :
          (∑ b : Fin 257, (maskBitCount mask (x :: rest) b.val : ℤ) * u b) =
            (∑ b : Fin 257, (if mask % 2 = 1 ∧ x.testBit b.val = true then u b else 0)) +
            (∑ b : Fin 257, (maskBitCount (mask / 2) rest b.val : ℤ) * u b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [maskBitCount, Nat.cast_add]
        split_ifs <;> ring
      rw [hsplit, hrest, add_zero]
      by_cases hm : mask % 2 = 1
      · simpa [hm] using hx0
      · simp [hm]

private def checkGF2InvAux (xs : List ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | mask :: rest, pow2 =>
      Nat.beq (xorMaskList mask xs 0) pow2 &&
      checkGF2InvAux xs rest (Nat.mul pow2 2)

private theorem checkGF2InvAux_sound (xs : List ℕ) :
    ∀ (B : List ℕ) (start : ℕ),
      checkGF2InvAux xs B (2 ^ start) = true →
      ∀ k < B.length, ∃ mask : ℕ, xorMaskList mask xs 0 = 2 ^ (start + k)
  | [], _, _, k, hk => by simp at hk
  | mask :: rest, start, hok, k, hk => by
      simp only [checkGF2InvAux, Bool.and_eq_true] at hok
      cases k with
      | zero =>
          exact ⟨mask, by simpa using Nat.eq_of_beq_eq_true hok.1⟩
      | succ k' =>
          have hmul : Nat.mul (2 ^ start) 2 = 2 ^ (start + 1) := by
            change 2 ^ start * 2 = 2 ^ (start + 1); rw [pow_succ]
          rw [hmul] at hok
          have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
          obtain ⟨m, hm⟩ := checkGF2InvAux_sound xs rest (start + 1) hok.2 k' hk'
          exact ⟨m, by rwa [show start + 1 + k' = start + (k' + 1) by omega] at hm⟩

/-- **2-Adic Descent Soundness (`gf2_inv_implies_zero`):**
If `xs : List ℕ` has a right-inverse over `GF(2)` on all `257` columns (`∀ r : Fin 257, ∃ mask,
xorMaskList mask xs 0 = 2 ^ r.val`), then the ONLY integer vector `u : Fin 257 → ℤ` orthogonal to
every row in `xs` is `u ≡ 0`! -/
private theorem gf2_inv_implies_zero (xs : List ℕ)
    (hinv : ∀ r : Fin 257, ∃ mask : ℕ, xorMaskList mask xs 0 = 2 ^ r.val)
    (u : Fin 257 → ℤ)
    (horth : ∀ x ∈ xs, (∑ b : Fin 257, if x.testBit b.val then u b else 0) = 0) :
    ∀ b : Fin 257, u b = 0 := by
  have hmain : ∀ (M : ℕ) (v : Fin 257 → ℤ),
      (∑ b : Fin 257, (v b).natAbs) = M →
      (∀ x ∈ xs, (∑ b : Fin 257, if x.testBit b.val then v b else 0) = 0) →
      ∀ b : Fin 257, v b = 0 := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
        intro v hM hv_orth
        by_cases hM0 : M = 0
        · subst hM0
          intro b
          have h0 : (v b).natAbs = 0 := (Finset.sum_eq_zero_iff.mp hM) b (Finset.mem_univ b)
          exact Int.natAbs_eq_zero.mp h0
        · have heven : ∀ r : Fin 257, (2 : ℤ) ∣ v r := by
            intro r
            obtain ⟨mask, hmask⟩ := hinv r
            have hlin := maskBitCount_linear_sum_zero v xs mask hv_orth
            have hpar : ∀ b : Fin 257,
                decide (maskBitCount mask xs b.val % 2 = 1) = decide (b = r) := by
              intro b
              have htb := xorMaskList_testBit xs mask 0 b.val
              rw [hmask, Nat.zero_testBit, Bool.false_xor] at htb
              rw [← htb, Nat.testBit_two_pow]
              exact decide_eq_decide.mpr (by rw [Fin.ext_iff, eq_comm])
            have hsplit := Finset.add_sum_erase Finset.univ
              (fun b : Fin 257 => (maskBitCount mask xs b.val : ℤ) * v b) (Finset.mem_univ r)
            rw [hlin] at hsplit
            have hdvd_other : (2 : ℤ) ∣
                ∑ b ∈ Finset.univ.erase r, (maskBitCount mask xs b.val : ℤ) * v b := by
              refine Finset.dvd_sum fun b hb => ?_
              have hne : b ≠ r := Finset.ne_of_mem_erase hb
              have hpb := hpar b
              rw [decide_eq_false hne, decide_eq_false_iff_not] at hpb
              have hmod0 : maskBitCount mask xs b.val % 2 = 0 := by omega
              have h2nat : 2 ∣ maskBitCount mask xs b.val := Nat.dvd_of_mod_eq_zero hmod0
              exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr h2nat) (v b)
            have hpr := hpar r
            rw [decide_eq_true rfl, decide_eq_true_eq] at hpr
            rcases hdvd_other with ⟨q, hq⟩
            have hcr : (maskBitCount mask xs r.val : ℤ) =
                2 * ((maskBitCount mask xs r.val / 2 : ℕ) : ℤ) + 1 := by omega
            refine ⟨-(((maskBitCount mask xs r.val / 2 : ℕ) : ℤ) * v r + q), ?_⟩
            rw [hq, hcr] at hsplit
            linarith
          let v' : Fin 257 → ℤ := fun b => v b / 2
          have hv_eq : ∀ b : Fin 257, v b = 2 * v' b := fun b =>
            (Int.mul_ediv_cancel' (heven b)).symm
          have hv'_orth : ∀ x ∈ xs, (∑ b : Fin 257, if x.testBit b.val then v' b else 0) = 0 := by
            intro x hx
            have h0 := hv_orth x hx
            have h2 : (∑ b : Fin 257, if x.testBit b.val then v b else 0) =
                2 * ∑ b : Fin 257, if x.testBit b.val then v' b else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [hv_eq b]; split_ifs <;> ring
            rw [h2] at h0; omega
          have hM_eq : M = 2 * ∑ b : Fin 257, (v' b).natAbs := by
            rw [← hM, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hv_eq b, Int.natAbs_mul]; rfl
          have hlt : (∑ b : Fin 257, (v' b).natAbs) < M := by omega
          have hv'_zero := ih (∑ b : Fin 257, (v' b).natAbs) hlt v' rfl hv'_orth
          intro b
          rw [hv_eq b, hv'_zero b, mul_zero]
  exact hmain (∑ b : Fin 257, (u b).natAbs) u rfl horth

private def posRows257 : List ℕ := posBasis257.map fun e => Nat.lor e.2.2 (2 ^ 256)
private def negRows257 : List ℕ := negBasis257.map fun e => Nat.lor e.2.2 (2 ^ 256)

private theorem posBasis257_valid : checkB3Stream true 1 chain176 posBasis257 = true := by
  decide +kernel
private theorem negBasis257_valid : checkB3Stream false 1 chain176 negBasis257 = true := by
  decide +kernel
private theorem posInvB257_len : posInvB257.length = 257 := by decide
private theorem negInvB257_len : negInvB257.length = 257 := by decide
private theorem posGF2_ok : checkGF2InvAux posRows257 posInvB257 1 = true := by decide +kernel
private theorem negGF2_ok : checkGF2InvAux negRows257 negInvB257 1 = true := by decide +kernel

private theorem affine_span_of_gf2_basis (isPos : Bool)
    (basis : List (ℕ × ℕ × ℕ)) (invB : List ℕ)
    (hstream : checkB3Stream isPos 1 chain176 basis = true)
    (hlen : invB.length = 257)
    (hgf2 : checkGF2InvAux (basis.map fun e => Nat.lor e.2.2 (2 ^ 256)) invB 1 = true)
    (w : Fin 256 → ℤ) (c : ℤ)
    (hconst : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = isPos →
      (∑ i : Fin 256, if compressedXBits k i then w i else 0) = c) :
    (∀ i : Fin 256, w i = 0) ∧ c = 0 := by
  have hvalid := checkB3Stream_sound isPos chain176 1 basis (by decide)
    (by rw [chain176_length]) chain176_spec hstream
  let rows := basis.map fun e => Nat.lor e.2.2 (2 ^ 256)
  have hinv : ∀ r : Fin 257, ∃ mask : ℕ, xorMaskList mask rows 0 = 2 ^ r.val := fun r => by
    have h := checkGF2InvAux_sound rows invB 0 (by rw [pow_zero]; exact hgf2) r.val (by omega)
    simpa only [zero_add] using h
  let u : Fin 257 → ℤ := fun b => if h : b.val < 256 then w ⟨b.val, h⟩ else -c
  have horth : ∀ x ∈ rows, (∑ b : Fin 257, if x.testBit b.val then u b else 0) = 0 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
    obtain ⟨s, hs_icc, hs_sgn, hs_bits⟩ := hvalid e he
    rw [Fin.sum_univ_castSucc]
    have hlo :
        (∑ i : Fin 256, if (Nat.lor e.2.2 (2 ^ 256)).testBit i.castSucc.val then u i.castSucc else 0) =
          ∑ i : Fin 256, if compressedXBits s i then w i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : (Nat.lor e.2.2 (2 ^ 256)).testBit i.val = e.2.2.testBit i.val := by
        change (e.2.2 ||| 2 ^ 256).testBit i.val = e.2.2.testBit i.val
        rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.or_false]
      simp only [Fin.val_castSucc, htb, ← hs_bits i, u, i.isLt, ↓reduceDIte]
    have hhi :
        (if (Nat.lor e.2.2 (2 ^ 256)).testBit (Fin.last 256).val then u (Fin.last 256) else 0) = -c := by
      have htb : (Nat.lor e.2.2 (2 ^ 256)).testBit 256 = true := by
        change (e.2.2 ||| 2 ^ 256).testBit 256 = true
        rw [Nat.testBit_or, Nat.testBit_two_pow, decide_eq_true rfl, Bool.or_true]
      simp only [Fin.val_last, htb, ↓reduceIte, u, lt_self_iff_false, ↓reduceDIte]
    rw [hlo, hhi, hconst s hs_icc hs_sgn]
    ring
  have huz := gf2_inv_implies_zero rows hinv u horth
  refine ⟨fun i => ?_, ?_⟩
  · have hi := huz i.castSucc
    simpa only [u, Fin.val_castSucc, i.isLt, ↓reduceDIte] using hi
  · have h256 := huz (Fin.last 256)
    simp only [u, Fin.val_last, lt_self_iff_false, ↓reduceDIte] at h256
    omega

/-- **Full Affine Span of `S_+ = {k | signFlipLabel k = true}` on `secp256k1`:**
NO nontrivial 256-bit affine hyperplane `∑ w_i x_i = c` contains `S_+`: any `(w, c)` constant on
`S_+` MUST satisfy `∀ i : Fin 256, w i = 0 ∧ c = 0`! -/
theorem secp256k1_signFlipLabel_pos_affine_span (w : Fin 256 → ℤ) (c : ℤ)
    (hconst : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = true →
      (∑ i : Fin 256, if compressedXBits k i then w i else 0) = c) :
    (∀ i : Fin 256, w i = 0) ∧ c = 0 :=
  affine_span_of_gf2_basis true posBasis257 posInvB257 posBasis257_valid posInvB257_len
    posGF2_ok w c hconst

/-- **Full Affine Span of `S_- = {k | signFlipLabel k = false}` on `secp256k1`:**
NO nontrivial 256-bit affine hyperplane `∑ w_i x_i = c` contains `S_-`: any `(w, c)` constant on
`S_-` MUST satisfy `∀ i : Fin 256, w i = 0 ∧ c = 0`! -/
theorem secp256k1_signFlipLabel_neg_affine_span (w : Fin 256 → ℤ) (c : ℤ)
    (hconst : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = false →
      (∑ i : Fin 256, if compressedXBits k i then w i else 0) = c) :
    (∀ i : Fin 256, w i = 0) ∧ c = 0 :=
  affine_span_of_gf2_basis false negBasis257 negInvB257 negBasis257_valid negInvB257_len
    negGF2_ok w c hconst

/-! ### Exact All-256-Bit `MAJ_3 ∘ LTF` / `TH_t^3 ∘ LTF` Unit-`y_par` Theorems (ZERO `x`-Only Assumption!) -/

private theorem evalLTF_snoc_val_sp (w : Fin 257 → ℤ) (θ : ℤ) (xb : Fin 256 → Bool) (b : Bool) :
    evalLTF w θ (Fin.snoc (α := fun _ => Bool) xb b) =
      decide (θ ≤ (∑ i : Fin 256, if xb i then w i.castSucc else 0) +
        if b then w ⟨256, by decide⟩ else 0) := by
  unfold evalLTF; rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; rfl

private theorem maj3_eval_snoc_at_signFlip_sp
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (Secp256k1.n - 1)) :
    evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) =
      signFlipLabel k ∧
    evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) =
      !(signFlipLabel k) := by
  have hki := Finset.mem_Icc.mp hk
  have hn1 : 1 < Secp256k1.n := by decide
  have hkn : k < Secp256k1.n := by omega
  have hnk_mem : Secp256k1.n - k ∈ Finset.Icc 1 (Secp256k1.n - 1) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsnoc : ∀ m, encodeCompressedSecp m =
      Fin.snoc (α := fun _ => Bool) (compressedXBits m) (compressedSignBit m) := fun m => by
    funext j; cases j using Fin.lastCases with | last => rfl | cast i => simp [compressedXBits]
  have hk_eq := hcomp k hk
  have hnk_eq := hcomp (Secp256k1.n - k) hnk_mem
  rw [hsnoc] at hk_eq hnk_eq
  rw [compressedXBits_neg hki.1 hkn, compressedSignBit_neg hki.1 hkn,
    secp256k1_lsb_negation_flip hki.1 hkn] at hnk_eq
  unfold signFlipLabel
  cases hsb : compressedSignBit k <;> rw [hsb] at hk_eq hnk_eq
  · simp only [Bool.not_false] at hnk_eq
    cases hl : decide (k % 2 = 1) <;> rw [hl] at hk_eq hnk_eq <;> simp_all
  · simp only [Bool.not_true] at hnk_eq
    cases hl : decide (k % 2 = 1) <;> rw [hl] at hk_eq hnk_eq <;> simp_all

private theorem evalMaj3LTF_perm12 {n : ℕ} (w₁ w₂ w₃ : Fin n → ℤ) (θ₁ θ₂ θ₃ : ℤ) (x : Cube n) :
    evalMaj3LTF w₂ w₁ w₃ θ₂ θ₁ θ₃ x = evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ x := by
  unfold evalMaj3LTF
  cases evalLTF w₁ θ₁ x <;> cases evalLTF w₂ θ₂ x <;> cases evalLTF w₃ θ₃ x <;> rfl

private theorem evalMaj3LTF_perm13 {n : ℕ} (w₁ w₂ w₃ : Fin n → ℤ) (θ₁ θ₂ θ₃ : ℤ) (x : Cube n) :
    evalMaj3LTF w₃ w₂ w₁ θ₃ θ₂ θ₁ x = evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ x := by
  unfold evalMaj3LTF
  cases evalLTF w₁ θ₁ x <;> cases evalLTF w₂ θ₂ x <;> cases evalLTF w₃ θ₃ x <;> rfl

private theorem evalMaj3LTF_perm23 {n : ℕ} (w₁ w₂ w₃ : Fin n → ℤ) (θ₁ θ₂ θ₃ : ℤ) (x : Cube n) :
    evalMaj3LTF w₁ w₃ w₂ θ₁ θ₃ θ₂ x = evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ x := by
  unfold evalMaj3LTF
  cases evalLTF w₁ θ₁ x <;> cases evalLTF w₂ θ₂ x <;> cases evalLTF w₃ θ₃ x <;> rfl

/-- **Lone Positive Unit Gate Collapse (`secp256k1_lsb_MAJ3_LTF_lone_pos_unit_collapses`):**
In ANY exact `MAJ_3(L₁, L₂, L₃)` computing `secp256k1` `lsb(k)` across ALL `256` bits with
`w₁ 256 ≤ 0`, `w₂ 256 ≤ 0`, and `w₃ 256 = 1`:
1. The lone positive gate `L₃` MUST collapse identically to the bare sign wire `y_par`
   (`∀ i : Fin 256, w₃ i.castSucc = 0`, `θ₃ = 1`, and `∀ z, evalLTF w₃ θ₃ z = z 256`), AND
2. BOTH remaining gates MUST have `y_par`-weight at most `-2` (`w₁ 256 ≤ -2 ∧ w₂ 256 ≤ -2`)! -/
theorem secp256k1_lsb_MAJ3_LTF_lone_pos_unit_collapses
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (hwy₁ : w₁ ⟨256, by decide⟩ ≤ 0)
    (hwy₂ : w₂ ⟨256, by decide⟩ ≤ 0)
    (hwy₃ : w₃ ⟨256, by decide⟩ = 1)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    (∀ i : Fin 256, w₃ i.castSucc = 0) ∧ θ₃ = 1 ∧
    (∀ z : Cube 257, evalLTF w₃ θ₃ z = z ⟨256, by decide⟩) ∧
    w₁ ⟨256, by decide⟩ ≤ -2 ∧ w₂ ⟨256, by decide⟩ ≤ -2 := by
  have hstruct := secp256k1_lsb_MAJ3_LTF_structure w₁ w₂ w₃ θ₁ θ₂ θ₃ hwy₁ hwy₂ (by omega) hcomp
  have hS3_const : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = true →
      (∑ i : Fin 256, if compressedXBits k i then w₃ i.castSucc else 0) = θ₃ - 1 := by
    intro k hk hsf
    obtain ⟨h3f, h3t⟩ := hstruct.1 k hk hsf
    rw [evalLTF_snoc_val_sp] at h3f h3t
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not] at h3f
    simp only [↓reduceIte, decide_eq_true_eq, hwy₃] at h3t
    omega
  obtain ⟨hw3_zero, hθ3_sub⟩ := secp256k1_signFlipLabel_pos_affine_span
    (fun i => w₃ i.castSucc) (θ₃ - 1) hS3_const
  have hθ3 : θ₃ = 1 := by omega
  have hL3_eq : ∀ z : Cube 257, evalLTF w₃ θ₃ z = z ⟨256, by decide⟩ := by
    intro z
    unfold evalLTF
    rw [Fin.sum_univ_castSucc]
    have hsum0 : (∑ i : Fin 256, if z i.castSucc then w₃ i.castSucc else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hw3_zero i]; simp
    rw [hsum0, zero_add, hθ3]
    change decide (1 ≤ if z ⟨256, by decide⟩ then w₃ ⟨256, by decide⟩ else 0) = z ⟨256, by decide⟩
    rw [hwy₃]
    cases z ⟨256, by decide⟩ <;> decide
  have hneg_le_neg2 : ∀ (wa wb : Fin 257 → ℤ) (θa θb : ℤ),
      wa ⟨256, by decide⟩ ≤ 0 →
      (∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalMaj3LTF wa wb w₃ θa θb θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1)) →
      wa ⟨256, by decide⟩ ≤ -2 := by
    intro wa wb θa θb hwa_le hca
    have hne0 : wa ⟨256, by decide⟩ ≠ 0 := by
      intro h0
      have hge2 := (secp256k1_lsb_MAJ3_LTF_x_only_forces_wy_abs_ge_2 wa wb w₃ θa θb θ₃ h0 hca).2
      rw [hwy₃] at hge2; norm_num at hge2
    have hne_m1 : wa ⟨256, by decide⟩ ≠ -1 := by
      intro hm1
      have hSa_const : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = false →
          (∑ i : Fin 256, if compressedXBits k i then wa i.castSucc else 0) = θa := by
        intro k hk hsf
        obtain ⟨ht, hf⟩ := maj3_eval_snoc_at_signFlip_sp wa wb w₃ θa θb θ₃ hca hk
        rw [hsf] at ht hf; rw [Bool.not_false] at hf
        unfold evalMaj3LTF at ht hf
        rw [hL3_eq] at ht hf
        simp only [show (⟨256, by decide⟩ : Fin 257) = Fin.last 256 from rfl, Fin.snoc_last] at ht hf
        have haf : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) = false := by
          cases ha : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) <;>
            cases evalLTF wb θb (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) <;>
            simp_all
        have hat : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = true := by
          cases ha : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) <;>
            cases evalLTF wb θb (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) <;>
            simp_all
        rw [evalLTF_snoc_val_sp] at haf hat
        simp only [↓reduceIte, decide_eq_false_iff_not, hm1] at haf
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_true_eq] at hat
        omega
      obtain ⟨hwa_zero, hθa⟩ := secp256k1_signFlipLabel_neg_affine_span
        (fun i => wa i.castSucc) θa hSa_const
      have hLa_eq : ∀ z : Cube 257, evalLTF wa θa z = !(z ⟨256, by decide⟩) := by
        intro z
        unfold evalLTF
        rw [Fin.sum_univ_castSucc]
        have hsum0 : (∑ i : Fin 256, if z i.castSucc then wa i.castSucc else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hwa_zero i]; simp
        rw [hsum0, zero_add, hθa]
        change decide (0 ≤ if z ⟨256, by decide⟩ then wa ⟨256, by decide⟩ else 0) =
          !(z ⟨256, by decide⟩)
        rw [hm1]
        cases z ⟨256, by decide⟩ <;> decide
      refine secp256k1_lsb_not_in_LTF wb θb fun k hk => ?_
      have hmk := hca k hk
      unfold evalMaj3LTF at hmk
      rw [hLa_eq, hL3_eq] at hmk
      have hsimp :
          (have b₁ := !(encodeCompressedSecp k ⟨256, by decide⟩);
           have b₂ := evalLTF wb θb (encodeCompressedSecp k);
           have b₃ := encodeCompressedSecp k ⟨256, by decide⟩;
           (b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)) =
            evalLTF wb θb (encodeCompressedSecp k) := by
        cases encodeCompressedSecp k ⟨256, by decide⟩ <;>
          cases evalLTF wb θb (encodeCompressedSecp k) <;> rfl
      exact hsimp.symm.trans hmk
    omega
  exact ⟨hw3_zero, hθ3, hL3_eq,
    hneg_le_neg2 w₁ w₂ θ₁ θ₂ hwy₁ hcomp,
    hneg_le_neg2 w₂ w₁ θ₂ θ₁ hwy₂ fun k hk =>
      (evalMaj3LTF_perm12 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)⟩

/-- **Lone Negative Unit Gate Collapse (`secp256k1_lsb_MAJ3_LTF_lone_neg_unit_collapses`):**
Symmetrically, in ANY exact `MAJ_3(L₁, L₂, L₃)` computing `secp256k1` `lsb(k)` across ALL `256`
bits with `0 ≤ w₁ 256`, `0 ≤ w₂ 256`, and `w₃ 256 = -1`:
1. The lone negative gate `L₃` MUST collapse identically to `!y_par`
   (`∀ i : Fin 256, w₃ i.castSucc = 0`, `θ₃ = 0`, and `∀ z, evalLTF w₃ θ₃ z = !(z 256)`), AND
2. BOTH remaining gates MUST have `y_par`-weight at least `+2` (`2 ≤ w₁ 256 ∧ 2 ≤ w₂ 256`)! -/
theorem secp256k1_lsb_MAJ3_LTF_lone_neg_unit_collapses
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (hwy₁ : 0 ≤ w₁ ⟨256, by decide⟩)
    (hwy₂ : 0 ≤ w₂ ⟨256, by decide⟩)
    (hwy₃ : w₃ ⟨256, by decide⟩ = -1)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    (∀ i : Fin 256, w₃ i.castSucc = 0) ∧ θ₃ = 0 ∧
    (∀ z : Cube 257, evalLTF w₃ θ₃ z = !(z ⟨256, by decide⟩)) ∧
    2 ≤ w₁ ⟨256, by decide⟩ ∧ 2 ≤ w₂ ⟨256, by decide⟩ := by
  have hmono : ∀ {w : Fin 257 → ℤ} {θ : ℤ} {xb : Fin 256 → Bool},
      0 ≤ w ⟨256, by decide⟩ →
      evalLTF w θ (Fin.snoc (α := fun _ => Bool) xb false) = true →
      evalLTF w θ (Fin.snoc (α := fun _ => Bool) xb true) = true := by
    intro w θ xb hge hf
    rw [evalLTF_snoc_val_sp] at hf ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_true_eq] at hf
    simp only [↓reduceIte]
    exact decide_eq_true (by omega)
  have hS3_const : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = false →
      (∑ i : Fin 256, if compressedXBits k i then w₃ i.castSucc else 0) = θ₃ := by
    intro k hk hsf
    obtain ⟨ht, hf⟩ := maj3_eval_snoc_at_signFlip_sp w₁ w₂ w₃ θ₁ θ₂ θ₃ hcomp hk
    rw [hsf] at ht hf; rw [Bool.not_false] at hf
    unfold evalMaj3LTF at ht hf
    have h3f : evalLTF w₃ θ₃ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = true := by
      by_contra hne
      have h3ff : evalLTF w₃ θ₃ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = false :=
        Bool.eq_false_iff.mpr hne
      rw [h3ff] at hf
      have h12f :
          evalLTF w₁ θ₁ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = true ∧
          evalLTF w₂ θ₂ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = true := by
        cases h1 : evalLTF w₁ θ₁ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) <;>
          cases h2 : evalLTF w₂ θ₂ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) <;>
          simp_all
      rw [hmono hwy₁ h12f.1, hmono hwy₂ h12f.2] at ht; simp at ht
    have h3t : evalLTF w₃ θ₃ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) = false := by
      by_contra hne
      have h3tt : evalLTF w₃ θ₃ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) = true :=
        Bool.eq_true_of_not_eq_false hne
      rw [h3tt] at ht
      have h12t :
          evalLTF w₁ θ₁ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) = false ∧
          evalLTF w₂ θ₂ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) = false := by
        cases h1 : evalLTF w₁ θ₁ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) <;>
          cases h2 : evalLTF w₂ θ₂ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) <;>
          simp_all
      have h1f : evalLTF w₁ θ₁ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = false := by
        by_contra h; exact Bool.noConfusion ((hmono hwy₁ (Bool.eq_true_of_not_eq_false h)).symm.trans h12t.1)
      have h2f : evalLTF w₂ θ₂ (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = false := by
        by_contra h; exact Bool.noConfusion ((hmono hwy₂ (Bool.eq_true_of_not_eq_false h)).symm.trans h12t.2)
      rw [h1f, h2f] at hf; simp at hf
    rw [evalLTF_snoc_val_sp] at h3f h3t
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_true_eq] at h3f
    simp only [↓reduceIte, decide_eq_false_iff_not, hwy₃] at h3t
    omega
  obtain ⟨hw3_zero, hθ3⟩ := secp256k1_signFlipLabel_neg_affine_span
    (fun i => w₃ i.castSucc) θ₃ hS3_const
  have hL3_eq : ∀ z : Cube 257, evalLTF w₃ θ₃ z = !(z ⟨256, by decide⟩) := by
    intro z
    unfold evalLTF
    rw [Fin.sum_univ_castSucc]
    have hsum0 : (∑ i : Fin 256, if z i.castSucc then w₃ i.castSucc else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hw3_zero i]; simp
    rw [hsum0, zero_add, hθ3]
    change decide (0 ≤ if z ⟨256, by decide⟩ then w₃ ⟨256, by decide⟩ else 0) =
      !(z ⟨256, by decide⟩)
    rw [hwy₃]
    cases z ⟨256, by decide⟩ <;> decide
  have hpos_ge_2 : ∀ (wa wb : Fin 257 → ℤ) (θa θb : ℤ),
      0 ≤ wa ⟨256, by decide⟩ →
      (∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalMaj3LTF wa wb w₃ θa θb θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1)) →
      2 ≤ wa ⟨256, by decide⟩ := by
    intro wa wb θa θb hwa_ge hca
    have hne0 : wa ⟨256, by decide⟩ ≠ 0 := by
      intro h0
      have hge2 := (secp256k1_lsb_MAJ3_LTF_x_only_forces_wy_abs_ge_2 wa wb w₃ θa θb θ₃ h0 hca).2
      rw [hwy₃] at hge2; norm_num at hge2
    have hne_p1 : wa ⟨256, by decide⟩ ≠ 1 := by
      intro hp1
      have hSa_const : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1), signFlipLabel k = true →
          (∑ i : Fin 256, if compressedXBits k i then wa i.castSucc else 0) = θa - 1 := by
        intro k hk hsf
        obtain ⟨ht, hf⟩ := maj3_eval_snoc_at_signFlip_sp wa wb w₃ θa θb θ₃ hca hk
        rw [hsf] at ht hf; rw [Bool.not_true] at hf
        unfold evalMaj3LTF at ht hf
        rw [hL3_eq] at ht hf
        simp only [show (⟨256, by decide⟩ : Fin 257) = Fin.last 256 from rfl, Fin.snoc_last,
          Bool.not_true, Bool.not_false] at ht hf
        have hat : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) = true := by
          cases ha : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) <;>
            cases evalLTF wb θb (Fin.snoc (α := fun _ => Bool) (compressedXBits k) true) <;>
            simp_all
        have haf : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) = false := by
          cases ha : evalLTF wa θa (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) <;>
            cases evalLTF wb θb (Fin.snoc (α := fun _ => Bool) (compressedXBits k) false) <;>
            simp_all
        rw [evalLTF_snoc_val_sp] at hat haf
        simp only [↓reduceIte, decide_eq_true_eq, hp1] at hat
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not] at haf
        omega
      obtain ⟨hwa_zero, hθa_sub⟩ := secp256k1_signFlipLabel_pos_affine_span
        (fun i => wa i.castSucc) (θa - 1) hSa_const
      have hθa : θa = 1 := by omega
      have hLa_eq : ∀ z : Cube 257, evalLTF wa θa z = z ⟨256, by decide⟩ := by
        intro z
        unfold evalLTF
        rw [Fin.sum_univ_castSucc]
        have hsum0 : (∑ i : Fin 256, if z i.castSucc then wa i.castSucc else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hwa_zero i]; simp
        rw [hsum0, zero_add, hθa]
        change decide (1 ≤ if z ⟨256, by decide⟩ then wa ⟨256, by decide⟩ else 0) =
          z ⟨256, by decide⟩
        rw [hp1]
        cases z ⟨256, by decide⟩ <;> decide
      refine secp256k1_lsb_not_in_LTF wb θb fun k hk => ?_
      have hmk := hca k hk
      unfold evalMaj3LTF at hmk
      rw [hLa_eq, hL3_eq] at hmk
      have hsimp :
          (have b₁ := encodeCompressedSecp k ⟨256, by decide⟩;
           have b₂ := evalLTF wb θb (encodeCompressedSecp k);
           have b₃ := !(encodeCompressedSecp k ⟨256, by decide⟩);
           (b₁ && b₂) || (b₁ && b₃) || (b₂ && b₃)) =
            evalLTF wb θb (encodeCompressedSecp k) := by
        cases encodeCompressedSecp k ⟨256, by decide⟩ <;>
          cases evalLTF wb θb (encodeCompressedSecp k) <;> rfl
      exact hsimp.symm.trans hmk
    omega
  exact ⟨hw3_zero, hθ3, hL3_eq,
    hpos_ge_2 w₁ w₂ θ₁ θ₂ hwy₁ hcomp,
    hpos_ge_2 w₂ w₁ θ₂ θ₁ hwy₂ fun k hk =>
      (evalMaj3LTF_perm12 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)⟩

/-- **All-256-Bit Opposing-Unit-`y_par` Impossibility (`secp256k1_lsb_MAJ3_LTF_no_opposing_unit_wy`):**
With **ZERO `x`-only gate assumption** and completely arbitrary unbounded integer weights on all
`256` `x`-bits AND on the third gate `w₃ 256 ∈ ℤ`, NO exact `MAJ_3(L₁, L₂, L₃)` computing
Bitcoin's `secp256k1` `lsb(k)` on `Icc 1 (n - 1)` can have `w₁ 256 = 1` AND `w₂ 256 = -1`! -/
theorem secp256k1_lsb_MAJ3_LTF_no_opposing_unit_wy
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (hwy₁ : w₁ ⟨256, by decide⟩ = 1)
    (hwy₂ : w₂ ⟨256, by decide⟩ = -1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1) := by
  intro hcomp
  rcases lt_trichotomy (w₃ ⟨256, by decide⟩) 0 with hlt | heq | hgt
  · have hperm : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalMaj3LTF w₃ w₂ w₁ θ₃ θ₂ θ₁ (encodeCompressedSecp k) = decide (k % 2 = 1) := fun k hk =>
      (evalMaj3LTF_perm13 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)
    have hcol := secp256k1_lsb_MAJ3_LTF_lone_pos_unit_collapses w₃ w₂ w₁ θ₃ θ₂ θ₁
      (by omega) (by omega) hwy₁ hperm
    omega
  · have hperm : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalMaj3LTF w₃ w₂ w₁ θ₃ θ₂ θ₁ (encodeCompressedSecp k) = decide (k % 2 = 1) := fun k hk =>
      (evalMaj3LTF_perm13 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)
    have hge2 := secp256k1_lsb_MAJ3_LTF_x_only_forces_wy_abs_ge_2 w₃ w₂ w₁ θ₃ θ₂ θ₁ heq hperm
    rw [hwy₁] at hge2; norm_num at hge2
  · have hperm : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalMaj3LTF w₁ w₃ w₂ θ₁ θ₃ θ₂ (encodeCompressedSecp k) = decide (k % 2 = 1) := fun k hk =>
      (evalMaj3LTF_perm23 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)
    have hcol := secp256k1_lsb_MAJ3_LTF_lone_neg_unit_collapses w₁ w₃ w₂ θ₁ θ₃ θ₂
      (by omega) (by omega) hwy₂ hperm
    omega

/-- **Unconditional All-256-Bit `|w_y| ≥ 2` Lower Bound on `MAJ_3 ∘ LTF` (ZERO `x`-Only Assumption!):**
In ANY exact `MAJ_3(L₁, L₂, L₃)` computing `secp256k1` `lsb(k)` across ALL `256` bits, at least
one gate MUST have `|w_j 256| ≥ 2` — and in fact EITHER every positive `y_par`-weight is `≥ 2` OR
every negative `y_par`-weight is `≤ -2`! -/
theorem secp256k1_lsb_MAJ3_LTF_forces_wy_abs_ge_2
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (hcomp : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1)) :
    (2 ≤ |w₁ ⟨256, by decide⟩| ∨ 2 ≤ |w₂ ⟨256, by decide⟩| ∨ 2 ≤ |w₃ ⟨256, by decide⟩|) ∧
    (((0 < w₁ ⟨256, by decide⟩ → 2 ≤ w₁ ⟨256, by decide⟩) ∧
      (0 < w₂ ⟨256, by decide⟩ → 2 ≤ w₂ ⟨256, by decide⟩) ∧
      (0 < w₃ ⟨256, by decide⟩ → 2 ≤ w₃ ⟨256, by decide⟩)) ∨
     ((w₁ ⟨256, by decide⟩ < 0 → w₁ ⟨256, by decide⟩ ≤ -2) ∧
      (w₂ ⟨256, by decide⟩ < 0 → w₂ ⟨256, by decide⟩ ≤ -2) ∧
      (w₃ ⟨256, by decide⟩ < 0 → w₃ ⟨256, by decide⟩ ≤ -2))) := by
  have hopp := secp256k1_lsb_MAJ3_LTF_sign_opposition w₁ w₂ w₃ θ₁ θ₂ θ₃ hcomp
  have hno_pair : ∀ (wa wb wc : Fin 257 → ℤ) (θa θb θc : ℤ),
      (∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalMaj3LTF wa wb wc θa θb θc (encodeCompressedSecp k) = decide (k % 2 = 1)) →
      ¬ (wa ⟨256, by decide⟩ = 1 ∧ wb ⟨256, by decide⟩ = -1) := fun wa wb wc θa θb θc hc ⟨h1, h2⟩ =>
    secp256k1_lsb_MAJ3_LTF_no_opposing_unit_wy wa wb wc θa θb θc h1 h2 hc
  have h12 : ¬ (w₁ ⟨256, by decide⟩ = 1 ∧ w₂ ⟨256, by decide⟩ = -1) := hno_pair _ _ _ _ _ _ hcomp
  have h21 : ¬ (w₂ ⟨256, by decide⟩ = 1 ∧ w₁ ⟨256, by decide⟩ = -1) :=
    hno_pair _ _ _ _ _ _ fun k hk => (evalMaj3LTF_perm12 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)
  have h13 : ¬ (w₁ ⟨256, by decide⟩ = 1 ∧ w₃ ⟨256, by decide⟩ = -1) :=
    hno_pair _ _ _ _ _ _ fun k hk => (evalMaj3LTF_perm23 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)
  have h31 : ¬ (w₃ ⟨256, by decide⟩ = 1 ∧ w₁ ⟨256, by decide⟩ = -1) :=
    hno_pair _ _ _ _ _ _ fun k hk =>
      (evalMaj3LTF_perm12 w₁ w₃ w₂ θ₁ θ₃ θ₂ _).trans
        ((evalMaj3LTF_perm23 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk))
  have h23 : ¬ (w₂ ⟨256, by decide⟩ = 1 ∧ w₃ ⟨256, by decide⟩ = -1) :=
    hno_pair _ _ _ _ _ _ fun k hk =>
      (evalMaj3LTF_perm23 w₂ w₁ w₃ θ₂ θ₁ θ₃ _).trans
        ((evalMaj3LTF_perm12 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk))
  have h32 : ¬ (w₃ ⟨256, by decide⟩ = 1 ∧ w₂ ⟨256, by decide⟩ = -1) :=
    hno_pair _ _ _ _ _ _ fun k hk => (evalMaj3LTF_perm13 w₁ w₂ w₃ θ₁ θ₂ θ₃ _).trans (hcomp k hk)
  have hdisj :
      ((0 < w₁ ⟨256, by decide⟩ → 2 ≤ w₁ ⟨256, by decide⟩) ∧
       (0 < w₂ ⟨256, by decide⟩ → 2 ≤ w₂ ⟨256, by decide⟩) ∧
       (0 < w₃ ⟨256, by decide⟩ → 2 ≤ w₃ ⟨256, by decide⟩)) ∨
      ((w₁ ⟨256, by decide⟩ < 0 → w₁ ⟨256, by decide⟩ ≤ -2) ∧
       (w₂ ⟨256, by decide⟩ < 0 → w₂ ⟨256, by decide⟩ ≤ -2) ∧
       (w₃ ⟨256, by decide⟩ < 0 → w₃ ⟨256, by decide⟩ ≤ -2)) := by
    by_cases hp : w₁ ⟨256, by decide⟩ = 1 ∨ w₂ ⟨256, by decide⟩ = 1 ∨ w₃ ⟨256, by decide⟩ = 1
    · right
      rcases hp with h | h | h <;> refine ⟨by omega, by omega, by omega⟩
    · left
      push Not at hp
      refine ⟨by omega, by omega, by omega⟩
  refine ⟨?_, hdisj⟩
  rcases hdisj with ⟨hp1, hp2, hp3⟩ | ⟨hn1, hn2, hn3⟩
  · rcases hopp.2.2.1 with h1 | h2 | h3
    · left; have := hp1 h1; rw [abs_of_pos h1]; exact this
    · right; left; have := hp2 h2; rw [abs_of_pos h2]; exact this
    · right; right; have := hp3 h3; rw [abs_of_pos h3]; exact this
  · rcases hopp.2.2.2.1 with h1 | h2 | h3
    · left; have := hn1 h1; rw [abs_of_neg h1]; omega
    · right; left; have := hn2 h2; rw [abs_of_neg h2]; omega
    · right; right; have := hn3 h3; rw [abs_of_neg h3]; omega

/-- **Unconditional All-256-Bit Impossibility of Unit-`y_par`-Weight `MAJ_3 ∘ LTF` (ZERO `x`-Only
Assumption!):**
NO `MAJ_3 ∘ LTF` whose three gates have `y_par`-weights in `{-1, 0, +1}` (with COMPLETELY
ARBITRARY unbounded integer weights on all `256` `x`-bits!) computes Bitcoin's `secp256k1`
private-key `lsb(k)` on `Icc 1 (n - 1)`! -/
theorem secp256k1_lsb_MAJ3_LTF_unit_wy_impossible
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (h1 : |w₁ ⟨256, by decide⟩| ≤ 1)
    (h2 : |w₂ ⟨256, by decide⟩| ≤ 1)
    (h3 : |w₃ ⟨256, by decide⟩| ≤ 1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalMaj3LTF w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1) := by
  intro hcomp
  have hge := (secp256k1_lsb_MAJ3_LTF_forces_wy_abs_ge_2 w₁ w₂ w₃ θ₁ θ₂ θ₃ hcomp).1
  omega

/-- **Unified All-256-Bit Impossibility of Unit-`y_par`-Weight Symmetric 3-Gate Threshold Circuits
`TH_t^3 ∘ LTF` (`t ∈ {1, 2, 3}` = `OR_3`, `MAJ_3`, `AND_3`) — ZERO `x`-Only Assumption:**
NO `OR_3 ∘ LTF`, `MAJ_3 ∘ LTF`, or `AND_3 ∘ LTF` with `y_par`-weights in `{-1, 0, +1}` (and
COMPLETELY ARBITRARY unbounded integer weights on all `256` `x`-bits!) computes Bitcoin's
`secp256k1` private-key `lsb(k)` on `Icc 1 (n - 1)`! -/
theorem secp256k1_lsb_not_in_TH3_LTF_unit_wy
    (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3)
    (w₁ w₂ w₃ : Fin 257 → ℤ) (θ₁ θ₂ θ₃ : ℤ)
    (h1 : |w₁ ⟨256, by decide⟩| ≤ 1)
    (h2 : |w₂ ⟨256, by decide⟩| ≤ 1)
    (h3 : |w₃ ⟨256, by decide⟩| ≤ 1) :
    ¬ ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
      evalTh3LTF t w₁ w₂ w₃ θ₁ θ₂ θ₃ (encodeCompressedSecp k) = decide (k % 2 = 1) := by
  intro hcomp
  rcases ht with rfl | rfl | rfl
  · have hor : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalOrLTF ![w₁, w₂, w₃] ![θ₁, θ₂, θ₃] (encodeCompressedSecp k) = decide (k % 2 = 1) :=
      fun k hk => (evalTh3LTF_one w₁ w₂ w₃ θ₁ θ₂ θ₃ _).symm.trans (hcomp k hk)
    have h4 := secp256k1_lsb_OR_LTF_ge_four ![w₁, w₂, w₃] ![θ₁, θ₂, θ₃] hor
    omega
  · refine secp256k1_lsb_MAJ3_LTF_unit_wy_impossible w₁ w₂ w₃ θ₁ θ₂ θ₃ h1 h2 h3 fun k hk => ?_
    exact (evalTh3LTF_two w₁ w₂ w₃ θ₁ θ₂ θ₃ _).symm.trans (hcomp k hk)
  · have hand : ∀ k ∈ Finset.Icc 1 (Secp256k1.n - 1),
        evalAndLTF ![w₁, w₂, w₃] ![θ₁, θ₂, θ₃] (encodeCompressedSecp k) = decide (k % 2 = 1) :=
      fun k hk => (evalTh3LTF_three w₁ w₂ w₃ θ₁ θ₂ θ₃ _).symm.trans (hcomp k hk)
    have h4 := secp256k1_lsb_AND_LTF_ge_four ![w₁, w₂, w₃] ![θ₁, θ₂, θ₃] hand
    omega

end RhoFloor.MAJ3SpectralPush
