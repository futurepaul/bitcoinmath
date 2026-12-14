module

public import MultiformCubicKoszul.RM3Core

/-!
# Asymmetric `(h_A, h_B)` Extraction, Wall 30D, Off-Diagonal (`5/4 n²`) & Direct (`7/6 n²`) Diagonal Compression, & `f2MatSq`

Self-contained pure-Mathlib4 proofs of:
1. Sharp asymmetric `(h_A, h_B)` rectangular and square extraction (`asymmetric_rect_extraction_sharp`,
   `asymmetric_square_extraction_sharp`, `asymmetric_square_exceeds_nsq_at_c1`) and the balanced
   product annihilation wall (`wall30D_balanced_product_annihilation`).
2. Direct block-orthogonal (`7/6 n²`, `coupled_diagonal_extraction_beyond_nsq`) and sharp off-diagonal
   (`5/4 n²`, `offdiag_diagonal_extraction_beyond_nsq`) diagonal compression beyond `h = n²` over
   every field `K`, paired with the nilpotent wall (`wall30D_diagonal_nilpotent_annihilation`).
3. Degree-3 binary matrix squaring (`f2MatSq n`) tensor-rank extraction bounds
   (`track30_deg3_matsq_sharp_quarter_nsq`, `track30_deg3_matsq_beyond_nsq`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-- Semantic algebraic degree `≤ d` on every wire of an `MCProgram`. -/
def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

/-!
## Section 4: Front B1 — Asymmetric `(h_A, h_B)` Extraction, Balanced-Cut Wall 30D,
## Off-Diagonal (`5/4 n²`) & Direct Block-Orthogonal (`7/6 n²`) Diagonal Compression Beyond `h = n²`,
## & Degree-3 Matrix Squaring `f2MatSq`

We establish both the exact boundary of worst-case balanced subspaces and two diagonal extraction
theorems breaking past the `h = n²` codimension wall on coupled diagonal subspaces `{(A, A) | A ∈ U}`:

1. **`asymmetric_rect_extraction_sharp` & `asymmetric_square_extraction_sharp`:** Over EVERY field
   `K`, using the canonical polarized split `V_A = {A | (A, 0) ∈ V}`, `V_B = π_B(V)` with
   `h_A = n² - dim V_A`, `h_B = n² - dim V_B`, exact `MM_{p, k, q}` is extracted whenever
   `∃ w ∈ [k..n]` with `h_A < (n - p + 1)(n - w + 1)` and `h_B < (n - q + 1)(w - k + 1)`.
   For square `c` (`D = n - c + 1`), this simplifies to `h_A / D + h_B / D < D`, strictly beating
   `h_A + h_B < D²` up to `h_A + h_B = D² + D - 2` (and reaching `h_A + h_B = n² + n - 2 > n²` at
   `c = 1`, formalized in `asymmetric_square_exceeds_nsq_at_c1`).
2. **`wall30D_balanced_product_annihilation`:** Honest rim wall showing that balancing `h_A, h_B`
   alone CANNOT break the worst-case `h = n²` barrier: for every `n, r ≤ n`, the explicit product
   subspace `V_A × V_B` with `h_A = (n - r) * n`, `h_B = r * n`, `h_A + h_B = n²` (100% balanced
   `h_A = h_B = n² / 2` when `n = 2 m, r = m`) satisfies `A * B = 0` identically over every field `K`.
3. **`offdiag_diagonal_extraction_beyond_nsq` (`5/4 n²`):** Over EVERY field `K`, for ANY `U ≤ Mat_n(K)`
   with `codim U ≤ h₀` (diagonal codimension `n² + codim U ≤ n² + h₀`, strictly `> n²` when `U` is a
   proper subspace), pulling back `U` along the standard off-diagonal embedding `J(A, B) = [[0, A], [B, 0]]`
   (`m = n / 2`) and applying `Track23.polarized_sharp_square_extraction` extracts exact
   `MM_{n / 2 - Nat.sqrt h₀}` via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` — strictly positive
   whenever `h₀ < (n / 2)^2` (asymptotic rate `1/4`, total diagonal codimension up to `(5/4) n²`).
4. **`coupled_diagonal_extraction_beyond_nsq` (`7/6 n²` companion):** Direct two-stage
   block-orthogonal compression (`P * T = 0`) extracting exact `MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}` —
   strictly positive whenever `3 * h₀ < 2 * (n / 2)^2` (asymptotic rate `1/6`, total diagonal
   codimension up to `(7/6) n²`).
5. **`wall30D_diagonal_nilpotent_annihilation`:** Exact diagonal rim wall over every field `K`: the
   upper-right nilpotent block `U_nil ≤ Mat_n(K)` of codimension `n² - (n / 2) * (n - n / 2)`
   (`⌈3 n² / 4⌉`, total diagonal codimension `≈ (7/4) n²`) satisfies `A₁ * A₂ = 0` and
   `A₁ * A₂ + A₂ * A₁ = 0` identically.
6. **`track30_deg3_matsq_sharp_quarter_nsq` & `track30_deg3_matsq_beyond_nsq`:** Arbitrary-depth
   degree-3 multiplicative-complexity bounds for Matrix Squaring `f2MatSq n` (`A ↦ A²` on `n²` inputs):
   `f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize` (strictly positive
   whenever `cubicSpanDim C.program < (n / 2)^2`) and the companion `3 * cubicSpanDim / 2` bound.
-/

section FrontB1BeyondCodimN2

open Module Submodule

/-- Canonical polarized rank-nullity split over ANY field `K`:
`V_A = V.comap inl`, `V_B = V.map snd`, `dim V_A + dim V_B = dim V`, and a global linear lift `Λ`
with `(Λ B, B) ∈ V` for all `B ∈ V_B`. -/
lemma polarized_rank_nullity_split_field_canonical {K : Type*} [Field K] {n : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K)) :
    let V_A := V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
    let V_B := V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
    ∃ Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K,
      finrank K V_A + finrank K V_B = finrank K V ∧
      (∀ A ∈ V_A, (A, (0 : Matrix (Fin n) (Fin n) K)) ∈ V) ∧
      (∀ B ∈ V_B, (Λ B, B) ∈ V) := by
  classical
  intro V_A V_B
  let πB : V →ₗ[K] Matrix (Fin n) (Fin n) K :=
    (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)).comp V.subtype
  have hrg_eq : LinearMap.range πB = V_B := by
    ext B; simp [πB, V_B]
  let eKer : LinearMap.ker πB ≃ₗ[K] V_A :=
    { toFun := fun v => ⟨v.1.1.1, by
        have hB0 : v.1.1.2 = 0 := v.2
        change (v.1.1.1, (0 : Matrix (Fin n) (Fin n) K)) ∈ V
        rw [← hB0]; exact v.1.2⟩
      invFun := fun a => ⟨⟨(a.1, 0), a.2⟩, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => Subtype.ext (Subtype.ext (Prod.ext rfl v.2.symm))
      right_inv := fun _ => rfl }
  have hsum : finrank K V_A + finrank K V_B = finrank K V := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πB
    rw [hrg_eq, eKer.finrank_eq] at hrn
    omega
  obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl V_B
  let bB := Module.finBasis K V_B
  have hlift : ∀ i : Fin (finrank K V_B), ∃ A : Matrix (Fin n) (Fin n) K, (A, (bB i).1) ∈ V := fun i => by
    rcases (bB i).2 with ⟨⟨A, B⟩, hAB, hBeq⟩
    have hB : B = (bB i).1 := hBeq
    exact ⟨A, hB ▸ hAB⟩
  choose liftA hliftA using hlift
  let Λ_sub : V_B →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun B => ∑ i : Fin (finrank K V_B), bB.repr B i • liftA i
      map_add' := fun B₁ B₂ => by
        simp only [map_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c B => by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let projB : Matrix (Fin n) (Fin n) K →ₗ[K] V_B := Submodule.projectionOnto V_B U hcompl
  let Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K := Λ_sub.comp projB
  refine ⟨Λ, hsum, fun A hA => hA, fun B hB => ?_⟩
  have hproj : projB B = ⟨B, hB⟩ := Submodule.projectionOnto_apply_left hcompl ⟨B, hB⟩
  have hB_repr : B = ∑ i : Fin (finrank K V_B), bB.repr ⟨B, hB⟩ i • (bB i).1 := by
    have h1 := congrArg Subtype.val (bB.sum_repr ⟨B, hB⟩).symm
    simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
  have hpair : (Λ B, B) = ∑ i : Fin (finrank K V_B), bB.repr ⟨B, hB⟩ i • (liftA i, (bB i).1) := by
    apply Prod.ext
    · change Λ_sub (projB B) = _
      rw [hproj]
      simp [Λ_sub, Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      exact hB_repr
  rw [hpair]
  exact V.sum_mem fun i _ => V.smul_mem _ (hliftA i)

/-- **`[FRONT B1 — POINTWISE-SHARP ASYMMETRIC RECTANGULAR EXTRACTION OVER EVERY FIELD K]`:**
For any field `K` and any subspace `V ≤ Mat_n(K) × Mat_n(K)` with canonical split codimensions
`h_A = n² - dim {A | (A, 0) ∈ V}` and `h_B = n² - dim π_B(V)`, if there exists an intermediate width
`w` (`1 ≤ k ≤ w ≤ n`, `p ≤ n`, `q ≤ n`) with `h_A < (n - p + 1)(n - w + 1)` and
`h_B < (n - q + 1)(w - k + 1)`, then exact rectangular matrix multiplication `MM_{p, k, q}` is
extracted inside `V`. -/
theorem asymmetric_rect_extraction_sharp {K : Type*} [Field K] {n p k q w : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hk_pos : 1 ≤ k) (hk_le_w : k ≤ w) (hw_le_n : w ≤ n) (hp_le_n : p ≤ n) (hq_le_n : q ≤ n)
    (hA_codim : n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - p + 1) * (n - w + 1))
    (hB_codim : n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - q + 1) * (w - k + 1)) :
    ∃ (ΦA : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin p) (Fin n) K)
      (Q : Matrix (Fin n) (Fin q) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  by_cases hp0 : p = 0
  · subst hp0
    exact ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem,
      fun _ _ => by ext i j; exact Fin.elim0 i⟩
  by_cases hq0 : q = 0
  · subst hq0
    exact ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem,
      fun _ _ => by ext i j; exact Fin.elim0 j⟩
  have hp_pos : 1 ≤ p := by omega
  have hw_pos : 1 ≤ w := le_trans hk_pos hk_le_w
  let V_A := V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  let V_B := V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))
  obtain ⟨Λ, _, hVA_mem, hVB_mem⟩ := polarized_rank_nullity_split_field_canonical V
  obtain ⟨P, T, Φ_A, hΦA_in, hPΦAT⟩ := rect_row_filtration_sharp hw_pos hw_le_n hp_le_n V_A hA_codim
  let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun C => T * C
      map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
      map_smul' := fun s C => Matrix.mul_smul T s C }
  have hmulT_inj : Function.Injective mulT := by
    rw [injective_iff_map_eq_zero]; intro C hTC; change T * C = 0 at hTC
    ext r j
    let i₀ : Fin p := ⟨0, hp_pos⟩
    let Z : Matrix (Fin p) (Fin w) K := Matrix.single i₀ r (1 : K)
    have hZC0 : Z * C = 0 := by
      calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
        _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hTC, Matrix.mul_zero]
    have hent : (Z * C) i₀ j = C r j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [Z, Matrix.single]
      · intro r' _ hne; simp [Z, Matrix.single, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ r) hm
    rw [← hent, hZC0]; rfl
  let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := V_B.comap mulT
  have hVB_le : finrank K V_B ≤ n * n := by
    have h1 := Submodule.finrank_le V_B; rwa [finrank_matrix_fin] at h1
  have hWC_dim : w * n ≤ finrank K W_C + (n * n - finrank K V_B) := by
    let fWC : W_C →ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
      { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
        map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
        map_smul' := fun s _ => Subtype.ext (map_smul mulT s _) }
    let eWC : W_C ≃ₗ[K] ↥(V_B ⊓ LinearMap.range mulT) :=
      LinearEquiv.ofBijective fWC
        ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
         fun ⟨M, hMVB, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ V_B; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
    have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
      rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_B (LinearMap.range mulT)
    have hsup_le : finrank K ↥(V_B ⊔ LinearMap.range mulT) ≤ n * n := by
      have h1 := Submodule.finrank_le (V_B ⊔ LinearMap.range mulT); rwa [finrank_matrix_fin] at h1
    rw [hrange_dim, ← eWC.finrank_eq] at hsup; omega
  let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
    { toFun := fun C => Cᵀ, invFun := fun M => Mᵀ
      map_add' := fun _ _ => Matrix.transpose_add _ _
      map_smul' := fun _ _ => Matrix.transpose_smul _ _
      left_inv := fun _ => Matrix.transpose_transpose _
      right_inv := fun _ => Matrix.transpose_transpose _ }
  let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
  have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
  have hstage2 : n * w - finrank K W_CT < (n - q + 1) * (w - k + 1) := by
    have hcodim_WCT : n * w - finrank K W_CT ≤ n * n - finrank K V_B := by
      rw [hWCT_dim, mul_comm n w]; omega
    exact lt_of_le_of_lt hcodim_WCT hB_codim
  obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_sharp hk_pos hk_le_w hq_le_n W_CT hstage2
  let Q : Matrix (Fin n) (Fin q) K := QTᵀ
  let M_left : Matrix (Fin k) (Fin w) K := MLTᵀ
  let Ψ_C : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
    { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
      map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun s Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
    rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
    have heq : Ψ_C Y = C := by change (Ψ_CT Yᵀ)ᵀ = C; rw [← hCT]; exact Matrix.transpose_transpose C
    rwa [heq]
  have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
    calc M_left * Ψ_C Y * Q = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
      _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
      _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
      _ = Y := Matrix.transpose_transpose Y
  let ΦA' : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Φ_A (X * M_left)
      map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
      map_smul' := fun s X => by rw [Matrix.smul_mul, map_smul]; rfl }
  let ΦB' : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => T * Ψ_C Y
      map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
      map_smul' := fun s Y => by rw [map_smul, Matrix.mul_smul]; rfl }
  refine ⟨ΦA', ΦB', Λ, P, Q, fun X Y => ?_, fun X Y => ?_⟩
  · have hA : (ΦA' X, (0 : Matrix (Fin n) (Fin n) K)) ∈ V := hVA_mem (ΦA' X) (hΦA_in (X * M_left))
    have hB : (Λ (ΦB' Y), ΦB' Y) ∈ V := hVB_mem (ΦB' Y) (hΨC_in_WC Y)
    simpa only [Prod.mk_add_mk, zero_add] using V.add_mem hA hB
  · calc P * (ΦA' X * ΦB' Y) * Q
        = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
      _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
      _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hMΨQ Y]

/-- **`[FRONT B1 — FLOOR-QUOTIENT ASYMMETRIC SQUARE EXTRACTION]`:**
For any field `K`, any `V ≤ Mat_n(K)²`, and any `c ≤ n` with `D := n - c + 1`, exact square `MM_c`
is extracted whenever `h_A / D + h_B / D < D`. This strictly improves Track 19's `h_A + h_B < D²`
whenever `h_A, h_B` have large remainders mod `D`, reaching `h_A + h_B = D² + D - 2`! -/
theorem asymmetric_square_extraction_sharp {K : Type*} [Field K] {n c : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hc_le : c ≤ n)
    (hfloor :
      (n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) +
      (n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) < n - c + 1) :
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨0, 0, 0, 0, 0, fun _ _ => by simp only [LinearMap.zero_apply, add_zero]; exact V.zero_mem,
      fun _ _ => by ext i j; exact Fin.elim0 i⟩
  have hc_pos : 1 ≤ c := by omega
  let D : ℕ := n - c + 1
  have hD_pos : 0 < D := by omega
  set h_A := n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))
  set h_B := n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))
  let a : ℕ := h_A / D
  let w : ℕ := n - a
  have hfloor' : a + h_B / D < D := hfloor
  have ha_lt_D : a < D := Nat.lt_of_add_right_lt hfloor'
  have hc_le_w : c ≤ w := by dsimp only [w, D] at ha_lt_D ⊢; omega
  have hw_le_n : w ≤ n := Nat.sub_le n a
  have hA_stage : h_A < (n - c + 1) * (n - w + 1) := by
    have hnw1 : n - w + 1 = a + 1 := by dsimp only [w]; omega
    rw [hnw1]; exact Nat.lt_mul_div_succ h_A hD_pos
  have hB_stage : h_B < (n - c + 1) * (w - c + 1) := by
    have hwc1 : w - c + 1 = D - a := by dsimp only [w, D]; omega
    rw [hwc1]
    have h1 : h_B < D * (h_B / D + 1) := Nat.lt_mul_div_succ h_B hD_pos
    have h2 : h_B / D + 1 ≤ D - a := by omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left D h2)
  exact asymmetric_rect_extraction_sharp V hc_pos hc_le_w hw_le_n hc_le hc_le hA_stage hB_stage

/-- Explicit corollary: at `c = 1`, `asymmetric_square_extraction_sharp` succeeds up to
`h_A = n - 1`, `h_B = n² - 1` (total codimension `h_A + h_B = n² + n - 2 > n²` for `n ≥ 3`). -/
theorem asymmetric_square_exceeds_nsq_at_c1 {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hA_lt : n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n)
    (hB_lt : n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n * n) :
    ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin 1) (Fin n) K)
      (Q : Matrix (Fin n) (Fin 1) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  refine asymmetric_square_extraction_sharp V hn ?_
  have hD : n - 1 + 1 = n := by omega
  rw [hD]
  have h1 : (n * n - finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) / n = 0 :=
    Nat.div_eq_of_lt hA_lt
  have h2 : (n * n - finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) / n < n :=
    Nat.div_lt_of_lt_mul hB_lt
  omega

/-- **`[WALL 30D (PART 1) — BALANCED-CODIMENSION PRODUCT ANNIHILATION AT h = n²]`:**
Over EVERY field `K` and for EVERY `n, r : ℕ` with `r ≤ n`, the explicit product subspace
`V = V_A × V_B ≤ Mat_n(K)²` (`V_A` zeroing columns `≥ r`, `V_B` zeroing rows `< r`) has exact
split codimensions `h_A = (n - r) * n`, `h_B = r * n`, total codimension `h_A + h_B = n²`
(100% balanced `h_A = h_B = n² / 2` when `n = 2 m, r = m`), and satisfies **`A * B = 0` identically**!
Thus balancing `(h_A, h_B)` alone does NOT break the worst-case `h = n²` annihilation wall. -/
theorem wall30D_balanced_product_annihilation (K : Type*) [Field K] {n r : ℕ} (hr : r ≤ n) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K)),
      n * n - finrank K V_A = (n - r) * n ∧
      n * n - finrank K V_B = r * n ∧
      (n * n + n * n) - finrank K (V_A.prod V_B) = n * n ∧
      ∀ A ∈ V_A, ∀ B ∈ V_B, A * B = 0 := by
  let V_A : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {A | ∀ i (j : Fin n), r ≤ j.1 → A i j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h1 h2 i j hj => by simp [h1 i j hj, h2 i j hj]
      smul_mem' := fun c _ h1 i j hj => by simp [h1 i j hj] }
  let V_B : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {B | ∀ (i : Fin n) j, i.1 < r → B i j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h1 h2 i j hi => by simp [h1 i j hi, h2 i j hi]
      smul_mem' := fun c _ h1 i j hi => by simp [h1 i j hi] }
  let eA : V_A ≃ₗ[K] Matrix (Fin n) (Fin r) K :=
    { toFun := fun A i j => A.1 i ⟨j.1, lt_of_lt_of_le j.isLt hr⟩
      invFun := fun M => ⟨fun i j => if h : j.1 < r then M i ⟨j.1, h⟩ else 0,
        fun i j hj => by dsimp only; exact dite_eq_right (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun A => Subtype.ext (by
        ext i j; by_cases h : j.1 < r
        · simp [h]
        · simp [h, A.2 i j (by omega)])
      right_inv := fun M => by ext i j; simp [j.isLt] }
  let eB : V_B ≃ₗ[K] Matrix (Fin (n - r)) (Fin n) K :=
    { toFun := fun B i j => B.1 ⟨r + i.1, by omega⟩ j
      invFun := fun M => ⟨fun i j => if h : r ≤ i.1 then M ⟨i.1 - r, by omega⟩ j else 0,
        fun i j hi => by dsimp only; exact dite_eq_right (by omega)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun B => Subtype.ext (by
        ext i j; by_cases h : r ≤ i.1
        · have heq : (⟨r + (i.1 - r), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          simp only [h, ↓reduceDIte, heq]
        · simp [h, B.2 i j (by omega)])
      right_inv := fun M => by
        ext i j
        have hge : r ≤ r + i.1 := Nat.le_add_right r i.1
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] }
  have hdimA : finrank K V_A = n * r := by rw [eA.finrank_eq, finrank_matrix_fin]
  have hdimB : finrank K V_B = (n - r) * n := by rw [eB.finrank_eq, finrank_matrix_fin]
  have hdimProd : finrank K (V_A.prod V_B) = n * r + (n - r) * n := by
    let eP : ↥(V_A.prod V_B) ≃ₗ[K] (V_A × V_B) :=
      { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [eP.finrank_eq, Module.finrank_prod, hdimA, hdimB]
  have hsplit : n * r + (n - r) * n = n * n := by
    calc n * r + (n - r) * n = r * n + (n - r) * n := by rw [mul_comm n r]
      _ = (r + (n - r)) * n := by rw [← add_mul]
      _ = n * n := by rw [Nat.add_sub_cancel' hr]
  refine ⟨V_A, V_B, ?_, ?_, ?_, fun A hA B hB => ?_⟩
  · rw [hdimA]; omega
  · rw [hdimB]; have : r * n + (n - r) * n = n * n := by rw [← add_mul, Nat.add_sub_cancel' hr]
    omega
  · rw [hdimProd, hsplit]; omega
  · ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < r
    · rw [hB k j hk, mul_zero]
    · rw [hA i k (by omega), zero_mul]

/-- **`[FRONT B1 COMPANION — DIRECT BLOCK-ORTHOGONAL DIAGONAL EXTRACTION (7/6 n² ASYMPTOTIC)]`:**
Over EVERY field `K`, for ANY `n, h₀ : ℕ` and ANY subspace `U ≤ Mat_n(K)` of codimension `≤ h₀`
(so the coupled diagonal subspace `W_diag = {(A, A) | A ∈ U} ≤ Mat_n(K)²` has total codimension
`n² + codim(U) ≤ n² + h₀`, strictly `> n²` whenever `U` is a proper subspace), direct two-stage
block-orthogonal compression (`P * T = 0`) extracts exact `MM_{n / 2 - ⌊√(3 h₀ / 2)⌋}` via the
anticommutator `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` with `Φ₁ X, Φ₂ Y ∈ U`.
The extracted size is strictly positive iff `3 * h₀ < 2 * (n / 2)^2` (asymptotic rate `1/6`,
total diagonal codimension asymptotically up to `(7/6) n²`; see `offdiag_diagonal_extraction_beyond_nsq`
for the sharper `n / 2 - ⌊√h₀⌋` / `(5/4) n²` bound via the off-diagonal squaring embedding). -/
theorem coupled_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt (3 * h₀ / 2)
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) := by
  classical
  intro c
  by_cases hc0 : c = 0
  · refine ⟨0, 0, 0, 0, fun _ => U.zero_mem, fun _ => U.zero_mem, fun X Y => ?_⟩
    ext i j; exact Fin.elim0 (hc0 ▸ i)
  have hc_pos : 1 ≤ c := by omega
  let r : ℕ := n / 2
  let s : ℕ := n - r
  have hrs : r + s = n := by dsimp only [r, s]; omega
  have hr_le_s : r ≤ s := by dsimp only [r, s]; omega
  have hsqrt_lt_r : Nat.sqrt (3 * h₀ / 2) < r := by dsimp only [c, r] at hc0 ⊢; omega
  let D : ℕ := Nat.sqrt (3 * h₀ / 2) + 1
  have hD_pos : 0 < D := Nat.succ_pos _
  have h3h0_lt : 3 * h₀ < 2 * (D * D) := by
    have hsq : 3 * h₀ / 2 < D * D := Nat.lt_succ_sqrt (3 * h₀ / 2)
    omega
  have hrc1 : r - c + 1 = D := by dsimp only [c, r, D]; omega
  let a : ℕ := h₀ / D
  let w : ℕ := s - a
  have ha_lt_D : a < D := Nat.div_lt_of_lt_mul (by omega : h₀ < D * D)
  have hc_le_w : c ≤ w := by dsimp only [w]; omega
  have hw_pos : 1 ≤ w := le_trans hc_pos hc_le_w
  have hw_le_s : w ≤ s := Nat.sub_le s a
  have hc_le_r : c ≤ r := by dsimp only [c, r]; omega
  have hc_le_n : c ≤ n := by omega
  -- Stage 1: Project `U` onto the top-right `r × s` block `π_UR : Mat_n →ₗ Mat_{r × s}`!
  let π_UR : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin r) (Fin s) K :=
    { toFun := fun A i j => A ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_surj : Function.Surjective π_UR := fun M => by
    refine ⟨Matrix.of fun i j => if h : i.1 < r ∧ r ≤ j.1 then M ⟨i.1, h.1⟩ ⟨j.1 - r, by omega⟩ else 0, ?_⟩
    ext i j
    have hcond : i.1 < r ∧ r ≤ r + j.1 := ⟨i.isLt, Nat.le_add_right r j.1⟩
    change (if h : i.1 < r ∧ r ≤ r + j.1 then M ⟨i.1, h.1⟩ ⟨r + j.1 - r, by omega⟩ else 0) = M i j
    rw [dite_eq_left hcond]
    simp only [Nat.add_sub_cancel_left, Fin.eta]
  let U_UR : Submodule K (Matrix (Fin r) (Fin s) K) := U.map π_UR
  have hUUR_codim : r * s - finrank K U_UR ≤ h₀ := by
    have hrn_all := LinearMap.finrank_range_add_finrank_ker π_UR
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, finrank_matrix_fin, finrank_matrix_fin] at hrn_all
    let π_U : U →ₗ[K] Matrix (Fin r) (Fin s) K := π_UR.comp U.subtype
    have hrgU : LinearMap.range π_U = U_UR := by ext M; simp [π_U, U_UR]
    have hkerU_le : finrank K (LinearMap.ker π_U) ≤ finrank K (LinearMap.ker π_UR) := by
      let fKer : LinearMap.ker π_U →ₗ[K] LinearMap.ker π_UR :=
        { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective fKer := fun _ _ h =>
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : LinearMap.ker π_UR → Matrix (Fin n) (Fin n) K) h))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hrnU := LinearMap.finrank_range_add_finrank_ker π_U
    rw [hrgU] at hrnU
    have hU_le : finrank K U ≤ n * n := by have h := Submodule.finrank_le U; rwa [finrank_matrix_fin] at h
    omega
  have hstage1 : r * s - finrank K U_UR < (r - c + 1) * (s - w + 1) := by
    have hsw1 : s - w + 1 = a + 1 := by dsimp only [w]; omega
    rw [hrc1, hsw1]
    exact lt_of_le_of_lt hUUR_codim (Nat.lt_mul_div_succ h₀ hD_pos)
  obtain ⟨P₀, T₀, Φ₀, hΦ₀_in, hP₀Φ₀T₀⟩ := rect_row_filtration_sharp hw_pos hw_le_s hc_le_r U_UR hstage1
  -- Linear lift `Φ_A : Mat_{c × w} →ₗ Mat_n` into `U` via standard matrix basis!
  have hbasis_lift : ∀ (i : Fin c) (j : Fin w), ∃ A : Matrix (Fin n) (Fin n) K,
      A ∈ U ∧ π_UR A = Φ₀ (Matrix.single i j (1 : K)) := fun i j => hΦ₀_in (Matrix.single i j (1 : K))
  choose liftA hliftA_U hliftA_π using hbasis_lift
  let Φ_A : Matrix (Fin c) (Fin w) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => ∑ i : Fin c, ∑ j : Fin w, X i j • liftA i j
      map_add' := fun X₁ X₂ => by
        simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t X => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hΦA_in : ∀ X, Φ_A X ∈ U := fun X => by
    change ∑ i : Fin c, ∑ j : Fin w, X i j • liftA i j ∈ U
    exact U.sum_mem fun i _ => U.sum_mem fun j _ => U.smul_mem _ (hliftA_U i j)
  have hΦA_π : ∀ X, π_UR (Φ_A X) = Φ₀ X := fun X => by
    have hX_decomp : X = ∑ i : Fin c, ∑ j : Fin w, X i j • Matrix.single i j (1 : K) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [Matrix.single]
        · intro j' _ hj'; simp [Matrix.single, hj']
        · intro hm; exact absurd (Finset.mem_univ j) hm
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [Matrix.single, hi']
      · intro hm; exact absurd (Finset.mem_univ i) hm
    calc π_UR (Φ_A X) = ∑ i : Fin c, ∑ j : Fin w, X i j • π_UR (liftA i j) := by
            simp only [Φ_A, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      _ = ∑ i : Fin c, ∑ j : Fin w, X i j • Φ₀ (Matrix.single i j (1 : K)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hliftA_π i j]
      _ = Φ₀ (∑ i : Fin c, ∑ j : Fin w, X i j • Matrix.single i j (1 : K)) := by
            simp only [map_sum, map_smul]
      _ = Φ₀ X := by rw [← hX_decomp]
  -- Pad `P₀` on the left (`cols < r`) and `T₀` on the bottom (`rows ≥ r`), forcing `P * T = 0`!
  let P : Matrix (Fin c) (Fin n) K :=
    Matrix.of fun i k => if h : k.1 < r then P₀ i ⟨k.1, h⟩ else 0
  let T : Matrix (Fin n) (Fin w) K :=
    Matrix.of fun k j => if h : r ≤ k.1 then T₀ ⟨k.1 - r, by omega⟩ j else 0
  have hPT_zero : P * T = 0 := by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < r
    · have hnot : ¬ r ≤ k.1 := by omega
      simp [T, hnot]
    · simp [P, hk]
  have hPAT : ∀ A : Matrix (Fin n) (Fin n) K, P * A * T = P₀ * π_UR A * T₀ := by
    intro A; ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have h1 : ∑ l : Fin n, (P * A) i l * T l j =
        ∑ l' : Fin s, (P * A) i ⟨r + l'.1, by omega⟩ * T₀ l' j := by
      calc ∑ l : Fin n, (P * A) i l * T l j
          = ∑ l ∈ Finset.univ.filter (fun l : Fin n => r ≤ l.1), (P * A) i l * T l j := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
              simp [T, hl]
        _ = ∑ l' : Fin s, (P * A) i ⟨r + l'.1, by omega⟩ * T₀ l' j := by
              refine Finset.sum_bij (fun l hl => ⟨l.1 - r, by omega⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro l₁ hl₁ l₂ hl₂ h
                have h1' : r ≤ l₁.1 := (Finset.mem_filter.mp hl₁).2
                have h2' : r ≤ l₂.1 := (Finset.mem_filter.mp hl₂).2
                have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
              · intro l' _; refine ⟨⟨r + l'.1, by omega⟩, by simp, Fin.ext (by simp)⟩
              · intro l hl
                have hge : r ≤ l.1 := (Finset.mem_filter.mp hl).2
                have heq : (⟨r + (l.1 - r), by omega⟩ : Fin n) = l := Fin.ext (by dsimp only; omega)
                simp only [T, Matrix.of_apply, hge, ↓reduceDIte, heq]
    rw [h1]
    refine Finset.sum_congr rfl fun l' _ => congrArg (· * T₀ l' j) ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ k : Fin n, P i k * A k ⟨r + l'.1, by omega⟩
        = ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < r), P i k * A k ⟨r + l'.1, by omega⟩ := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            simp [P, hk]
      _ = ∑ k' : Fin r, P₀ i k' * π_UR A k' l' := by
            refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro k' _; refine ⟨⟨k'.1, by omega⟩, by simp [k'.isLt], Fin.ext rfl⟩
            · intro k hk
              have hlt : k.1 < r := (Finset.mem_filter.mp hk).2
              simp only [P, Matrix.of_apply, hlt, ↓reduceDIte]
              rfl
  have hPΦAT : ∀ X : Matrix (Fin c) (Fin w) K, P * Φ_A X * T = X := fun X => by
    rw [hPAT, hΦA_π, hP₀Φ₀T₀]
  -- Stage 2: Pull `U` back along `C ↦ T * C` and extract `Q, M_left, Ψ_C`!
  let mulT : Matrix (Fin w) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun C => T * C
      map_add' := fun C₁ C₂ => Matrix.mul_add T C₁ C₂
      map_smul' := fun t C => Matrix.mul_smul T t C }
  have hmulT_inj : Function.Injective mulT := by
    rw [injective_iff_map_eq_zero]; intro C hTC; change T * C = 0 at hTC
    ext r' j
    let i₀ : Fin c := ⟨0, hc_pos⟩
    let Z : Matrix (Fin c) (Fin w) K := Matrix.single i₀ r' (1 : K)
    have hZC0 : Z * C = 0 := by
      calc Z * C = (P * Φ_A Z * T) * C := by rw [hPΦAT Z]
        _ = P * Φ_A Z * (T * C) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hTC, Matrix.mul_zero]
    have hent : (Z * C) i₀ j = C r' j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r']
      · simp [Z, Matrix.single]
      · intro r'' _ hne; simp [Z, Matrix.single, hne.symm]
      · intro hm; exact absurd (Finset.mem_univ r') hm
    rw [← hent, hZC0]; rfl
  let W_C : Submodule K (Matrix (Fin w) (Fin n) K) := U.comap mulT
  have hWC_dim : w * n ≤ finrank K W_C + h₀ := by
    let fWC : W_C →ₗ[K] ↥(U ⊓ LinearMap.range mulT) :=
      { toFun := fun C => ⟨mulT C.1, C.2, C.1, rfl⟩
        map_add' := fun _ _ => Subtype.ext (map_add mulT _ _)
        map_smul' := fun t _ => Subtype.ext (map_smul mulT t _) }
    let eWC : W_C ≃ₗ[K] ↥(U ⊓ LinearMap.range mulT) :=
      LinearEquiv.ofBijective fWC
        ⟨fun C₁ C₂ h => Subtype.ext (hmulT_inj (congrArg Subtype.val h)),
         fun ⟨M, hMU, C, hCM⟩ => ⟨⟨C, by change mulT C ∈ U; rwa [hCM]⟩, Subtype.ext hCM⟩⟩
    have hrange_dim : finrank K (LinearMap.range mulT) = w * n := by
      rw [LinearMap.finrank_range_of_inj hmulT_inj, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range mulT)
    have hsup_le : finrank K ↥(U ⊔ LinearMap.range mulT) ≤ n * n := by
      have h1 := Submodule.finrank_le (U ⊔ LinearMap.range mulT); rwa [finrank_matrix_fin] at h1
    have hU_le : finrank K U ≤ n * n := by have h1 := Submodule.finrank_le U; rwa [finrank_matrix_fin] at h1
    rw [hrange_dim, ← eWC.finrank_eq] at hsup; omega
  let transpEquiv : Matrix (Fin w) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin w) K :=
    { toFun := fun C => Cᵀ, invFun := fun M => Mᵀ
      map_add' := fun _ _ => Matrix.transpose_add _ _
      map_smul' := fun _ _ => Matrix.transpose_smul _ _
      left_inv := fun _ => Matrix.transpose_transpose _
      right_inv := fun _ => Matrix.transpose_transpose _ }
  let W_CT : Submodule K (Matrix (Fin n) (Fin w) K) := W_C.map transpEquiv.toLinearMap
  have hWCT_dim : finrank K W_CT = finrank K W_C := transpEquiv.finrank_map_eq W_C
  have hstage2 : n * w - finrank K W_CT < (n - c + 1) * (w - c + 1) := by
    have hcodim_WCT : n * w - finrank K W_CT ≤ h₀ := by rw [hWCT_dim, mul_comm n w]; omega
    have h2D_le : 2 * D ≤ n - c + 1 := by omega
    have hDa_le_wc : D - a ≤ w - c + 1 := by dsimp only [w]; omega
    have hDa_mul : D * a ≤ h₀ := Nat.mul_div_le h₀ D
    have h2Da : 2 * D * a = 2 * (D * a) := by ring
    have h2DD_split : 2 * D * a + 2 * D * (D - a) = 2 * (D * D) := by
      calc 2 * D * a + 2 * D * (D - a) = 2 * D * (a + (D - a)) := by rw [← mul_add]
        _ = 2 * D * D := by rw [Nat.add_sub_cancel' (le_of_lt ha_lt_D)]
        _ = 2 * (D * D) := by ring
    have hh0_lt : h₀ < 2 * D * (D - a) := by omega
    exact lt_of_le_of_lt hcodim_WCT (lt_of_lt_of_le hh0_lt (Nat.mul_le_mul h2D_le hDa_le_wc))
  obtain ⟨QT, MLT, Ψ_CT, hΨCT_in, hQTΨMLT⟩ := rect_row_filtration_sharp hc_pos hc_le_w hc_le_n W_CT hstage2
  let Q : Matrix (Fin n) (Fin c) K := QTᵀ
  let M_left : Matrix (Fin c) (Fin w) K := MLTᵀ
  let Ψ_C : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin w) (Fin n) K :=
    { toFun := fun Y => (Ψ_CT Yᵀ)ᵀ
      map_add' := fun Y₁ Y₂ => by rw [Matrix.transpose_add, map_add, Matrix.transpose_add]
      map_smul' := fun t Y => by rw [Matrix.transpose_smul, map_smul, Matrix.transpose_smul]; rfl }
  have hΨC_in_WC : ∀ Y, Ψ_C Y ∈ W_C := fun Y => by
    rcases hΨCT_in Yᵀ with ⟨C, hC, hCT⟩
    have heq : Ψ_C Y = C := by change (Ψ_CT Yᵀ)ᵀ = C; rw [← hCT]; exact Matrix.transpose_transpose C
    rwa [heq]
  have hMΨQ : ∀ Y, M_left * Ψ_C Y * Q = Y := fun Y => by
    calc M_left * Ψ_C Y * Q = MLTᵀ * (Ψ_CT Yᵀ)ᵀ * QTᵀ := rfl
      _ = (QT * (Ψ_CT Yᵀ * MLT))ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (QT * Ψ_CT Yᵀ * MLT)ᵀ := by rw [Matrix.mul_assoc]
      _ = (Yᵀ)ᵀ := by rw [hQTΨMLT Yᵀ]
      _ = Y := Matrix.transpose_transpose Y
  let Φ₁ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => Φ_A (X * M_left)
      map_add' := fun X₁ X₂ => by rw [Matrix.add_mul, map_add]
      map_smul' := fun t X => by rw [Matrix.smul_mul, map_smul]; rfl }
  let Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y => T * Ψ_C Y
      map_add' := fun Y₁ Y₂ => by rw [map_add, Matrix.mul_add]
      map_smul' := fun t Y => by rw [map_smul, Matrix.mul_smul]; rfl }
  refine ⟨Φ₁, Φ₂, P, Q, fun X => hΦA_in (X * M_left), fun Y => hΨC_in_WC Y, fun X Y => ?_⟩
  have hterm1 : P * (Φ₁ X * Φ₂ Y) * Q = X * Y := by
    calc P * (Φ₁ X * Φ₂ Y) * Q = P * (Φ_A (X * M_left) * (T * Ψ_C Y)) * Q := rfl
      _ = (P * Φ_A (X * M_left) * T) * (Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = (X * M_left) * (Ψ_C Y * Q) := by rw [hPΦAT (X * M_left)]
      _ = X * (M_left * Ψ_C Y * Q) := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hMΨQ Y]
  have hterm2 : P * (Φ₂ Y * Φ₁ X) * Q = 0 := by
    calc P * (Φ₂ Y * Φ₁ X) * Q = P * ((T * Ψ_C Y) * Φ₁ X) * Q := rfl
      _ = (P * T) * (Ψ_C Y * Φ₁ X * Q) := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hPT_zero, Matrix.zero_mul]
  rw [Matrix.mul_add, Matrix.add_mul, hterm1, hterm2, add_zero]

/-- **`[FRONT B1 UPGRADE — OFF-DIAGONAL DIAGONAL EXTRACTION BEYOND h = n² UP TO (5/4) n²]`:**
Over EVERY field `K`, for ANY `n, h₀ : ℕ` and ANY subspace `U ≤ Mat_n(K)` with `codim U ≤ h₀`
(so the diagonal embedding `W_diag = {(A, A) | A ∈ U} ≤ Mat_n(K)²` has total codimension
`n² + codim U ≤ n² + h₀`, strictly `> n²` whenever `U` is proper), pulling `U` back along the
standard off-diagonal squaring embedding `J(A, B) = [[0, A], [B, 0]]` (`m = n / 2`, zero-padded
for odd `n`) and applying `Track23.polarized_sharp_square_extraction` extracts exact
`MM_{n / 2 - Nat.sqrt h₀}` via `P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y` with `Φ₁ X, Φ₂ Y ∈ U`.
The extracted size is strictly positive iff `h₀ < (n / 2)^2` (asymptotic rate `1/4`, total diagonal
codimension asymptotically up to `(5/4) n²`). -/
theorem offdiag_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt h₀
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) := by
  intro c
  let m : ℕ := n / 2
  have h2m : m + m ≤ n := by dsimp only [m]; omega
  let J : (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) →ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun AB => Matrix.of fun i j =>
        if h1 : i.1 < m ∧ m ≤ j.1 ∧ j.1 < m + m then AB.1 ⟨i.1, h1.1⟩ ⟨j.1 - m, by omega⟩
        else if h2 : m ≤ i.1 ∧ i.1 < m + m ∧ j.1 < m then AB.2 ⟨i.1 - m, by omega⟩ ⟨j.1, h2.2.2⟩
        else 0
      map_add' := fun AB₁ AB₂ => by
        ext i j; simp only [Matrix.add_apply, Matrix.of_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> simp
      map_smul' := fun s AB => by
        ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        split_ifs <;> simp }
  have hJ_ur : ∀ (A B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      J (A, B) ⟨i.1, by omega⟩ ⟨m + j.1, by omega⟩ = A i j := fun A B i j => by
    have hc : i.1 < m ∧ m ≤ m + j.1 ∧ m + j.1 < m + m := ⟨i.isLt, by omega, by omega⟩
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_left hc, Nat.add_sub_cancel_left, Fin.eta]
  have hJ_ll : ∀ (A B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      J (A, B) ⟨m + i.1, by omega⟩ ⟨j.1, by omega⟩ = B i j := fun A B i j => by
    have hnc : ¬ (m + i.1 < m ∧ m ≤ j.1 ∧ j.1 < m + m) := by omega
    have hc : m ≤ m + i.1 ∧ m + i.1 < m + m ∧ j.1 < m := ⟨by omega, by omega, j.isLt⟩
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_right hnc, dite_eq_left hc,
      Nat.add_sub_cancel_left, Fin.eta]
  have hJ_inj : Function.Injective J := by
    rw [injective_iff_map_eq_zero]; rintro ⟨A, B⟩ h0
    apply Prod.ext <;> ext i j
    · simpa [hJ_ur] using congrFun (congrFun h0 ⟨i.1, by omega⟩) ⟨m + j.1, by omega⟩
    · simpa [hJ_ll] using congrFun (congrFun h0 ⟨m + i.1, by omega⟩) ⟨j.1, by omega⟩
  let V : Submodule K (Matrix (Fin m) (Fin m) K × Matrix (Fin m) (Fin m) K) := U.comap J
  have hcodimV : (m * m + m * m) - finrank K V ≤ h₀ := by
    let eV : V ≃ₗ[K] ↥(U ⊓ LinearMap.range J) := LinearEquiv.ofBijective
      ({ toFun := fun x => ⟨J x.1, x.2, x.1, rfl⟩
         map_add' := fun _ _ => Subtype.ext (map_add J _ _)
         map_smul' := fun s _ => Subtype.ext (map_smul J s _) } : V →ₗ[K] ↥(U ⊓ LinearMap.range J))
      ⟨fun _ _ h => Subtype.ext (hJ_inj (congrArg Subtype.val h)),
       fun ⟨M, hMU, AB, hAB⟩ => ⟨⟨AB, by change J AB ∈ U; rwa [hAB]⟩, Subtype.ext hAB⟩⟩
    have hrg : finrank K (LinearMap.range J) = m * m + m * m := by
      rw [LinearMap.finrank_range_of_inj hJ_inj, Module.finrank_prod, finrank_matrix_fin]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range J)
    have hsup_le : finrank K ↥(U ⊔ LinearMap.range J) ≤ n * n := by
      have h := Submodule.finrank_le (U ⊔ LinearMap.range J); rwa [finrank_matrix_fin] at h
    have hU_le : finrank K U ≤ n * n := by have h := Submodule.finrank_le U; rwa [finrank_matrix_fin] at h
    rw [hrg, ← eV.finrank_eq] at hsup; omega
  obtain ⟨ΦA, ΦB, Λ, P₀, Q₀, hMem, hEx⟩ := polarized_sharp_square_extraction V hcodimV
  let Φ₁ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    J.comp ((LinearMap.inl K (Matrix (Fin m) (Fin m) K) (Matrix (Fin m) (Fin m) K)).comp ΦA)
  let Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K :=
    J.comp (LinearMap.prod (Λ.comp ΦB) ΦB)
  let P : Matrix (Fin c) (Fin n) K := Matrix.of fun i k => if h : k.1 < m then P₀ i ⟨k.1, h⟩ else 0
  let Q : Matrix (Fin n) (Fin c) K := Matrix.of fun k j => if h : k.1 < m then Q₀ ⟨k.1, h⟩ j else 0
  refine ⟨Φ₁, Φ₂, P, Q, fun X => by simpa [Φ₁, V] using hMem X 0,
    fun Y => by simpa [Φ₂, V] using hMem 0 Y, fun X Y => ?_⟩
  have hsum_lt : ∀ (f : Fin n → K), (∀ k : Fin n, ¬ k.1 < m → f k = 0) →
      ∑ k : Fin n, f k = ∑ k : Fin m, f ⟨k.1, by omega⟩ := fun f hf => by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin n => k.1 < m) Finset.univ)
      (fun k _ hk => hf k (by simpa using hk))]
    exact Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun k' _ => ⟨⟨k'.1, by omega⟩, by simp [k'.isLt], Fin.ext rfl⟩) (fun _ _ => rfl)
  have hsum_mid : ∀ (f : Fin n → K), (∀ k : Fin n, ¬ (m ≤ k.1 ∧ k.1 < m + m) → f k = 0) →
      ∑ k : Fin n, f k = ∑ r : Fin m, f ⟨m + r.1, by omega⟩ := fun f hf => by
    rw [← Finset.sum_subset (Finset.filter_subset (fun k : Fin n => m ≤ k.1 ∧ k.1 < m + m) Finset.univ)
      (fun k _ hk => hf k (by simpa using hk))]
    exact Finset.sum_bij (fun k hk => ⟨k.1 - m, by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k₁ hk₁ k₂ hk₂ h => by
        have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
      (fun r _ => ⟨⟨m + r.1, by omega⟩, by simp [r.isLt], Fin.ext (by simp)⟩)
      (fun k hk => by
        have hkr := (Finset.mem_filter.mp hk).2
        congr 1; exact Fin.ext (by dsimp only; omega))
  have hTL_mul : ∀ (A C B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      (J (A, 0) * J (C, B)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (A * B) i j := fun A C B i j => by
    rw [Matrix.mul_apply, Matrix.mul_apply, hsum_mid]
    · exact Finset.sum_congr rfl fun r _ => by rw [hJ_ur, hJ_ll]
    · intro k hk
      have h1 : ¬ (i.1 < m ∧ m ≤ k.1 ∧ k.1 < m + m) := fun h => hk h.2
      have h2 : ¬ (m ≤ i.1 ∧ i.1 < m + m ∧ k.1 < m) := by omega
      have hJ0 : J (A, 0) ⟨i.1, by omega⟩ k = 0 := by
        simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_right h1, dite_eq_right h2]
      rw [hJ0, zero_mul]
  have hTL_rev : ∀ (A C B : Matrix (Fin m) (Fin m) K) (i j : Fin m),
      (J (C, B) * J (A, 0)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = 0 := fun A C B i j => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnc1 : ¬ (k.1 < m ∧ m ≤ j.1 ∧ j.1 < m + m) := by omega
    have hJ0 : J (A, 0) k ⟨j.1, by omega⟩ = 0 := by
      simp only [J, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, dite_eq_right hnc1]; split_ifs <;> rfl
    rw [hJ0, mul_zero]
  have hPMQ : ∀ M : Matrix (Fin n) (Fin n) K,
      P * M * Q = P₀ * (Matrix.of fun i j : Fin m => M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) * Q₀ := by
    intro M; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply, hsum_lt _ (fun l hl => by simp [Q, hl])]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [Q, Matrix.of_apply, dite_eq_left l'.isLt]
    congr 1; rw [Matrix.mul_apply, Matrix.mul_apply, hsum_lt _ (fun k hk => by simp [P, hk])]
    exact Finset.sum_congr rfl fun k' _ => by simp [P, k'.isLt]
  rw [hPMQ]
  have hblock : (Matrix.of fun i j : Fin m => (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) =
      ΦA X * ΦB Y := by
    ext i j
    change (J (ΦA X, 0) * J (Λ (ΦB Y), ΦB Y)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ +
      (J (Λ (ΦB Y), ΦB Y) * J (ΦA X, 0)) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = (ΦA X * ΦB Y) i j
    rw [hTL_mul, hTL_rev, add_zero]
  rw [hblock, hEx X Y]

/-- **`[WALL 30D (PART 2) — DIAGONAL NILPOTENT ANNIHILATION AT h₀ = ⌈3 n² / 4⌉]`:**
Over EVERY field `K` and for EVERY `n : ℕ`, the upper-right strictly nilpotent block
`U_nil ≤ Mat_n(K)` has exact codimension `n² - (n / 2) * (n - n / 2)` (`≈ 3 n² / 4`, corresponding
to total diagonal codimension `≈ (7/4) n²` inside `Mat_n(K)²`) and satisfies **`A₁ * A₂ = 0`** and
**`A₁ * A₂ + A₂ * A₁ = 0`** identically for all `A₁, A₂ ∈ U_nil`. -/
theorem wall30D_diagonal_nilpotent_annihilation (K : Type*) [Field K] (n : ℕ) :
    ∃ U_nil : Submodule K (Matrix (Fin n) (Fin n) K),
      n * n - finrank K U_nil = n * n - (n / 2) * (n - n / 2) ∧
      ∀ A₁ ∈ U_nil, ∀ A₂ ∈ U_nil, A₁ * A₂ = 0 ∧ A₁ * A₂ + A₂ * A₁ = 0 := by
  let r := n / 2
  let s := n - r
  let U_nil : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {A | ∀ (i j : Fin n), ¬ (i.1 < r ∧ r ≤ j.1) → A i j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun h1 h2 i j h => by simp [h1 i j h, h2 i j h]
      smul_mem' := fun c _ h1 i j h => by simp [h1 i j h] }
  let eU : U_nil ≃ₗ[K] Matrix (Fin r) (Fin s) K :=
    { toFun := fun A i j => A.1 ⟨i.1, by omega⟩ ⟨r + j.1, by omega⟩
      invFun := fun M => ⟨fun i j => if h : i.1 < r ∧ r ≤ j.1 then M ⟨i.1, h.1⟩ ⟨j.1 - r, by omega⟩ else 0,
        fun i j hnot => by simp [hnot]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun A => Subtype.ext (by
        ext i j; by_cases h : i.1 < r ∧ r ≤ j.1
        · have hj : (⟨r + (j.1 - r), by omega⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
          change (if h' : i.1 < r ∧ r ≤ j.1 then A.1 ⟨i.1, by omega⟩ ⟨r + (j.1 - r), by omega⟩ else 0) = A.1 i j
          rw [dite_eq_left h, hj]
        · simp [h, A.2 i j h])
      right_inv := fun M => by
        ext i j
        have hcond : i.1 < r ∧ r ≤ r + j.1 := ⟨i.isLt, Nat.le_add_right r j.1⟩
        simp only [hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] }
  have hdim : finrank K U_nil = r * s := by rw [eU.finrank_eq, finrank_matrix_fin]
  refine ⟨U_nil, by rw [hdim], fun A₁ h1 A₂ h2 => ?_⟩
  have hmul0 : ∀ X ∈ U_nil, ∀ Y ∈ U_nil, X * Y = 0 := fun X hX Y hY => by
    ext i j; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < r
    · rw [hX i k (by omega), zero_mul]
    · rw [hY k j (by omega), mul_zero]
  have h12 := hmul0 A₁ h1 A₂ h2
  have h21 := hmul0 A₂ h2 A₁ h1
  exact ⟨h12, by rw [h12, h21, add_zero]⟩

lemma boolToZ2_f2MatSq_flatten {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    boolToZ2 (f2MatSq n (fun k => z2ToBool (matRectFlattenEquivK (ZMod 2) n n A k)) (matIdx i j)) =
      (A * A) i j := by
  have heq : (fun idx : Fin (n * n + n * n) =>
      if h : idx.1 < n * n then z2ToBool (matRectFlattenEquivK (ZMod 2) n n A ⟨idx.1, h⟩)
      else z2ToBool (matRectFlattenEquivK (ZMod 2) n n A ⟨idx.1 - n * n, by omega⟩)) =
      (fun idx => z2ToBool (packMatPair n (A, A) idx)) := by
    funext idx; by_cases h : idx.1 < n * n <;> simp [packMatPair, packMatRectPair, h]
  unfold f2MatSq
  rw [heq]
  exact boolToZ2_f2MM_packMatPair A A i j

/-- Private bridge: any anticommutator `MM_c` extraction on `U ≤ Mat_n(𝔽₂)` (`codim U ≤ cubicSpanDim`)
yields `f2MMTensorRank c ≤ 3150 * C.mcSize` for any degree-3 circuit computing `f2MatSq n`. -/
private lemma matsq_tensor_rank_of_anticomm_extraction {n c : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program)
    (hextract : ∀ U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)),
      n * n - finrank (ZMod 2) U ≤ cubicSpanDim C.program →
      ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
        (P : Matrix (Fin c) (Fin n) (ZMod 2))
        (Q : Matrix (Fin n) (Fin c) (ZMod 2)),
        (∀ X, Φ₁ X ∈ U) ∧ (∀ Y, Φ₂ Y ∈ U) ∧
        (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y)) :
    f2MMTensorRank c ≤ 3150 * C.mcSize := by
  have hdeg3_top : ∀ i : Fin (n * n + C.mcSize),
      IsDegLe 3 (fun x : (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)) => C.program.wireZ2 i x.1) :=
    fun i => isDegLe_comp_linear (⊤ : Submodule (ZMod 2) (Fin (n * n) → ZMod 2)).subtype (hdeg3 i)
  obtain ⟨W, _, hcodimW, G, H, hspan⟩ :=
    deg3_non_erasure_one_cut_peeling C.program (cubicSpanDim C.program) ⊤ rfl hdeg3_top
  rw [finrank_top, Module.finrank_fin_fun] at hcodimW
  let eFlat := matRectFlattenEquivK (ZMod 2) n n
  let U : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)) := W.comap eFlat.toLinearMap
  have hdimU : finrank (ZMod 2) U = finrank (ZMod 2) W := by
    have hmap : U.map eFlat.toLinearMap = W := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr eFlat.surjective]; exact le_top)
    rw [← hmap, eFlat.finrank_map_eq]
  have hcodimU : n * n - finrank (ZMod 2) U ≤ cubicSpanDim C.program := by rw [hdimU]; exact hcodimW
  obtain ⟨Φ₁, Φ₂, P, Q, hΦ₁U, hΦ₂U, hanti⟩ := hextract U hcodimU
  -- For every output coordinate `(i, j)`, express `polarForm (out_{ij})` in the span of `G r · H r`!
  have hout_span : ∀ i j : Fin n, ∃ coeff : Fin (3150 * C.mcSize) → ZMod 2,
      ∀ x y : W, polarForm (fun z : W =>
        boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) x y =
        ∑ r : Fin (3150 * C.mcSize), coeff r * (G r x * H r y) := by
    intro i j
    choose cW hcW using hspan
    let mask := (C.outputs (matIdx i j)).mask
    refine ⟨fun r => ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * cW w r, fun x y => ?_⟩
    have hout_eq : (fun z : W => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) =
        fun z : W => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1 := by
      funext z
      have hc := congrFun (hcomp (fun k => z2ToBool (z.1 k))) (matIdx i j)
      rw [← hc]
      change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (z.1 k)))) = _
      simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2, mask]
    rw [hout_eq]
    have hsplit : (fun z : W => boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1) =
        (fun _ => boolToZ2 (C.outputs (matIdx i j)).const) +
        (fun z : W => ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1) := rfl
    rw [hsplit, polarForm_add_fn, polarForm_const, zero_add]
    have hsum_pf : polarForm (fun z : W => ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * C.program.wireZ2 w z.1) x y =
        ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * polarForm (fun z : W => C.program.wireZ2 w z.1) x y := by
      unfold polarForm
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hsum_pf]
    calc ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * polarForm (fun z : W => C.program.wireZ2 w z.1) x y
        = ∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * ∑ r : Fin (3150 * C.mcSize), cW w r * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun w _ => congrArg _ (hcW w x y)
      _ = ∑ w : Fin (n * n + C.mcSize), ∑ r : Fin (3150 * C.mcSize), (boolToZ2 (mask w) * cW w r) * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin (3150 * C.mcSize), ∑ w : Fin (n * n + C.mcSize), (boolToZ2 (mask w) * cW w r) * (G r x * H r y) :=
            Finset.sum_comm
      _ = ∑ r : Fin (3150 * C.mcSize), (∑ w : Fin (n * n + C.mcSize), boolToZ2 (mask w) * cW w r) * (G r x * H r y) := by
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
  choose coeff hcoeff using hout_span
  -- Assemble exact `MMRectBilinearDecomp (ZMod 2) c c c (3150 * C.mcSize)`!
  refine mmRectTensorRank_le_of_decomp
    { U := fun r a b => G r ⟨eFlat (Φ₁ (Matrix.single a b (1 : ZMod 2))), hΦ₁U _⟩
      V := fun r c' d => H r ⟨eFlat (Φ₂ (Matrix.single c' d (1 : ZMod 2))), hΦ₂U _⟩
      W := fun r i j => ∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j
      spec := fun i j a b c' d => by
        let E1 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single a b 1
        let E2 : Matrix (Fin c) (Fin c) (ZMod 2) := Matrix.single c' d 1
        let xW : W := ⟨eFlat (Φ₁ E1), hΦ₁U E1⟩
        let yW : W := ⟨eFlat (Φ₂ E2), hΦ₂U E2⟩
        have hpf_entry : ∀ p q : Fin n,
            polarForm (fun z : W => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx p q))) xW yW =
              (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q := fun p q => by
          unfold polarForm
          have hadd : (xW + yW).1 = eFlat (Φ₁ E1 + Φ₂ E2) := by
            change eFlat (Φ₁ E1) + eFlat (Φ₂ E2) = eFlat (Φ₁ E1 + Φ₂ E2)
            exact (map_add eFlat _ _).symm
          have h0 : (0 : W).1 = eFlat 0 := (map_zero eFlat).symm
          dsimp only
          rw [hadd, h0]
          change boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1 + Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₁ E1) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat (Φ₂ E2) k)) (matIdx p q)) +
            boolToZ2 (f2MatSq n (fun k => z2ToBool (eFlat 0 k)) (matIdx p q)) = _
          rw [boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten, boolToZ2_f2MatSq_flatten,
            boolToZ2_f2MatSq_flatten]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_zero, Matrix.add_apply, Matrix.zero_apply, add_zero]
          set t11 := (Φ₁ E1 * Φ₁ E1) p q
          set t12 := (Φ₁ E1 * Φ₂ E2) p q
          set t21 := (Φ₂ E2 * Φ₁ E1) p q
          set t22 := (Φ₂ E2 * Φ₂ E2) p q
          calc (t11 + t21 + (t12 + t22)) + t11 + t22
              = (t11 + t11) + (t22 + t22) + (t12 + t21) := by ring
            _ = t12 + t21 := by simp [zmod2_add_self]
        have hLHS : ∑ r : Fin (3150 * C.mcSize),
              G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j) =
            (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
          calc ∑ r : Fin (3150 * C.mcSize),
                G r xW * H r yW * (∑ p : Fin n, ∑ q : Fin n, P i p * coeff p q r * Q q j)
              = ∑ r : Fin (3150 * C.mcSize), ∑ p : Fin n, ∑ q : Fin n,
                  P i p * (coeff p q r * (G r xW * H r yW)) * Q q j := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p *
                  (∑ r : Fin (3150 * C.mcSize), coeff p q r * (G r xW * H r yW)) * Q q j := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
            _ = ∑ p : Fin n, ∑ q : Fin n, P i p * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) p q * Q q j := by
                  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
                  rw [← hcoeff p q xW yW, hpf_entry p q]
            _ = (P * (Φ₁ E1 * Φ₂ E2 + Φ₂ E2 * Φ₁ E1) * Q) i j := by
                  rw [Matrix.mul_apply]
                  simp_rw [Matrix.mul_apply, Finset.sum_mul]
                  exact Finset.sum_comm
        rw [hLHS, hanti E1 E2, Matrix.mul_apply]
        by_cases h : i = a ∧ b = c' ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [E1, E2, Matrix.single]
          · intro t _ ht; simp [E1, Matrix.single, ht.symm]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · simp only [h, ↓reduceIte]
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases h1 : a = i ∧ b = t
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (c' = b ∧ d = j) := fun ⟨hcb, hdj⟩ => h ⟨rfl, hcb.symm, hdj⟩
            simp [E2, Matrix.single, h2]
          · simp [E1, Matrix.single, h1] }

/-- **`[FRONT B1 HEADLINE — DEGREE-3 MATRIX SQUARING VIA OFF-DIAGONAL EMBEDDING (5/4 n²)]`:**
For EVERY `n : ℕ` and EVERY arbitrary-depth degree-3 multiplicative-complexity circuit
`C : MCCircuit (n * n) (n * n)` computing Matrix Squaring `f2MatSq n` (`A ↦ A²` over `𝔽₂`),
combining Track 23's degree-3 peeling with the standard off-diagonal squaring reduction
`J(A, B) = [[0, A], [B, 0]]` and `Track23.polarized_sharp_square_extraction` yields:
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right)
  \;\le\; 3150 \cdot \mathrm{mcSize}(C). $$
The extracted size is strictly positive iff `cubicSpanDim C.program < (n / 2)^2` (asymptotic rate
`1/4`, total diagonal codimension `n² + codim(U)` asymptotically up to `(5/4) n²`). -/
theorem track30_deg3_matsq_sharp_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize :=
  matsq_tensor_rank_of_anticomm_extraction C hcomp hdeg3
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)

/-- **`[FRONT B1 COMPANION — DEGREE-3 MATRIX SQUARING VIA DIRECT BLOCK-ORTHOGONAL COMPRESSION]`:**
Companion bound via direct `P * T = 0` block-orthogonal compression (`coupled_diagonal_extraction_beyond_nsq`):
$$ R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor \sqrt{3 \cdot \mathrm{cubicSpanDim}(C) / 2} \rfloor}\right)
  \;\le\; 3150 \cdot \mathrm{mcSize}(C), $$
strictly positive iff `3 * cubicSpanDim C.program < 2 * (n / 2)^2` (asymptotic rate `1/6`). -/
theorem track30_deg3_matsq_beyond_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * cubicSpanDim C.program / 2)) ≤ 3150 * C.mcSize :=
  matsq_tensor_rank_of_anticomm_extraction C hcomp hdeg3
    (fun U hU => coupled_diagonal_extraction_beyond_nsq U hU)

end FrontB1BeyondCodimN2

end MultiformCubicKoszul.Proofs
