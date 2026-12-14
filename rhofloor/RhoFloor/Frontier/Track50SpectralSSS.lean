module

public import RhoFloor.Frontier.Track50CodeRigidity

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.ExplicitRigidityFloor

open Cslib.Circuits RhoFloor.CircuitDefs RhoFloor.RangeAvoidance
open RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Compression RhoFloor.MetaComplexityOWFFloor
open scoped BigOperators Matrix
open Finset

variable {N r s k : ℕ}

def f2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

def signMatrix (M : Matrix (Fin N) (Fin N) (ZMod 2)) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun i j => f2Sign (M i j)

private theorem sign_sq (x : ZMod 2) : f2Sign x ^ 2 = 1 := by
  unfold f2Sign
  split <;> norm_num

private theorem correlation (M L : Matrix (Fin N) (Fin N) (ZMod 2)) :
    (N * N : ℤ) - 2 * matrixHammingDist M L =
      ∑ i, ∑ j, signMatrix M i j * signMatrix L i j := by
  have e (x y : ZMod 2) : f2Sign x * f2Sign y = 1 - 2 * (if x ≠ y then 1 else 0) := by
    revert x y
    decide
  simp only [signMatrix, Matrix.of_apply, e]
  rw [← Fintype.sum_prod_type', sum_sub_distrib, ← mul_sum, sum_boole]
  simp [matrixHammingDist]

/-- Squared norm bound on row sums. Indicator vectors suffice for the fiber argument. -/
def RowSumBound (S : Matrix (Fin N) (Fin N) ℤ) (B : ℤ) : Prop :=
  ∀ A : Finset (Fin N), ∑ j, (∑ i ∈ A, S i j) ^ 2 ≤ B * #A

private theorem gram_sum (S : Matrix (Fin N) (Fin N) ℤ) (A : Finset (Fin N)) :
    ∑ j, (∑ i ∈ A, S i j) ^ 2 = ∑ i ∈ A, ∑ l ∈ A, (S * Sᵀ) i l := by
  simp only [sq, sum_mul, mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem spectral_f2_rigidity_sq_le {M L : Matrix (Fin N) (Fin N) (ZMod 2)} {B : ℤ}
    (hB : RowSumBound (signMatrix M) B) (hL : HasRankLe r L) :
    ((N * N : ℤ) - 2 * matrixHammingDist M L) ^ 2 ≤ (2 : ℤ) ^ r * (N : ℤ) ^ 2 * B := by
  classical
  obtain ⟨U, V, rfl⟩ := hL
  let S := signMatrix M
  let A (a : Fin r → ZMod 2) := univ.filter fun i => U i = a
  let z (a : Fin r → ZMod 2) (j : Fin N) := f2Sign ((a ᵥ* V) j)
  let g (a : Fin r → ZMod 2) := ∑ j, (∑ i ∈ A a, S i j) * z a j
  have hc : (N * N : ℤ) - 2 * matrixHammingDist M (U * V) = ∑ a, g a := by
    rw [correlation, ← sum_fiberwise univ (fun i => U i)]
    apply sum_congr rfl
    intro a _
    unfold g
    simp_rw [sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr (by ext; simp [A]) ?_
    intro i hi
    have hi' : U i = a := (mem_filter.mp hi).2
    rw [← hi']
    rfl
  have hg (a : Fin r → ZMod 2) : (g a) ^ 2 ≤ B * #(A a) * N := by
    apply (sum_mul_sq_le_sq_mul_sq univ (fun j => ∑ i ∈ A a, S i j) (z a)).trans
    simp only [z, sign_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_right (hB (A a)) (by positivity)
  have ha : ∑ a, (#(A a) : ℤ) = N := by
    have hh := sum_fiberwise univ (fun i => U i) (fun _ => (1 : ℤ))
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro a _
    congr 2
    ext
    simp [A]
  rw [hc]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℤ)) g
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcs
  refine hcs.trans ?_
  have hsum := sum_le_sum (s := univ) (fun a _ => hg a)
  rw [← sum_mul, ← mul_sum, ha] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℤ) ≤ 2 ^ r)).trans_eq (by ring)

theorem hadamard_f2_rigidity_sq_le {M L : Matrix (Fin N) (Fin N) (ZMod 2)}
    (hHad : signMatrix M * (signMatrix M)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ))
    (hL : HasRankLe r L) :
    ((N * N : ℤ) - 2 * matrixHammingDist M L) ^ 2 ≤ (2 : ℤ) ^ r * (N : ℤ) ^ 3 := by
  have hb : RowSumBound (signMatrix M) N := fun A => by
    rw [gram_sum, hHad]
    simp [Matrix.one_apply, mul_ite, mul_comm]
  exact (spectral_f2_rigidity_sq_le hb hL).trans_eq (by ring)

noncomputable def wordEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

noncomputable def sylvesterIPMatrix (n : ℕ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (ZMod 2) :=
  Matrix.of fun i j => wordEquiv n i ⬝ᵥ wordEquiv n j

theorem sylvesterIP_hasRankLe (n : ℕ) : HasRankLe n (sylvesterIPMatrix n) := by
  let U : Matrix (Fin (2 ^ n)) (Fin n) (ZMod 2) := Matrix.of (wordEquiv n)
  exact ⟨U, Uᵀ, rfl⟩

private theorem walsh_cancel {n : ℕ} (x y : Fin n → ZMod 2) (h : x ≠ y) :
    ∑ z : Fin n → ZMod 2, f2Sign (x ⬝ᵥ z) * f2Sign (y ⬝ᵥ z) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  let g (z : Fin n → ZMod 2) := f2Sign (x ⬝ᵥ z) * f2Sign (y ⬝ᵥ z)
  let e : Equiv.Perm (Fin n → ZMod 2) := Equiv.addRight (Pi.single i (1 : ZMod 2))
  have he (z) : g (e z) = -g z := by
    have aux : ∀ a b c d : ZMod 2, c ≠ d →
        f2Sign (a + c) * f2Sign (b + d) = -(f2Sign a * f2Sign b) := by decide
    simp only [g, e, Equiv.coe_addRight, dotProduct_add, dotProduct_single, mul_one]
    exact aux _ _ _ _ hi
  have hz := Equiv.sum_comp e g
  simp_rw [he, sum_neg_distrib] at hz
  change ∑ z, g z = 0
  omega

theorem sylvester_tight (n : ℕ) :
    let M := sylvesterIPMatrix n
    let N : ℕ := 2 ^ n
    HasRankLe n M ∧ signMatrix M * (signMatrix M)ᵀ = (N : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ) ∧
      ((N * N : ℤ) - 2 * matrixHammingDist M M) ^ 2 = (2 : ℤ) ^ n * (N : ℤ) ^ 3 := by
  refine ⟨sylvesterIP_hasRankLe n, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, signMatrix, Matrix.of_apply, sylvesterIPMatrix]
    by_cases hij : i = j
    · subst j
      simp [← sq, sign_sq]
    · simp only [hij, ↓reduceIte, mul_zero]
      rw [(wordEquiv n).sum_comp (fun z =>
        f2Sign (wordEquiv n i ⬝ᵥ z) * f2Sign (wordEquiv n j ⬝ᵥ z))]
      exact walsh_cancel _ _ ((wordEquiv n).injective.ne hij)
  · simp [matrixHammingDist]
    ring


/-! ## Greedy deletion over any field -/

variable {F : Type*} [Field F]

def AllSubmatricesFullRank (k : ℕ) (M : Matrix (Fin N) (Fin N) F) : Prop :=
  ∀ rows cols : Fin k ↪ Fin N, (M.submatrix rows cols).rank = k

private theorem chooseColumn [DecidableEq F] {S : Matrix (Fin N) (Fin N) F}
    {R C : Finset (Fin N)} {w : ℕ} (hc : N - r ≤ #C) (hn : r < N)
    (hw : ∀ i ∈ R, vecWeight (S i) ≤ w) :
    ∃ j ∈ C, (N - r - w) * #R ≤ (N - r) * #(R.filter fun i => S i j = 0) := by
  let D (j : Fin N) := #(R.filter fun i => S i j ≠ 0)
  have ht : ∑ j ∈ C, D j ≤ #R * w := calc
    _ = ∑ j ∈ C, ∑ i ∈ R, if S i j ≠ 0 then 1 else 0 := by simp only [D, sum_boole, Nat.cast_id]
    _ ≤ ∑ i ∈ R, w := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      exact (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
        ((vecWeight_sum (S i)).symm.le.trans (hw i hi))
    _ = _ := by simp
  obtain ⟨j, hj, hj'⟩ := C.exists_min_image D (card_pos.mp (by omega))
  have hd : (N - r) * D j ≤ #R * w := calc
    _ ≤ #C * D j := Nat.mul_le_mul_right _ hc
    _ = ∑ _l ∈ C, D j := by simp
    _ ≤ _ := (sum_le_sum hj').trans ht
  refine ⟨j, hj, ?_⟩
  have he : #(R.filter fun i => S i j = 0) + D j = #R := by
    simpa only [D, Ne] using card_filter_add_card_filter_not (s := R) fun i => S i j = 0
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add]
  nlinarith only [hd, congrArg (fun x => (N - r) * x) he]

private theorem cleanRectangle [DecidableEq F] {S : Matrix (Fin N) (Fin N) F}
    {R₀ : Finset (Fin N)} {w : ℕ} (hw : ∀ i ∈ R₀, vecWeight (S i) ≤ w)
    (hn : r < N) (t : ℕ) (ht : t ≤ r + 1) :
    ∃ R C : Finset (Fin N), R ⊆ R₀ ∧ #C = N - t ∧
      (∀ i ∈ R, ∀ j ∉ C, S i j = 0) ∧
      (N - r - w) ^ t * #R₀ ≤ (N - r) ^ t * #R := by
  induction t with
  | zero => exact ⟨R₀, univ, by simp⟩
  | succ t ih =>
    obtain ⟨R, C, hR, hC, hz, hh⟩ := ih (by omega)
    obtain ⟨j, hj, hd⟩ := chooseColumn (S := S) (R := R) (C := C)
      (by omega) hn (fun i hi => hw i (hR hi))
    refine ⟨R.filter fun i => S i j = 0, C.erase j, (filter_subset _ _).trans hR,
      by rw [card_erase_of_mem hj]; omega, ?_, ?_⟩
    · intro i hi l hl
      by_cases he : l = j
      · subst l; exact (mem_filter.mp hi).2
      · exact hz i (mem_filter.mp hi).1 l fun h => hl (mem_erase.mpr ⟨he, h⟩)
    · rw [pow_succ, pow_succ]
      calc
        _ = (N - r - w) * ((N - r - w) ^ t * #R₀) := by ring
        _ ≤ (N - r - w) * ((N - r) ^ t * #R) := Nat.mul_le_mul_left _ hh
        _ = (N - r) ^ t * ((N - r - w) * #R) := by ring
        _ ≤ _ := by rw [mul_assoc ((N - r) ^ t)]; exact Nat.mul_le_mul_left _ hd

private theorem lightHalf [DecidableEq F] {S : Matrix (Fin N) (Fin N) F}
    (hS : rectSparsity S ≤ s) :
    ∃ (w : ℕ) (R : Finset (Fin N)), N ≤ 2 * #R ∧ N * w ≤ 2 * s ∧ ∀ i ∈ R, vecWeight (S i) ≤ w := by
  let w := s / (N - (N + 1) / 2 + 1)
  let R := univ.filter fun i => vecWeight (S i) ≤ w
  have h0 : (N + 1) / 2 ≤ #R := lightRows hS (by omega)
  refine ⟨w, R, by omega, ?_, fun _ h => (mem_filter.mp h).2⟩
  have hw : (N - (N + 1) / 2 + 1) * w ≤ s := Nat.mul_div_le _ _
  have hh : N ≤ 2 * (N - (N + 1) / 2 + 1) := by omega
  exact (Nat.mul_le_mul_right w hh).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hw)

private theorem survivor_bound {M L S : Matrix (Fin N) (Fin N) F}
    (hTN : AllSubmatricesFullRank (r + 1) M) (hEq : M = L + S) (hL : HasRectRankLe r L)
    (hn : r < N) {R C : Finset (Fin N)} (hC : #C = N - (r + 1))
    (hz : ∀ i ∈ R, ∀ j ∉ C, S i j = 0) : #R ≤ r := by
  by_contra! hbig
  obtain ⟨e, he⟩ := selectRows (m := r + 1) hbig
  obtain ⟨f, hf⟩ := selectRows (m := r + 1) (I := Cᶜ) (by rw [card_compl, Fintype.card_fin]; omega)
  have eq : M.submatrix e f = L.submatrix e f := by
    ext i j
    simp [hEq, hz _ (he i) _ (mem_compl.mp (hf j))]
  have hl := hTN e f
  rw [eq] at hl
  obtain ⟨U, V, rfl⟩ := hL
  have hle := ((U * V).rank_submatrix_le e f).trans
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width U))
  rw [hl, Fintype.card_fin] at hle
  omega

private theorem sss_arithmetic {w a b : ℕ} (h0 : N ≤ 2 * a) (hw : N * w ≤ 2 * s)
    (hd : (N - r - w) ^ (r + 1) * a ≤ (N - r) ^ (r + 1) * b) (hR : b ≤ r) :
    N * (N * (N - r) - 2 * s) ^ (r + 1) ≤ 2 * r * (N * (N - r)) ^ (r + 1) := by
  have hbase : N * (N - r) - 2 * s ≤ N * (N - r - w) := by rw [Nat.mul_sub N (N - r) w]; omega
  calc
    _ ≤ (2 * a) * (N * (N - r - w)) ^ (r + 1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbase _)
    _ = 2 * N ^ (r + 1) * ((N - r - w) ^ (r + 1) * a) := by rw [mul_pow]; ring
    _ ≤ 2 * N ^ (r + 1) * ((N - r) ^ (r + 1) * r) :=
      Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ hR))
    _ = _ := by rw [mul_pow]; ring

theorem sss_totally_nonsingular_rigidity_nat [DecidableEq F]
    {M L S : Matrix (Fin N) (Fin N) F} (hTN : AllSubmatricesFullRank (r + 1) M)
    (hEq : M = L + S) (hL : HasRectRankLe r L) (hS : rectSparsity S ≤ s) :
    N * (N * (N - r) - 2 * s) ^ (r + 1) ≤ 2 * r * (N * (N - r)) ^ (r + 1) := by
  by_cases hn : r < N
  · obtain ⟨w, R₀, h0, hw, hrows⟩ := lightHalf hS
    obtain ⟨R, C, _, hC, hz, hd⟩ := cleanRectangle hrows hn (r + 1) le_rfl
    have hR := survivor_bound hTN hEq hL hn hC hz
    exact sss_arithmetic h0 hw hd hR
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hn)]

/-! ## Cauchy witnesses by elimination -/

private theorem cauchy_kernel (x y : Fin k → F) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j)
    (v : Fin k → F) (hv : ∀ i, ∑ j, (x i - y j)⁻¹ * v j = 0) : v = 0 := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    let w (j : Fin k) := (y j.succ - y 0) * (x 0 - y j.succ)⁻¹ * v j.succ
    have hw : w = 0 := by
      apply ih (x ∘ Fin.succ) (y ∘ Fin.succ) (hx.comp (Fin.succ_injective _))
        (hy.comp (Fin.succ_injective _)) (fun i j => hxy _ _)
      intro i
      have hi := hv i.succ
      have h0 := hv 0
      have eq (j : Fin (k + 1)) :
          (x i.succ - y 0) * ((x i.succ - y j)⁻¹ * v j) -
          (x 0 - y 0) * ((x 0 - y j)⁻¹ * v j) =
          (x 0 - x i.succ) * ((x i.succ - y j)⁻¹ *
            ((y j - y 0) * (x 0 - y j)⁻¹ * v j)) := by
        have h₁ := sub_ne_zero.mpr (hxy i.succ j)
        have h₂ := sub_ne_zero.mpr (hxy 0 j)
        field_simp
        ring
      have h : (x i.succ - y 0) * (∑ j, (x i.succ - y j)⁻¹ * v j) -
          (x 0 - y 0) * (∑ j, (x 0 - y j)⁻¹ * v j) = 0 := by rw [hi, h0]; ring
      rw [mul_sum, mul_sum, ← sum_sub_distrib] at h
      simp_rw [eq] at h
      rw [← mul_sum, Fin.sum_univ_succ] at h
      have hn := sub_ne_zero.mpr (hx.ne (Fin.succ_ne_zero i).symm)
      simpa [w] using (mul_eq_zero.mp h).resolve_left hn
    have hv' (j : Fin k) : v j.succ = 0 := by
      have hj := congrFun hw j
      exact (mul_eq_zero.mp hj).resolve_left (mul_ne_zero
        (sub_ne_zero.mpr (hy.ne (Fin.succ_ne_zero j)))
        (inv_ne_zero (sub_ne_zero.mpr (hxy _ _))))
    funext j
    refine Fin.cases ?_ hv' j
    have h0 := hv 0
    simp only [Fin.sum_univ_succ, hv', mul_zero, sum_const_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (sub_ne_zero.mpr (hxy _ _)))

def cauchyMatrix (x y : Fin N → F) : Matrix (Fin N) (Fin N) F :=
  Matrix.of fun i j => (x i - y j)⁻¹

theorem cauchy_allSubmatricesFullRank (x y : Fin N → F) (hx : Function.Injective x)
    (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) (k : ℕ) :
    AllSubmatricesFullRank k (cauchyMatrix x y) := by
  intro e f
  let M := (cauchyMatrix x y).submatrix e f
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v h
    exact cauchy_kernel (x ∘ e) (y ∘ f) (hx.comp e.injective) (hy.comp f.injective)
      (fun i j => hxy _ _) v (fun i => congrFun h i)
  change M.rank = _
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

theorem finiteField_cauchy_witness (F : Type*) [Field F] [Fintype F] (N : ℕ)
    (hq : 2 * N ≤ Fintype.card F) :
    ∃ x y : Fin N → F, ∀ k, AllSubmatricesFullRank k (cauchyMatrix x y) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin N ⊕ Fin N) (β := F)
    (by simpa [two_mul] using hq)
  exact ⟨e ∘ Sum.inl, e ∘ Sum.inr, cauchy_allSubmatricesFullRank _ _
    (e.injective.comp Sum.inl_injective) (e.injective.comp Sum.inr_injective)
    (fun _ _ => e.injective.ne (by simp))⟩

end RhoFloor.ExplicitRigidityFloor
