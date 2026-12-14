module

public import RhoFloor.LayerSliceMCFloor

/-! Binary ANF, affine restrictions and symplectic rank for multiplicative complexity. -/

@[expose] public section

namespace RhoFloor.BeyondDegreeMCFloor

open scoped BigOperators Matrix
open Cslib.Circuits
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.LayerSliceMCFloor
open RhoFloor.ConcreteCircuitPush4

/-! ## Section 1: Core `𝔽₂` ANF Algebra & Beyond-Degree `MC` Engines -/

/-! ### 1.1 Exact `𝔽₂` Möbius Inversion (ANF Expansion) & Product Formula -/

/-- Support of a Boolean vector `x : Fin n → Bool`: indices where `x i = true`. -/
def boolSupp {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i = true

/-- Characteristic Boolean vector of a subset `S : Finset (Fin n)`. -/
def subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp] theorem mem_boolSupp {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    i ∈ boolSupp x ↔ x i = true := by
  simp [boolSupp]

@[simp] theorem boolSupp_subsetToBoolVec {n : ℕ} (S : Finset (Fin n)) :
    boolSupp (subsetToBoolVec S) = S := by
  ext i; simp [boolSupp, subsetToBoolVec]

@[simp] theorem subsetToBoolVec_boolSupp {n : ℕ} (x : Fin n → Bool) :
    subsetToBoolVec (boolSupp x) = x := by
  funext i; cases h : x i <;> simp [boolSupp, subsetToBoolVec, h]

theorem mem_f2Cube_iff_boolSupp_subset {n : ℕ} (x : Fin n → Bool) (S : Finset (Fin n)) :
    x ∈ f2Cube S ↔ boolSupp x ⊆ S := by
  simp only [f2Cube, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_iff, mem_boolSupp]
  constructor
  · intro h i hi
    by_contra hnot
    have := h i hnot
    simp [hi] at this
  · intro h i hnot
    cases hx : x i
    · rfl
    · exact absurd (h hx) hnot

/-- Indicator of the monomial `∏_{i ∈ S} x_i` in `ZMod 2`. -/
def monomialEvalZ2 {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ZMod 2 :=
  ∏ i ∈ S, boolToZ2 (x i)

theorem monomialEvalZ2_eq_ite {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEvalZ2 S x = if S ⊆ boolSupp x then 1 else 0 := by
  unfold monomialEvalZ2
  by_cases h : S ⊆ boolSupp x
  · simp only [h, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi => ?_
    have hxi : x i = true := (mem_boolSupp x i).mp (h hi)
    simp [hxi, boolToZ2]
  · simp only [h, ↓reduceIte]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiS, hnot⟩ := h
    have hxi : x i = false := by cases hx : x i <;> simp_all [mem_boolSupp]
    exact Finset.prod_eq_zero hiS (by simp [hxi, boolToZ2])

theorem monomialEvalZ2_union {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    monomialEvalZ2 A x * monomialEvalZ2 B x = monomialEvalZ2 (A ∪ B) x := by
  rw [monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite, monomialEvalZ2_eq_ite]
  by_cases hA : A ⊆ boolSupp x <;> by_cases hB : B ⊆ boolSupp x <;>
    simp [hA, hB, Finset.union_subset_iff]

private theorem two_pow_eq_ite_z2 (k : ℕ) :
    ((2 : ZMod 2) ^ k) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k' =>
      have h2 : (2 : ZMod 2) = 0 := rfl
      simp [pow_succ, h2]

private theorem card_interval_subsets_z2 {n : ℕ} (A B : Finset (Fin n)) (hAB : A ⊆ B) :
    (((Finset.univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card : ℕ) : ZMod 2) =
      if A = B then 1 else 0 := by
  have hbij : (Finset.univ.filter fun S : Finset (Fin n) => A ⊆ S ∧ S ⊆ B).card =
      (B \ A).powerset.card := by
    refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.2 (Finset.Subset.refl A))
    · intro S₁ hS₁ S₂ hS₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.1, ← Finset.sdiff_union_of_subset hS₂.1, hEq]
    · intro T hT
      have hTsub : T ⊆ B \ A := Finset.mem_powerset.mp hT
      refine ⟨A ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.subset_union_left, Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset)⟩
      · have hdisj : Disjoint A T := Finset.disjoint_of_subset_right hTsub disjoint_sdiff_self_right
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hiA | hiT, hnot⟩
          · exact absurd hiA hnot
          · exact hiT
        · intro hiT
          exact ⟨Or.inr hiT, Finset.disjoint_right.mp hdisj hiT⟩
  rw [hbij, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, two_pow_eq_ite_z2]
  have hiff : (B \ A).card = 0 ↔ A = B := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun hBA => Finset.Subset.antisymm hAB hBA, fun h => h ▸ Finset.Subset.refl A⟩
  by_cases h : A = B
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- **Exact `𝔽₂` Möbius Inversion (ANF Expansion):** every Boolean function equals the `ZMod 2`
sum of its ANF monomials `f2MonomialCoeff f S * ∏_{i ∈ S} x_i`. -/
theorem f2_anf_expansion {n : ℕ} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    boolToZ2 (f x) = ∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S x := by
  classical
  simp_rw [f2MonomialCoeff, monomialEvalZ2_eq_ite, Finset.sum_mul]
  have hrewrite :
      (∑ S : Finset (Fin n), ∑ y ∈ f2Cube S, boolToZ2 (f y) * (if S ⊆ boolSupp x then (1 : ZMod 2) else 0)) =
      ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
        if boolSupp y ⊆ S ∧ S ⊆ boolSupp x then boolToZ2 (f y) else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfilt : f2Cube S = Finset.univ.filter (fun y => y ∈ f2Cube S) := by ext y; simp
    conv_lhs => rw [hfilt]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mem_f2Cube_iff_boolSupp_subset]
    by_cases h1 : boolSupp y ⊆ S <;> by_cases h2 : S ⊆ boolSupp x <;> simp [h1, h2]
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ y : Fin n → Bool,
      (∑ S : Finset (Fin n), if boolSupp y ⊆ S ∧ S ⊆ boolSupp x then boolToZ2 (f y) else 0) =
      if y = x then boolToZ2 (f x) else 0 := fun y => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hsub : boolSupp y ⊆ boolSupp x
    · rw [card_interval_subsets_z2 (boolSupp y) (boolSupp x) hsub]
      have heq_iff : boolSupp y = boolSupp x ↔ y = x := by
        constructor
        · intro h; rw [← subsetToBoolVec_boolSupp y, ← subsetToBoolVec_boolSupp x, h]
        · intro h; rw [h]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, mt heq_iff.mp hyx]
    · have hempty : (Finset.univ.filter fun S : Finset (Fin n) =>
          boolSupp y ⊆ S ∧ S ⊆ boolSupp x) = ∅ := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro h1 h2; exact hsub (h1.trans h2)
      have hne : y ≠ x := fun h => hsub (by rw [h])
      simp [hempty, hne]
  simp_rw [hinner]
  simp

/-- ANF coefficient of a single indicator monomial `A`: `1` iff `A = S`, else `0`. -/
theorem f2MonomialCoeff_monomial {n : ℕ} (A S : Finset (Fin n)) :
    (∑ x ∈ f2Cube S, monomialEvalZ2 A x) = if A = S then 1 else 0 := by
  classical
  simp_rw [monomialEvalZ2_eq_ite]
  have hsum : (∑ x ∈ f2Cube S, if A ⊆ boolSupp x then (1 : ZMod 2) else 0) =
      (((f2Cube S).filter fun x => A ⊆ boolSupp x).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hcard : ((f2Cube S).filter fun x => A ⊆ boolSupp x).card =
      (Finset.univ.filter fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ S).card := by
    refine Finset.card_bij (fun x _ => boolSupp x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx.2, (mem_f2Cube_iff_boolSupp_subset x S).mp hx.1⟩
    · intro x₁ _ x₂ _ hEq
      rw [← subsetToBoolVec_boolSupp x₁, ← subsetToBoolVec_boolSupp x₂, hEq]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      refine ⟨subsetToBoolVec T, ?_, boolSupp_subsetToBoolVec T⟩
      simp only [Finset.mem_filter, mem_f2Cube_iff_boolSupp_subset, boolSupp_subsetToBoolVec]
      exact ⟨hT.2, hT.1⟩
  rw [hcard]
  by_cases hAS : A ⊆ S
  · exact card_interval_subsets_z2 A S hAS
  · have hempty : (Finset.univ.filter fun T : Finset (Fin n) => A ⊆ T ∧ T ⊆ S) = ∅ := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro h1 h2; exact hAS (h1.trans h2)
    have hne : A ≠ S := fun h => hAS (by rw [h])
    simp [hempty, hne]

/-- Uniqueness of ANF representation: summing `c A * monomialEvalZ2 A x` recovers `c S`. -/
theorem f2MonomialCoeff_of_anf_sum {n : ℕ} (c : Finset (Fin n) → ZMod 2)
    (f : (Fin n → Bool) → Bool)
    (hf : ∀ x, boolToZ2 (f x) = ∑ A : Finset (Fin n), c A * monomialEvalZ2 A x)
    (S : Finset (Fin n)) :
    f2MonomialCoeff f S = c S := by
  unfold f2MonomialCoeff
  simp_rw [hf]
  rw [Finset.sum_comm]
  have hterm : ∀ A : Finset (Fin n),
      (∑ x ∈ f2Cube S, c A * monomialEvalZ2 A x) = if A = S then c S else 0 := fun A => by
    rw [← Finset.mul_sum, f2MonomialCoeff_monomial]
    by_cases h : A = S
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

/-- Two Boolean functions with identical ANF coefficients are equal. -/
theorem fun_eq_of_f2MonomialCoeff_eq {n : ℕ} {f g : (Fin n → Bool) → Bool}
    (h : ∀ S : Finset (Fin n), f2MonomialCoeff f S = f2MonomialCoeff g S) :
    f = g := by
  funext x
  have h1 := f2_anf_expansion f x
  have h2 := f2_anf_expansion g x
  simp_rw [h] at h1
  have hz : boolToZ2 (f x) = boolToZ2 (g x) := h1.trans h2.symm
  cases hf : f x <;> cases hg : g x <;> first | rfl | (rw [hf, hg] at hz; exact absurd hz (by decide))

/-- **Exact ANF Product Formula:** the coefficient of `S` in `f && g` is the `ZMod 2` sum of
`f2MonomialCoeff f A * f2MonomialCoeff g B` over all pairs `(A, B)` with `A ∪ B = S`. -/
theorem f2MonomialCoeff_and_eq_sum {n : ℕ} (f g : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    f2MonomialCoeff (fun x => f x && g x) S =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if A ∪ B = S then f2MonomialCoeff f A * f2MonomialCoeff g B else 0 := by
  classical
  have hfg : ∀ x : Fin n → Bool,
      boolToZ2 (f x && g x) =
        ∑ U : Finset (Fin n),
          (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            if A ∪ B = U then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) *
          monomialEvalZ2 U x := fun x => by
    rw [boolToZ2_and, f2_anf_expansion f x, f2_anf_expansion g x, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hmul : ∀ A B : Finset (Fin n),
        f2MonomialCoeff f A * monomialEvalZ2 A x * (f2MonomialCoeff g B * monomialEvalZ2 B x) =
        (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 (A ∪ B) x := fun A B => by
      rw [← monomialEvalZ2_union]; ring
    simp_rw [hmul]
    symm
    calc ∑ U : Finset (Fin n),
            (∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
              if A ∪ B = U then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) *
            monomialEvalZ2 U x
        = ∑ U : Finset (Fin n), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            if A ∪ B = U then (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 U x else 0 := by
          refine Finset.sum_congr rfl fun U _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun B _ => by split_ifs <;> simp
      _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), ∑ U : Finset (Fin n),
            if A ∪ B = U then (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 U x else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
            (f2MonomialCoeff f A * f2MonomialCoeff g B) * monomialEvalZ2 (A ∪ B) x := by
          refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
          simp
  exact f2MonomialCoeff_of_anf_sum _ (fun x => f x && g x) hfg S

/-- **`f2Degree` Subadditivity under `AND`:** `f2Degree (f && g) ≤ f2Degree f + f2Degree g`. -/
theorem f2Degree_and_le_add {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    f2Degree (fun x => f x && g x) ≤ f2Degree f + f2Degree g := by
  rw [f2Degree_le_iff]
  intro S hne
  rw [f2MonomialCoeff_and_eq_sum] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with hAB
  · by_cases hA : f2MonomialCoeff f A = 0
    · simp [hA]
    · by_cases hB : f2MonomialCoeff g B = 0
      · simp [hB]
      · have hAd : A.card ≤ f2Degree f := f2Degree_le_iff.mp le_rfl A hA
        have hBd : B.card ≤ f2Degree g := f2Degree_le_iff.mp le_rfl B hB
        have hU : S.card ≤ A.card + B.card := by
          rw [← hAB]; exact Finset.card_union_le A B
        omega
  · rfl

/-- **`f2Degree` under `XOR`:** `f2Degree (xor f g) ≤ max (f2Degree f) (f2Degree g)`. -/
theorem f2Degree_xor_le_max {n : ℕ} (f g : (Fin n → Bool) → Bool) :
    f2Degree (fun x => xor (f x) (g x)) ≤ max (f2Degree f) (f2Degree g) := by
  rw [f2Degree_le_iff]
  intro S hne
  rw [f2MonomialCoeff_xor] at hne
  by_cases hf : f2MonomialCoeff f S = 0
  · rw [hf, zero_add] at hne
    exact le_trans (f2Degree_le_iff.mp le_rfl S hne) (le_max_right _ _)
  · exact le_trans (f2Degree_le_iff.mp le_rfl S hf) (le_max_left _ _)

/-- Constant functions have `f2Degree = 0`. -/
theorem f2Degree_const {n : ℕ} (c : Bool) : f2Degree (fun _ : Fin n → Bool => c) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [f2Degree_le_iff]
  intro S hne
  by_contra hpos
  exact hne (f2MonomialCoeff_const c S (Finset.card_pos.mp (by omega)))

/-- Affine forms have `f2Degree ≤ 1`. -/
theorem f2Degree_mcAffine_le_one {n : ℕ} (a : MCAffine n) : f2Degree a.eval ≤ 1 := by
  rw [f2Degree_le_iff]
  intro S hne
  by_contra hgt
  exact hne (f2MonomialCoeff_mcAffine_eq_zero a S (by omega))

/-- Negating a Boolean function (`!f`) does not increase `f2Degree` (preserves it for `deg ≥ 1`). -/
theorem f2Degree_not_le {n : ℕ} (f : (Fin n → Bool) → Bool) :
    f2Degree (fun x => !(f x)) ≤ f2Degree f := by
  have heq : (fun x => !(f x)) = fun x => xor true (f x) := by funext x; cases f x <;> rfl
  rw [heq]
  have h := f2Degree_xor_le_max (fun _ : Fin n → Bool => true) f
  simpa [f2Degree_const] using h

/-- `f2Degree` is always bounded above by the number of variables `n`. -/
theorem f2Degree_le_n {n : ℕ} (f : (Fin n → Bool) → Bool) : f2Degree f ≤ n := by
  rw [f2Degree_le_iff]
  intro S _
  simpa using S.card_le_univ

/-- Exact top-degree exterior wedge formula for `f && g`: when `f2Degree f ≤ d₁`,
`f2Degree g ≤ d₂`, and `S.card = d₁ + d₂`, `f2MonomialCoeff (f && g) S` depends ONLY on the
degree-`d₁` coefficients of `f` and degree-`d₂` coefficients of `g`. -/
theorem f2MonomialCoeff_and_topDegree {n d₁ d₂ : ℕ} {f g : (Fin n → Bool) → Bool}
    (hf : f2Degree f ≤ d₁) (hg : f2Degree g ≤ d₂)
    (S : Finset (Fin n)) (hS : S.card = d₁ + d₂) :
    f2MonomialCoeff (fun x => f x && g x) S =
      ∑ A ∈ S.powersetCard d₁, f2MonomialCoeff f A * f2MonomialCoeff g (S \ A) := by
  classical
  rw [f2MonomialCoeff_and_eq_sum]
  have hterm : ∀ A : Finset (Fin n),
      (∑ B : Finset (Fin n), if A ∪ B = S then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) =
      if A ∈ S.powersetCard d₁ then f2MonomialCoeff f A * f2MonomialCoeff g (S \ A) else 0 := fun A => by
    by_cases hA : A ∈ S.powersetCard d₁
    · simp only [hA, ↓reduceIte]
      rw [Finset.mem_powersetCard] at hA
      have huniq : ∀ B : Finset (Fin n),
          (if A ∪ B = S then f2MonomialCoeff f A * f2MonomialCoeff g B else 0) =
          if B = S \ A then f2MonomialCoeff f A * f2MonomialCoeff g (S \ A) else 0 := fun B => by
        by_cases hB : B = S \ A
        · subst hB
          have hu : A ∪ (S \ A) = S := Finset.union_sdiff_of_subset hA.1
          simp [hu]
        · simp only [hB, ↓reduceIte]
          split_ifs with hAB
          · by_cases hgz : f2MonomialCoeff g B = 0
            · simp [hgz]
            · have hBd : B.card ≤ d₂ := le_trans (f2Degree_le_iff.mp le_rfl B hgz) hg
              have hdisj : Disjoint A B := by
                rw [Finset.disjoint_iff_inter_eq_empty]
                have hcu := Finset.card_union_add_card_inter A B
                rw [hAB, hS, hA.2] at hcu
                exact Finset.card_eq_zero.mp (by omega)
              have hBeq : B = S \ A := by
                rw [← hAB, Finset.union_sdiff_cancel_left hdisj]
              exact absurd hBeq hB
          · rfl
      simp_rw [huniq]
      simp
    · simp only [hA, ↓reduceIte]
      refine Finset.sum_eq_zero fun B _ => ?_
      split_ifs with hAB
      · by_cases hfz : f2MonomialCoeff f A = 0
        · simp [hfz]
        · by_cases hgz : f2MonomialCoeff g B = 0
          · simp [hgz]
          · have hAd : A.card ≤ d₁ := le_trans (f2Degree_le_iff.mp le_rfl A hfz) hf
            have hBd : B.card ≤ d₂ := le_trans (f2Degree_le_iff.mp le_rfl B hgz) hg
            have hU : S.card ≤ A.card + B.card := by rw [← hAB]; exact Finset.card_union_le A B
            have hAcard : A.card = d₁ := by omega
            have hAsub : A ⊆ S := by rw [← hAB]; exact Finset.subset_union_left
            exact absurd (Finset.mem_powersetCard.mpr ⟨hAsub, hAcard⟩) hA
      · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  congr 1
  ext A
  simp

/-- Shifting inputs by `base` (`shiftCube base`) does not change `f2Degree`. -/
theorem f2Degree_shiftCube_le {n : ℕ} (base : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    f2Degree (fun x => f (shiftCube base x)) ≤ f2Degree f := by
  classical
  -- Induct on Hamming weight of `base` or directly expand `f` via ANF!
  have hexp : ∀ x : Fin n → Bool,
      boolToZ2 (f (shiftCube base x)) =
        ∑ S : Finset (Fin n),
          f2MonomialCoeff f S * ∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i)) := fun x => by
    rw [f2_anf_expansion f (shiftCube base x)]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    unfold monomialEvalZ2 shiftCube
    refine Finset.prod_congr rfl fun i _ => boolToZ2_xor (base i) (x i)
  rw [f2Degree_le_iff]
  intro T hne
  -- Compute coefficient of T directly from `hexp`:
  have hcoeff : f2MonomialCoeff (fun x => f (shiftCube base x)) T =
      ∑ S : Finset (Fin n), f2MonomialCoeff f S *
        (∑ x ∈ f2Cube T, ∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i))) := by
    unfold f2MonomialCoeff
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
  rw [hcoeff] at hne
  by_contra hgt
  apply hne
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hfz : f2MonomialCoeff f S = 0
  · simp [hfz]
  · have hSd : S.card ≤ f2Degree f := f2Degree_le_iff.mp le_rfl S hfz
    have hnot : ¬ T ⊆ S := fun hTS => by
      have := Finset.card_le_card hTS; omega
    obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hnot
    -- The product `∏ i ∈ S, (base i + x i)` is independent of `x j` since `j ∉ S`!
    have hzero : (∑ x ∈ f2Cube T, ∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i))) = 0 := by
      let hfn : (Fin n → Bool) → Bool := fun x =>
        z2ToBool (∏ i ∈ S, (boolToZ2 (base i) + boolToZ2 (x i)))
      have hind : f2MonomialCoeff hfn T = 0 :=
        f2MonomialCoeff_of_indep hfn T hjT fun x => by
          unfold hfn; congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => hjS (h ▸ hi)
          simp [Function.update_of_ne hij]
      unfold f2MonomialCoeff at hind
      simpa [hfn, boolToZ2_z2ToBool] using hind
    rw [hzero, mul_zero]

/-! ### 1.2 Fundamental `MC` Affine-Subspace Collapse (`mcCircuit_affine_on_codim_subspace`) -/

/-- The linear functional `v ↦ ∑ i, mask i * v i` associated with an `MCAffine n`. -/
def mcAffineLinMap {n : ℕ} (a : MCAffine n) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun v := ∑ i : Fin n, boolToZ2 (a.mask i) * v i
  map_add' u v := by simp_rw [Pi.add_apply, mul_add]; exact Finset.sum_add_distrib
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem mcAffine_eval_z2VecToBool {n : ℕ} (a : MCAffine n) (u : Fin n → ZMod 2) :
    boolToZ2 (a.eval (z2VecToBool u)) = boolToZ2 a.const + mcAffineLinMap a u := by
  rw [MCAffine.boolToZ2_eval]
  unfold MCAffine.evalZ2 mcAffineLinMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, z2VecToBool, boolToZ2_z2ToBool]

theorem mcAffine_eval_const_on_ker {n : ℕ} (a : MCAffine n) (x₀ v : Fin n → ZMod 2)
    (hv : mcAffineLinMap a v = 0) :
    a.eval (z2VecToBool (x₀ + v)) = a.eval (z2VecToBool x₀) := by
  have h1 : boolToZ2 (a.eval (z2VecToBool (x₀ + v))) = boolToZ2 (a.eval (z2VecToBool x₀)) := by
    rw [mcAffine_eval_z2VecToBool, mcAffine_eval_z2VecToBool, map_add, hv, add_zero]
  cases ha : a.eval (z2VecToBool (x₀ + v)) <;> cases hb : a.eval (z2VecToBool x₀) <;>
    first | rfl | (rw [ha, hb] at h1; exact absurd h1 (by decide))

/-- A Boolean function `f` is affine on the coset `x₀ + W` in `𝔽₂^n`. -/
def IsAffineOn {n : ℕ} (f : (Fin n → Bool) → Bool)
    (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  ∃ a : MCAffine n, ∀ v ∈ W, f (z2VecToBool (x₀ + v)) = a.eval (z2VecToBool (x₀ + v))

private theorem finrank_inf_ker_ge {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) (W ⊓ LinearMap.ker φ : Submodule (ZMod 2) _) + 1 := by
  let ψ : W →ₗ[ZMod 2] ZMod 2 := φ.domRestrict W
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 1 := by
    calc Module.finrank (ZMod 2) (LinearMap.range ψ)
        ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod 2)
  have hker : Module.finrank (ZMod 2) (LinearMap.ker ψ) =
      Module.finrank (ZMod 2) (W ⊓ LinearMap.ker φ : Submodule (ZMod 2) _) := by
    let e : LinearMap.ker ψ ≃ₗ[ZMod 2] (W ⊓ LinearMap.ker φ : Submodule (ZMod 2) _) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  omega

/-- Inductive engine for `mcCircuit_affine_on_codim_subspace`: inside ANY subspace `W`, peeling `k`
`AND` gates restricts `C` to an affine function on `x₀ + W'` with `W' ≤ W` and
`finrank W ≤ finrank W' + k`. -/
theorem mcProgram_affine_on_codim_subspace {n : ℕ} :
    ∀ (k : ℕ) (P : MCProgram n k) (out : MCAffine (n + k))
      (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      ∃ (W' : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : MCAffine n),
        W' ≤ W ∧
        Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W' + k ∧
        ∀ v ∈ W', (⟨k, P, fun _ => out⟩ : MCCircuit n 1).eval (z2VecToBool (x₀ + v)) 0 =
          a.eval (z2VecToBool (x₀ + v))
  | 0, .empty, out, _, W =>
      ⟨W, out, le_rfl, by omega, fun _ _ => rfl⟩
  | k + 1, P, out, x₀, W => by
      let g₀ := P.firstGate
      let φ := mcAffineLinMap g₀.1
      let W₁ : Submodule (ZMod 2) (Fin n → ZMod 2) := W ⊓ LinearMap.ker φ
      have hdim₁ : Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) W₁ + 1 :=
        finrank_inf_ker_ge W φ
      let b₀ : Bool := g₀.1.eval (z2VecToBool x₀)
      let r : MCAffine n := if b₀ then g₀.2 else MCAffine.constForm false
      obtain ⟨W', a, hW'1, hdim', hev'⟩ :=
        mcProgram_affine_on_codim_subspace k (P.substFirstGate r) (out.substFirst r) x₀ W₁
      refine ⟨W', a, hW'1.trans inf_le_left, by omega, fun v hv => ?_⟩
      have hv1 : v ∈ W₁ := hW'1 hv
      have hker : φ v = 0 := hv1.2
      have hLconst : g₀.1.eval (z2VecToBool (x₀ + v)) = b₀ :=
        mcAffine_eval_const_on_ker g₀.1 x₀ v hker
      have hr_match : r.eval (z2VecToBool (x₀ + v)) =
          (P.firstGate.1.eval (z2VecToBool (x₀ + v)) && P.firstGate.2.eval (z2VecToBool (x₀ + v))) := by
        change r.eval (z2VecToBool (x₀ + v)) =
          (g₀.1.eval (z2VecToBool (x₀ + v)) && g₀.2.eval (z2VecToBool (x₀ + v)))
        rw [hLconst]
        unfold r
        cases b₀ <;> simp
      have hsub := congrFun (MCCircuit.eval_substFirst r P (fun _ => out) (z2VecToBool (x₀ + v)) hr_match) (0 : Fin 1)
      rw [← hsub]
      exact hev' v hv

/-- **Fundamental `MC` Affine-Subspace Collapse Theorem (`mcCircuit_affine_on_codim_subspace`):**
For EVERY `MCCircuit n 1` and ANY prescribed basepoint `x₀ : Fin n → ZMod 2`, there exists a linear
subspace `W ≤ (Fin n → ZMod 2)` of dimension `≥ n - C.mcSize` (`n ≤ finrank W + C.mcSize`) on
whose affine coset `x₀ + W` the circuit `C` restricts to an **affine (`𝔽₂`-degree `≤ 1`)** function! -/
theorem mcCircuit_affine_on_codim_subspace {n : ℕ} (C : MCCircuit n 1) (x₀ : Fin n → ZMod 2) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      n ≤ Module.finrank (ZMod 2) W + C.mcSize ∧
      IsAffineOn (fun x => C.eval x 0) x₀ W := by
  obtain ⟨W', a, _, hdim, hev⟩ :=
    mcProgram_affine_on_codim_subspace C.mcSize C.program (C.outputs 0) x₀ ⊤
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = n := by
    rw [finrank_top, Module.finrank_pi]
    simp
  refine ⟨W', by omega, a, hev⟩

/-- **Exact Affine-Codimension Lower Bound (`mc_ge_of_no_affine_subspace`):**
If `f` is non-affine on every affine subspace of dimension `≥ d`, then every `MCCircuit n 1`
computing `f` satisfies `n < C.mcSize + d` (hence `n - d + 1 ≤ C.mcSize` whenever `d ≤ n`). -/
theorem mc_ge_of_no_affine_subspace {n d : ℕ} {f : (Fin n → Bool) → Bool}
    (hno : ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      d ≤ Module.finrank (ZMod 2) W → ¬ IsAffineOn f x₀ W)
    (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    n < C.mcSize + d := by
  obtain ⟨W, hdim, a, hev⟩ := mcCircuit_affine_on_codim_subspace C 0
  have haff : IsAffineOn f 0 W := ⟨a, fun v hv => by rw [← hC]; exact hev v hv⟩
  have hlt : Module.finrank (ZMod 2) W < d := by
    by_contra hge
    exact hno 0 W (by omega) haff
  omega

theorem mc_ge_sub_add_one_of_no_affine_subspace {n d : ℕ} (hd : d ≤ n)
    {f : (Fin n → Bool) → Bool}
    (hno : ∀ (x₀ : Fin n → ZMod 2) (W : Submodule (ZMod 2) (Fin n → ZMod 2)),
      d ≤ Module.finrank (ZMod 2) W → ¬ IsAffineOn f x₀ W)
    (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    n - d + 1 ≤ C.mcSize := by
  have h := mc_ge_of_no_affine_subspace hno C hC
  omega

/-! ### 1.3 Mirwald–Schnorr Symplectic Bilinear-Rank Theorem & `IP_{2k}` (`128×` Beyond-Degree Separation!) -/

/-- Second directional derivative at `0` (bilinear derivative form over `ZMod 2`). -/
def bilinearDeriv {n : ℕ} (f : (Fin n → Bool) → Bool) (u v : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (f (z2VecToBool (u + v))) + boolToZ2 (f (z2VecToBool u)) +
  boolToZ2 (f (z2VecToBool v)) + boolToZ2 (f (z2VecToBool 0))

/-- Symplectic derivative matrix `B_f(i, j) = D_{e_i} D_{e_j} f(0)` over `ZMod 2`. -/
def symplecticMatrix {n : ℕ} (f : (Fin n → Bool) → Bool) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => bilinearDeriv f (Pi.single i 1) (Pi.single j 1)

private theorem z2_add_self_loc (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- For any affine function `a.eval`, the second directional derivative vanishes identically. -/
theorem bilinearDeriv_mcAffine_eq_zero {n : ℕ} (a : MCAffine n) (u v : Fin n → ZMod 2) :
    bilinearDeriv a.eval u v = 0 := by
  unfold bilinearDeriv
  simp_rw [mcAffine_eval_z2VecToBool]
  rw [map_add, map_zero]
  have h2 : ∀ z : ZMod 2, z + z = 0 := z2_add_self_loc
  calc (boolToZ2 a.const + (mcAffineLinMap a u + mcAffineLinMap a v)) +
        (boolToZ2 a.const + mcAffineLinMap a u) +
        (boolToZ2 a.const + mcAffineLinMap a v) +
        (boolToZ2 a.const + 0)
      = (boolToZ2 a.const + boolToZ2 a.const) + (boolToZ2 a.const + boolToZ2 a.const) +
        (mcAffineLinMap a u + mcAffineLinMap a u) + (mcAffineLinMap a v + mcAffineLinMap a v) := by ring
    _ = 0 := by simp [h2]

/-- Entry `(i, j)` of `symplecticMatrix f` for a quadratic function `f2Degree f ≤ 2` equals
`f2MonomialCoeff f {i, j}` for `i ≠ j` and `0` on the diagonal `i = j`. -/
private theorem monomial_bilinearDeriv_deg_le_two {n : ℕ} (S : Finset (Fin n)) (hS : S.card ≤ 2)
    (u v : Fin n → ZMod 2) :
    monomialEvalZ2 S (z2VecToBool (u + v)) + monomialEvalZ2 S (z2VecToBool u) +
    monomialEvalZ2 S (z2VecToBool v) + monomialEvalZ2 S (z2VecToBool 0) =
    if S.card = 2 then
      ∑ i : Fin n, ∑ j : Fin n,
        if i ≠ j ∧ S = {i, j} then u i * v j else 0
    else 0 := by
  have hev : ∀ w : Fin n → ZMod 2, monomialEvalZ2 S (z2VecToBool w) = ∏ i ∈ S, w i := fun w => by
    unfold monomialEvalZ2 z2VecToBool
    refine Finset.prod_congr rfl fun i _ => boolToZ2_z2ToBool (w i)
  simp_rw [hev]
  have hcard_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    simp only [Finset.prod_empty, Finset.card_empty, OfNat.zero_ne_ofNat, ↓reduceIte]
    decide
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.prod_singleton, Pi.add_apply, Pi.zero_apply, Finset.card_singleton,
      OfNat.one_ne_ofNat, ↓reduceIte]
    have : u a + v a + u a + v a + 0 = (u a + u a) + (v a + v a) := by ring
    rw [this, z2_add_self_loc, z2_add_self_loc, add_zero]
  · simp only [h2, ↓reduceIte]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.prod_pair hab, Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    have hLHS : (u a + v a) * (u b + v b) + u a * u b + v a * v b = u a * v b + u b * v a := by
      have : (u a + v a) * (u b + v b) + u a * u b + v a * v b =
          (u a * u b + u a * u b) + (v a * v b + v a * v b) + (u a * v b + u b * v a) := by ring
      rw [this, z2_add_self_loc, z2_add_self_loc, zero_add, zero_add]
    rw [hLHS]
    have hRHS : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
        u a * v b + u b * v a := by
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n, if i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
          (if i = a then u a * v b else 0) + (if i = b then u b * v a else 0) := fun i => by
        by_cases hia : i = a
        · subst hia
          have hj : ∀ j : Fin n,
              (if i ≠ j ∧ ({i, b} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
              if j = b then u i * v b else 0 := fun j => by
            by_cases hjb : j = b
            · subst hjb; simp [hab]
            · have hne_set : ¬ (i ≠ j ∧ ({i, b} : Finset (Fin n)) = {i, j}) := by
                rintro ⟨_, heq⟩
                have hbmem : b ∈ ({i, j} : Finset (Fin n)) :=
                  heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                simp [hab.symm] at hbmem
                exact hjb hbmem.symm
              simp [hjb, hne_set]
          simp_rw [hj]; simp [hab]
        · by_cases hib : i = b
          · subst hib
            have hj : ∀ j : Fin n,
                (if i ≠ j ∧ ({a, i} : Finset (Fin n)) = {i, j} then u i * v j else 0) =
                if j = a then u i * v a else 0 := fun j => by
              by_cases hja : j = a
              · subst hja; simp [hab.symm, Finset.pair_comm]
              · have hne_set : ¬ (i ≠ j ∧ ({a, i} : Finset (Fin n)) = {i, j}) := by
                  rintro ⟨_, heq⟩
                  have hamem : a ∈ ({i, j} : Finset (Fin n)) :=
                    heq ▸ Finset.mem_insert_self a _
                  simp [hab] at hamem
                  exact hja hamem.symm
                simp [hja, hne_set]
            simp_rw [hj]; simp [hab.symm]
          · simp only [hia, hib, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne_set : ¬ (i ≠ j ∧ ({a, b} : Finset (Fin n)) = {i, j}) := by
              rintro ⟨_, heq⟩
              have himem : i ∈ ({a, b} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self i _
              simp [hia, hib] at himem
            simp [hne_set]
      simp_rw [hinner, Finset.sum_add_distrib]
      simp
    rw [hRHS]

/-- **Bilinearity of `bilinearDeriv` for quadratic functions (`f2Degree f ≤ 2`):**
`bilinearDeriv f u v = dotProduct u ((symplecticMatrix f).mulVec v)`. -/
theorem bilinearDeriv_eq_symplectic_of_deg_le_two {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hdeg : f2Degree f ≤ 2) (u v : Fin n → ZMod 2) :
    bilinearDeriv f u v = dotProduct u ((symplecticMatrix f).mulVec v) := by
  have hgen : ∀ u' v' : Fin n → ZMod 2,
      bilinearDeriv f u' v' =
        ∑ i : Fin n, ∑ j : Fin n,
          (if i ≠ j then f2MonomialCoeff f {i, j} else 0) * u' i * v' j := fun u' v' => by
    unfold bilinearDeriv
    rw [f2_anf_expansion f (z2VecToBool (u' + v')), f2_anf_expansion f (z2VecToBool u'),
      f2_anf_expansion f (z2VecToBool v'), f2_anf_expansion f (z2VecToBool 0)]
    have hcomb :
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool (u' + v'))) +
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool u')) +
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool v')) +
        (∑ S : Finset (Fin n), f2MonomialCoeff f S * monomialEvalZ2 S (z2VecToBool 0)) =
        ∑ S : Finset (Fin n), f2MonomialCoeff f S *
          (monomialEvalZ2 S (z2VecToBool (u' + v')) + monomialEvalZ2 S (z2VecToBool u') +
           monomialEvalZ2 S (z2VecToBool v') + monomialEvalZ2 S (z2VecToBool 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [hcomb]
    have hstep : ∀ S : Finset (Fin n),
        f2MonomialCoeff f S *
          (monomialEvalZ2 S (z2VecToBool (u' + v')) + monomialEvalZ2 S (z2VecToBool u') +
           monomialEvalZ2 S (z2VecToBool v') + monomialEvalZ2 S (z2VecToBool 0)) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ S = {i, j} then f2MonomialCoeff f S * (u' i * v' j) else 0 := fun S => by
      by_cases hfz : f2MonomialCoeff f S = 0
      · simp [hfz]
      · have hS2 : S.card ≤ 2 := le_trans (f2Degree_le_iff.mp le_rfl S hfz) hdeg
        rw [monomial_bilinearDeriv_deg_le_two S hS2 u' v']
        by_cases hc2 : S.card = 2
        · simp only [hc2, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
        · simp only [hc2, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          have hne_pair : ¬ (i ≠ j ∧ S = {i, j}) := fun h =>
            hc2 (by rw [h.2, Finset.card_pair h.1])
          simp [hne_pair]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · have hsingle : (∑ S : Finset (Fin n), if i ≠ j ∧ S = {i, j} then f2MonomialCoeff f S * (u' i * v' j) else 0) =
          f2MonomialCoeff f {i, j} * (u' i * v' j) := by
        simp [hij]
      rw [hsingle]; simp [hij]; ring
    · simp [hij]
  have hentry : ∀ i j : Fin n,
      symplecticMatrix f i j = if i ≠ j then f2MonomialCoeff f {i, j} else 0 := fun i j => by
    unfold symplecticMatrix
    rw [Matrix.of_apply, hgen (Pi.single (M := fun _ => ZMod 2) i 1) (Pi.single (M := fun _ => ZMod 2) j 1)]
    have hsingle : ∀ a b : Fin n,
        (if a ≠ b then f2MonomialCoeff f {a, b} else 0) *
          (Pi.single (M := fun _ => ZMod 2) i 1 a) *
          (Pi.single (M := fun _ => ZMod 2) j 1 b) =
        if a = i ∧ b = j then (if i ≠ j then f2MonomialCoeff f {i, j} else 0) else 0 := fun a b => by
      by_cases ha : a = i <;> by_cases hb : b = j
      · subst ha; subst hb; simp [Pi.single_eq_same]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    simp_rw [hsingle]
    have hsplit : ∀ a : Fin n,
        (∑ b : Fin n, if a = i ∧ b = j then (if i ≠ j then f2MonomialCoeff f {i, j} else 0) else 0) =
        if a = i then (if i ≠ j then f2MonomialCoeff f {i, j} else 0) else 0 := fun a => by
      by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    simp_rw [hsplit]
    simp
  rw [hgen u v]
  unfold Matrix.mulVec
  simp_rw [dotProduct, hentry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Mirwald–Schnorr (1992) Symplectic Bilinear-Rank Lower Bound (`mc_ge_half_symplectic_rank`):**
For EVERY quadratic Boolean function `f` (`f2Degree f ≤ 2`) and EVERY unbounded-depth `MCCircuit n 1`
computing `f`, `(symplecticMatrix f).rank ≤ 2 * C.mcSize` (equivalently `rank / 2 ≤ C.mcSize`). -/
theorem mc_ge_half_symplectic_rank {n : ℕ} {f : (Fin n → Bool) → Bool}
    (hdeg : f2Degree f ≤ 2) (C : MCCircuit n 1) (hC : ∀ x, C.eval x 0 = f x) :
    (symplecticMatrix f).rank ≤ 2 * C.mcSize := by
  obtain ⟨W, hdim, a, hev⟩ := mcCircuit_affine_on_codim_subspace C 0
  have hzeroW : ∀ u ∈ W, ∀ v ∈ W,
      dotProduct u ((symplecticMatrix f).mulVec v) = 0 := fun u hu v hv => by
    rw [← bilinearDeriv_eq_symplectic_of_deg_le_two hdeg u v]
    have h0 : (0 : Fin n → ZMod 2) ∈ W := W.zero_mem
    have huv : u + v ∈ W := W.add_mem hu hv
    have hfeq : ∀ w ∈ W, f (z2VecToBool w) = a.eval (z2VecToBool w) := fun w hw => by
      have h1 := hev w hw
      dsimp only at h1
      rw [zero_add, hC] at h1
      exact h1
    unfold bilinearDeriv
    rw [hfeq (u + v) huv, hfeq u hu, hfeq v hv, hfeq 0 h0]
    exact bilinearDeriv_mcAffine_eq_zero a u v
  let dotDual : (Fin n → ZMod 2) →ₗ[ZMod 2] (W →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun w =>
        { toFun := fun u => dotProduct u.1 w
          map_add' := fun u₁ u₂ => add_dotProduct u₁.1 u₂.1 w
          map_smul' := fun c u => by simp [smul_dotProduct] }
      map_add' := fun w₁ w₂ => by ext u; exact dotProduct_add u.1 w₁ w₂
      map_smul' := fun c w => by ext u; simp [dotProduct_smul] }
  let Wperp : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker dotDual
  have hsurj : Function.Surjective dotDual := by
    intro φ
    obtain ⟨Wc, hcompl⟩ := Submodule.exists_isCompl W
    let e := Submodule.prodEquivOfIsCompl W Wc hcompl
    let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (φ.comp (LinearMap.fst (ZMod 2) W Wc)).comp e.symm.toLinearMap
    refine ⟨fun i => ψ (Pi.single (M := fun _ => ZMod 2) i 1), ?_⟩
    ext u
    have hu : e.symm u.1 = (u, 0) := by
      apply e.injective
      simp [e]
    change dotProduct u.1 (fun i => ψ (Pi.single (M := fun _ => ZMod 2) i 1)) = φ u
    have hvec : u.1 = ∑ i : Fin n, u.1 i • Pi.single (M := fun _ => ZMod 2) i (1 : ZMod 2) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    have hψu : ψ u.1 = φ u := by simp [ψ, hu]
    rw [← hψu]
    conv_rhs => rw [hvec]
    rw [map_sum]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hperp_dim : Module.finrank (ZMod 2) Wperp + Module.finrank (ZMod 2) W = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dotDual
    have hrange : LinearMap.range dotDual = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrn
    have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    change Module.finrank (ZMod 2) (LinearMap.ker dotDual) + Module.finrank (ZMod 2) W = n
    omega
  let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := Matrix.mulVecLin (symplecticMatrix f)
  obtain ⟨Wc, hcompl⟩ := Submodule.exists_isCompl W
  have hWc_dim : Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) Wc = n := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W Wc
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have htot : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    omega
  have hWmap_le : W.map M ≤ Wperp := by
    rintro y ⟨v, hv, rfl⟩
    change dotDual (M v) = 0
    ext u
    exact hzeroW u.1 u.2 v hv
  have hrange_eq : LinearMap.range M = W.map M ⊔ Wc.map M := by
    rw [← Submodule.map_sup, hcompl.sup_eq_top, Submodule.map_top]
  have hrank_le : Module.finrank (ZMod 2) (LinearMap.range M) ≤
      Module.finrank (ZMod 2) (W.map M) + Module.finrank (ZMod 2) (Wc.map M) := by
    rw [hrange_eq]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (W.map M) (Wc.map M)
    omega
  have h1 : Module.finrank (ZMod 2) (W.map M) ≤ Module.finrank (ZMod 2) Wperp :=
    Submodule.finrank_mono hWmap_le
  have h2 : Module.finrank (ZMod 2) (Wc.map M) ≤ Module.finrank (ZMod 2) Wc :=
    Submodule.finrank_map_le M Wc
  change Module.finrank (ZMod 2) (LinearMap.range M) ≤ 2 * C.mcSize
  omega

end RhoFloor.BeyondDegreeMCFloor
