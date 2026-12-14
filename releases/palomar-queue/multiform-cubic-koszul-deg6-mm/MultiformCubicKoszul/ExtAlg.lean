module

public import MultiformCubicKoszul.SympPeelingBase

/-!
# Exterior Algebra `ExtAlg N` Lemmas & Coordinate-Free `AlternatingMap` Isomorphism Bridge

Properties of `ExtAlg N` (`basisElem`, `IsHomog`, `homogSubmodule`, `finrank_homogSubmodule`,
`smul_mul_assoc'`, `mul_smul_comm'`, `mul_self_of_isHomog_pos`), bilinearity/functoriality of
`wedgeAlt`, and the exact graded algebra isomorphism `toExtAlg_wedgeAlt` / `altFormEquivExtHomog`
giving `finrank_altFormOn = Nat.choose (finrank E) m`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-- Coordinate exterior algebra `Λ^*(𝔽₂^N)` over `𝔽₂` with basis indexed by subsets `S : Finset (Fin N)`,
equipped with `CommRing (ExtAlg N)` and `Module (ZMod 2) (ExtAlg N)`. -/
@[ext]
structure ExtAlg (N : ℕ) : Type where
  coeff : Finset (Fin N) → ZMod 2

namespace ExtAlg

variable {N : ℕ}

instance instZero : Zero (ExtAlg N) := ⟨⟨fun _ => 0⟩⟩
instance instOne : One (ExtAlg N) := ⟨⟨fun U => if U = ∅ then 1 else 0⟩⟩
instance instAdd : Add (ExtAlg N) := ⟨fun f g => ⟨fun U => f.coeff U + g.coeff U⟩⟩
instance instNeg : Neg (ExtAlg N) := ⟨fun f => f⟩
instance instSub : Sub (ExtAlg N) := ⟨fun f g => ⟨fun U => f.coeff U + g.coeff U⟩⟩
instance instSMul : SMul (ZMod 2) (ExtAlg N) := ⟨fun c f => ⟨fun U => c * f.coeff U⟩⟩

/-- Exterior wedge product over `𝔽₂`: `(f * g)_U = ∑_{S ⊆ U} f_S · g_{U \ S}` (sign-free in char 2). -/
instance instMul : Mul (ExtAlg N) :=
  ⟨fun f g => ⟨fun U => ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S)⟩⟩

instance instCommRing : CommRing (ExtAlg N) := by
  have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hcomm : ∀ f g : ExtAlg N, f * g = g * f := fun f g => by
    ext U; change ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S) = ∑ S ∈ U.powerset, g.coeff S * f.coeff (U \ S)
    refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powerset] at hS ⊢; exact Finset.sdiff_subset
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_powerset] at hS₁ hS₂
      rw [← Finset.sdiff_sdiff_eq_self hS₁, ← Finset.sdiff_sdiff_eq_self hS₂, hEq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hT⟩
    · intro S hS
      rw [Finset.mem_powerset] at hS; rw [Finset.sdiff_sdiff_eq_self hS, mul_comm]
  have hassoc : ∀ f g h : ExtAlg N, (f * g) * h = f * (g * h) := fun f g h => by
    ext U
    change (∑ T ∈ U.powerset, (∑ S ∈ T.powerset, f.coeff S * g.coeff (T \ S)) * h.coeff (U \ T)) =
      ∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)
    have hL : (∑ T ∈ U.powerset, (∑ S ∈ T.powerset, f.coeff S * g.coeff (T \ S)) * h.coeff (U \ T)) =
        ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ⊆ p.2),
          f.coeff p.1 * g.coeff (p.2 \ p.1) * h.coeff (U \ p.2) := by
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.sum_mul]; rw [Finset.mem_powerset] at hT
      have hsub : T.powerset = U.powerset.filter (fun S => S ⊆ T) := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hST => ⟨hST.trans hT, hST⟩, fun h => h.2⟩
      rw [hsub, Finset.sum_filter]
    have hR : (∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)) =
        ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ⊆ p.2),
          f.coeff p.1 * g.coeff (p.2 \ p.1) * h.coeff (U \ p.2) := by
      have hR1 : (∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)) =
          ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.2 ⊆ U \ p.1),
            f.coeff p.1 * g.coeff p.2 * h.coeff ((U \ p.1) \ p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        have hsub : (U \ S).powerset = U.powerset.filter (fun R => R ⊆ U \ S) := by
          ext R; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hR => ⟨hR.trans Finset.sdiff_subset, hR⟩, fun h => h.2⟩
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
      rw [hR1]
      refine Finset.sum_bij (fun p _ => (p.1, p.1 ∪ p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢
        exact ⟨⟨hp.1.1, Finset.union_subset hp.1.1 (hp.2.trans Finset.sdiff_subset)⟩, Finset.subset_union_left⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
        have h2 : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := (Prod.mk.inj hEq).2
        have hd1 : Disjoint p₁.1 p₁.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp₁.2 hx2)).2 hx1
        have hd2 : Disjoint p₂.1 p₂.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp₂.2 hx2)).2 hx1
        exact Prod.ext h1 (by rw [← Finset.union_sdiff_cancel_left hd1, h2, h1, Finset.union_sdiff_cancel_left hd2])
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
        refine ⟨(q.1, q.2 \ q.1), ?_, Prod.ext rfl (Finset.union_sdiff_of_subset hq.2)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        exact ⟨⟨hq.1.1, Finset.sdiff_subset.trans hq.1.2⟩, Finset.sdiff_subset_sdiff hq.1.2 (le_refl _)⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
        have hd : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp.2 hx2)).2 hx1
        have hsdiff : U \ (p.1 ∪ p.2) = (U \ p.1) \ p.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
        dsimp only; rw [Finset.union_sdiff_cancel_left hd, hsdiff]
    rw [hL, hR]
  have hone : ∀ f : ExtAlg N, (1 : ExtAlg N) * f = f := fun f => by
    ext U
    change ∑ S ∈ U.powerset, (if S = ∅ then (1 : ZMod 2) else 0) * f.coeff (U \ S) = f.coeff U
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.empty_mem_powerset U) h
  have haddmul : ∀ f g h : ExtAlg N, (f + g) * h = f * h + g * h := fun f g h => by
    ext U
    change (∑ S ∈ U.powerset, (f.coeff S + g.coeff S) * h.coeff (U \ S)) =
      (∑ S ∈ U.powerset, f.coeff S * h.coeff (U \ S)) + ∑ S ∈ U.powerset, g.coeff S * h.coeff (U \ S)
    simp only [add_mul, Finset.sum_add_distrib]
  exact
    { add_assoc := fun a b c => by ext U; exact add_assoc (a.coeff U) (b.coeff U) (c.coeff U)
      zero_add := fun a => by ext U; exact zero_add (a.coeff U)
      add_zero := fun a => by ext U; exact add_zero (a.coeff U)
      add_comm := fun a b => by ext U; exact add_comm (a.coeff U) (b.coeff U)
      neg_add_cancel := fun a => by ext U; exact hz2 (a.coeff U)
      sub_eq_add_neg := fun _ _ => rfl
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := hassoc
      one_mul := hone
      mul_one := fun a => by rw [hcomm, hone]
      left_distrib := fun a b c => by rw [hcomm, haddmul, hcomm b, hcomm c]
      right_distrib := haddmul
      zero_mul := fun a => by
        ext U; change ∑ S ∈ U.powerset, (0 : ZMod 2) * a.coeff (U \ S) = 0; simp
      mul_zero := fun a => by
        ext U; change ∑ S ∈ U.powerset, a.coeff S * (0 : ZMod 2) = 0; simp
      mul_comm := hcomm }

instance instModule : Module (ZMod 2) (ExtAlg N) where
  one_smul a := by ext U; exact one_mul (a.coeff U)
  mul_smul c d a := by ext U; exact mul_assoc c d (a.coeff U)
  smul_zero c := by ext U; exact mul_zero c
  smul_add c a b := by ext U; exact mul_add c (a.coeff U) (b.coeff U)
  add_smul c d a := by ext U; exact add_mul c d (a.coeff U)
  zero_smul a := by ext U; exact zero_mul (a.coeff U)

/-- Degree-`m` homogeneity predicate on `ExtAlg N`. -/
def IsHomog (m : ℕ) (f : ExtAlg N) : Prop := ∀ S : Finset (Fin N), f.coeff S ≠ 0 → S.card = m

end ExtAlg

end MultiformCubicKoszul.Proofs

namespace MultiformCubicKoszul.Proofs.ExtAlg

open scoped BigOperators Matrix
open Module Submodule

variable {N : ℕ}

@[simp] lemma zero_coeff (U : Finset (Fin N)) : (0 : ExtAlg N).coeff U = 0 := rfl
@[simp] lemma one_coeff (U : Finset (Fin N)) : (1 : ExtAlg N).coeff U = if U = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : ExtAlg N) (U : Finset (Fin N)) : (f + g).coeff U = f.coeff U + g.coeff U := rfl
@[simp] lemma neg_coeff (f : ExtAlg N) (U : Finset (Fin N)) : (-f).coeff U = f.coeff U := rfl
@[simp] lemma sub_coeff (f g : ExtAlg N) (U : Finset (Fin N)) : (f - g).coeff U = f.coeff U + g.coeff U := rfl
@[simp] lemma smul_coeff (c : ZMod 2) (f : ExtAlg N) (U : Finset (Fin N)) : (c • f).coeff U = c * f.coeff U := rfl
@[simp] lemma mul_coeff (f g : ExtAlg N) (U : Finset (Fin N)) : (f * g).coeff U = ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S) := rfl

lemma mul_comm' (f g : ExtAlg N) : f * g = g * f := mul_comm f g
lemma mul_assoc' (f g h : ExtAlg N) : (f * g) * h = f * (g * h) := mul_assoc f g h
lemma one_mul' (f : ExtAlg N) : (1 : ExtAlg N) * f = f := one_mul f
lemma add_mul' (f g h : ExtAlg N) : (f + g) * h = f * h + g * h := add_mul f g h

lemma smul_mul_assoc' (c : ZMod 2) (f g : ExtAlg N) : (c • f) * g = c • (f * g) := by
  ext U; simp only [mul_coeff, smul_coeff, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

lemma mul_smul_comm' (c : ZMod 2) (f g : ExtAlg N) : f * (c • g) = c • (f * g) := by rw [mul_comm, smul_mul_assoc', mul_comm]

lemma add_self_eq_zero (f : ExtAlg N) : f + f = 0 := by ext U; simp [zmod2_add_self]

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ExtAlg N) (U : Finset (Fin N)) :
    (∑ i ∈ s, f i).coeff U = ∑ i ∈ s, (f i).coeff U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Square-zero law in characteristic 2:** any element of `ExtAlg N` with zero degree-0 part
satisfies `f * f = 0`! -/
lemma mul_self_of_coeff_empty_zero {f : ExtAlg N} (h0 : f.coeff ∅ = 0) : f * f = 0 := by
  ext U; simp only [mul_coeff, zero_coeff]
  by_cases hU : U = ∅
  · subst hU; simp [h0]
  · -- Partition `U.powerset` into two equal halves using any fixed element `u₀ ∈ U`.
    obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU; let P1 := U.powerset.filter (fun S => u₀ ∈ S); let P2 := U.powerset.filter (fun S => u₀ ∉ S)
    have hpart : U.powerset = P1 ∪ P2 := by
      ext S; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => (em (u₀ ∈ S)).imp (fun hm => ⟨h, hm⟩) (fun hm => ⟨h, hm⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun S h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2; rw [hpart, Finset.sum_union hdisj]
    have heq : ∑ S ∈ P1, f.coeff S * f.coeff (U \ S) = ∑ S ∈ P2, f.coeff S * f.coeff (U \ S) := by
      refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P1, P2, Finset.mem_filter, Finset.mem_powerset] at hS ⊢; exact ⟨Finset.sdiff_subset, fun hm => (Finset.mem_sdiff.mp hm).2 hS.2⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [P1, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂; rw [← Finset.sdiff_sdiff_eq_self hS₁.1, ← Finset.sdiff_sdiff_eq_self hS₂.1, hEq]
      · intro T hT
        simp only [P1, P2, Finset.mem_filter, Finset.mem_powerset] at hT ⊢; exact ⟨U \ T, ⟨Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨hu₀, hT.2⟩⟩, Finset.sdiff_sdiff_eq_self hT.1⟩
      · intro S hS
        simp only [P1, Finset.mem_filter, Finset.mem_powerset] at hS; rw [Finset.sdiff_sdiff_eq_self hS.1, mul_comm]
    rw [heq, zmod2_add_self]

/-- Basis element `e_S` of `ExtAlg N` supported on a single subset `S : Finset (Fin N)`. -/
def basisElem (S : Finset (Fin N)) : ExtAlg N := ⟨fun U => if U = S then 1 else 0⟩

@[simp] lemma basisElem_coeff (S U : Finset (Fin N)) : (basisElem S).coeff U = if U = S then 1 else 0 := rfl

lemma basisElem_mul_coeff (S : Finset (Fin N)) (f : ExtAlg N) (U : Finset (Fin N)) :
    (basisElem S * f).coeff U = if S ⊆ U then f.coeff (U \ S) else 0 := by
  simp only [mul_coeff, basisElem_coeff]
  by_cases hSU : S ⊆ U
  · simp only [hSU, ↓reduceIte]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS; simp [hTS]
    · intro h; exact absurd (Finset.mem_powerset.mpr hSU) h
  · simp only [hSU, ↓reduceIte]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ≠ S := fun h => hSU (h ▸ Finset.mem_powerset.mp hT); simp [hTS]

lemma basisElem_mul_basisElem (S T : Finset (Fin N)) :
    basisElem S * basisElem T = if Disjoint S T then basisElem (S ∪ T) else 0 := by
  ext U; rw [basisElem_mul_coeff]
  by_cases hd : Disjoint S T
  · simp only [hd, ↓reduceIte, basisElem_coeff]
    by_cases hSU : S ⊆ U
    · simp only [hSU, ↓reduceIte]
      by_cases hU : U = S ∪ T
      · subst hU; simp [Finset.union_sdiff_cancel_left hd]
      · have hne : U \ S ≠ T := fun hEq => hU (by rw [← hEq, Finset.union_sdiff_of_subset hSU])
        simp [hU, hne]
    · have hU : U ≠ S ∪ T := fun h => hSU (h ▸ Finset.subset_union_left)
      simp [hSU, hU]
  · simp only [hd, ↓reduceIte, zero_coeff]
    split_ifs with hSU
    · have hne : U \ S ≠ T := fun hEq => hd (hEq ▸ Finset.disjoint_sdiff)
      simp [basisElem_coeff, hne]
    · rfl

lemma basisElem_empty : basisElem (∅ : Finset (Fin N)) = (1 : ExtAlg N) := rfl

lemma basisElem_prod (S : Finset (Fin N)) :
    S.prod (fun i => basisElem ({i} : Finset (Fin N))) = basisElem S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [basisElem_empty]
  | insert a S ha ih => rw [Finset.prod_insert ha, ih, basisElem_mul_basisElem]; simp [ha]

lemma isHomog_zero (m : ℕ) : IsHomog m (0 : ExtAlg N) := fun _ h => absurd rfl h

lemma isHomog_one : IsHomog 0 (1 : ExtAlg N) := fun S h => by
  simp only [one_coeff] at h
  split_ifs at h with hS
  · simp [hS]
  · exact absurd rfl h

lemma isHomog_add {m : ℕ} {f g : ExtAlg N} (hf : IsHomog m f) (hg : IsHomog m g) :
    IsHomog m (f + g) := fun S h => by
  by_cases h1 : f.coeff S ≠ 0
  · exact hf S h1
  · push Not at h1
    have h2 : g.coeff S ≠ 0 := by simpa [h1] using h
    exact hg S h2

lemma isHomog_smul {m : ℕ} (c : ZMod 2) {f : ExtAlg N} (hf : IsHomog m f) : IsHomog m (c • f) := fun S h => hf S (fun h0 => h (by simp [h0]))

lemma isHomog_sum {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → ExtAlg N)
    (hf : ∀ i ∈ s, IsHomog m (f i)) : IsHomog m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isHomog_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isHomog_basisElem (S : Finset (Fin N)) : IsHomog S.card (basisElem S) := fun U h => by
  simp only [basisElem_coeff] at h
  split_ifs at h with hU
  · rw [hU]
  · exact absurd rfl h

lemma isHomog_mul {p q : ℕ} {f g : ExtAlg N} (hf : IsHomog p f) (hg : IsHomog q g) :
    IsHomog (p + q) (f * g) := fun U h => by
  simp only [mul_coeff] at h
  have hex : ∃ S ∈ U.powerset, f.coeff S * g.coeff (U \ S) ≠ 0 := by
    by_contra hall; push Not at hall
    exact h (Finset.sum_eq_zero fun S hS => hall S hS)
  obtain ⟨S, hSU, hne⟩ := hex; have h1 : f.coeff S ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
  have h2 : g.coeff (U \ S) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero]); have hc1 := hf S h1; have hc2 := hg (U \ S) h2; have hsub := Finset.mem_powerset.mp hSU
  have hcard : S.card + (U \ S).card = U.card := by rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  omega

lemma isHomog_prod {ι : Type*} {d : ℕ} (I : Finset ι) (f : ι → ExtAlg N)
    (hf : ∀ i ∈ I, IsHomog d (f i)) : IsHomog (I.card * d) (∏ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isHomog_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hmul := isHomog_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : d + s.card * d = (s.card + 1) * d := by ring
      rwa [heq] at hmul

lemma mul_self_of_isHomog_pos {m : ℕ} (hm : 1 ≤ m) {f : ExtAlg N} (hf : IsHomog m f) : f * f = 0 :=
  mul_self_of_coeff_empty_zero (by
    by_contra hne
    have := hf ∅ hne
    simp at this; omega)

lemma mul_prod_eq_zero_of_mem {ι : Type*} {d : ℕ} (hd : 1 ≤ d) {I : Finset ι}
    {f : ι → ExtAlg N} (hf : ∀ i ∈ I, IsHomog d (f i)) {a : ι} (ha : a ∈ I) :
    f a * (∏ i ∈ I, f i) = 0 := by
  classical
  rw [← Finset.mul_prod_erase I f ha, ← mul_assoc, mul_self_of_isHomog_pos hd (hf a ha), zero_mul]

/-- The submodule of degree-`m` homogeneous exterior forms `Λ^m(𝔽₂^N)` inside `ExtAlg N`. -/
def homogSubmodule (N m : ℕ) : Submodule (ZMod 2) (ExtAlg N) where
  carrier := { f | IsHomog m f }
  zero_mem' := isHomog_zero m
  add_mem' ha hb := isHomog_add ha hb
  smul_mem' c _ ha := isHomog_smul c ha

/-- Dimension of `homogSubmodule N m` equals `Nat.choose N m`. -/
lemma finrank_homogSubmodule (N m : ℕ) :
    finrank (ZMod 2) (homogSubmodule N m) = Nat.choose N m := by
  let S_m := { S : Finset (Fin N) // S.card = m }
  let e : homogSubmodule N m ≃ₗ[ZMod 2] (S_m → ZMod 2) :=
    { toFun := fun f S => f.1.coeff S.1
      invFun := fun g =>
        ⟨⟨fun S => if h : S.card = m then g ⟨S, h⟩ else 0⟩, fun S hS => by
          by_contra hne; exact hS (by simp [hne])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨f, hf⟩ => Subtype.ext <| by
        ext S; change (if h : S.card = m then f.coeff S else 0) = f.coeff S
        split_ifs with h
        · rfl
        · symm; by_contra hne; exact h (hf S hne)
      right_inv := fun g => funext fun ⟨S, hS⟩ => by simp [hS] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card]; change Fintype.card { S : Finset (Fin N) // S.card = m } = Nat.choose N m; rw [Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun S : Finset (Fin N) => S.card = m) =
      Finset.powersetCard m (Finset.univ : Finset (Fin N)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]


end MultiformCubicKoszul.Proofs.ExtAlg

namespace MultiformCubicKoszul.Proofs

open scoped BigOperators Matrix
open Module Submodule

/-- Extract the coordinate exterior element `toExtAlg τ : ExtAlg N` from `τ : AltFormOn (Fin N → ZMod 2) m`. -/
def toExtAlg {N m : ℕ} (τ : AltFormOn (Fin N → ZMod 2) m) : ExtAlg N :=
  ⟨fun S => if h : S.card = m then τ (fun a => Pi.single (S.orderEmbOfFin h a) 1) else 0⟩

/-! ### `q`-Fold Exterior Wedge Operator & Koszul-Trivial Submodule -/

/-- `q`-element subsets of `Fin s`. -/
abbrev QSet (s q : ℕ) : Type := { I : Finset (Fin s) // I.card = q }

/-- The `q`-fold wedge operator `Ψ_{q}(C) = ∑_{|I| = q} C_I * ∏_{i ∈ I} ω_i` in `ExtAlg N`. -/
def qfoldWedge {N s q : ℕ} (ω : Fin s → ExtAlg N) (C : QSet s q → ExtAlg N) : ExtAlg N :=
  ∑ I : QSet s q, C I * (∏ i ∈ I.1, ω i)

/-- Koszul-trivial `q`-fold syzygy submodule `trivQFoldSubmodule q m ω` inside `QSet s q → ExtAlg N`:
- For `m < 2`: `{0}` (`⊥`).
- For `m ≥ 2`: `𝔽₂`-span of Type-1 (`|I| = q, a ∈ I, α ∈ Λ^{m-2}`) and
  Type-2 (`|J| = q + 1, u, v ∈ J, α ∈ Λ^{m-2}`) generators. -/
def trivQFoldSubmodule {N s : ℕ} (q m : ℕ) (ω : Fin s → ExtAlg N) :
    Submodule (ZMod 2) (QSet s q → ExtAlg N) :=
  if m < 2 then ⊥
  else
    Submodule.span (ZMod 2)
      ({ g : QSet s q → ExtAlg N |
          ∃ (I : QSet s q) (a : Fin s) (_ : a ∈ I.1) (α : ExtAlg N),
            ExtAlg.IsHomog (m - 2) α ∧ g = Pi.single I (α * ω a) } ∪
       { g : QSet s q → ExtAlg N |
          ∃ (J : Finset (Fin s)) (hJ : J.card = q + 1) (u v : Fin s) (hu : u ∈ J) (hv : v ∈ J) (α : ExtAlg N),
            ExtAlg.IsHomog (m - 2) α ∧
            g = Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩ : QSet s q) (α * ω u) +
                Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩ : QSet s q) (α * ω v) })

/-- Left exterior multiplication by a 2-form `ω`: `τ ↦ ω ∧ τ : AltFormOn E k →ₗ AltFormOn E (2 + k)`. -/
def wedgeLeftAlt2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ) : AltFormOn E k →ₗ[ZMod 2] AltFormOn E (2 + k) where
  toFun τ := wedgeAlt (alt2ToAltForm ω) τ
  map_add' τ₁ τ₂ := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c τ := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · ring
    · simp


section ExteriorAlgebraGeneral

/-- Every permutation sign acts trivially on any `ZMod 2`-module (`-1 = 1` in `ZMod 2`). -/
lemma zmod2_perm_sign_smul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (x : M) :
    Equiv.Perm.sign σ • x = x := by
  rw [Units.smul_def]; have h1 : ∀ z : ℤ, z • x = (z : ZMod 2) • x := fun z => by rw [Int.cast_smul_eq_zsmul]
  rw [h1]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
    simp [h, hm1]

/-- Over `ZMod 2`, an `AlternatingMap` is invariant under arbitrary permutations of its arguments! -/
lemma alternatingMap_perm_zmod2 {E M : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup M] [Module (ZMod 2) M] {m : ℕ}
    (τ : AlternatingMap (ZMod 2) E M (Fin m)) (v : Fin m → E) (σ : Equiv.Perm (Fin m)) :
    τ (v ∘ σ) = τ v := by
  rw [τ.map_perm v σ, zmod2_perm_sign_smul]


/-- Convert a coordinate-free `AltFormOn E 2` back to an `Alt2FormOn E`. -/
def altFormToAlt2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 2) : Alt2FormOn E where
  bilin :=
    { toFun := fun x =>
        { toFun := fun y => τ ![x, y]
          map_add' := fun y₁ y₂ => by
            have h := τ.map_update_add ![x, y₁] 1 y₁ y₂; have h1 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := funext fun i => by fin_cases i <;> rfl
            have h2 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := funext fun i => by fin_cases i <;> rfl
            have h3 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := funext fun i => by fin_cases i <;> rfl
            rw [h1, h2, h3] at h; exact h
          map_smul' := fun c y => by
            have h := τ.map_update_smul ![x, y] 1 c y; have h1 : Function.update ![x, y] 1 (c • y) = ![x, c • y] := funext fun i => by fin_cases i <;> rfl
            have h2 : Function.update ![x, y] 1 y = ![x, y] := funext fun i => by fin_cases i <;> rfl
            rw [h1, h2] at h; exact h }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        have h := τ.map_update_add ![x₁, y] 0 x₁ x₂; have h1 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := funext fun i => by fin_cases i <;> rfl
        have h2 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := funext fun i => by fin_cases i <;> rfl
        have h3 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := funext fun i => by fin_cases i <;> rfl
        rw [h1, h2, h3] at h; exact h
      map_smul' := fun c x => LinearMap.ext fun y => by
        have h := τ.map_update_smul ![x, y] 0 c x; have h1 : Function.update ![x, y] 0 (c • x) = ![c • x, y] := funext fun i => by fin_cases i <;> rfl
        have h2 : Function.update ![x, y] 0 x = ![x, y] := funext fun i => by fin_cases i <;> rfl
        rw [h1, h2] at h; exact h }
  alt := fun x => τ.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

/-- Helper: cardinality of complement of a `p`-element subset of `Fin (p + q)` equals `q`. -/
lemma card_compl_of_card_eq {p q : ℕ} {S : Finset (Fin (p + q))} (hS : S.card = p) :
    Sᶜ.card = q := by
  have h := Finset.card_compl S; rw [Fintype.card_fin, hS] at h; omega

lemma wedgeAlt_apply {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) (v : Fin (p + q) → E) :
    wedgeAlt α β v =
      ∑ S ∈ (Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))).attach, α (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a)) *
        β (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2) b)) := by
  let U := Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))
  let term : Finset (Fin (p + q)) → ZMod 2 := fun S =>
    if h : S.card = p then
      α (fun a => v (S.orderEmbOfFin h a)) * β (fun b => v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq h) b))
    else 0
  have h1 : wedgeAlt α β v = ∑ S ∈ U, term S := rfl; rw [h1, ← Finset.sum_attach U term]
  refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ => ?_
  have hc : S.card = p := (Finset.mem_powersetCard.mp hS).2; simp [term, hc]

lemma wedgeAlt_compLinearMap {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] {p q : ℕ}
    (φ : E₁ →ₗ[ZMod 2] E₂) (α : AltFormOn E₂ p) (β : AltFormOn E₂ q) :
    (wedgeAlt α β).compLinearMap φ = wedgeAlt (α.compLinearMap φ) (β.compLinearMap φ) := by
  ext v; simp [wedgeAlt_apply]

lemma altFormOn_sum_apply {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
    (s : Finset ι) (f : ι → AltFormOn E m) (v : Fin m → E) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma wedgeAlt_add_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (α₁ α₂ : AltFormOn E p) (β : AltFormOn E q) :
    wedgeAlt (α₁ + α₂) β = wedgeAlt α₁ β + wedgeAlt α₂ β := by
  ext v; simp only [wedgeAlt_apply, add_apply, add_mul, Finset.sum_add_distrib]

lemma wedgeAlt_add_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β₁ β₂ : AltFormOn E q) :
    wedgeAlt α (β₁ + β₂) = wedgeAlt α β₁ + wedgeAlt α β₂ := by
  ext v; simp only [wedgeAlt_apply, add_apply, mul_add, Finset.sum_add_distrib]

lemma wedgeAlt_smul_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (c : ZMod 2) (α : AltFormOn E p) (β : AltFormOn E q) :
    wedgeAlt (c • α) β = c • wedgeAlt α β := by
  ext v; simp only [wedgeAlt_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma wedgeAlt_smul_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (c : ZMod 2) (α : AltFormOn E p) (β : AltFormOn E q) :
    wedgeAlt α (c • β) = c • wedgeAlt α β := by
  ext v; simp only [wedgeAlt_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

lemma wedgeAlt_sum_left {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (s : Finset ι) (α : ι → AltFormOn E p) (β : AltFormOn E q) :
    wedgeAlt (∑ i ∈ s, α i) β = ∑ i ∈ s, wedgeAlt (α i) β := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp [wedgeAlt_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, wedgeAlt_add_left, ih, Finset.sum_insert ha]

lemma wedgeAlt_sum_right {E ι : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (s : Finset ι) (α : AltFormOn E p) (β : ι → AltFormOn E q) :
    wedgeAlt α (∑ i ∈ s, β i) = ∑ i ∈ s, wedgeAlt α (β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp [wedgeAlt_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, wedgeAlt_add_right, ih, Finset.sum_insert ha]

lemma toExtAlg_isHomog {N m : ℕ} (τ : AltFormOn (Fin N → ZMod 2) m) :
    ExtAlg.IsHomog m (toExtAlg τ) := fun S h => by
  by_contra hne; exact h (by simp [toExtAlg, hne])

lemma toExtAlg_add {N m : ℕ} (τ₁ τ₂ : AltFormOn (Fin N → ZMod 2) m) :
    toExtAlg (τ₁ + τ₂) = toExtAlg τ₁ + toExtAlg τ₂ := by
  ext S; simp only [toExtAlg, ExtAlg.add_coeff]; split_ifs <;> simp

lemma toExtAlg_smul {N m : ℕ} (c : ZMod 2) (τ : AltFormOn (Fin N → ZMod 2) m) :
    toExtAlg (c • τ) = c • toExtAlg τ := by
  ext S; simp only [toExtAlg, ExtAlg.smul_coeff]; split_ifs <;> simp

lemma toExtAlg_sum {N m : ℕ} {ι : Type*} (s : Finset ι) (τ : ι → AltFormOn (Fin N → ZMod 2) m) :
    toExtAlg (∑ i ∈ s, τ i) = ∑ i ∈ s, toExtAlg (τ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext S; simp [toExtAlg]
  | insert a s ha ih => rw [Finset.sum_insert ha, toExtAlg_add, ih, Finset.sum_insert ha]

/-- Elementary alternating `m`-form `e_S*` on `Fin N → ZMod 2` via `Matrix.detRowAlternating`. -/
def elemAlt {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m) : AltFormOn (Fin N → ZMod 2) m :=
  (Matrix.detRowAlternating (R := ZMod 2) (n := Fin m)).compLinearMap
    { toFun := fun v b => v (S.orderEmbOfFin hS b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

lemma elemAlt_apply_basis {N m : ℕ} (S T : Finset (Fin N)) (hS : S.card = m) (hT : T.card = m) :
    elemAlt S hS (fun a => Pi.single (T.orderEmbOfFin hT a) 1) = if S = T then 1 else 0 := by
  change (Matrix.of fun a b : Fin m =>
    (Pi.single (T.orderEmbOfFin hT a) (1 : ZMod 2) : Fin N → ZMod 2) (S.orderEmbOfFin hS b)).det = _
  by_cases hEq : S = T
  · subst hEq
    simp only [↓reduceIte]
    have h1 : (Matrix.of fun a b : Fin m =>
        (Pi.single (S.orderEmbOfFin hS a) (1 : ZMod 2) : Fin N → ZMod 2) (S.orderEmbOfFin hS b)) =
        (1 : Matrix (Fin m) (Fin m) (ZMod 2)) := by
      ext a b; simp only [Matrix.of_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    rw [h1, Matrix.det_one]
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ x ∈ S, x ∉ T := by
      by_contra hall; push Not at hall
      exact hEq (Finset.eq_of_subset_of_card_le hall (by omega))
    obtain ⟨x, hxS, hxT⟩ := hex; let b₀ : Fin m := (S.orderIsoOfFin hS).symm ⟨x, hxS⟩; have hb₀ : S.orderEmbOfFin hS b₀ = x := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hxS⟩)
    refine Matrix.det_eq_zero_of_column_eq_zero b₀ fun a => ?_
    simp only [Matrix.of_apply, hb₀]; have hne : x ≠ T.orderEmbOfFin hT a := fun h => hxT (h ▸ T.orderEmbOfFin_mem hT a); exact Pi.single_eq_of_ne hne 1

/-- Reconstruct an `AltFormOn (Fin N → ZMod 2) m` from a coordinate exterior polynomial `f : ExtAlg N`. -/
def ofExtAlg {N : ℕ} (m : ℕ) (f : ExtAlg N) : AltFormOn (Fin N → ZMod 2) m := ∑ S ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin N))).attach, f.coeff S.1 • elemAlt S.1 (Finset.mem_powersetCard.mp S.2).2

lemma toExtAlg_ofExtAlg {N m : ℕ} {f : ExtAlg N} (hf : ExtAlg.IsHomog m f) :
    toExtAlg (ofExtAlg m f) = f := by
  ext T; simp only [toExtAlg]
  by_cases hT : T.card = m
  · simp only [hT, ↓reduceDIte, ofExtAlg, altFormOn_sum_apply, smul_apply, smul_eq_mul]
    have hTm : T ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)) := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩; rw [Finset.sum_eq_single ⟨T, hTm⟩]
    · rw [elemAlt_apply_basis T T hT hT]; simp
    · intro ⟨S, hS⟩ _ hne
      have hST : S ≠ T := fun h => hne (Subtype.ext h); rw [elemAlt_apply_basis S T (Finset.mem_powersetCard.mp hS).2 hT]; simp [hST]
    · intro hm; exact absurd (Finset.mem_attach _ ⟨T, hTm⟩) hm
  · simp only [hT, ↓reduceDIte]
    symm; by_contra hne; exact hT (hf T hne)

/-- Two alternating `m`-forms on `Fin N → ZMod 2` agreeing on all strictly increasing standard
basis tuples are identically equal! -/
lemma altFormOn_ext_basis {N m : ℕ} (τ₁ τ₂ : AltFormOn (Fin N → ZMod 2) m)
    (h : ∀ (S : Finset (Fin N)) (hS : S.card = m), τ₁ (fun a => Pi.single (S.orderEmbOfFin hS a) 1) = τ₂ (fun a => Pi.single (S.orderEmbOfFin hS a) 1)) :
    τ₁ = τ₂ := by
  refine (Pi.basisFun (ZMod 2) (Fin N)).ext_alternating (f := τ₁) (g := τ₂) fun idx hinj => ?_
  let S : Finset (Fin N) := Finset.univ.image idx; have hcard : S.card = m := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let eIdx : Fin m ≃ S := Equiv.ofBijective (fun a => ⟨idx a, Finset.mem_image_of_mem idx (Finset.mem_univ a)⟩)
    ⟨fun _ _ hEq => hinj (congrArg Subtype.val hEq),
     fun ⟨y, hy⟩ => by rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩
  let eOrd : Fin m ≃ S := (S.orderIsoOfFin hcard).toEquiv; let σ : Equiv.Perm (Fin m) := eIdx.trans eOrd.symm
  have hcomp : (fun a : Fin m => (Pi.single (idx a) (1 : ZMod 2) : Fin N → ZMod 2)) =
      (fun a : Fin m => (Pi.single (S.orderEmbOfFin hcard a) (1 : ZMod 2) : Fin N → ZMod 2)) ∘ σ := by
    funext a
    dsimp only [Function.comp_apply, σ, Equiv.trans_apply]; have hval : (S.orderEmbOfFin hcard) (eOrd.symm (eIdx a)) = idx a := congrArg Subtype.val (eOrd.apply_symm_apply (eIdx a)); rw [hval]
  have hpi : (fun i : Fin m => Pi.basisFun (ZMod 2) (Fin N) (idx i)) =
      fun a : Fin m => (Pi.single (idx a) (1 : ZMod 2) : Fin N → ZMod 2) := by
    funext i; exact Pi.basisFun_apply (ZMod 2) (Fin N) (idx i)
  rw [hpi, hcomp, alternatingMap_perm_zmod2, alternatingMap_perm_zmod2]; exact h S hcard

lemma ofExtAlg_toExtAlg {N m : ℕ} (τ : AltFormOn (Fin N → ZMod 2) m) :
    ofExtAlg m (toExtAlg τ) = τ := by
  refine altFormOn_ext_basis _ _ fun T hT => ?_
  have h1 := congrArg (fun x : ExtAlg N => x.coeff T) (toExtAlg_ofExtAlg (toExtAlg_isHomog τ)); simpa [toExtAlg, hT] using h1

lemma ofExtAlg_add {N m : ℕ} (f g : ExtAlg N) :
    ofExtAlg m (f + g) = ofExtAlg m f + ofExtAlg m g := by
  simp only [ofExtAlg, ExtAlg.add_coeff, add_smul, Finset.sum_add_distrib]

lemma ofExtAlg_smul {N m : ℕ} (c : ZMod 2) (f : ExtAlg N) :
    ofExtAlg m (c • f) = c • ofExtAlg m f := by
  simp only [ofExtAlg, ExtAlg.smul_coeff, smul_smul, Finset.smul_sum]

/-- **Graded Algebra Homomorphism Law:** `toExtAlg (wedgeAlt α β) = toExtAlg α * toExtAlg β`! -/
theorem toExtAlg_wedgeAlt {N p q : ℕ}
    (α : AltFormOn (Fin N → ZMod 2) p) (β : AltFormOn (Fin N → ZMod 2) q) :
    toExtAlg (wedgeAlt α β) = toExtAlg α * toExtAlg β := by
  ext U; simp only [toExtAlg, ExtAlg.mul_coeff]
  by_cases hU : U.card = p + q
  · simp only [hU, ↓reduceDIte, wedgeAlt_apply]
    let emb : Fin (p + q) ↪o Fin N := U.orderEmbOfFin hU
    -- Filter `U.powerset` down to `p`-element subsets of `U`.
    have hRHS : (∑ S ∈ U.powerset, (if h : S.card = p then α (fun a => Pi.single (S.orderEmbOfFin h a) 1) else 0) * (if h : (U \ S).card = q then β (fun b => Pi.single ((U \ S).orderEmbOfFin h b) 1) else 0)) =
        ∑ S ∈ Finset.powersetCard p U, (if h : S.card = p then α (fun a => Pi.single (S.orderEmbOfFin h a) 1) else 0) *
          (if h : (U \ S).card = q then β (fun b => Pi.single ((U \ S).orderEmbOfFin h b) 1) else 0) := by
      symm
      refine Finset.sum_subset (fun S hS => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1)
        fun S hS hnot => ?_
      have hne : S.card ≠ p := fun hc => hnot (Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hS, hc⟩); simp [hne]
    rw [hRHS]
    -- Bijection between `p`-subsets of `Fin (p + q)` and `p`-subsets of `U` via `emb`!
    refine Finset.sum_bij (fun x _ => x.1.map emb.toEmbedding) ?_ ?_ ?_ ?_
    · intro ⟨I, hI⟩ _
      have hIc : I.card = p := (Finset.mem_powersetCard.mp hI).2
      refine Finset.mem_powersetCard.mpr ⟨?_, by simp [hIc]⟩
      intro y hy; rcases Finset.mem_map.mp hy with ⟨k, _, rfl⟩; exact U.orderEmbOfFin_mem hU k
    · intro ⟨I₁, _⟩ _ ⟨I₂, _⟩ _ hEq
      apply Subtype.ext; ext k; constructor <;> intro hk
      · have : emb k ∈ I₂.map emb.toEmbedding := hEq ▸ Finset.mem_map.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp this with ⟨k', hk', hkEq⟩; exact (emb.injective hkEq) ▸ hk'
      · have : emb k ∈ I₁.map emb.toEmbedding := hEq.symm ▸ Finset.mem_map.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp this with ⟨k', hk', hkEq⟩; exact (emb.injective hkEq) ▸ hk'
    · intro S hS
      have ⟨hSU, hSc⟩ := Finset.mem_powersetCard.mp hS; let I : Finset (Fin (p + q)) := Finset.univ.filter (fun k => emb k ∈ S)
      have hImap : I.map emb.toEmbedding = S := by
        ext y; simp only [Finset.mem_map, I, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hyS
          let k : Fin (p + q) := (U.orderIsoOfFin hU).symm ⟨y, hSU hyS⟩; have hk : emb k = y := congrArg Subtype.val ((U.orderIsoOfFin hU).apply_symm_apply ⟨y, hSU hyS⟩); exact ⟨k, hk.symm ▸ hyS, hk⟩
      have hIc : I.card = p := by have h := congrArg Finset.card hImap; simp only [Finset.card_map] at h; omega
      exact ⟨⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIc⟩⟩, Finset.mem_attach _ _, hImap⟩
    · intro ⟨I, hI⟩ _
      have hIc : I.card = p := (Finset.mem_powersetCard.mp hI).2; have hICc : Iᶜ.card = q := card_compl_of_card_eq hIc
      let S := I.map emb.toEmbedding; have hSc : S.card = p := by simp [S, hIc]
      have hSU : S ⊆ U := fun y hy => by
        rcases Finset.mem_map.mp hy with ⟨k, _, rfl⟩; exact U.orderEmbOfFin_mem hU k
      have hUS : U \ S = Iᶜ.map emb.toEmbedding := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_compl, S, RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨hyU, hnot⟩
          let k : Fin (p + q) := (U.orderIsoOfFin hU).symm ⟨y, hyU⟩; have hk : emb k = y := congrArg Subtype.val ((U.orderIsoOfFin hU).apply_symm_apply ⟨y, hyU⟩); exact ⟨k, fun hkI => hnot ⟨k, hkI, hk⟩, hk⟩
        · rintro ⟨k, hkC, rfl⟩
          exact ⟨U.orderEmbOfFin_mem hU k, fun ⟨k', hk', heq⟩ => hkC ((emb.injective heq) ▸ hk')⟩
      have hUSc : (U \ S).card = q := by rw [hUS, Finset.card_map, hICc]
      have hSc' : (I.map emb.toEmbedding).card = p := hSc; have hUSc' : (U \ I.map emb.toEmbedding).card = q := hUSc; dsimp only; simp only [hSc', hUSc', ↓reduceDIte]
      have hmono_map : ∀ {r : ℕ} (A : Finset (Fin (p + q))) (hA : A.card = r)
          (hAm : (A.map emb.toEmbedding).card = r),
          (A.map emb.toEmbedding).orderEmbOfFin hAm = (A.orderEmbOfFin hA).trans emb := fun A hA hAm => by
        have hrange : Set.range ((A.orderEmbOfFin hA).trans emb) = ↑(A.map emb.toEmbedding) := by
          ext y; simp only [Set.mem_range, RelEmbedding.trans_apply, Finset.coe_map, Set.mem_image, Finset.mem_coe, RelEmbedding.coe_toEmbedding]
          constructor
          · rintro ⟨a, rfl⟩; exact ⟨A.orderEmbOfFin hA a, A.orderEmbOfFin_mem hA a, rfl⟩
          · rintro ⟨k, hkA, rfl⟩
            let a := (A.orderIsoOfFin hA).symm ⟨k, hkA⟩
            exact ⟨a, by rw [show A.orderEmbOfFin hA a = k from congrArg Subtype.val ((A.orderIsoOfFin hA).apply_symm_apply ⟨k, hkA⟩)]⟩
        exact (Finset.orderEmbOfFin_unique' hAm
          (f := (A.orderEmbOfFin hA).trans emb) fun a => by
            rw [← Finset.mem_coe, ← hrange]; exact Set.mem_range_self a).symm
      have h1 : S.orderEmbOfFin hSc = (I.orderEmbOfFin hIc).trans emb := hmono_map I hIc hSc
      have h2 : (U \ S).orderEmbOfFin hUSc = (Iᶜ.orderEmbOfFin hICc).trans emb := by
        have hm := hmono_map Iᶜ hICc (by simp [hICc])
        have hcast : ∀ (B₁ B₂ : Finset (Fin N)) (hEq : B₁ = B₂) (h1 : B₁.card = q) (h2 : B₂.card = q),
            B₁.orderEmbOfFin h1 = B₂.orderEmbOfFin h2 := by rintro B _ rfl _ _; rfl
        exact (hcast _ _ hUS hUSc (by simp [hICc])).trans hm
      rw [h1, h2]; rfl
  · simp only [hU, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun S hSU => ?_
    by_cases h1 : S.card = p
    · have h2 : (U \ S).card ≠ q := by
        intro hc
        have hsum : S.card + (U \ S).card = U.card := by rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hSU)]
        omega
      simp [h1, h2]
    · simp [h1]

/-- Coordinate linear equivalence `AltFormOn (Fin N → ZMod 2) m ≃ₗ[ZMod 2] ExtAlg.homogSubmodule N m`. -/
def altFormEquivExtHomog (N m : ℕ) : AltFormOn (Fin N → ZMod 2) m ≃ₗ[ZMod 2] ExtAlg.homogSubmodule N m where
  toFun τ := ⟨toExtAlg τ, toExtAlg_isHomog τ⟩
  invFun f := ofExtAlg m f.1
  map_add' τ₁ τ₂ := Subtype.ext (toExtAlg_add τ₁ τ₂)
  map_smul' c τ := Subtype.ext (toExtAlg_smul c τ)
  left_inv τ := ofExtAlg_toExtAlg τ
  right_inv f := Subtype.ext (toExtAlg_ofExtAlg f.2)

/-- Dimension of `AltFormOn E m` for any finite-dimensional `𝔽₂`-vector space `E` equals `C(dim E, m)`. -/
lemma finrank_altFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) :
    finrank (ZMod 2) (AltFormOn E m) = Nat.choose (finrank (ZMod 2) E) m := by
  let N := finrank (ZMod 2) E; let eE : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let eAlt : AltFormOn E m ≃ₗ[ZMod 2] AltFormOn (Fin N → ZMod 2) m :=
    { toFun := fun τ => τ.compLinearMap eE.symm.toLinearMap
      invFun := fun σ => σ.compLinearMap eE.toLinearMap
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl
      left_inv := fun τ => by ext v; simp
      right_inv := fun σ => by ext v; simp }
  rw [(eAlt.trans (altFormEquivExtHomog N m)).finrank_eq, ExtAlg.finrank_homogSubmodule]

/-- Correspondence between `Alt2FormOn (Fin N → ZMod 2)` and degree-2 `ExtAlg N` coefficients:
`(toExtAlg (alt2ToAltForm ω)).coeff {a, b} = ω.bilin (e_a) (e_b)` for `a ≠ b`! -/
lemma toExtAlg_alt2FormOn_pair {N : ℕ} (ω : Alt2FormOn (Fin N → ZMod 2)) {a b : Fin N} (hab : a ≠ b) :
    (toExtAlg (alt2ToAltForm ω)).coeff ({a, b} : Finset (Fin N)) = ω.bilin (Pi.single a 1) (Pi.single b 1) := by
  have hcard : ({a, b} : Finset (Fin N)).card = 2 := Finset.card_pair hab; simp only [toExtAlg, hcard, ↓reduceDIte, alt2ToAltForm]
  change ω.bilin (Pi.single (({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0) 1)
    (Pi.single (({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1) 1) = _
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h0 : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 = a := by
      have hm0 := ({a, b} : Finset (Fin N)).orderEmbOfFin_mem hcard 0; have hm1 := ({a, b} : Finset (Fin N)).orderEmbOfFin_mem hcard 1
      have hord : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 < ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 := (({a, b} : Finset (Fin N)).orderEmbOfFin hcard).strictMono (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1; rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> omega
    have h1 : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 = b := by
      have hm1 := ({a, b} : Finset (Fin N)).orderEmbOfFin_mem hcard 1
      have hord : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 < ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 := (({a, b} : Finset (Fin N)).orderEmbOfFin hcard).strictMono (by decide)
      rw [h0] at hord; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; rcases hm1 with h | h <;> omega
    rw [h0, h1]
  · have h0 : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 = b := by
      have hm0 := ({a, b} : Finset (Fin N)).orderEmbOfFin_mem hcard 0; have hm1 := ({a, b} : Finset (Fin N)).orderEmbOfFin_mem hcard 1
      have hord : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 < ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 := (({a, b} : Finset (Fin N)).orderEmbOfFin hcard).strictMono (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1; rcases hm0 with h0 | h0 <;> rcases hm1 with h1 | h1 <;> omega
    have h1 : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 = a := by
      have hm1 := ({a, b} : Finset (Fin N)).orderEmbOfFin_mem hcard 1
      have hord : ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 0 < ({a, b} : Finset (Fin N)).orderEmbOfFin hcard 1 := (({a, b} : Finset (Fin N)).orderEmbOfFin hcard).strictMono (by decide)
      rw [h0] at hord; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; rcases hm1 with h | h <;> omega
    rw [h0, h1, ω.symm]

end ExteriorAlgebraGeneral

end MultiformCubicKoszul.Proofs
