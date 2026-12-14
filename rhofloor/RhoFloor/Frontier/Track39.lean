module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track23
public import RhoFloor.Frontier.Track30
public import RhoFloor.Frontier.Track35
public import RhoFloor.Frontier.Track36

/-!
# Track 39: Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2` vs `2ks`),
  Arbitrary Constant-Degree-`D` Unstructured `(2, d - 2)` `MM_n`/`f2MatSq` Collapse,
  and Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Rigidity

Self-contained Lean 4 formalization importing only Mathlib4 and the pure-Mathlib4
frontier modules `Track23`, `Track30`, `Track35`, and `Track36` (zero heavy shards; pure kernel proofs).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track39

open scoped BigOperators Matrix
open Module Submodule
open RhoFloor.Frontier.Track23
open RhoFloor.Frontier.Track30
open RhoFloor.Frontier.Track35
open RhoFloor.Frontier.Track36

/-! ## Section 1: Exterior Algebra `ExtAlg N` over `𝔽₂` & Coordinate-Free `AlternatingMap` Bridge -/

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

/-- Coordinate exterior algebra `Λ^*(𝔽₂^N)` with basis indexed by subsets `S : Finset (Fin N)`. -/
@[ext]
structure ExtAlg (N : ℕ) : Type where
  coeff : Finset (Fin N) → ZMod 2

namespace ExtAlg

variable {N : ℕ}

instance : Zero (ExtAlg N) := ⟨⟨fun _ => 0⟩⟩
instance : One (ExtAlg N) := ⟨⟨fun U => if U = ∅ then 1 else 0⟩⟩
instance : Add (ExtAlg N) := ⟨fun f g => ⟨fun U => f.coeff U + g.coeff U⟩⟩
instance : Neg (ExtAlg N) := ⟨fun f => f⟩
instance : Sub (ExtAlg N) := ⟨fun f g => ⟨fun U => f.coeff U + g.coeff U⟩⟩
instance : SMul (ZMod 2) (ExtAlg N) := ⟨fun c f => ⟨fun U => c * f.coeff U⟩⟩

/-- Exterior wedge product over `𝔽₂`: `(f * g)_U = ∑_{S ⊆ U} f_S · g_{U \ S}` (sign-free in char 2). -/
instance : Mul (ExtAlg N) := ⟨fun f g => ⟨fun U => ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S)⟩⟩

@[simp] lemma zero_coeff (U : Finset (Fin N)) : (0 : ExtAlg N).coeff U = 0 := rfl
@[simp] lemma one_coeff (U : Finset (Fin N)) : (1 : ExtAlg N).coeff U = if U = ∅ then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : ExtAlg N) (U : Finset (Fin N)) : (f + g).coeff U = f.coeff U + g.coeff U := rfl
@[simp] lemma neg_coeff (f : ExtAlg N) (U : Finset (Fin N)) : (-f).coeff U = f.coeff U := rfl
@[simp] lemma sub_coeff (f g : ExtAlg N) (U : Finset (Fin N)) : (f - g).coeff U = f.coeff U + g.coeff U := rfl
@[simp] lemma smul_coeff (c : ZMod 2) (f : ExtAlg N) (U : Finset (Fin N)) : (c • f).coeff U = c * f.coeff U := rfl
@[simp] lemma mul_coeff (f g : ExtAlg N) (U : Finset (Fin N)) : (f * g).coeff U = ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S) := rfl

lemma mul_comm' (f g : ExtAlg N) : f * g = g * f := by
  ext U; simp only [mul_coeff]
  refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢; exact Finset.sdiff_subset
  · intro S₁ hS₁ S₂ hS₂ hEq
    rw [Finset.mem_powerset] at hS₁ hS₂; have h1 : U \ (U \ S₁) = S₁ := Finset.sdiff_sdiff_eq_self hS₁; have h2 : U \ (U \ S₂) = S₂ := Finset.sdiff_sdiff_eq_self hS₂; rw [← h1, ← h2, hEq]
  · intro T hT
    rw [Finset.mem_powerset] at hT; exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hT⟩
  · intro S hS
    rw [Finset.mem_powerset] at hS; rw [Finset.sdiff_sdiff_eq_self hS, mul_comm]

lemma mul_assoc' (f g h : ExtAlg N) : (f * g) * h = f * (g * h) := by
  ext U; simp only [mul_coeff]
  have hL : (∑ T ∈ U.powerset, (∑ S ∈ T.powerset, f.coeff S * g.coeff (T \ S)) * h.coeff (U \ T)) =
      ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ⊆ p.2),
        f.coeff p.1 * g.coeff (p.2 \ p.1) * h.coeff (U \ p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_mul]; rw [Finset.mem_powerset] at hT
    have hsub : T.powerset = U.powerset.filter (fun S => S ⊆ T) := by ext S; simp only [Finset.mem_powerset, Finset.mem_filter]; exact ⟨fun hST => ⟨hST.trans hT, hST⟩, fun h => h.2⟩
    rw [hsub, Finset.sum_filter]
  have hR : (∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)) =
      ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ⊆ p.2),
        f.coeff p.1 * g.coeff (p.2 \ p.1) * h.coeff (U \ p.2) := by
    have hR1 : (∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)) =
        ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.2 ⊆ U \ p.1),
          f.coeff p.1 * g.coeff p.2 * h.coeff ((U \ p.1) \ p.2) := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.mul_sum]
      have hsub : (U \ S).powerset = U.powerset.filter (fun R => R ⊆ U \ S) := by ext R; simp only [Finset.mem_powerset, Finset.mem_filter]; exact ⟨fun hR => ⟨hR.trans Finset.sdiff_subset, hR⟩, fun h => h.2⟩
      rw [hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
    rw [hR1]
    refine Finset.sum_bij (fun p _ => (p.1, p.1 ∪ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢; exact ⟨⟨hp.1.1, Finset.union_subset hp.1.1 (hp.2.trans Finset.sdiff_subset)⟩, Finset.subset_union_left⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂; have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1; have h2 : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := (Prod.mk.inj hEq).2
      have hd1 : Disjoint p₁.1 p₁.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp₁.2 hx2)).2 hx1
      have hd2 : Disjoint p₂.1 p₂.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp₂.2 hx2)).2 hx1
      have hs1 : (p₁.1 ∪ p₁.2) \ p₁.1 = p₁.2 := Finset.union_sdiff_cancel_left hd1; have hs2 : (p₂.1 ∪ p₂.2) \ p₂.1 = p₂.2 := Finset.union_sdiff_cancel_left hd2; exact Prod.ext h1 (by rw [← hs1, h2, h1, hs2])
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
      refine ⟨(q.1, q.2 \ q.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        exact ⟨⟨hq.1.1, Finset.sdiff_subset.trans hq.1.2⟩, Finset.sdiff_subset_sdiff hq.1.2 (le_refl _)⟩
      · exact Prod.ext rfl (Finset.union_sdiff_of_subset hq.2)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp; have hd : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp.2 hx2)).2 hx1
      have hsdiff : U \ (p.1 ∪ p.2) = (U \ p.1) \ p.2 := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      dsimp only; rw [Finset.union_sdiff_cancel_left hd, hsdiff]
  rw [hL, hR]

lemma one_mul' (f : ExtAlg N) : (1 : ExtAlg N) * f = f := by
  ext U; simp only [mul_coeff, one_coeff]; rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS; simp [hS]
  · intro h; exact absurd (Finset.empty_mem_powerset U) h

lemma add_mul' (f g h : ExtAlg N) : (f + g) * h = f * h + g * h := by ext U; simp only [mul_coeff, add_coeff, add_mul, Finset.sum_add_distrib]

instance : CommRing (ExtAlg N) where
  add_assoc a b c := by ext U; simp [add_assoc]
  zero_add a := by ext U; simp
  add_zero a := by ext U; simp
  add_comm a b := by ext U; simp [add_comm]
  neg_add_cancel a := by ext U; simp [zmod2_add_self]
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one a := by rw [mul_comm', one_mul']
  left_distrib a b c := by rw [mul_comm', add_mul', mul_comm' b, mul_comm' c]
  right_distrib := add_mul'
  zero_mul a := by ext U; simp
  mul_zero a := by ext U; simp
  mul_comm := mul_comm'

instance : Module (ZMod 2) (ExtAlg N) where
  one_smul a := by ext U; simp
  mul_smul c d a := by ext U; simp [mul_assoc]
  smul_zero c := by ext U; simp
  smul_add c a b := by ext U; simp [mul_add]
  add_smul c d a := by ext U; simp [add_mul]
  zero_smul a := by ext U; simp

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

/-- Degree-`m` homogeneity predicate on `ExtAlg N`. -/
def IsHomog (m : ℕ) (f : ExtAlg N) : Prop := ∀ S : Finset (Fin N), f.coeff S ≠ 0 → S.card = m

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

end ExtAlg

/-! ### 1.2 Coordinate-Free `AltFormOn E m`, `wedgeAlt`, & Graded Algebra Isomorphism to `ExtAlg N` -/

/-- Coordinate-free alternating `m`-form on an `𝔽₂`-vector space `E`. -/
abbrev AltFormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (m : ℕ) : Type _ := AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)

/-- Convert an `Alt2FormOn E` to a coordinate-free `AltFormOn E 2`. -/
def alt2ToAltForm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) : AltFormOn E 2 where
  toFun v := ω.bilin (v 0) (v 1)
  map_update_add' := fun v i x y => by
    fin_cases i
    · simp [map_add]
    · simp [map_add]
  map_update_smul' := fun v i c x => by
    fin_cases i
    · simp [map_smul]
    · simp [map_smul]
  map_eq_zero_of_eq' := fun v i j hv hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ω.bilin (v 0) (v 1) = 0
      have hv' : v 0 = v 1 := hv; rw [hv']; exact ω.alt _
    · change ω.bilin (v 0) (v 1) = 0
      have hv' : v 1 = v 0 := hv; rw [hv']; exact ω.alt _
    · exact absurd rfl hij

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

/-- Helper: permutation induced by `Equiv.swap i j` mapping `S` to `S' = S.map (Equiv.swap i j)`
satisfies `α (v ∘ S'.orderEmbOfFin) = α (v ∘ S.orderEmbOfFin)` whenever `v i = v j`! -/
private lemma alternatingMap_swap_subset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {n p : ℕ} (α : AltFormOn E p) (v : Fin n → E) {i j : Fin n} (hv : v i = v j)
    (S : Finset (Fin n)) (hS : S.card = p) :
    let sw := Equiv.swap i j; let S' := S.map sw.toEmbedding
    α (fun a => v (S'.orderEmbOfFin (by simp [S', hS]) a)) =
      α (fun a => v (S.orderEmbOfFin hS a)) := by
  intro sw S'
  have hv_sw : ∀ x : Fin n, v (sw x) = v x := fun x => by
    by_cases hxi : x = i
    · subst hxi; simp [sw, hv]
    · by_cases hxj : x = j
      · subst hxj; simp [sw, hv]
      · simp [sw, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have hS' : S'.card = p := by simp [S', hS]
  let e1 : Fin p ≃ S := S.orderIsoOfFin hS; let e2 : Fin p ≃ S' := S'.orderIsoOfFin hS'
  let eSw : S ≃ S' :=
    { toFun := fun x => ⟨sw x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨sw y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have : sw y.1 = x := by rw [← hxy]; exact Equiv.swap_apply_self i j x
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (Equiv.swap_apply_self i j x.1)
      right_inv := fun y => Subtype.ext (Equiv.swap_apply_self i j y.1) }
  let σ : Equiv.Perm (Fin p) := (e2.trans eSw.symm).trans e1.symm
  have hfun : (fun a : Fin p => v (S'.orderEmbOfFin hS' a)) =
      (fun a : Fin p => v (S.orderEmbOfFin hS a)) ∘ σ := by
    funext a
    dsimp only [Function.comp_apply, σ, Equiv.trans_apply]
    have hval : (S.orderEmbOfFin hS) (e1.symm (eSw.symm (e2 a))) = sw (S'.orderEmbOfFin hS' a) := by
      have h1 : (e1 (e1.symm (eSw.symm (e2 a)))).1 = (eSw.symm (e2 a)).1 := congrArg Subtype.val (e1.apply_symm_apply _); exact h1
    rw [hval, hv_sw]
  rw [hfun, alternatingMap_perm_zmod2]

/-- Coordinate-free exterior wedge product `Λ^p(E) × Λ^q(E) → Λ^{p + q}(E)` over `𝔽₂`. -/
def wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) : AltFormOn E (p + q) where
  toFun v :=
    ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
      if h : S.card = p then
        α (fun a => v (S.orderEmbOfFin h a)) *
        β (fun b => v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq h) b))
      else 0
  map_update_add' := @fun inst v k x y => by
    cases Subsingleton.elim inst (instDecidableEqFin (p + q))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2; have hcardC : Sᶜ.card = q := card_compl_of_card_eq hcard; simp only [hcard, ↓reduceDIte]
    by_cases hk : k ∈ S
    · have hkC : k ∉ Sᶜ := Finset.notMem_compl.mpr hk
      have hβ : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          fun b => v (Sᶜ.orderEmbOfFin hcardC b) := fun z => funext fun b =>
        Function.update_of_ne (by intro h; exact hkC (h ▸ Sᶜ.orderEmbOfFin_mem hcardC b)) z v
      let a₀ : Fin p := (S.orderIsoOfFin hcard).symm ⟨k, hk⟩; have ha₀ : S.orderEmbOfFin hcard a₀ = k := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨k, hk⟩)
      have hupd : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          Function.update (fun a => v (S.orderEmbOfFin hcard a)) a₀ z := fun z => funext fun a => by
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · have hne : S.orderEmbOfFin hcard a ≠ k := fun h => ha ((S.orderEmbOfFin hcard).injective (h.trans ha₀.symm))
          simp [ha, hne]
      rw [hβ (x + y), hβ x, hβ y, hupd (x + y), hupd x, hupd y, α.map_update_add, add_mul]
    · have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      have hα : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          fun a => v (S.orderEmbOfFin hcard a) := fun z => funext fun a =>
        Function.update_of_ne (by intro h; exact hk (h ▸ S.orderEmbOfFin_mem hcard a)) z v
      let b₀ : Fin q := (Sᶜ.orderIsoOfFin hcardC).symm ⟨k, hkC⟩; have hb₀ : Sᶜ.orderEmbOfFin hcardC b₀ = k := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcardC).apply_symm_apply ⟨k, hkC⟩)
      have hupd : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          Function.update (fun b => v (Sᶜ.orderEmbOfFin hcardC b)) b₀ z := fun z => funext fun b => by
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · have hne : Sᶜ.orderEmbOfFin hcardC b ≠ k := fun h => hb ((Sᶜ.orderEmbOfFin hcardC).injective (h.trans hb₀.symm))
          simp [hb, hne]
      rw [hα (x + y), hα x, hα y, hupd (x + y), hupd x, hupd y, β.map_update_add, mul_add]
  map_update_smul' := @fun inst v k c x => by
    cases Subsingleton.elim inst (instDecidableEqFin (p + q))
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2; have hcardC : Sᶜ.card = q := card_compl_of_card_eq hcard; simp only [hcard, ↓reduceDIte]
    by_cases hk : k ∈ S
    · have hkC : k ∉ Sᶜ := Finset.notMem_compl.mpr hk
      have hβ : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          fun b => v (Sᶜ.orderEmbOfFin hcardC b) := fun z => funext fun b =>
        Function.update_of_ne (by intro h; exact hkC (h ▸ Sᶜ.orderEmbOfFin_mem hcardC b)) z v
      let a₀ : Fin p := (S.orderIsoOfFin hcard).symm ⟨k, hk⟩; have ha₀ : S.orderEmbOfFin hcard a₀ = k := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨k, hk⟩)
      have hupd : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          Function.update (fun a => v (S.orderEmbOfFin hcard a)) a₀ z := fun z => funext fun a => by
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · have hne : S.orderEmbOfFin hcard a ≠ k := fun h => ha ((S.orderEmbOfFin hcard).injective (h.trans ha₀.symm))
          simp [ha, hne]
      rw [hβ (c • x), hβ x, hupd (c • x), hupd x, α.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
    · have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      have hα : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          fun a => v (S.orderEmbOfFin hcard a) := fun z => funext fun a =>
        Function.update_of_ne (by intro h; exact hk (h ▸ S.orderEmbOfFin_mem hcard a)) z v
      let b₀ : Fin q := (Sᶜ.orderIsoOfFin hcardC).symm ⟨k, hkC⟩; have hb₀ : Sᶜ.orderEmbOfFin hcardC b₀ = k := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcardC).apply_symm_apply ⟨k, hkC⟩)
      have hupd : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          Function.update (fun b => v (Sᶜ.orderEmbOfFin hcardC b)) b₀ z := fun z => funext fun b => by
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · have hne : Sᶜ.orderEmbOfFin hcardC b ≠ k := fun h => hb ((Sᶜ.orderEmbOfFin hcardC).injective (h.trans hb₀.symm))
          simp [hb, hne]
      rw [hα (c • x), hα x, hupd (c • x), hupd x, β.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
  map_eq_zero_of_eq' := fun v i j hv hij => by
    let U := Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))); let P_both := U.filter (fun S => (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S))
    let P_ij := U.filter (fun S => i ∈ S ∧ j ∉ S); let P_ji := U.filter (fun S => i ∉ S ∧ j ∈ S)
    have hU : U = P_both ∪ (P_ij ∪ P_ji) := by
      ext S; simp only [P_both, P_ij, P_ji, Finset.mem_union, Finset.mem_filter]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    have hd1 : Disjoint P_both (P_ij ∪ P_ji) := Finset.disjoint_left.mpr fun S h1 h2 => by
      simp only [P_both, P_ij, P_ji, Finset.mem_union, Finset.mem_filter] at h1 h2; rcases h1.2 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rcases h2 with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩ <;> tauto
    have hd2 : Disjoint P_ij P_ji := Finset.disjoint_left.mpr fun S h1 h2 => by simp only [P_ij, P_ji, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    let term : Finset (Fin (p + q)) → ZMod 2 := fun S =>
      if h : S.card = p then
        α (fun a => v (S.orderEmbOfFin h a)) * β (fun b => v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq h) b))
      else 0
    change ∑ S ∈ U, term S = 0; rw [hU, Finset.sum_union hd1, Finset.sum_union hd2]
    have hboth : ∑ S ∈ P_both, term S = 0 := Finset.sum_eq_zero fun S hS => by
      have hSU : S ∈ U := (Finset.mem_filter.mp hS).1; have hc : S.card = p := (Finset.mem_powersetCard.mp hSU).2
      have hcC : Sᶜ.card = q := card_compl_of_card_eq hc; simp only [term, hc, ↓reduceDIte]; rcases (Finset.mem_filter.mp hS).2 with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · let a₁ := (S.orderIsoOfFin hc).symm ⟨i, hi⟩
        let a₂ := (S.orderIsoOfFin hc).symm ⟨j, hj⟩; have h1 : S.orderEmbOfFin hc a₁ = i := congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨i, hi⟩)
        have h2 : S.orderEmbOfFin hc a₂ = j := congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨j, hj⟩)
        have hne : a₁ ≠ a₂ := fun heq => hij (by rw [← h1, ← h2, heq]); rw [α.map_eq_zero_of_eq _ (i := a₁) (j := a₂) (by simp [h1, h2, hv]) hne, zero_mul]
      · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hjC : j ∈ Sᶜ := Finset.mem_compl.mpr hj; let b₁ := (Sᶜ.orderIsoOfFin hcC).symm ⟨i, hiC⟩; let b₂ := (Sᶜ.orderIsoOfFin hcC).symm ⟨j, hjC⟩
        have h1 : Sᶜ.orderEmbOfFin hcC b₁ = i := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcC).apply_symm_apply ⟨i, hiC⟩)
        have h2 : Sᶜ.orderEmbOfFin hcC b₂ = j := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcC).apply_symm_apply ⟨j, hjC⟩)
        have hne : b₁ ≠ b₂ := fun heq => hij (by rw [← h1, ← h2, heq]); rw [β.map_eq_zero_of_eq _ (i := b₁) (j := b₂) (by simp [h1, h2, hv]) hne, mul_zero]
    let sw := Equiv.swap i j
    have hpair : ∑ S ∈ P_ij, term S = ∑ S ∈ P_ji, term S := by
      refine Finset.sum_bij (fun S _ => S.map sw.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P_ij, P_ji, U, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, ?_, ?_⟩
        · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxi⟩
          have : x = j := sw.injective (hxi.trans (Equiv.swap_apply_right i j).symm); exact hS.2.2 (this ▸ hx)
        · exact Finset.mem_map.mpr ⟨i, hS.2.1, Equiv.swap_apply_left i j⟩
      · intro S₁ _ S₂ _ hEq
        ext x; constructor <;> intro hx
        · have hmem : sw x ∈ S₂.map sw.toEmbedding := hEq ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩; exact (sw.injective hyx) ▸ hy
        · have hmem : sw x ∈ S₁.map sw.toEmbedding := hEq.symm ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩; exact (sw.injective hyx) ▸ hy
      · intro T hT
        simp only [P_ij, P_ji, U, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        refine ⟨T.map sw.toEmbedding, ⟨⟨Finset.subset_univ _, by simp [hT.1.2]⟩, ?_, ?_⟩, ?_⟩
        · exact Finset.mem_map.mpr ⟨j, hT.2.2, Equiv.swap_apply_right i j⟩
        · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxj⟩
          have : x = i := sw.injective (hxj.trans (Equiv.swap_apply_left i j).symm); exact hT.2.1 (this ▸ hx)
        · ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ => by subst hzy; rw [← hyx, Equiv.swap_apply_self]; exact hz,
            fun hx => ⟨sw x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self i j x⟩⟩
      · intro S hS
        have hc : S.card = p := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2; have hc' : (S.map sw.toEmbedding).card = p := by simp [hc]
        have hcompl_eq : (S.map sw.toEmbedding)ᶜ = Sᶜ.map sw.toEmbedding := by
          ext x; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro h; refine ⟨sw x, ?_, Equiv.swap_apply_self i j x⟩
            intro hmem; exact h ⟨sw x, hmem, Equiv.swap_apply_self i j x⟩
          · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
            exact hy ((sw.injective hzy) ▸ hz)
        simp only [term, hc, hc', ↓reduceDIte]; have h1 := alternatingMap_swap_subset α v hv S hc
        have h2 := alternatingMap_swap_subset β v hv Sᶜ (card_compl_of_card_eq hc); dsimp only at h1 h2; rw [← h1, ← h2]; congr 1
        refine congrArg β (funext fun b => ?_)
        congr 1
        have hord : ∀ (A B : Finset (Fin (p + q))) (hAB : A = B) (hA : A.card = q) (hB : B.card = q),
            A.orderEmbOfFin hA b = B.orderEmbOfFin hB b := by
          rintro A _ rfl _ _; rfl
        exact hord _ _ hcompl_eq.symm _ _
    rw [hboth, zero_add, hpair, zmod2_add_self]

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

/-- Extract the coordinate exterior polynomial `toExtAlg τ : ExtAlg N` from `τ : AltFormOn (Fin N → ZMod 2) m`. -/
def toExtAlg {N m : ℕ} (τ : AltFormOn (Fin N → ZMod 2) m) : ExtAlg N := ⟨fun S => if h : S.card = m then τ (fun a => Pi.single (S.orderEmbOfFin h a) 1) else 0⟩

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

/-! ## Section 2: Front A — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2` vs `2ks`) -/

section FrontAAllSKKoszul

/-! ### 2.1 Regular Vectors, Adapted `E = 𝔽₂·e ⊕ F ⊕ H₀` Splitting, and `ExtAlg` Projections -/

/-- Under `min_rank(ω) ≥ 2s + 2` (`s ≥ 1`), strictly more than half of `E` consists of regular
vectors `v` for which `ω_0(v, ·), …, ω_{s-1}(v, ·)` are linearly independent in `E*`. -/
lemma exists_many_regular_vectors
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (hs : 1 ≤ s) (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    ∃ S : Finset E, 2 ^ (finrank (ZMod 2) E - 1) < S.card ∧
      ∀ v ∈ S, ∀ c : Fin s → ZMod 2, c ≠ 0 → (∑ i : Fin s, c i • (ω i).bilin) v ≠ 0 := by
  classical
  let _ : Fintype E := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) E).equivFun.toEquiv.symm; let N := finrank (ZMod 2) E
  have hcardE : Fintype.card E = 2 ^ N := by rw [Fintype.card_congr (Module.finBasis (ZMod 2) E).equivFun.toEquiv, card_fin_fun_zmod2]
  have hN_ge : 2 * s + 2 ≤ N := by
    let c1 : Fin s → ZMod 2 := Pi.single ⟨0, hs⟩ 1; have hc1 : c1 ≠ 0 := fun h0 => by have := congrFun h0 ⟨0, hs⟩; simp [c1] at this
    have h1 := hrk c1 hc1; have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c1 i • (ω i).bilin); omega
  let nzC : Finset (Fin s → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hnzC_card : nzC.card < 2 ^ s := by
    have hfilt : nzC = Finset.univ.erase 0 := by ext c; simp [nzC]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, card_fin_fun_zmod2]; have hpos : 0 < 2 ^ s := pow_pos (by omega) s; omega
  let nonReg : Finset E := nzC.biUnion fun c => Finset.univ.filter fun v : E => (∑ i : Fin s, c i • (ω i).bilin) v = 0
  have hker_card : ∀ c ∈ nzC,
      (Finset.univ.filter fun v : E => (∑ i : Fin s, c i • (ω i).bilin) v = 0).card ≤ 2 ^ (N - (2 * s + 2)) := by
    intro c hc
    have hdim_ker : finrank (ZMod 2) (LinearMap.ker (∑ i : Fin s, c i • (ω i).bilin)) ≤ N - (2 * s + 2) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ω i).bilin); have hge := hrk c (Finset.mem_filter.mp hc).2; omega
    have hcard_ker : (Finset.univ.filter fun v : E => (∑ i : Fin s, c i • (ω i).bilin) v = 0).card =
        2 ^ finrank (ZMod 2) (LinearMap.ker (∑ i : Fin s, c i • (ω i).bilin)) := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2)
        (V := LinearMap.ker (∑ i : Fin s, c i • (ω i).bilin))
    rw [hcard_ker]; exact Nat.pow_le_pow_right (by omega) hdim_ker
  have hnonReg_lt : nonReg.card < 2 ^ (N - 1) := by
    have h1 : nonReg.card ≤ nzC.card * 2 ^ (N - (2 * s + 2)) :=
      le_trans Finset.card_biUnion_le
        (by simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hker_card)
    have hpos : 0 < 2 ^ (N - (2 * s + 2)) := pow_pos (by omega) _; have hlt1 : nzC.card * 2 ^ (N - (2 * s + 2)) < 2 ^ s * 2 ^ (N - (2 * s + 2)) := by nlinarith
    have hpow : 2 ^ s * 2 ^ (N - (2 * s + 2)) ≤ 2 ^ (N - 1) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨Finset.univ \ nonReg, ?_, fun v hv c hc h0 => ?_⟩
  · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcardE]
    have h2 : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ]
      ring
    change 2 ^ (N - 1) < _; omega
  · have hnot : v ∉ nonReg := (Finset.mem_sdiff.mp hv).2
    exact hnot (Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)

/-- Any linear functional vanishing on strictly more than `2^(dim E - 1)` vectors of `E` is `0`. -/
lemma linearMap_eq_zero_of_card_vanish_gt_half
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2)
    (S : Finset E) (hgt : 2 ^ (finrank (ZMod 2) E - 1) < S.card)
    (hvan : ∀ v ∈ S, L v = 0) : L = 0 := by
  classical
  let _ : Fintype E := Fintype.ofEquiv _ (Module.finBasis (ZMod 2) E).equivFun.toEquiv.symm
  have hsub : S ⊆ Finset.univ.filter fun v : E => L v = 0 := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvan v hv⟩
  have hcard : (Finset.univ.filter fun v : E => L v = 0).card = 2 ^ finrank (ZMod 2) (LinearMap.ker L) := by
    rw [← Fintype.card_subtype]; simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
  have hle := Finset.card_le_card hsub; rw [hcard] at hle; have hlt : 2 ^ (finrank (ZMod 2) E - 1) < 2 ^ finrank (ZMod 2) (LinearMap.ker L) := lt_of_lt_of_le hgt hle
  have hdim_gt : finrank (ZMod 2) E - 1 < finrank (ZMod 2) (LinearMap.ker L) := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  have hdim_le : finrank (ZMod 2) (LinearMap.ker L) ≤ finrank (ZMod 2) E := Submodule.finrank_le _
  have hdim_eq : finrank (ZMod 2) (LinearMap.ker L) = finrank (ZMod 2) E := by omega
  have htop : LinearMap.ker L = ⊤ := Submodule.eq_top_of_finrank_eq hdim_eq; exact LinearMap.ext fun v => by have : v ∈ LinearMap.ker L := htop ▸ trivial; exact this

/-- Zero-padding linear map embedding `Fin M → ZMod 2` into the `H₀` block of `Fin (1 + s + M) → ZMod 2`. -/
def padH0 (s M : ℕ) : (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2) where
  toFun x a := if h : 1 + s ≤ a.1 then x ⟨a.1 - (1 + s), by omega⟩ else 0
  map_add' x y := by funext a; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by funext a; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp

/-- Pull back a bilinear form on `E` to `Fin M → ZMod 2` via `eAdapt.symm ∘ padH0 s M`. -/
def pullBilinH0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s M : ℕ}
    (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2))
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) :
    (Fin M → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := (B (eAdapt.symm (padH0 s M x))).comp (eAdapt.symm.toLinearMap.comp (padH0 s M))
  map_add' x₁ x₂ := LinearMap.ext fun y => by simp [map_add]
  map_smul' r x := LinearMap.ext fun y => by simp [map_smul]

/-- Given a regular vector `e ∈ E` for `ω : Fin s → Alt2FormOn E`, construct an adapted linear
equivalence `eAdapt : E ≃ₗ[ZMod 2] (Fin N → ZMod 2)` with `N = 1 + s + M` such that:
- `e` maps to `e_0` (`idx 0`),
- dual vectors `f_j` (`ω_i(e, f_j) = δ_{ij}`) map to `e_{1 + j}`,
- a complement `H₀` of `span {e}` inside `H = ⋂_i ker(ω_i(e, ·))` maps to `e_{1 + s + k}`,
- and the restricted 2-forms `ω₀` on `Fin M → ZMod 2` lose at most `2 * s` symplectic rank! -/
lemma exists_adapted_equiv_of_regular
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s : ℕ} (hs : 1 ≤ s) (ω : Fin s → Alt2FormOn E)
    (e : E) (hreg : ∀ c : Fin s → ZMod 2, c ≠ 0 → (∑ i : Fin s, c i • (ω i).bilin) e ≠ 0) :
    ∃ (M : ℕ) (hN : finrank (ZMod 2) E = 1 + s + M)
      (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2)),
      eAdapt e = Pi.single ⟨0, by omega⟩ 1 ∧
      (∀ i j : Fin s,
        (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
          (eAdapt.symm (Pi.single ⟨1 + j.1, by omega⟩ 1)) = if i = j then 1 else 0) ∧
      (∀ (i : Fin s) (k : Fin M),
        (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
          (eAdapt.symm (Pi.single ⟨1 + s + k.1, by omega⟩ 1)) = 0) ∧
      (∀ c : Fin s → ZMod 2,
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) ≤
          finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • pullBilinH0 eAdapt (ω i).bilin)) + 2 * s) := by
  classical
  let β : Fin s → (E →ₗ[ZMod 2] ZMod 2) := fun i => (ω i).bilin e
  have hβ_li : LinearIndependent (ZMod 2) β := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne
    have hc_ne : c ≠ 0 := fun h0 => hne (fun i => congrFun h0 i); exact hreg c hc_ne (by simpa [β, LinearMap.sum_apply, LinearMap.smul_apply] using hc)
  have hex_f : ∀ j : Fin s, ∃ f : E, β j f = 1 ∧ ∀ i : Fin s, i ≠ j → β i f = 0 := fun j => exists_dual_vector_of_linearIndependent β hβ_li j
  choose f hf1 hf0 using hex_f
  have hω_ef : ∀ i j : Fin s, (ω i).bilin e (f j) = if i = j then 1 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simp [hf1 i, β]
    · simp [hij, hf0 j i hij, β]
  let H : Submodule (ZMod 2) E := ⨅ i : Fin s, LinearMap.ker (β i); have he_mem_H : e ∈ H := (Submodule.mem_iInf _).mpr fun i => (ω i).alt e
  have he_ne : e ≠ 0 := fun h0 => by
    have h := hf1 ⟨0, hs⟩; simp [β, h0] at h
  -- Direct complement `H₀` of `span {e}` inside `H`.
  let eH : H := ⟨e, he_mem_H⟩; obtain ⟨H0sub, hH0compl⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) ({eH} : Set H))
  let H0 : Submodule (ZMod 2) E := H0sub.map H.subtype; have hH0_le : H0 ≤ H := by rintro _ ⟨x, _, rfl⟩; exact x.2
  let M : ℕ := finrank (ZMod 2) H0; let bH0 : Module.Basis (Fin M) (ZMod 2) H0 := Module.finBasis (ZMod 2) H0
  -- Assemble candidate basis vectors `vec : Fin (1 + s + M) → E`.
  let vec : Fin (1 + s + M) → E := fun a =>
    if h0 : a.1 = 0 then e
    else if h1 : a.1 < 1 + s then f ⟨a.1 - 1, by omega⟩
    else (bH0 ⟨a.1 - (1 + s), by omega⟩).1
  -- Prove `vec` is linearly independent and spans `E`!
  have hvec_li : LinearIndependent (ZMod 2) vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    -- First apply `β i` to `∑ c a • vec a = 0` to kill all `f`-coordinates `1 .. s`!
    have hc_f : ∀ j : Fin s, c ⟨1 + j.1, by omega⟩ = 0 := fun j => by
      have h0 := congrArg (β j) hc; rw [map_sum, map_zero] at h0; rw [Finset.sum_eq_single ⟨1 + j.1, by omega⟩] at h0
      · have hvf : vec ⟨1 + j.1, by omega⟩ = f j := by
          dsimp only [vec]; simp only [show 1 + j.1 ≠ 0 by omega, ↓reduceDIte, show 1 + j.1 < 1 + s by omega]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [map_smul, hvf, hf1 j, smul_eq_mul, mul_one] at h0; exact h0
      · intro a _ hne
        rw [map_smul, smul_eq_mul]; dsimp only [vec]; split_ifs with ha0 ha1
        · rw [show β j e = 0 from (ω j).alt e, mul_zero]
        · have hne' : j ≠ ⟨a.1 - 1, by omega⟩ := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
          rw [hf0 ⟨a.1 - 1, by omega⟩ j hne', mul_zero]
        · have hmem : (bH0 ⟨a.1 - (1 + s), by omega⟩).1 ∈ H := hH0_le (bH0 _).2
          rw [Submodule.mem_iInf] at hmem; rw [show β j (bH0 ⟨a.1 - (1 + s), by omega⟩).1 = 0 from hmem j, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Now the remaining sum lies in `span {eH} ⊕ H0sub` inside `H`!
    have hsum_H : c ⟨0, by omega⟩ • eH +
        ∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_sum, ZeroMemClass.coe_zero, ← hc]
      -- Split `∑ a : Fin (1 + s + M)` into `0`, `1..s`, and `1+s..`.
      have hsplit : (∑ a : Fin (1 + s + M), c a • vec a) =
          c ⟨0, by omega⟩ • vec ⟨0, by omega⟩ +
          (∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s), c a • vec a) +
          (∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 1 + s ≤ a.1), c a • vec a) := by
        have hpart : (Finset.univ : Finset (Fin (1 + s + M))) =
            insert ⟨0, by omega⟩
              ((Finset.univ.filter fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s) ∪
               (Finset.univ.filter fun a : Fin (1 + s + M) => 1 + s ≤ a.1)) := by
          ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          by_cases h0 : a.1 = 0
          · exact Or.inl (Fin.ext h0)
          · by_cases h1 : a.1 < 1 + s
            · exact Or.inr (Or.inl ⟨by omega, h1⟩)
            · exact Or.inr (Or.inr (by omega))
        have hnot : (⟨0, by omega⟩ : Fin (1 + s + M)) ∉
            (Finset.univ.filter fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s) ∪
            (Finset.univ.filter fun a : Fin (1 + s + M) => 1 + s ≤ a.1) := by simp
        have hdisj : Disjoint
            (Finset.univ.filter fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s)
            (Finset.univ.filter fun a : Fin (1 + s + M) => 1 + s ≤ a.1) :=
          Finset.disjoint_left.mpr fun a h1 h2 => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_insert hnot, Finset.sum_union hdisj, ← add_assoc]
      rw [hsplit]
      have hmid : ∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 0 < a.1 ∧ a.1 < 1 + s), c a • vec a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ⟨hgt, hlt⟩ := (Finset.mem_filter.mp ha).2; have hca : c a = c ⟨1 + (a.1 - 1), by omega⟩ := congrArg c (Fin.ext (by dsimp only; omega))
          rw [hca, hc_f ⟨a.1 - 1, by omega⟩, zero_smul]
      have htail : (∑ a ∈ Finset.univ.filter (fun a : Fin (1 + s + M) => 1 + s ≤ a.1), c a • vec a) =
          ∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (bH0 k).1 := by
        refine Finset.sum_bij (fun a ha => ⟨a.1 - (1 + s), by have := (Finset.mem_filter.mp ha).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a₁ ha₁ a₂ ha₂ hEq => Fin.ext (by
            have h1 := (Finset.mem_filter.mp ha₁).2; have h2 := (Finset.mem_filter.mp ha₂).2
            have hv := congrArg Fin.val hEq; dsimp only at hv; omega))
          (fun k _ => ⟨⟨1 + s + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
          (fun a ha => by
            have hge := (Finset.mem_filter.mp ha).2; have hca : a = ⟨1 + s + (a.1 - (1 + s)), by omega⟩ := Fin.ext (by dsimp only; omega)
            dsimp only [vec]; simp only [show a.1 ≠ 0 by omega, ↓reduceDIte, show ¬ a.1 < 1 + s by omega]
            congr 1; exact congrArg c hca)
      rw [hmid, add_zero, htail]; simp [vec, eH]
    have hmem_e : c ⟨0, by omega⟩ • eH ∈ Submodule.span (ZMod 2) ({eH} : Set H) := Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hmem_H0 : (∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H)) ∈ H0sub :=
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (by
        rcases (bH0 k).2 with ⟨y, hy, hyEq⟩
        exact (show (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H) = y from Subtype.ext hyEq.symm) ▸ hy)
    have hboth0 : c ⟨0, by omega⟩ • eH = 0 ∧
        (∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H)) = 0 := by
      have hneg : c ⟨0, by omega⟩ • eH = -(∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • (⟨(bH0 k).1, hH0_le (bH0 k).2⟩ : H)) := eq_neg_of_add_eq_zero_left hsum_H
      have hinf : c ⟨0, by omega⟩ • eH ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊓ H0sub := ⟨hmem_e, hneg ▸ Submodule.neg_mem _ hmem_H0⟩
      rw [hH0compl.inf_eq_bot, Submodule.mem_bot] at hinf; exact ⟨hinf, by rwa [hinf, zero_add] at hsum_H⟩
    have hc0 : c ⟨0, by omega⟩ = 0 := by
      rcases zmod2_eq_zero_or_one (c ⟨0, by omega⟩) with h0 | h1
      · exact h0
      · exfalso; rw [h1, one_smul] at hboth0
        exact he_ne (congrArg Subtype.val hboth0.1)
    have hcH0 : ∀ k : Fin M, c ⟨1 + s + k.1, by omega⟩ = 0 := by
      have h0 : ∑ k : Fin M, c ⟨1 + s + k.1, by omega⟩ • bH0 k = 0 := by
        apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
        have := congrArg Subtype.val hboth0.2; simpa [Submodule.coe_sum] using this
      exact (Fintype.linearIndependent_iff.mp bH0.linearIndependent) _ h0
    intro a
    by_cases ha0 : a.1 = 0
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact hc0
    · by_cases ha1 : a.1 < 1 + s
      · rw [show a = ⟨1 + (a.1 - 1), by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hc_f ⟨a.1 - 1, by omega⟩
      · rw [show a = ⟨1 + s + (a.1 - (1 + s)), by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hcH0 ⟨a.1 - (1 + s), by omega⟩
  have hvec_span : Submodule.span (ZMod 2) (Set.range vec) = ⊤ := by
    rw [eq_top_iff]; intro x _; let xH : E := x + ∑ j : Fin s, β j x • f j
    have hxH_mem : xH ∈ H := (Submodule.mem_iInf _).mpr fun i => by
      change β i (x + ∑ j : Fin s, β j x • f j) = 0; rw [map_add, map_sum, Finset.sum_eq_single i]
      · rw [map_smul, hf1 i, smul_eq_mul, mul_one, zmod2_add_self]
      · intro j _ hji; rw [map_smul, hf0 j i (Ne.symm hji), smul_zero]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    have hxH_decomp : (⟨xH, hxH_mem⟩ : H) ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊔ H0sub := by rw [hH0compl.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hxH_decomp with ⟨u, hu, w, hw, huw⟩; rcases Submodule.mem_span_singleton.mp hu with ⟨ce, rfl⟩; have hw_H0 : w.1 ∈ H0 := ⟨w, hw, rfl⟩; have hw_repr := bH0.sum_repr ⟨w.1, hw_H0⟩
    have hx_eq : x = (∑ j : Fin s, β j x • f j) + ce • e + ∑ k : Fin M, bH0.repr ⟨w.1, hw_H0⟩ k • (bH0 k).1 := by
      have hxH_eq : xH = ce • e + w.1 := congrArg Subtype.val huw.symm
      have hw_eq : w.1 = ∑ k : Fin M, bH0.repr ⟨w.1, hw_H0⟩ k • (bH0 k).1 := by have h := congrArg Subtype.val hw_repr; rw [Submodule.coe_sum] at h; simpa [Submodule.coe_smul_of_tower] using h.symm
      have hadd : x + xH = ∑ j : Fin s, β j x • f j := by
        dsimp only [xH]; rw [← add_assoc]
        have hxx : x + x = 0 := by have h := add_smul (1 : ZMod 2) (1 : ZMod 2) x; rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h; exact h.symm
        rw [hxx, zero_add]
      have hx2 : x = (∑ j : Fin s, β j x • f j) + xH := by
        rw [← hadd, add_assoc]
        have hxx : xH + xH = 0 := by have h := add_smul (1 : ZMod 2) (1 : ZMod 2) xH; rw [show (1 : ZMod 2) + 1 = 0 from rfl, zero_smul, one_smul] at h; exact h.symm
        rw [hxx, add_zero]
      have htmp : x = (∑ j : Fin s, β j x • f j) + ce • e + w.1 := hx2.trans (by rw [hxH_eq, add_assoc]); exact htmp.trans (congrArg (fun z => (∑ j : Fin s, β j x • f j) + ce • e + z) hw_eq)
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨1 + j.1, by omega⟩, ?_⟩
      dsimp only [vec]; simp only [show 1 + j.1 ≠ 0 by omega, ↓reduceDIte, show 1 + j.1 < 1 + s by omega]
      congr 1; exact Fin.ext (by dsimp only; omega)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, by omega⟩, by simp [vec]⟩)
    · refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨1 + s + k.1, by omega⟩, ?_⟩
      dsimp only [vec]; simp only [show 1 + s + k.1 ≠ 0 by omega, ↓reduceDIte, show ¬ 1 + s + k.1 < 1 + s by omega]
      congr 2; exact Fin.ext (by dsimp only; omega)
  let bE : Module.Basis (Fin (1 + s + M)) (ZMod 2) E := Module.Basis.mk hvec_li (le_of_eq hvec_span.symm)
  have hN : finrank (ZMod 2) E = 1 + s + M := by rw [Module.finrank_eq_card_basis bE, Fintype.card_fin]
  let eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2) := bE.equivFun
  have heAdapt_symm_single : ∀ a : Fin (1 + s + M), eAdapt.symm (Pi.single a 1) = vec a := fun a => by
    have h1 : eAdapt (vec a) = Pi.single a 1 := by
      have hba : bE a = vec a := by simp [bE]
      rw [← hba]; ext k; simp [eAdapt, Pi.single_apply, eq_comm]
    rw [← h1, eAdapt.symm_apply_apply]
  refine ⟨M, hN, eAdapt, ?_, ?_, ?_, ?_⟩
  · have h1 := heAdapt_symm_single ⟨0, by omega⟩
    have h0 : vec ⟨0, by omega⟩ = e := by simp [vec]
    rw [h0] at h1; rw [← h1, eAdapt.apply_symm_apply]
  · intro i j
    rw [heAdapt_symm_single, heAdapt_symm_single]; have h0 : vec ⟨0, by omega⟩ = e := by simp [vec]
    have h1 : vec ⟨1 + j.1, by omega⟩ = f j := by
      dsimp only [vec]; simp only [show 1 + j.1 ≠ 0 by omega, ↓reduceDIte, show 1 + j.1 < 1 + s by omega]
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [h0, h1]; exact hω_ef i j
  · intro i k
    rw [heAdapt_symm_single, heAdapt_symm_single]; have h0 : vec ⟨0, by omega⟩ = e := by simp [vec]
    have h1 : vec ⟨1 + s + k.1, by omega⟩ = (bH0 k).1 := by
      dsimp only [vec]; simp only [show 1 + s + k.1 ≠ 0 by omega, ↓reduceDIte, show ¬ 1 + s + k.1 < 1 + s by omega]
      congr 2; exact Fin.ext (by dsimp only; omega)
    rw [h0, h1]; have hmem : (bH0 k).1 ∈ H := hH0_le (bH0 k).2; rw [Submodule.mem_iInf] at hmem; exact hmem i
  · intro c
    -- Show `rank(∑ c_i ω_i) ≤ rank(∑ c_i ω_i|_{H0}) + 2 * s`, since `e ∈ rad(∑ c_i ω_i|_H)`!
    let B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • (ω i).bilin
    have hcodH : finrank (ZMod 2) E - finrank (ZMod 2) H ≤ s := codim_iInf_ker_le β; have hresH := finrank_range_restrict_ge B H
    -- On `H = span {e} ⊕ H0`, `B e y = 0` and `B y e = 0` for all `y ∈ H`, so `rank(B|_H) = rank(B|_{H0})`!
    have hBeH : ∀ y ∈ H, B e y = 0 := fun y hy => by
      simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rw [Submodule.mem_iInf] at hy
      exact Finset.sum_eq_zero fun i _ => by rw [show (ω i).bilin e y = 0 from hy i, mul_zero]
    have hBHe : ∀ y ∈ H, B y e = 0 := fun y hy => by
      simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rw [Submodule.mem_iInf] at hy
      exact Finset.sum_eq_zero fun i _ => by rw [(ω i).symm, show (ω i).bilin e y = 0 from hy i, mul_zero]
    have hrk_H_le_H0 : finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) ≤
        finrank (ZMod 2) (LinearMap.range (restrictBilin B H0)) := by
      -- Map `range(restrictBilin B H)` injectively into `range(restrictBilin B H0)` by restricting functionals to `H0`!
      let resH0 : (H →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (H0 →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp (Submodule.inclusion hH0_le)
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
      have hrg_sub : (LinearMap.range (restrictBilin B H)).map resH0 ≤ LinearMap.range (restrictBilin B H0) := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        have hx_decomp : x ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊔ H0sub := by rw [hH0compl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx_decomp with ⟨u, hu, w, hw, huw⟩; rcases Submodule.mem_span_singleton.mp hu with ⟨ce, rfl⟩
        refine ⟨⟨w.1, ⟨w, hw, rfl⟩⟩, LinearMap.ext fun y => ?_⟩
        change B w.1 y.1 = B x.1 y.1; have hx1 : x.1 = ce • e + w.1 := congrArg Subtype.val huw.symm
        rw [hx1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hBeH y.1 (hH0_le y.2), mul_zero, zero_add]
      have hinj_on : LinearMap.ker resH0 ⊓ LinearMap.range (restrictBilin B H) = ⊥ := by
        rw [eq_bot_iff]; rintro φ ⟨hker, x, rfl⟩; rw [Submodule.mem_bot]
        refine LinearMap.ext fun y => ?_
        have hy_decomp : y ∈ Submodule.span (ZMod 2) ({eH} : Set H) ⊔ H0sub := by rw [hH0compl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hy_decomp with ⟨u, hu, w, hw, huw⟩; rcases Submodule.mem_span_singleton.mp hu with ⟨ce, rfl⟩
        have hy1 : y.1 = ce • e + w.1 := congrArg Subtype.val huw.symm; change B x.1 y.1 = 0
        rw [hy1, map_add, map_smul, smul_eq_mul, hBHe x.1 x.2, mul_zero, zero_add]; exact LinearMap.congr_fun hker ⟨w.1, ⟨w, hw, rfl⟩⟩
      have hfin_eq : finrank (ZMod 2) ((LinearMap.range (restrictBilin B H)).map resH0) =
          finrank (ZMod 2) (LinearMap.range (restrictBilin B H)) := by
        let S := LinearMap.range (restrictBilin B H)
        let fMap : S →ₗ[ZMod 2] S.map resH0 :=
          { toFun := fun x => ⟨resH0 x.1, Submodule.mem_map_of_mem x.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add resH0 _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul resH0 _ _) }
        have hf_bij : Function.Bijective fMap := by
          refine ⟨fun ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ hEq => Subtype.ext ?_, ?_⟩
          · have h0 : resH0 (φ₁ - φ₂) = 0 := by
              rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
            have hmem : φ₁ - φ₂ ∈ LinearMap.ker resH0 ⊓ S := ⟨h0, Submodule.sub_mem _ hφ₁ hφ₂⟩; rw [hinj_on, Submodule.mem_bot, sub_eq_zero] at hmem; exact hmem
          · rintro ⟨ψ, φ, hφ, rfl⟩; exact ⟨⟨φ, hφ⟩, rfl⟩
        exact (LinearEquiv.ofBijective fMap hf_bij).finrank_eq.symm
      rw [← hfin_eq]; exact Submodule.finrank_mono hrg_sub
    -- Transport `restrictBilin B H0` to `pullBilinH0` via `bH0.equivFun`!
    have hrk_H0_eq : finrank (ZMod 2) (LinearMap.range (restrictBilin B H0)) =
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • pullBilinH0 eAdapt (ω i).bilin)) := by
      let eH0 : H0 ≃ₗ[ZMod 2] (Fin M → ZMod 2) := bH0.equivFun
      have hpad_eq : ∀ x : Fin M → ZMod 2,
          eAdapt.symm (padH0 s M x) = (eH0.symm x).1 := fun x => by
        have hvec_pad : padH0 s M x =
            ∑ k : Fin M, x k • (Pi.single ⟨1 + s + k.1, by omega⟩ (1 : ZMod 2) : Fin (1 + s + M) → ZMod 2) := by
          funext a; rw [Finset.sum_apply]; dsimp only [padH0, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hge : 1 + s ≤ a.1
          · simp only [hge, ↓reduceDIte]
            rw [Finset.sum_eq_single ⟨a.1 - (1 + s), by omega⟩]
            · simp [show (⟨1 + s + (a.1 - (1 + s)), by omega⟩ : Fin (1 + s + M)) = a from Fin.ext (by dsimp only; omega)]
            · intro k _ hk
              have hne : a ≠ ⟨1 + s + k.1, by omega⟩ := fun h => hk (Fin.ext (by have := congrArg Fin.val h; dsimp only at this ⊢; omega))
              simp [Pi.single_eq_of_ne hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hge, ↓reduceDIte]
            exact (Finset.sum_eq_zero fun k _ => by
              have hne : a ≠ ⟨1 + s + k.1, by omega⟩ := fun h => hge (by have := congrArg Fin.val h; dsimp only at this; omega)
              simp [Pi.single_eq_of_ne hne]).symm
        rw [hvec_pad, map_sum]
        have hsum_e : (∑ k : Fin M, eAdapt.symm (x k • Pi.single ⟨1 + s + k.1, by omega⟩ 1)) =
            ∑ k : Fin M, x k • (bH0 k).1 := Finset.sum_congr rfl fun k _ => by
          rw [map_smul, heAdapt_symm_single]; dsimp only [vec]; simp only [show 1 + s + k.1 ≠ 0 by omega, ↓reduceDIte, show ¬ 1 + s + k.1 < 1 + s by omega]
          have hidx : (⟨1 + s + k.1 - (1 + s), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
          rw [hidx]
        rw [hsum_e]
        have h2 : (eH0.symm x).1 = (∑ k : Fin M, x k • bH0 k).1 := by
          congr 1; exact (eH0.eq_symm_apply.mpr (by
            ext k; simp [eH0, bH0.equivFun_apply, map_sum, map_smul, bH0.repr_self, Finsupp.single_apply])).symm
        rw [h2, Submodule.coe_sum]; simp only [Submodule.coe_smul_of_tower]
      let eDual : (H0 →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ((Fin M → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp eH0.symm.toLinearMap
          invFun := fun ψ => ψ.comp eH0.toLinearMap
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
          left_inv := fun φ => LinearMap.ext fun x => by simp
          right_inv := fun ψ => LinearMap.ext fun y => by simp }
      have hrg : (LinearMap.range (restrictBilin B H0)).map eDual.toLinearMap =
          LinearMap.range (∑ i : Fin s, c i • pullBilinH0 eAdapt (ω i).bilin) := by
        ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨eH0 x, LinearMap.ext fun y => ?_⟩
          simp [eDual, restrictBilin, B, pullBilinH0, hpad_eq]
        · rintro ⟨x, rfl⟩
          refine ⟨restrictBilin B H0 (eH0.symm x), ⟨eH0.symm x, rfl⟩, LinearMap.ext fun y => ?_⟩
          simp [eDual, restrictBilin, B, pullBilinH0, hpad_eq]
      rw [← eDual.finrank_map_eq, hrg]
    change finrank (ZMod 2) (LinearMap.range B) ≤ _; omega

/-! ### 2.2 `ExtAlg` Block Decomposition (`Fin (1 + s + M)`), `TrivQFold`, and Master Theorem `Star(q, m)` -/

/-- `q`-element subsets of `Fin s`. -/
abbrev QSet (s q : ℕ) : Type := { I : Finset (Fin s) // I.card = q }

/-- The `q`-fold wedge operator `Ψ_{q, m}(C) = ∑_{|I| = q} C_I * ∏_{i ∈ I} ω_i` in `ExtAlg N`. -/
def qfoldWedge {N s q : ℕ} (ω : Fin s → ExtAlg N) (C : QSet s q → ExtAlg N) : ExtAlg N := ∑ I : QSet s q, C I * (∏ i ∈ I.1, ω i)

/-- Koszul-trivial `q`-fold syzygy submodule `TrivQFold s q m ω` inside `QSet s q → ExtAlg N`:
- For `m < 2`: `{0}` (`⊥`).
- For `m ≥ 2`: `𝔽₂`-span of:
  * Type 1 (`|I| = q, a ∈ I, α ∈ Λ^{m-2}`): `Pi.single I (α * ω a)`,
  * Type 2 (`|J| = q + 1, u, v ∈ J, α ∈ Λ^{m-2}`):
      `Pi.single (J \ {u}) (α * ω u) + Pi.single (J \ {v}) (α * ω v)`. -/
def trivQFoldSubmodule {N s : ℕ} (q m : ℕ) (ω : Fin s → ExtAlg N) : Submodule (ZMod 2) (QSet s q → ExtAlg N) :=
  if m < 2 then ⊥
  else
    Submodule.span (ZMod 2)
      ({ g : QSet s q → ExtAlg N |
          ∃ (I : QSet s q) (a : Fin s) (_ : a ∈ I.1) (α : ExtAlg N), ExtAlg.IsHomog (m - 2) α ∧ g = Pi.single I (α * ω a) } ∪
       { g : QSet s q → ExtAlg N |
          ∃ (J : Finset (Fin s)) (hJ : J.card = q + 1) (u v : Fin s) (hu : u ∈ J) (hv : v ∈ J) (α : ExtAlg N), ExtAlg.IsHomog (m - 2) α ∧
            g = Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩ : QSet s q) (α * ω u) +
                Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩ : QSet s q) (α * ω v) })

lemma mem_trivQFold_type1 {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    (I : QSet s q) {a : Fin s} (ha : a ∈ I.1) {α : ExtAlg N} (hα : ExtAlg.IsHomog (m - 2) α) :
    (Pi.single I (α * ω a) : QSet s q → ExtAlg N) ∈ trivQFoldSubmodule q m ω := by
  unfold trivQFoldSubmodule; simp only [show ¬ m < 2 by omega, ↓reduceIte]
  exact Submodule.subset_span (Or.inl ⟨I, a, ha, α, hα, rfl⟩)

lemma mem_trivQFold_type2 {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    (J : Finset (Fin s)) (hJ : J.card = q + 1) {u v : Fin s} (hu : u ∈ J) (hv : v ∈ J)
    {α : ExtAlg N} (hα : ExtAlg.IsHomog (m - 2) α) :
    (Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩ : QSet s q) (α * ω u) +
     Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩ : QSet s q) (α * ω v) :
       QSet s q → ExtAlg N) ∈ trivQFoldSubmodule q m ω := by
  unfold trivQFoldSubmodule; simp only [show ¬ m < 2 by omega, ↓reduceIte]
  exact Submodule.subset_span (Or.inr ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)

lemma qfoldWedge_add {N s q : ℕ} (ω : Fin s → ExtAlg N) (C₁ C₂ : QSet s q → ExtAlg N) :
    qfoldWedge ω (C₁ + C₂) = qfoldWedge ω C₁ + qfoldWedge ω C₂ := by
  simp only [qfoldWedge, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma qfoldWedge_smul {N s q : ℕ} (ω : Fin s → ExtAlg N) (c : ZMod 2) (C : QSet s q → ExtAlg N) :
    qfoldWedge ω (c • C) = c • qfoldWedge ω C := by
  simp only [qfoldWedge, Pi.smul_apply, ExtAlg.smul_mul_assoc', Finset.smul_sum]

/-- Every element of `trivQFoldSubmodule q m ω` is homogeneous of degree `m` and satisfies `qfoldWedge ω C = 0`! -/
lemma trivQFold_isHomog_and_syzygy {N s q m : ℕ} {ω : Fin s → ExtAlg N}
    (hω : ∀ i, ExtAlg.IsHomog 2 (ω i)) {C : QSet s q → ExtAlg N}
    (hC : C ∈ trivQFoldSubmodule q m ω) :
    (∀ I, ExtAlg.IsHomog m (C I)) ∧ qfoldWedge ω C = 0 := by
  by_cases hm : m < 2
  · unfold trivQFoldSubmodule at hC; simp only [hm, ↓reduceIte, Submodule.mem_bot] at hC
    subst hC; exact ⟨fun _ => ExtAlg.isHomog_zero m, by simp [qfoldWedge]⟩
  · unfold trivQFoldSubmodule at hC; simp only [hm, ↓reduceIte] at hC
    have hm2 : m - 2 + 2 = m := by omega
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hC
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · refine ⟨fun K => ?_, ?_⟩
        · by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; rw [← hm2]; exact ExtAlg.isHomog_mul hα (hω a)
          · simp only [Pi.single_eq_of_ne hKI]; exact ExtAlg.isHomog_zero m
        · unfold qfoldWedge
          rw [Finset.sum_eq_single I]
          · rw [Pi.single_eq_same, mul_assoc, ExtAlg.mul_prod_eq_zero_of_mem (by omega) (fun i _ => hω i) ha, mul_zero]
          · intro K _ hKI; rw [Pi.single_eq_of_ne hKI, zero_mul]
          · intro h; exact absurd (Finset.mem_univ I) h
      · let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        refine ⟨fun K => ExtAlg.isHomog_add ?_ ?_, ?_⟩
        · change ExtAlg.IsHomog m ((Pi.single Iu (α * ω u) : QSet s q → ExtAlg N) K)
          by_cases hK : K = Iu
          · subst hK; simp only [Pi.single_eq_same]; rw [← hm2]; exact ExtAlg.isHomog_mul hα (hω u)
          · simp only [Pi.single_eq_of_ne hK]; exact ExtAlg.isHomog_zero m
        · change ExtAlg.IsHomog m ((Pi.single Iv (α * ω v) : QSet s q → ExtAlg N) K)
          by_cases hK : K = Iv
          · subst hK; simp only [Pi.single_eq_same]; rw [← hm2]; exact ExtAlg.isHomog_mul hα (hω v)
          · simp only [Pi.single_eq_of_ne hK]; exact ExtAlg.isHomog_zero m
        · rw [qfoldWedge_add]
          have h1 : qfoldWedge ω (Pi.single Iu (α * ω u)) = α * (∏ i ∈ J, ω i) := by
            unfold qfoldWedge; rw [Finset.sum_eq_single Iu]
            · rw [Pi.single_eq_same, mul_assoc, Finset.mul_prod_erase J ω hu]
            · intro K _ hK; rw [Pi.single_eq_of_ne hK, zero_mul]
            · intro h; exact absurd (Finset.mem_univ Iu) h
          have h2 : qfoldWedge ω (Pi.single Iv (α * ω v)) = α * (∏ i ∈ J, ω i) := by
            unfold qfoldWedge; rw [Finset.sum_eq_single Iv]
            · rw [Pi.single_eq_same, mul_assoc, Finset.mul_prod_erase J ω hv]
            · intro K _ hK; rw [Pi.single_eq_of_ne hK, zero_mul]
            · intro h; exact absurd (Finset.mem_univ Iv) h
          rw [h1, h2, ExtAlg.add_self_eq_zero]
    · exact ⟨fun _ => ExtAlg.isHomog_zero m, by simp [qfoldWedge]⟩
    · intro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      exact ⟨fun I => ExtAlg.isHomog_add (hx1 I) (hy1 I), by rw [qfoldWedge_add, hx2, hy2, add_zero]⟩
    · intro c x _ ⟨hx1, hx2⟩
      exact ⟨fun I => ExtAlg.isHomog_smul c (hx1 I), by rw [qfoldWedge_smul, hx2, smul_zero]⟩

/-- Embeddings of `Fin s` and `Fin M` into `Fin (1 + s + M)` for the adapted basis `E = 𝔽₂·e ⊕ F ⊕ H₀`. -/
def embF (s M : ℕ) : Fin s ↪ Fin (1 + s + M) := ⟨fun j => ⟨1 + j.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

def embH (s M : ℕ) : Fin M ↪ Fin (1 + s + M) := ⟨fun k => ⟨1 + s + k.1, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩

@[simp] lemma embF_val (s M : ℕ) (j : Fin s) : (embF s M j).1 = 1 + j.1 := rfl
@[simp] lemma embH_val (s M : ℕ) (k : Fin M) : (embH s M k).1 = 1 + s + k.1 := rfl

/-- Lift `g : ExtAlg M` into `ExtAlg (1 + s + M)` supported on `range (embH s M)`. -/
def liftH {s M : ℕ} (g : ExtAlg M) : ExtAlg (1 + s + M) :=
  ⟨fun U =>
    if h : ∀ x ∈ U, 1 + s ≤ x.1 then
      g.coeff (U.attach.image fun x => ⟨x.1.1 - (1 + s), by have := h x.1 x.2; omega⟩)
    else 0⟩

/-- Project `f : ExtAlg (1 + s + M)` onto the `ε * φ_S` component in `ExtAlg M` (`coeffA f S`). -/
def coeffA {s M : ℕ} (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : ExtAlg M := ⟨fun U => f.coeff (insert ⟨0, by omega⟩ (S.map (embF s M) ∪ U.map (embH s M)))⟩

/-- Project `f : ExtAlg (1 + s + M)` onto the pure-`φ_S` (no `ε`) component in `ExtAlg M` (`coeffB f S`). -/
def coeffB {s M : ℕ} (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : ExtAlg M := ⟨fun U => f.coeff (S.map (embF s M) ∪ U.map (embH s M))⟩

@[simp] lemma coeffA_zero {s M : ℕ} (S : Finset (Fin s)) : coeffA (0 : ExtAlg (1 + s + M)) S = 0 := rfl
@[simp] lemma coeffB_zero {s M : ℕ} (S : Finset (Fin s)) : coeffB (0 : ExtAlg (1 + s + M)) S = 0 := rfl

lemma coeffA_add {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffA (f + g) S = coeffA f S + coeffA g S := rfl

lemma coeffB_add {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffB (f + g) S = coeffB f S + coeffB g S := rfl

lemma coeffA_smul {s M : ℕ} (c : ZMod 2) (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffA (c • f) S = c • coeffA f S := rfl

lemma coeffB_smul {s M : ℕ} (c : ZMod 2) (f : ExtAlg (1 + s + M)) (S : Finset (Fin s)) : coeffB (c • f) S = c • coeffB f S := rfl

lemma coeffA_sum {s M : ℕ} {ι : Type*} (t : Finset ι) (f : ι → ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffA (∑ i ∈ t, f i) S = ∑ i ∈ t, coeffA (f i) S := by
  ext U; simp [coeffA, ExtAlg.coeff_sum]

lemma coeffB_sum {s M : ℕ} {ι : Type*} (t : Finset ι) (f : ι → ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffB (∑ i ∈ t, f i) S = ∑ i ∈ t, coeffB (f i) S := by
  ext U; simp [coeffB, ExtAlg.coeff_sum]

/-- Disjointness of `idx0`, `embF`, and `embH` images inside `Fin (1 + s + M)`. -/
private lemma disjoint_embF_embH {s M : ℕ} (S : Finset (Fin s)) (U : Finset (Fin M)) : Disjoint (S.map (embF s M)) (U.map (embH s M)) :=
  Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_map.mp h1 with ⟨j, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨k, _, hEq⟩; have := congrArg Fin.val hEq; simp only [embF_val, embH_val] at this; omega

private lemma zero_notMem_embF_union_embH {s M : ℕ} (S : Finset (Fin s)) (U : Finset (Fin M)) :
    (⟨0, by omega⟩ : Fin (1 + s + M)) ∉ S.map (embF s M) ∪ U.map (embH s M) := by
  intro hm; rcases Finset.mem_union.mp hm with h1 | h2
  · rcases Finset.mem_map.mp h1 with ⟨j, _, hEq⟩; have := congrArg Fin.val hEq; simp only [embF_val] at this; omega
  · rcases Finset.mem_map.mp h2 with ⟨k, _, hEq⟩; have := congrArg Fin.val hEq; simp only [embH_val] at this; omega

private lemma liftH_map_eq {s M : ℕ} (g : ExtAlg M) (U : Finset (Fin M)) :
    (liftH (s := s) g).coeff (U.map (embH s M)) = g.coeff U := by
  have hall : ∀ x ∈ U.map (embH s M), 1 + s ≤ x.1 := fun x hx => by
    rcases Finset.mem_map.mp hx with ⟨k, _, rfl⟩; simp only [embH_val]; omega
  change (if h : ∀ x ∈ U.map (embH s M), 1 + s ≤ x.1 then _ else 0) = g.coeff U
  split_ifs
  congr 1; ext k; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_map]
  constructor
  · rintro ⟨x, ⟨k', hk', rfl⟩, hEq⟩
    have : k' = k := Fin.ext (by have := congrArg Fin.val hEq; simp only [embH_val] at this; omega)
    rwa [← this]
  · intro hk; exact ⟨embH s M k, ⟨k, hk, rfl⟩, Fin.ext (by simp only [embH_val]; omega)⟩

lemma liftH_isHomog {s M m : ℕ} {g : ExtAlg M} (hg : ExtAlg.IsHomog m g) :
    ExtAlg.IsHomog m (liftH (s := s) g) := fun V hV => by
  simp only [liftH] at hV
  split_ifs at hV with hall
  · have hc := hg _ hV
    have hinj : Set.InjOn (fun x : {x // x ∈ V} => (⟨x.1.1 - (1 + s), by have := hall x.1 x.2; omega⟩ : Fin M))
        (V.attach : Set {x // x ∈ V}) := fun x₁ _ x₂ _ hEq => Subtype.ext <| Fin.ext (by
      have h1 := hall x₁.1 x₁.2; have h2 := hall x₂.1 x₂.2
      have hv := congrArg Fin.val hEq; dsimp only at hv; omega)
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hc; exact hc
  · exact absurd rfl hV

lemma liftH_mul {s M : ℕ} (g₁ g₂ : ExtAlg M) :
    liftH (s := s) (g₁ * g₂) = liftH (s := s) g₁ * liftH (s := s) g₂ := by
  ext V
  by_cases hall : ∀ x ∈ V, 1 + s ≤ x.1
  · let U : Finset (Fin M) := V.attach.image fun x => ⟨x.1.1 - (1 + s), by have := hall x.1 x.2; omega⟩
    have hV_eq : V = U.map (embH s M) := by
      ext x; simp only [Finset.mem_map, U, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hx; exact ⟨⟨x.1 - (1 + s), by have := hall x hx; omega⟩, ⟨x, hx, rfl⟩,
          Fin.ext (by have := hall x hx; simp only [embH_val]; omega)⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hEq : embH s M ⟨y.1 - (1 + s), by have := hall y hy; omega⟩ = y := Fin.ext (by have := hall y hy; simp only [embH_val]; omega)
        rwa [hEq]
    rw [hV_eq, liftH_map_eq, ExtAlg.mul_coeff, ExtAlg.mul_coeff]
    refine Finset.sum_bij (fun T _ => T.map (embH s M)) ?_ ?_ ?_ ?_
    · intro T hT; exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
    · intro T₁ _ T₂ _ hEq; ext k; constructor <;> intro hk
      · have : embH s M k ∈ T₂.map (embH s M) := hEq ▸ Finset.mem_map.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp this with ⟨k', hk', he⟩; exact ((embH s M).injective he) ▸ hk'
      · have : embH s M k ∈ T₁.map (embH s M) := hEq.symm ▸ Finset.mem_map.mpr ⟨k, hk, rfl⟩
        rcases Finset.mem_map.mp this with ⟨k', hk', he⟩; exact ((embH s M).injective he) ▸ hk'
    · intro W hW
      have hWU : W ⊆ U.map (embH s M) := Finset.mem_powerset.mp hW; let T : Finset (Fin M) := U.filter fun k => embH s M k ∈ W
      refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      ext x; simp only [Finset.mem_map, T, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨_, hkW⟩, rfl⟩; exact hkW
      · intro hxW; rcases Finset.mem_map.mp (hWU hxW) with ⟨k, hkU, rfl⟩; exact ⟨k, ⟨hkU, hxW⟩, rfl⟩
    · intro T _
      have hsdiff : U.map (embH s M) \ T.map (embH s M) = (U \ T).map (embH s M) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_map]
        constructor
        · rintro ⟨⟨k, hkU, rfl⟩, hnot⟩; exact ⟨k, ⟨hkU, fun hkT => hnot ⟨k, hkT, rfl⟩⟩, rfl⟩
        · rintro ⟨k, ⟨hkU, hkT⟩, rfl⟩; exact ⟨⟨k, hkU, rfl⟩, fun ⟨k', hk', he⟩ => hkT (((embH s M).injective he) ▸ hk')⟩
      rw [hsdiff, liftH_map_eq, liftH_map_eq]
  · change (if h : ∀ x ∈ V, 1 + s ≤ x.1 then _ else 0) = _
    simp only [hall, ↓reduceDIte, ExtAlg.mul_coeff]; symm; refine Finset.sum_eq_zero fun W _ => ?_; change (if h : ∀ x ∈ W, 1 + s ≤ x.1 then _ else 0) * (if h : ∀ x ∈ V \ W, 1 + s ≤ x.1 then _ else 0) = 0
    by_cases h1 : ∀ x ∈ W, 1 + s ≤ x.1
    · have h2 : ¬ ∀ x ∈ V \ W, 1 + s ≤ x.1 := fun h2 => hall fun x hx =>
        if hxW : x ∈ W then h1 x hxW else h2 x (Finset.mem_sdiff.mpr ⟨hx, hxW⟩)
      simp only [h2, ↓reduceDIte, mul_zero]
    · simp only [h1, ↓reduceDIte, zero_mul]

/-- Extensionality on `ExtAlg (1 + s + M)` via `coeffA` and `coeffB`! -/
lemma extAlg_eq_zero_of_coeffA_coeffB {s M : ℕ} {f : ExtAlg (1 + s + M)}
    (hA : ∀ S : Finset (Fin s), coeffA f S = 0)
    (hB : ∀ S : Finset (Fin s), coeffB f S = 0) : f = 0 := by
  ext V; let S : Finset (Fin s) := Finset.univ.filter fun j => embF s M j ∈ V; let U : Finset (Fin M) := Finset.univ.filter fun k => embH s M k ∈ V
  by_cases h0 : (⟨0, by omega⟩ : Fin (1 + s + M)) ∈ V
  · have hV : V = insert ⟨0, by omega⟩ (S.map (embF s M) ∪ U.map (embH s M)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_map, S, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hx0 : x.1 = 0
        · exact Or.inl (Fin.ext hx0)
        · by_cases hx1 : x.1 < 1 + s
          · exact Or.inr (Or.inl ⟨⟨x.1 - 1, by omega⟩, by
              have hEq : embF s M ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp only [embF_val]; omega)
              rwa [hEq], Fin.ext (by simp only [embF_val]; omega)⟩)
          · exact Or.inr (Or.inr ⟨⟨x.1 - (1 + s), by omega⟩, by
              have hEq : embH s M ⟨x.1 - (1 + s), by omega⟩ = x := Fin.ext (by simp only [embH_val]; omega)
              rwa [hEq], Fin.ext (by simp only [embH_val]; omega)⟩)
      · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact h0
        · exact hj
        · exact hk
    rw [hV]; exact congrArg (fun g : ExtAlg M => g.coeff U) (hA S)
  · have hV : V = S.map (embF s M) ∪ U.map (embH s M) := by
      ext x; simp only [Finset.mem_union, Finset.mem_map, S, U, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx0 : x.1 ≠ 0 := fun hz => h0 ((Fin.ext hz : x = ⟨0, by omega⟩) ▸ hx)
        by_cases hx1 : x.1 < 1 + s
        · exact Or.inl ⟨⟨x.1 - 1, by omega⟩, by
            have hEq : embF s M ⟨x.1 - 1, by omega⟩ = x := Fin.ext (by simp only [embF_val]; omega)
            rwa [hEq], Fin.ext (by simp only [embF_val]; omega)⟩
        · exact Or.inr ⟨⟨x.1 - (1 + s), by omega⟩, by
            have hEq : embH s M ⟨x.1 - (1 + s), by omega⟩ = x := Fin.ext (by simp only [embH_val]; omega)
            rwa [hEq], Fin.ext (by simp only [embH_val]; omega)⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨k, hk, rfl⟩)
        · exact hj
        · exact hk
    rw [hV]; exact congrArg (fun g : ExtAlg M => g.coeff U) (hB S)

lemma coeffA_isHomog {s M m : ℕ} {f : ExtAlg (1 + s + M)} (hf : ExtAlg.IsHomog m f) (S : Finset (Fin s)) :
    (m < S.card + 1 → coeffA f S = 0) ∧ (S.card + 1 ≤ m → ExtAlg.IsHomog (m - 1 - S.card) (coeffA f S)) := by
  have hcard : ∀ U : Finset (Fin M),
      (insert (⟨0, by omega⟩ : Fin (1 + s + M)) (S.map (embF s M) ∪ U.map (embH s M))).card =
      1 + S.card + U.card := fun U => by
    rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH S U), Finset.card_union_of_disjoint (disjoint_embF_embH S U), Finset.card_map, Finset.card_map]; omega
  refine ⟨fun hlt => ?_, fun hle U hU => ?_⟩
  · ext U; by_contra hne
    have := hf _ hne; rw [hcard] at this; omega
  · have := hf _ hU; rw [hcard] at this; omega

lemma coeffB_isHomog {s M m : ℕ} {f : ExtAlg (1 + s + M)} (hf : ExtAlg.IsHomog m f) (S : Finset (Fin s)) :
    (m < S.card → coeffB f S = 0) ∧ (S.card ≤ m → ExtAlg.IsHomog (m - S.card) (coeffB f S)) := by
  have hcard : ∀ U : Finset (Fin M),
      (S.map (embF s M) ∪ U.map (embH s M)).card = S.card + U.card := fun U => by
    rw [Finset.card_union_of_disjoint (disjoint_embF_embH S U), Finset.card_map, Finset.card_map]
  refine ⟨fun hlt => ?_, fun hle U hU => ?_⟩
  · ext U; by_contra hne
    have := hf _ hne; rw [hcard] at this; omega
  · have := hf _ hU; rw [hcard] at this; omega

/-- Helper: every subset `W ⊆ S.map embF ∪ U.map embH` decomposes uniquely into `(S₁ ⊆ S, U₁ ⊆ U)`. -/
private lemma powerset_embF_union_embH_sum {s M : ℕ} (S : Finset (Fin s)) (U : Finset (Fin M))
    (F : Finset (Fin (1 + s + M)) → ZMod 2) :
    (∑ W ∈ (S.map (embF s M) ∪ U.map (embH s M)).powerset, F W) =
      ∑ S₁ ∈ S.powerset, ∑ U₁ ∈ U.powerset, F (S₁.map (embF s M) ∪ U₁.map (embH s M)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun W _ => (S.filter fun j => embF s M j ∈ W, U.filter fun k => embH s M k ∈ W))
    ?_ ?_ ?_ ?_
  · intro W _; exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  · intro W₁ hW₁ W₂ hW₂ hEq
    have h1 := (Prod.mk.inj hEq).1; have h2 := (Prod.mk.inj hEq).2; have hsub1 := Finset.mem_powerset.mp hW₁; have hsub2 := Finset.mem_powerset.mp hW₂; ext x; constructor <;> intro hx
    · rcases Finset.mem_union.mp (hsub1 hx) with hF | hH
      · rcases Finset.mem_map.mp hF with ⟨j, hjS, rfl⟩
        have : j ∈ S.filter fun j => embF s M j ∈ W₂ := h1 ▸ Finset.mem_filter.mpr ⟨hjS, hx⟩; exact (Finset.mem_filter.mp this).2
      · rcases Finset.mem_map.mp hH with ⟨k, hkU, rfl⟩
        have : k ∈ U.filter fun k => embH s M k ∈ W₂ := h2 ▸ Finset.mem_filter.mpr ⟨hkU, hx⟩; exact (Finset.mem_filter.mp this).2
    · rcases Finset.mem_union.mp (hsub2 hx) with hF | hH
      · rcases Finset.mem_map.mp hF with ⟨j, hjS, rfl⟩
        have : j ∈ S.filter fun j => embF s M j ∈ W₁ := h1.symm ▸ Finset.mem_filter.mpr ⟨hjS, hx⟩; exact (Finset.mem_filter.mp this).2
      · rcases Finset.mem_map.mp hH with ⟨k, hkU, rfl⟩
        have : k ∈ U.filter fun k => embH s M k ∈ W₁ := h2.symm ▸ Finset.mem_filter.mpr ⟨hkU, hx⟩; exact (Finset.mem_filter.mp this).2
  · intro ⟨S₁, U₁⟩ hSU
    have hS₁ := Finset.mem_powerset.mp (Finset.mem_product.mp hSU).1; have hU₁ := Finset.mem_powerset.mp (Finset.mem_product.mp hSU).2
    refine ⟨S₁.map (embF s M) ∪ U₁.map (embH s M), Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.map_subset_map.mpr hS₁) (Finset.map_subset_map.mpr hU₁)), Prod.ext ?_ ?_⟩
    · ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨j', hj', he⟩ | ⟨k, _, he⟩⟩
        · exact ((embF s M).injective he) ▸ hj'
        · exfalso; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
      · intro hj; exact ⟨hS₁ hj, Or.inl ⟨j, hj, rfl⟩⟩
    · ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨j, _, he⟩ | ⟨k', hk', he⟩⟩
        · exfalso; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
        · exact ((embH s M).injective he) ▸ hk'
      · intro hk; exact ⟨hU₁ hk, Or.inr ⟨k, hk, rfl⟩⟩
  · intro W hW
    have hsub := Finset.mem_powerset.mp hW; congr 1; ext x; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter]
    constructor
    · intro hx; rcases Finset.mem_union.mp (hsub hx) with hF | hH
      · rcases Finset.mem_map.mp hF with ⟨j, hjS, rfl⟩; exact Or.inl ⟨j, ⟨hjS, hx⟩, rfl⟩
      · rcases Finset.mem_map.mp hH with ⟨k, hkU, rfl⟩; exact Or.inr ⟨k, ⟨hkU, hx⟩, rfl⟩
    · rintro (⟨j, ⟨_, hj⟩, rfl⟩ | ⟨k, ⟨_, hk⟩, rfl⟩) <;> assumption

private lemma sdiff_embF_union_embH {s M : ℕ} {S₁ S : Finset (Fin s)} {U₁ U : Finset (Fin M)} :
    (S.map (embF s M) ∪ U.map (embH s M)) \ (S₁.map (embF s M) ∪ U₁.map (embH s M)) =
      (S \ S₁).map (embF s M) ∪ (U \ U₁).map (embH s M) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, hjS, rfl⟩ | ⟨k, hkU, rfl⟩, hnot⟩
    · exact Or.inl ⟨j, ⟨hjS, fun hj1 => hnot (Or.inl ⟨j, hj1, rfl⟩)⟩, rfl⟩
    · exact Or.inr ⟨k, ⟨hkU, fun hk1 => hnot (Or.inr ⟨k, hk1, rfl⟩)⟩, rfl⟩
  · rintro (⟨j, ⟨hjS, hj1⟩, rfl⟩ | ⟨k, ⟨hkU, hk1⟩, rfl⟩)
    · refine ⟨Or.inl ⟨j, hjS, rfl⟩, fun h => ?_⟩
      rcases h with ⟨j', hj', he⟩ | ⟨k', _, he⟩
      · exact hj1 (((embF s M).injective he) ▸ hj')
      · have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
    · refine ⟨Or.inr ⟨k, hkU, rfl⟩, fun h => ?_⟩
      rcases h with ⟨j', _, he⟩ | ⟨k', hk', he⟩
      · have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
      · exact hk1 (((embH s M).injective he) ▸ hk')

/-- **Master `coeffB` Product Formula:**
For ANY `f, g : ExtAlg (1 + s + M)` and ANY `S : Finset (Fin s)`:
`coeffB (f * g) S = ∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffB g (S \ S₁)`. -/
lemma coeffB_mul {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffB (f * g) S = ∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffB g (S \ S₁) := by
  ext U; simp only [coeffB, ExtAlg.mul_coeff, ExtAlg.coeff_sum]; rw [powerset_embF_union_embH_sum S U]
  refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun U₁ _ => ?_
  rw [sdiff_embF_union_embH]

/-- **Master `coeffA` Product Formula:**
For ANY `f, g : ExtAlg (1 + s + M)` and ANY `S : Finset (Fin s)`:
`coeffA (f * g) S = ∑ S₁ ∈ S.powerset, (coeffA f S₁ * coeffB g (S \ S₁) + coeffB f S₁ * coeffA g (S \ S₁))`. -/
lemma coeffA_mul {s M : ℕ} (f g : ExtAlg (1 + s + M)) (S : Finset (Fin s)) :
    coeffA (f * g) S =
      ∑ S₁ ∈ S.powerset, (coeffA f S₁ * coeffB g (S \ S₁) + coeffB f S₁ * coeffA g (S \ S₁)) := by
  ext U; simp only [coeffA, coeffB, ExtAlg.mul_coeff, ExtAlg.coeff_sum, ExtAlg.add_coeff]; let idx0 : Fin (1 + s + M) := ⟨0, by omega⟩
  let V : Finset (Fin (1 + s + M)) := S.map (embF s M) ∪ U.map (embH s M); have h0V : idx0 ∉ V := zero_notMem_embF_union_embH S U
  have hpow : (insert idx0 V).powerset = V.powerset ∪ V.powerset.image (insert idx0) := by
    ext W; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hW
      by_cases h0 : idx0 ∈ W
      · refine Or.inr ⟨W.erase idx0, fun x hx => ?_, Finset.insert_erase h0⟩
        have hmem := hW (Finset.mem_of_mem_erase hx); exact (Finset.mem_insert.mp hmem).resolve_left (Finset.ne_of_mem_erase hx)
      · exact Or.inl fun x hx => (Finset.mem_insert.mp (hW hx)).resolve_left fun hx0 => h0 (hx0 ▸ hx)
    · rintro (hW | ⟨W', hW', rfl⟩)
      · exact hW.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert idx0 hW'
  have hdisj : Disjoint V.powerset (V.powerset.image (insert idx0)) :=
    Finset.disjoint_left.mpr fun W h1 h2 => by
      rcases Finset.mem_image.mp h2 with ⟨W', _, rfl⟩; exact h0V (Finset.mem_powerset.mp h1 (Finset.mem_insert_self idx0 W'))
  have hinj : Set.InjOn (insert idx0) (V.powerset : Set (Finset (Fin (1 + s + M)))) :=
    fun W₁ h1 W₂ h2 hEq => by
      have h01 : idx0 ∉ W₁ := fun h => h0V (Finset.mem_powerset.mp h1 h); have h02 : idx0 ∉ W₂ := fun h => h0V (Finset.mem_powerset.mp h2 h); rw [← Finset.erase_insert h01, ← Finset.erase_insert h02, hEq]
  rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj, add_comm, ← Finset.sum_add_distrib]; change ∑ W ∈ V.powerset, _ = _; rw [powerset_embF_union_embH_sum S U]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U₁ _ => ?_
  have h0W : idx0 ∉ S₁.map (embF s M) ∪ U₁.map (embH s M) := zero_notMem_embF_union_embH S₁ U₁
  have hs1 : insert idx0 V \ insert idx0 (S₁.map (embF s M) ∪ U₁.map (embH s M)) =
      (S \ S₁).map (embF s M) ∪ (U \ U₁).map (embH s M) := by
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem h0V]; exact sdiff_embF_union_embH
  have hs2 : insert idx0 V \ (S₁.map (embF s M) ∪ U₁.map (embH s M)) =
      insert idx0 ((S \ S₁).map (embF s M) ∪ (U \ U₁).map (embH s M)) := by
    rw [Finset.insert_sdiff_of_notMem _ h0W]; exact congrArg (insert idx0) sdiff_embF_union_embH
  rw [hs1, hs2]

/-- In an adapted basis (`ω_i(e, f_j) = δ_{ij}`, `ω_i(e, H_0) = 0`), `coeffA (ωE i) S` is nonzero
ONLY at `S = {i}` where it equals `1 : ExtAlg M`! -/
lemma coeffA_adapted_omega {s M : ℕ} {ω : ExtAlg (1 + s + M)} (h2 : ExtAlg.IsHomog 2 ω)
    (i : Fin s)
    (hf : ∀ j : Fin s, ω.coeff ({⟨0, by omega⟩, embF s M j} : Finset (Fin (1 + s + M))) = if i = j then 1 else 0)
    (hH : ∀ k : Fin M, ω.coeff ({⟨0, by omega⟩, embH s M k} : Finset (Fin (1 + s + M))) = 0)
    (S : Finset (Fin s)) :
    coeffA ω S = if S = {i} then 1 else 0 := by
  ext U; simp only [coeffA]
  by_cases hU : U = ∅
  · subst hU
    by_cases hS : S = {i}
    · subst hS
      have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) (({i} : Finset (Fin s)).map (embF s M) ∪ (∅ : Finset (Fin M)).map (embH s M)) =
          {⟨0, by omega⟩, embF s M i} := by simp
      rw [hset, hf i]; simp
    · simp only [hS, ↓reduceIte, ExtAlg.zero_coeff]
      by_cases hSc : S.card = 1
      · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hSc
        have hij : i ≠ j := fun h => hS (by rw [h])
        have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) (({j} : Finset (Fin s)).map (embF s M) ∪ (∅ : Finset (Fin M)).map (embH s M)) =
            {⟨0, by omega⟩, embF s M j} := by simp
        rw [hset, hf j]; simp [hij]
      · by_contra hne
        have hc := h2 _ hne; rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH S ∅), Finset.map_empty, Finset.union_empty, Finset.card_map] at hc; omega
  · have hRHS : (if S = {i} then (1 : ExtAlg M) else 0).coeff U = 0 := by split_ifs <;> simp [hU]
    rw [hRHS]
    by_cases hS0 : S = ∅
    · subst hS0
      by_cases hUc : U.card = 1
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hUc
        have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) ((∅ : Finset (Fin s)).map (embF s M) ∪ ({k} : Finset (Fin M)).map (embH s M)) =
            {⟨0, by omega⟩, embH s M k} := by simp
        rw [hset, hH k]
      · by_contra hne
        have hc := h2 _ hne; rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH ∅ U), Finset.map_empty, Finset.empty_union, Finset.card_map] at hc; omega
    · by_contra hne
      have hc := h2 _ hne; rw [Finset.card_insert_of_notMem (zero_notMem_embF_union_embH S U), Finset.card_union_of_disjoint (disjoint_embF_embH S U), Finset.card_map, Finset.card_map] at hc
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0); have h2' : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU); omega

/-- Exact `coeffB` and `coeffA` of `∏ i ∈ I, ωE i` at `S = ∅` and `S = {a}`! -/
lemma coeffB_prod_empty {s M : ℕ} (ωE : Fin s → ExtAlg (1 + s + M)) (I : Finset (Fin s)) :
    coeffB (∏ i ∈ I, ωE i) ∅ = ∏ i ∈ I, coeffB (ωE i) ∅ := by
  classical
  induction I using Finset.induction_on with
  | empty => ext U; simp [coeffB]
  | insert a I ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, coeffB_mul]; simp [ih]

lemma coeffA_prod_adapted {s M : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (hA : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0) (I : Finset (Fin s)) :
    coeffA (∏ i ∈ I, ωE i) ∅ = 0 ∧
    ∀ a : Fin s, coeffA (∏ i ∈ I, ωE i) {a} = if a ∈ I then ∏ i ∈ I.erase a, coeffB (ωE i) ∅ else 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      refine ⟨?_, fun a => ?_⟩
      · ext U; simp [coeffA]
      · ext U; simp [coeffA]
  | insert b I hb ih =>
      refine ⟨?_, fun a => ?_⟩
      · rw [Finset.prod_insert hb, coeffA_mul]
        simp [hA b ∅, ih.1]
      · rw [Finset.prod_insert hb, coeffA_mul]
        have hpow : ({a} : Finset (Fin s)).powerset = {∅, {a}} := by ext T; simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton, Finset.subset_singleton_iff]
        have hne : (∅ : Finset (Fin s)) ≠ {a} := (Finset.singleton_ne_empty a).symm; rw [hpow, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
        simp only [Finset.sdiff_empty, Finset.sdiff_self, hA b ∅, show (∅ : Finset (Fin s)) ≠ {b} from (Finset.singleton_ne_empty b).symm,
          ↓reduceIte, zero_mul, zero_add, ih.1, mul_zero, add_zero, coeffB_prod_empty]
        by_cases hab : a = b
        · subst hab
          rw [hA a {a}]; simp only [↓reduceIte, one_mul, Finset.mem_insert_self, Finset.erase_insert hb, ih.2 a, hb, mul_zero, zero_add]
        · have hne_ab : ({a} : Finset (Fin s)) ≠ {b} := fun h => hab (Finset.singleton_injective h)
          rw [hA b {a}]; simp only [hne_ab, ↓reduceIte, zero_mul, add_zero, ih.2 a, Finset.mem_insert, hab, false_or]
          by_cases haI : a ∈ I
          · simp only [haI, ↓reduceIte, Finset.erase_insert_of_ne (Ne.symm hab), Finset.prod_insert (fun h => hb (Finset.mem_of_mem_erase h))]
          · simp [haI]

/-- Leading `coeffB` of a product when `f` has `coeffB f T = 0` for all `|T| < r`. -/
lemma coeffB_mul_leading {s M : ℕ} {f g : ExtAlg (1 + s + M)} {r : ℕ}
    (hfB : ∀ T : Finset (Fin s), T.card < r → coeffB f T = 0)
    (S : Finset (Fin s)) (hS : S.card = r) :
    coeffB (f * g) S = coeffB f S * coeffB g ∅ := by
  rw [coeffB_mul, Finset.sum_eq_single S]
  · simp
  · intro S₁ hS₁ hne
    have hlt : S₁.card < r := by have hss : S₁ ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS₁, hne⟩; have := Finset.card_lt_card hss; omega
    rw [hfB S₁ hlt, zero_mul]
  · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S)) hm

/-- Leading `coeffA` of `f * ∏ i ∈ I, ωE i` when `f` vanishes in `A` below `r` and in `B` below `r - 1`! -/
lemma coeffA_mul_prod_leading {s M : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0)
    {f : ExtAlg (1 + s + M)} {r : ℕ}
    (hfA : ∀ S : Finset (Fin s), S.card < r → coeffA f S = 0)
    (hfB : ∀ T : Finset (Fin s), T.card + 1 < r → coeffB f T = 0)
    (I : Finset (Fin s)) (S : Finset (Fin s)) (hS : S.card = r) :
    coeffA (f * ∏ i ∈ I, ωE i) S = coeffA f S * (∏ i ∈ I, coeffB (ωE i) ∅) +
      ∑ a ∈ S, (if a ∈ I then coeffB f (S.erase a) * (∏ i ∈ I.erase a, coeffB (ωE i) ∅) else 0) := by
  rw [coeffA_mul, Finset.sum_add_distrib]
  have hpart1 : (∑ S₁ ∈ S.powerset, coeffA f S₁ * coeffB (∏ i ∈ I, ωE i) (S \ S₁)) =
      coeffA f S * (∏ i ∈ I, coeffB (ωE i) ∅) := by
    rw [Finset.sum_eq_single S]
    · simp [coeffB_prod_empty]
    · intro S₁ hS₁ hne
      have hlt : S₁.card < r := by have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS₁, hne⟩); omega
      rw [hfA S₁ hlt, zero_mul]
    · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S)) hm
  have hpart2 : (∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffA (∏ i ∈ I, ωE i) (S \ S₁)) =
      ∑ a ∈ S, (if a ∈ I then coeffB f (S.erase a) * (∏ i ∈ I.erase a, coeffB (ωE i) ∅) else 0) := by
    have hfilt : (∑ S₁ ∈ S.powerset, coeffB f S₁ * coeffA (∏ i ∈ I, ωE i) (S \ S₁)) =
        ∑ S₁ ∈ S.powerset.filter (fun T => (S \ T).card = 1), coeffB f S₁ * coeffA (∏ i ∈ I, ωE i) (S \ S₁) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S₁ hS₁ hnot => ?_; have hsub := Finset.mem_powerset.mp hS₁
      have hcard_eq : S₁.card + (S \ S₁).card = r := by rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub, hS]
      have hne1 : (S \ S₁).card ≠ 1 := fun hc => hnot (Finset.mem_filter.mpr ⟨hS₁, hc⟩)
      by_cases h0 : (S \ S₁).card = 0
      · have hE : S \ S₁ = ∅ := Finset.card_eq_zero.mp h0
        rw [hE, (coeffA_prod_adapted ωE hA_om I).1, mul_zero]
      · have hlt : S₁.card + 1 < r := by omega
        rw [hfB S₁ hlt, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun S₁ hS₁ => (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose)
      ?_ ?_ ?_ ?_
    · intro S₁ hS₁
      set a := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose
      have hspec : S \ S₁ = {a} := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec
      have hmem : a ∈ S \ S₁ := by rw [hspec]; exact Finset.mem_singleton_self a
      exact (Finset.mem_sdiff.mp hmem).1
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hsub1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1; have hsub2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      have hs1 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec; have hs2 := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₂).2).choose_spec
      have hsd : S \ S₁ = S \ S₂ := by rw [hs1, hs2, hEq]
      rw [← Finset.sdiff_sdiff_eq_self hsub1, ← Finset.sdiff_sdiff_eq_self hsub2, hsd]
    · intro a ha
      have hsd : S \ S.erase a = {a} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨hxS, hnot⟩; by_contra hne; exact hnot ⟨hne, hxS⟩
        · rintro rfl; exact ⟨ha, fun h => h.1 rfl⟩
      have hmem : S.erase a ∈ S.powerset.filter (fun T => (S \ T).card = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset a S), by rw [hsd]; simp⟩
      refine ⟨S.erase a, hmem, ?_⟩
      have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hmem).2).choose_spec; exact (Finset.singleton_injective (hsd.symm.trans hspec)).symm
    · intro S₁ hS₁
      set a := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose
      have ha_eq : S \ S₁ = {a} := (Finset.card_eq_one.mp (Finset.mem_filter.mp hS₁).2).choose_spec; have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have hS1_eq : S₁ = S.erase a := by rw [← Finset.sdiff_sdiff_eq_self hsub, ha_eq]; exact Finset.sdiff_singleton_eq_erase a S
      rw [ha_eq, hS1_eq, (coeffA_prod_adapted ωE hA_om I).2 a]
      split_ifs <;> simp
  rw [hpart1, hpart2]

/-- Lifting lemma (Type B): lift any `g ∈ trivQFoldSubmodule q m₀ ω0` by multiplying its generators
by `φ_T` (`|T| = r`, `m₀ + r = m`) to obtain `G ∈ trivQFoldSubmodule q m ωE` matching `g` at
`coeffB · T`, vanishing in `coeffB` for all `|T'| < r` (and `T' ≠ T` of size `r`), and vanishing
in `coeffA` for all `|S| ≤ r`! -/
private lemma lift_trivQFold_B {s M q m r : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0)
    (T : Finset (Fin s)) (hT : T.card = r) (hr : r ≤ m)
    {g : QSet s q → ExtAlg M}
    (hg : g ∈ trivQFoldSubmodule q (m - r) (fun i => coeffB (ωE i) ∅)) :
    ∃ G ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r → coeffA (G I) S = 0) ∧ (∀ I T', T'.card < r → coeffB (G I) T' = 0) ∧
      (∀ I T', T'.card = r → coeffB (G I) T' = if T' = T then g I else 0) := by
  by_cases hmr : m - r < 2
  · unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte, Submodule.mem_bot] at hg
    subst hg; exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  · have hm2 : 2 ≤ m := by omega
    unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte] at hg; let φT : ExtAlg (1 + s + M) := ExtAlg.basisElem (T.map (embF s M))
    have hφT_hom : ExtAlg.IsHomog r φT := by have := ExtAlg.isHomog_basisElem (T.map (embF s M)); rwa [Finset.card_map, hT] at this
    have hφT_A : ∀ (α : ExtAlg M) (S : Finset (Fin s)), coeffA (φT * liftH α) S = 0 := fun α S => by
      ext U; simp only [coeffA, φT, ExtAlg.basisElem_mul_coeff, ExtAlg.zero_coeff]
      split_ifs with hsub
      · dsimp only [liftH]; split_ifs with hall
        · exfalso
          have h0 : (⟨0, by omega⟩ : Fin (1 + s + M)) ∈ insert ⟨0, by omega⟩ (S.map (embF s M) ∪ U.map (embH s M)) \ T.map (embF s M) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _, fun hm => by
              rcases Finset.mem_map.mp hm with ⟨j, _, he⟩; have := congrArg Fin.val he; simp only [embF_val] at this; omega⟩
          have := hall _ h0; dsimp only at this; omega
        · rfl
      · rfl
    have hφT_B : ∀ (α : ExtAlg M) (T' : Finset (Fin s)),
        coeffB (φT * liftH α) T' = if T' = T then α else 0 := fun α T' => by
      ext U; simp only [coeffB, φT, ExtAlg.basisElem_mul_coeff]
      by_cases hEq : T' = T
      · rcases hEq with rfl
        have hsub : T'.map (embF s M) ⊆ T'.map (embF s M) ∪ U.map (embH s M) := Finset.subset_union_left; simp only [hsub, ↓reduceIte]
        rw [Finset.union_sdiff_cancel_left (disjoint_embF_embH T' U), liftH_map_eq]
      · simp only [hEq, ↓reduceIte, ExtAlg.zero_coeff]
        split_ifs with hsub
        · dsimp only [liftH]; split_ifs with hall
          · exfalso; apply hEq
            have hTT' : T ⊆ T' := fun j hj => by
              rcases Finset.mem_union.mp (hsub (Finset.mem_map.mpr ⟨j, hj, rfl⟩)) with hF | hH
              · rcases Finset.mem_map.mp hF with ⟨j', hj', he⟩; exact ((embF s M).injective he) ▸ hj'
              · rcases Finset.mem_map.mp hH with ⟨k, _, he⟩; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
            have hT'T : T' ⊆ T := fun j hj => by
              by_contra hnot
              have hmem : embF s M j ∈ (T'.map (embF s M) ∪ U.map (embH s M)) \ T.map (embF s M) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩),
                  fun hm => by rcases Finset.mem_map.mp hm with ⟨j', hj', he⟩; exact hnot (((embF s M).injective he) ▸ hj')⟩
              have := hall _ hmem; simp only [embF_val] at this; omega
            exact Finset.Subset.antisymm hT'T hTT'
          · rfl
        · rfl
    have hmul_props : ∀ (α : ExtAlg M) (a : Fin s), (∀ S, S.card ≤ r → coeffA (φT * liftH α * ωE a) S = 0) ∧ (∀ T', T'.card < r → coeffB (φT * liftH α * ωE a) T' = 0) ∧
        (∀ T', T'.card = r → coeffB (φT * liftH α * ωE a) T' = if T' = T then α * coeffB (ωE a) ∅ else 0) := fun α a => by
      refine ⟨fun S hS => ?_, fun T' hT' => ?_, fun T' hT' => ?_⟩
      · rw [coeffA_mul]
        refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
        rw [hφT_A, zero_mul, zero_add, hφT_B]
        by_cases h1 : S₁ = T
        · rcases h1 with rfl
          have hsub : S₁ ⊆ S := Finset.mem_powerset.mp hS₁; have hEq : S₁ = S := Finset.eq_of_subset_of_card_le hsub (by omega)
          rcases hEq with rfl; simp only [↓reduceIte, Finset.sdiff_self, hA_om a ∅, show (∅ : Finset (Fin s)) ≠ {a} from (Finset.singleton_ne_empty a).symm, mul_zero]
        · simp [h1]
      · rw [coeffB_mul]
        refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
        rw [hφT_B]
        have hne : S₁ ≠ T := fun h => by
          have := Finset.card_le_card (Finset.mem_powerset.mp hS₁); rw [h, hT] at this; omega
        simp [hne]
      · rw [coeffB_mul]
        by_cases hEq : T' = T
        · rcases hEq with rfl; simp only [↓reduceIte]
          rw [Finset.sum_eq_single T']
          · simp [hφT_B]
          · intro S₁ _ hne; simp [hφT_B, hne]
          · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl T')) hm
        · simp only [hEq, ↓reduceIte]
          refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
          have hne : S₁ ≠ T := fun h => hEq (Finset.eq_of_subset_of_card_le (h ▸ Finset.mem_powerset.mp hS₁) (by omega)).symm; simp [hφT_B, hne]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · have hα_hom : ExtAlg.IsHomog (m - 2) (φT * liftH α) := by
          have := ExtAlg.isHomog_mul hφT_hom (liftH_isHomog hα)
          rwa [show r + (m - r - 2) = m - 2 by omega] at this
        refine ⟨Pi.single I (φT * liftH α * ωE a), mem_trivQFold_type1 hm2 I ha hα_hom, ?_, ?_, ?_⟩
        · intro K S hS; by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; exact (hmul_props α a).1 S hS
          · simp [Pi.single_eq_of_ne hKI]
        · intro K T' hT'; by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; exact (hmul_props α a).2.1 T' hT'
          · simp [Pi.single_eq_of_ne hKI]
        · intro K T' hT'; by_cases hKI : K = I
          · subst hKI; simp only [Pi.single_eq_same]; exact (hmul_props α a).2.2 T' hT'
          · simp [Pi.single_eq_of_ne hKI]
      · have hα_hom : ExtAlg.IsHomog (m - 2) (φT * liftH α) := by
          have := ExtAlg.isHomog_mul hφT_hom (liftH_isHomog hα)
          rwa [show r + (m - r - 2) = m - 2 by omega] at this
        let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        refine ⟨Pi.single Iu (φT * liftH α * ωE u) + Pi.single Iv (φT * liftH α * ωE v), mem_trivQFold_type2 hm2 J hJ hu hv hα_hom, ?_, ?_, ?_⟩
        · intro K S hS; simp only [Pi.add_apply, coeffA_add]
          have h1 : coeffA ((Pi.single Iu (φT * liftH α * ωE u) : QSet s q → ExtAlg _) K) S = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).1 S hS]
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffA ((Pi.single Iv (φT * liftH α * ωE v) : QSet s q → ExtAlg _) K) S = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).1 S hS]
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K T' hT'; simp only [Pi.add_apply, coeffB_add]
          have h1 : coeffB ((Pi.single Iu (φT * liftH α * ωE u) : QSet s q → ExtAlg _) K) T' = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.1 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffB ((Pi.single Iv (φT * liftH α * ωE v) : QSet s q → ExtAlg _) K) T' = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.1 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K T' hT'; simp only [Pi.add_apply, coeffB_add]
          have h1 : coeffB ((Pi.single Iu (φT * liftH α * ωE u) : QSet s q → ExtAlg _) K) T' =
              if T' = T then (Pi.single Iu (α * coeffB (ωE u) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.2 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffB ((Pi.single Iv (φT * liftH α * ωE v) : QSet s q → ExtAlg _) K) T' =
              if T' = T then (Pi.single Iv (α * coeffB (ωE v) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.2 T' hT']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2]; by_cases hEq : T' = T <;> simp [hEq, Iu, Iv]
    · exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
    · rintro x y _ _ ⟨Gx, hGx, hAx, hBx1, hBx2⟩ ⟨Gy, hGy, hAy, hBy1, hBy2⟩
      refine ⟨Gx + Gy, Submodule.add_mem _ hGx hGy,
        fun I S hS => by simp [coeffA_add, hAx I S hS, hAy I S hS],
        fun I T' hT' => by simp [coeffB_add, hBx1 I T' hT', hBy1 I T' hT'],
        fun I T' hT' => by simp only [Pi.add_apply, coeffB_add, hBx2 I T' hT', hBy2 I T' hT']; split_ifs <;> simp⟩
    · rintro c x _ ⟨Gx, hGx, hAx, hBx1, hBx2⟩
      refine ⟨c • Gx, Submodule.smul_mem _ c hGx,
        fun I S hS => by simp [coeffA_smul, hAx I S hS],
        fun I T' hT' => by simp [coeffB_smul, hBx1 I T' hT'],
        fun I T' hT' => by simp only [Pi.smul_apply, coeffB_smul, hBx2 I T' hT']; split_ifs <;> simp⟩

/-- Lifting lemma (Type A): lift any `g ∈ trivQFoldSubmodule q (m - 1 - r) ω0` by multiplying its
generators by `ε * φ_S` (`|S| = r`, `r + 1 ≤ m`) to obtain `G ∈ trivQFoldSubmodule q m ωE`
whose `coeffB` is **IDENTICALLY ZERO**, `coeffA` vanishes below `r`, and `coeffA · S' = if S' = S then g else 0`! -/
private lemma lift_trivQFold_A {s M q m r : ℕ} (ωE : Fin s → ExtAlg (1 + s + M))
    (S : Finset (Fin s)) (hS : S.card = r) (hr : r + 1 ≤ m)
    {g : QSet s q → ExtAlg M}
    (hg : g ∈ trivQFoldSubmodule q (m - 1 - r) (fun i => coeffB (ωE i) ∅)) :
    ∃ G ∈ trivQFoldSubmodule q m ωE, (∀ I T, coeffB (G I) T = 0) ∧ (∀ I S', S'.card < r → coeffA (G I) S' = 0) ∧
      (∀ I S', S'.card = r → coeffA (G I) S' = if S' = S then g I else 0) := by
  by_cases hmr : m - 1 - r < 2
  · unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte, Submodule.mem_bot] at hg
    subst hg; exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  · have hm2 : 2 ≤ m := by omega
    unfold trivQFoldSubmodule at hg; simp only [hmr, ↓reduceIte] at hg; let εφS : ExtAlg (1 + s + M) := ExtAlg.basisElem (insert ⟨0, by omega⟩ (S.map (embF s M)))
    have hεφS_hom : ExtAlg.IsHomog (r + 1) εφS := by
      have h0 : (⟨0, by omega⟩ : Fin (1 + s + M)) ∉ S.map (embF s M) := fun hm => by
        rcases Finset.mem_map.mp hm with ⟨j, _, he⟩; have := congrArg Fin.val he; simp only [embF_val] at this; omega
      have := ExtAlg.isHomog_basisElem (insert ⟨0, by omega⟩ (S.map (embF s M)))
      rwa [Finset.card_insert_of_notMem h0, Finset.card_map, hS] at this
    have hεφS_B : ∀ (α : ExtAlg M) (T : Finset (Fin s)), coeffB (εφS * liftH α) T = 0 := fun α T => by
      ext U; simp only [coeffB, εφS, ExtAlg.basisElem_mul_coeff, ExtAlg.zero_coeff]
      split_ifs with hsub
      · exfalso; exact zero_notMem_embF_union_embH T U (hsub (Finset.mem_insert_self _ _))
      · rfl
    have hεφS_A : ∀ (α : ExtAlg M) (S' : Finset (Fin s)),
        coeffA (εφS * liftH α) S' = if S' = S then α else 0 := fun α S' => by
      ext U; simp only [coeffA, εφS, ExtAlg.basisElem_mul_coeff]
      by_cases hEq : S' = S
      · rcases hEq with rfl
        have hsub : insert (⟨0, by omega⟩ : Fin (1 + s + M)) (S'.map (embF s M)) ⊆
            insert ⟨0, by omega⟩ (S'.map (embF s M) ∪ U.map (embH s M)) :=
          Finset.insert_subset_insert _ Finset.subset_union_left
        simp only [hsub, ↓reduceIte]; rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem (zero_notMem_embF_union_embH S' U), Finset.union_sdiff_cancel_left (disjoint_embF_embH S' U), liftH_map_eq]
      · simp only [hEq, ↓reduceIte, ExtAlg.zero_coeff]
        split_ifs with hsub
        · dsimp only [liftH]; split_ifs with hall
          · exfalso; apply hEq
            have hSS' : S ⊆ S' := fun j hj => by
              have hm := hsub (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)); rcases Finset.mem_insert.mp hm with h0 | hU
              · have := congrArg Fin.val h0; simp only [embF_val] at this; omega
              · rcases Finset.mem_union.mp hU with hF | hH
                · rcases Finset.mem_map.mp hF with ⟨j', hj', he⟩; exact ((embF s M).injective he) ▸ hj'
                · rcases Finset.mem_map.mp hH with ⟨k, _, he⟩; have := congrArg Fin.val he; simp only [embF_val, embH_val] at this; omega
            have hS'S : S' ⊆ S := fun j hj => by
              by_contra hnot
              have hmem : embF s M j ∈ insert (⟨0, by omega⟩ : Fin (1 + s + M)) (S'.map (embF s M) ∪ U.map (embH s M)) \
                  insert ⟨0, by omega⟩ (S.map (embF s M)) :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)),
                  fun hm => by
                    rcases Finset.mem_insert.mp hm with h0 | hF
                    · have := congrArg Fin.val h0; simp only [embF_val] at this; omega
                    · rcases Finset.mem_map.mp hF with ⟨j', hj', he⟩; exact hnot (((embF s M).injective he) ▸ hj')⟩
              have := hall _ hmem; simp only [embF_val] at this; omega
            exact Finset.Subset.antisymm hS'S hSS'
          · rfl
        · rfl
    have hmul_props : ∀ (α : ExtAlg M) (a : Fin s), (∀ T, coeffB (εφS * liftH α * ωE a) T = 0) ∧ (∀ S', S'.card < r → coeffA (εφS * liftH α * ωE a) S' = 0) ∧
        (∀ S', S'.card = r → coeffA (εφS * liftH α * ωE a) S' = if S' = S then α * coeffB (ωE a) ∅ else 0) := fun α a => by
      refine ⟨fun T => by rw [coeffB_mul]; exact Finset.sum_eq_zero fun S₁ _ => by rw [hεφS_B, zero_mul],
        fun S' hS' => ?_, fun S' hS' => ?_⟩
      · rw [coeffA_mul]
        refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
        rw [hεφS_B, zero_mul, add_zero, hεφS_A]
        have hne : S₁ ≠ S := fun h => by
          have := Finset.card_le_card (Finset.mem_powerset.mp hS₁); rw [h, hS] at this; omega
        simp [hne]
      · rw [coeffA_mul]
        by_cases hEq : S' = S
        · rcases hEq with rfl; simp only [↓reduceIte]
          rw [Finset.sum_eq_single S']
          · simp [hεφS_A, hεφS_B]
          · intro S₁ _ hne; simp [hεφS_A, hεφS_B, hne]
          · intro hm; exact absurd (Finset.mem_powerset.mpr (le_refl S')) hm
        · simp only [hEq, ↓reduceIte]
          refine Finset.sum_eq_zero fun S₁ hS₁ => ?_
          have hne : S₁ ≠ S := fun h => hEq (Finset.eq_of_subset_of_card_le (h ▸ Finset.mem_powerset.mp hS₁) (by omega)).symm; simp [hεφS_A, hεφS_B, hne]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · have hα_hom : ExtAlg.IsHomog (m - 2) (εφS * liftH α) := by
          have := ExtAlg.isHomog_mul hεφS_hom (liftH_isHomog hα)
          rwa [show r + 1 + (m - 1 - r - 2) = m - 2 by omega] at this
        refine ⟨Pi.single I (εφS * liftH α * ωE a), mem_trivQFold_type1 hm2 I ha hα_hom, ?_, ?_, ?_⟩
        · intro K T; by_cases hK : K = I
          · subst hK; simp [(hmul_props α a).1 T]
          · simp [Pi.single_eq_of_ne hK]
        · intro K S' hS'; by_cases hK : K = I
          · subst hK; simp [(hmul_props α a).2.1 S' hS']
          · simp [Pi.single_eq_of_ne hK]
        · intro K S' hS'; by_cases hK : K = I
          · subst hK; simp [(hmul_props α a).2.2 S' hS']
          · simp [Pi.single_eq_of_ne hK]
      · have hα_hom : ExtAlg.IsHomog (m - 2) (εφS * liftH α) := by
          have := ExtAlg.isHomog_mul hεφS_hom (liftH_isHomog hα)
          rwa [show r + 1 + (m - 1 - r - 2) = m - 2 by omega] at this
        let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        refine ⟨Pi.single Iu (εφS * liftH α * ωE u) + Pi.single Iv (εφS * liftH α * ωE v), mem_trivQFold_type2 hm2 J hJ hu hv hα_hom, ?_, ?_, ?_⟩
        · intro K T; simp only [Pi.add_apply, coeffB_add]
          have h1 : coeffB ((Pi.single Iu (εφS * liftH α * ωE u) : QSet s q → ExtAlg _) K) T = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).1 T]
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffB ((Pi.single Iv (εφS * liftH α * ωE v) : QSet s q → ExtAlg _) K) T = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).1 T]
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K S' hS'; simp only [Pi.add_apply, coeffA_add]
          have h1 : coeffA ((Pi.single Iu (εφS * liftH α * ωE u) : QSet s q → ExtAlg _) K) S' = 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.1 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffA ((Pi.single Iv (εφS * liftH α * ωE v) : QSet s q → ExtAlg _) K) S' = 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.1 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2, add_zero]
        · intro K S' hS'; simp only [Pi.add_apply, coeffA_add]
          have h1 : coeffA ((Pi.single Iu (εφS * liftH α * ωE u) : QSet s q → ExtAlg _) K) S' =
              if S' = S then (Pi.single Iu (α * coeffB (ωE u) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iu; · subst hK; simp [(hmul_props α u).2.2 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          have h2 : coeffA ((Pi.single Iv (εφS * liftH α * ωE v) : QSet s q → ExtAlg _) K) S' =
              if S' = S then (Pi.single Iv (α * coeffB (ωE v) ∅) : QSet s q → ExtAlg M) K else 0 := by
            by_cases hK : K = Iv; · subst hK; simp [(hmul_props α v).2.2 S' hS']
            · simp [Pi.single_eq_of_ne hK]
          rw [h1, h2]; by_cases hEq : S' = S <;> simp [hEq, Iu, Iv]
    · exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
    · rintro x y _ _ ⟨Gx, hGx, hBx, hAx1, hAx2⟩ ⟨Gy, hGy, hBy, hAy1, hAy2⟩
      refine ⟨Gx + Gy, Submodule.add_mem _ hGx hGy,
        fun I T => by simp [coeffB_add, hBx I T, hBy I T],
        fun I S' hS' => by simp [coeffA_add, hAx1 I S' hS', hAy1 I S' hS'],
        fun I S' hS' => by simp only [Pi.add_apply, coeffA_add, hAx2 I S' hS', hAy2 I S' hS']; split_ifs <;> simp⟩
    · rintro c x _ ⟨Gx, hGx, hBx, hAx1, hAx2⟩
      refine ⟨c • Gx, Submodule.smul_mem _ c hGx,
        fun I T => by simp [coeffB_smul, hBx I T],
        fun I S' hS' => by simp [coeffA_smul, hAx1 I S' hS'],
        fun I S' hS' => by simp only [Pi.smul_apply, coeffA_smul, hAx2 I S' hS']; split_ifs <;> simp⟩

/-! ### 2.3 Master Inductive Rigidity Theorem `Star(q, m)` and Coordinate-Free All-`(s, k)` Rigidity -/

/-- Pullback of an `Alt2FormOn` along a linear map `L : E₂ →ₗ[ZMod 2] E₁`. -/
def pullAlt2 {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂]
    (L : E₂ →ₗ[ZMod 2] E₁) (α : Alt2FormOn E₁) : Alt2FormOn E₂ where
  bilin :=
    { toFun := fun x => (α.bilin (L x)).comp L
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by simp [map_add]
      map_smul' := fun r x => LinearMap.ext fun y => by simp [map_smul] }
  alt x := α.alt (L x)

lemma alt2ToAltForm_pullAlt2 {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂]
    (L : E₂ →ₗ[ZMod 2] E₁) (α : Alt2FormOn E₁) :
    alt2ToAltForm (pullAlt2 L α) = (alt2ToAltForm α).compLinearMap L := by
  ext v; rfl

/-- Coordinate change on `ExtAlg` induced by a linear equivalence `e : (Fin N₁ → ZMod 2) ≃ₗ (Fin N₂ → ZMod 2)`. -/
def mapExt {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f : ExtAlg N₁) : ExtAlg N₂ := toExtAlg ((ofExtAlg m f).compLinearMap e.symm.toLinearMap)

private lemma mapExt_isHomog {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f : ExtAlg N₁) : ExtAlg.IsHomog m (mapExt e m f) := toExtAlg_isHomog _

private lemma mapExt_zero {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) :
    mapExt e m 0 = 0 := by
  dsimp only [mapExt]; have h0 : ofExtAlg m (0 : ExtAlg N₁) = 0 := by simp [ofExtAlg]
  rw [h0]; have h1 : (0 : AltFormOn (Fin N₁ → ZMod 2) m).compLinearMap e.symm.toLinearMap = 0 := by ext v; rfl
  rw [h1]; ext S; simp [toExtAlg]

private lemma mapExt_add {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f g : ExtAlg N₁) :
    mapExt e m (f + g) = mapExt e m f + mapExt e m g := by
  dsimp only [mapExt]; rw [ofExtAlg_add]
  have h1 : (ofExtAlg m f + ofExtAlg m g).compLinearMap e.symm.toLinearMap =
      (ofExtAlg m f).compLinearMap e.symm.toLinearMap + (ofExtAlg m g).compLinearMap e.symm.toLinearMap := by ext v; rfl
  rw [h1, toExtAlg_add]

private lemma mapExt_smul {N₁ N₂ : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ)
    (c : ZMod 2) (f : ExtAlg N₁) : mapExt e m (c • f) = c • mapExt e m f := by
  dsimp only [mapExt]; rw [ofExtAlg_smul]
  have h1 : (c • ofExtAlg m f).compLinearMap e.symm.toLinearMap = c • (ofExtAlg m f).compLinearMap e.symm.toLinearMap := by ext v; rfl
  rw [h1, toExtAlg_smul]

private lemma mapExt_sum {N₁ N₂ : ℕ} {ι : Type*} (t : Finset ι)
    (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2)) (m : ℕ) (f : ι → ExtAlg N₁) :
    mapExt e m (∑ i ∈ t, f i) = ∑ i ∈ t, mapExt e m (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mapExt_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapExt_add, ih]

private lemma mapExt_mul {N₁ N₂ p q : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    {f g : ExtAlg N₁} (hf : ExtAlg.IsHomog p f) (hg : ExtAlg.IsHomog q g) :
    mapExt e (p + q) (f * g) = mapExt e p f * mapExt e q g := by
  have hfg : f * g = toExtAlg (wedgeAlt (ofExtAlg p f) (ofExtAlg q g)) := by rw [toExtAlg_wedgeAlt, toExtAlg_ofExtAlg hf, toExtAlg_ofExtAlg hg]
  dsimp only [mapExt]; rw [hfg, ofExtAlg_toExtAlg, wedgeAlt_compLinearMap, toExtAlg_wedgeAlt]

private lemma mapExt_toExtAlg {N₁ N₂ m : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (f : AltFormOn (Fin N₁ → ZMod 2) m) :
    mapExt e m (toExtAlg f) = toExtAlg (f.compLinearMap e.symm.toLinearMap) := by
  dsimp only [mapExt]; rw [ofExtAlg_toExtAlg]

private lemma mapExt_symm_mapExt {N₁ N₂ m : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    {f : ExtAlg N₁} (hf : ExtAlg.IsHomog m f) :
    mapExt e.symm m (mapExt e m f) = f := by
  dsimp only [mapExt]; rw [ofExtAlg_toExtAlg]
  have hcomp : ((ofExtAlg m f).compLinearMap e.symm.toLinearMap).compLinearMap e.symm.symm.toLinearMap = ofExtAlg m f := by ext v; simp
  rw [hcomp, toExtAlg_ofExtAlg hf]

private lemma mapExt_prod_deg2 {N₁ N₂ s : ℕ} (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (ω : Fin s → ExtAlg N₁) (hω : ∀ i, ExtAlg.IsHomog 2 (ω i)) (I : Finset (Fin s)) :
    mapExt e (I.card * 2) (∏ i ∈ I, ω i) = ∏ i ∈ I, mapExt e 2 (ω i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
      have h1 : (1 : ExtAlg N₁) = toExtAlg (AlternatingMap.constOfIsEmpty (ZMod 2) (Fin N₁ → ZMod 2) (Fin 0) (1 : ZMod 2)) := by
        ext U; dsimp only [toExtAlg]; by_cases hU : U.card = 0
        · have hE : U = ∅ := Finset.card_eq_zero.mp hU; subst hE; simp
        · have hne : U ≠ ∅ := fun h => hU (by rw [h]; simp); simp [hU, hne]
      rw [h1, mapExt_toExtAlg]; ext U; dsimp only [toExtAlg]; by_cases hU : U.card = 0
      · have hE : U = ∅ := Finset.card_eq_zero.mp hU; subst hE; simp
      · have hne : U ≠ ∅ := fun h => hU (by rw [h]; simp); simp [hU, hne]
  | insert a I ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hhom : ExtAlg.IsHomog (I.card * 2) (∏ i ∈ I, ω i) := ExtAlg.isHomog_prod I ω (fun i _ => hω i); have hEq : (I.card + 1) * 2 = 2 + I.card * 2 := by omega
      rw [hEq, mapExt_mul e (hω a) hhom, ih]

private lemma mapExt_qfoldWedge {N₁ N₂ s q m : ℕ}
    (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (ω : Fin s → ExtAlg N₁) (hω : ∀ i, ExtAlg.IsHomog 2 (ω i))
    (C : QSet s q → ExtAlg N₁) (hC : ∀ I, ExtAlg.IsHomog m (C I)) :
    mapExt e (m + q * 2) (qfoldWedge ω C) =
      qfoldWedge (fun i => mapExt e 2 (ω i)) (fun I => mapExt e m (C I)) := by
  unfold qfoldWedge; rw [mapExt_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hhom : ExtAlg.IsHomog (q * 2) (∏ i ∈ I.1, ω i) := by have := ExtAlg.isHomog_prod I.1 ω (fun i _ => hω i); rwa [I.2] at this
  rw [mapExt_mul e (hC I) hhom]; congr 1; have h := mapExt_prod_deg2 e ω hω I.1; rwa [I.2] at h

private lemma mapExt_trivQFold {N₁ N₂ s q m : ℕ}
    (e : (Fin N₁ → ZMod 2) ≃ₗ[ZMod 2] (Fin N₂ → ZMod 2))
    (ω : Fin s → ExtAlg N₁) (hω : ∀ i, ExtAlg.IsHomog 2 (ω i))
    {C : QSet s q → ExtAlg N₁} (hC : C ∈ trivQFoldSubmodule q m ω) :
    (fun I => mapExt e m (C I)) ∈ trivQFoldSubmodule q m (fun i => mapExt e 2 (ω i)) := by
  by_cases hm : m < 2
  · unfold trivQFoldSubmodule at hC ⊢; simp only [hm, ↓reduceIte, Submodule.mem_bot] at hC ⊢
    subst hC; funext I; exact mapExt_zero e m
  · have hm2 : 2 ≤ m := by omega
    have hm_eq : m - 2 + 2 = m := by omega
    unfold trivQFoldSubmodule at hC; simp only [hm, ↓reduceIte] at hC
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hC
    · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
      · have hEq : (fun K => mapExt e m ((Pi.single I (α * ω a) : QSet s q → ExtAlg N₁) K)) =
            Pi.single I (mapExt e (m - 2) α * mapExt e 2 (ω a)) := by
          funext K; by_cases hK : K = I
          · subst hK; simp only [Pi.single_eq_same]; conv_lhs => rw [← hm_eq, mapExt_mul e hα (hω a)]
          · simp only [Pi.single_eq_of_ne hK]; exact mapExt_zero e m
        rw [hEq]; exact mem_trivQFold_type1 hm2 I ha (mapExt_isHomog e _ α)
      · let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
        let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
        have hEq : (fun K => mapExt e m (((Pi.single Iu (α * ω u) + Pi.single Iv (α * ω v)) : QSet s q → ExtAlg N₁) K)) = Pi.single Iu (mapExt e (m - 2) α * mapExt e 2 (ω u)) +
            Pi.single Iv (mapExt e (m - 2) α * mapExt e 2 (ω v)) := by
          funext K; simp only [Pi.add_apply, mapExt_add]
          congr 1
          · by_cases hK : K = Iu
            · subst hK; simp only [Pi.single_eq_same]; conv_lhs => rw [← hm_eq, mapExt_mul e hα (hω u)]
            · simp only [Pi.single_eq_of_ne hK]; exact mapExt_zero e m
          · by_cases hK : K = Iv
            · subst hK; simp only [Pi.single_eq_same]; conv_lhs => rw [← hm_eq, mapExt_mul e hα (hω v)]
            · simp only [Pi.single_eq_of_ne hK]; exact mapExt_zero e m
        rw [hEq]; exact mem_trivQFold_type2 hm2 J hJ hu hv (mapExt_isHomog e _ α)
    · have h0 : (fun I : QSet s q => mapExt e m ((0 : QSet s q → ExtAlg N₁) I)) = 0 :=
        funext fun _ => mapExt_zero e m
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have : (fun I => mapExt e m ((x + y) I)) = (fun I => mapExt e m (x I)) + (fun I => mapExt e m (y I)) := funext fun I => mapExt_add e m (x I) (y I); rw [this]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      have : (fun I => mapExt e m ((c • x) I)) = c • (fun I => mapExt e m (x I)) := funext fun I => mapExt_smul e m c (x I); rw [this]; exact Submodule.smul_mem _ c hx

/-- Every coordinate of `C ∈ trivQFoldSubmodule q m ω` (`m ≥ 2`) lies in `∑ j, Λ^{m-2} * ω j`. -/
private lemma trivQFold_coord_mem_span_omega {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    {C : QSet s q → ExtAlg N} (hC : C ∈ trivQFoldSubmodule q m ω) (I : QSet s q) :
    ∃ E : Fin s → ExtAlg N, (∀ j, ExtAlg.IsHomog (m - 2) (E j)) ∧ C I = ∑ j : Fin s, E j * ω j := by
  unfold trivQFoldSubmodule at hC; simp only [show ¬ m < 2 by omega, ↓reduceIte] at hC
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hC
  · rintro g (⟨K, a, _, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
    · by_cases hIK : I = K
      · subst hIK
        refine ⟨Pi.single a α, fun j => ?_, ?_⟩
        · by_cases hj : j = a
          · subst hj; simpa using hα
          · rw [Pi.single_eq_of_ne hj]; exact ExtAlg.isHomog_zero _
        · rw [Pi.single_eq_same, Finset.sum_eq_single a]
          · simp
          · intro j _ hja; simp [Pi.single_eq_of_ne hja]
          · intro hm; exact absurd (Finset.mem_univ a) hm
      · exact ⟨0, fun _ => ExtAlg.isHomog_zero _, by simp [Pi.single_eq_of_ne hIK]⟩
    · let Iu : QSet s q := ⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩
      let Iv : QSet s q := ⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩
      let E₁ : Fin s → ExtAlg N := if I = Iu then Pi.single u α else 0; let E₂ : Fin s → ExtAlg N := if I = Iv then Pi.single v α else 0
      refine ⟨E₁ + E₂, fun j => ExtAlg.isHomog_add ?_ ?_, ?_⟩
      · dsimp only [E₁]; split_ifs
        · by_cases hj : j = u
          · subst hj; simpa using hα
          · rw [Pi.single_eq_of_ne hj]; exact ExtAlg.isHomog_zero _
        · exact ExtAlg.isHomog_zero _
      · dsimp only [E₂]; split_ifs
        · by_cases hj : j = v
          · subst hj; simpa using hα
          · rw [Pi.single_eq_of_ne hj]; exact ExtAlg.isHomog_zero _
        · exact ExtAlg.isHomog_zero _
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        congr 1
        · change (Pi.single Iu (α * ω u) : QSet s q → ExtAlg N) I = ∑ j, E₁ j * ω j
          dsimp only [E₁]; by_cases hI : I = Iu
          · simp only [hI, ↓reduceIte, Pi.single_eq_same]
            rw [Finset.sum_eq_single u]; · simp
            · intro j _ hju; simp [Pi.single_eq_of_ne hju]
            · intro hm; exact absurd (Finset.mem_univ u) hm
          · simp [hI]
        · change (Pi.single Iv (α * ω v) : QSet s q → ExtAlg N) I = ∑ j, E₂ j * ω j
          dsimp only [E₂]; by_cases hI : I = Iv
          · simp only [hI, ↓reduceIte, Pi.single_eq_same]
            rw [Finset.sum_eq_single v]; · simp
            · intro j _ hjv; simp [Pi.single_eq_of_ne hjv]
            · intro hm; exact absurd (Finset.mem_univ v) hm
          · simp [hI]
  · exact ⟨0, fun _ => ExtAlg.isHomog_zero _, by simp⟩
  · rintro x y _ _ ⟨Ex, hEx1, hEx2⟩ ⟨Ey, hEy1, hEy2⟩
    exact ⟨Ex + Ey, fun j => ExtAlg.isHomog_add (hEx1 j) (hEy1 j), by
      simp [Pi.add_apply, hEx2, hEy2, add_mul, Finset.sum_add_distrib]⟩
  · rintro c x _ ⟨Ex, hEx1, hEx2⟩
    exact ⟨c • Ex, fun j => ExtAlg.isHomog_smul c (hEx1 j), by
      simp [Pi.smul_apply, hEx2, ExtAlg.smul_mul_assoc', Finset.smul_sum]⟩

/-- Canonical pushforward `pushMin` from `QSet s (q + 1)` to `QSet s q` by peeling off `J.min'`. -/
def pushMin {N s q : ℕ} (ω : Fin s → ExtAlg N) (F : QSet s (q + 1) → ExtAlg N) : QSet s q → ExtAlg N :=
  fun I => ∑ J : QSet s (q + 1),
    let mJ := J.1.min' (Finset.card_pos.mp (by omega))
    if J.1.erase mJ = I.1 then F J * ω mJ else 0

private lemma pushMin_add {N s q : ℕ} (ω : Fin s → ExtAlg N) (F₁ F₂ : QSet s (q + 1) → ExtAlg N) :
    pushMin ω (F₁ + F₂) = pushMin ω F₁ + pushMin ω F₂ := by
  funext I; simp only [pushMin, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp

private lemma pushMin_smul {N s q : ℕ} (ω : Fin s → ExtAlg N) (c : ZMod 2) (F : QSet s (q + 1) → ExtAlg N) :
    pushMin ω (c • F) = c • pushMin ω F := by
  funext I; simp only [pushMin, Pi.smul_apply, ExtAlg.smul_mul_assoc', Finset.smul_sum]
  refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp

private lemma qfoldWedge_pushMin {N s q : ℕ} (ω : Fin s → ExtAlg N) (F : QSet s (q + 1) → ExtAlg N) :
    qfoldWedge ω (pushMin ω F) = qfoldWedge ω F := by
  unfold qfoldWedge pushMin
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  let mJ : Fin s := J.1.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J.1 := Finset.min'_mem J.1 _
  let I_J : QSet s q := ⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem hmJ, J.2]; omega⟩
  rw [Finset.sum_eq_single I_J]
  · dsimp only [I_J, mJ]; simp only [↓reduceIte, mul_assoc]
    rw [Finset.mul_prod_erase J.1 ω (Finset.min'_mem _ _)]
  · intro I _ hne
    have hne' : J.1.erase mJ ≠ I.1 := fun h => hne (Subtype.ext h.symm); dsimp only [mJ] at hne'; simp [hne']
  · intro hm; exact absurd (Finset.mem_univ I_J) hm

/-- `pushMin` maps `trivQFoldSubmodule (q + 1) (m - 2) ω` into `trivQFoldSubmodule q m ω`! -/
private lemma pushMin_mem_trivQFold {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    (hω : ∀ i, ExtAlg.IsHomog 2 (ω i)) {F : QSet s (q + 1) → ExtAlg N}
    (hF : F ∈ trivQFoldSubmodule (q + 1) (m - 2) ω) :
    pushMin ω F ∈ trivQFoldSubmodule q m ω := by
  by_cases hm4 : m - 2 < 2
  · unfold trivQFoldSubmodule at hF; simp only [hm4, ↓reduceIte, Submodule.mem_bot] at hF
    subst hF; have h0 : pushMin ω (0 : QSet s (q + 1) → ExtAlg N) = 0 := by funext I; simp [pushMin]
    rw [h0]; exact Submodule.zero_mem _
  · have hm_eq : m - 2 - 2 + 2 = m - 2 := by omega
    unfold trivQFoldSubmodule at hF; simp only [hm4, ↓reduceIte] at hF
    have hpush_single : ∀ (J : QSet s (q + 1)) (x : ExtAlg N),
        let mJ := J.1.min' (Finset.card_pos.mp (by omega))
        pushMin ω (Pi.single J x) =
          Pi.single (⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; omega⟩ : QSet s q) (x * ω mJ) := by
      intro J x; dsimp only; let mJ := J.1.min' (Finset.card_pos.mp (by omega))
      let I_J : QSet s q := ⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; omega⟩
      funext I; unfold pushMin
      rw [Finset.sum_eq_single J]
      · simp only [Pi.single_eq_same]
        by_cases hI : I = I_J
        · subst hI; simp [I_J, mJ]
        · have hne : J.1.erase mJ ≠ I.1 := fun h => hI (Subtype.ext h.symm)
          dsimp only [mJ] at hne; rw [Pi.single_eq_of_ne hI]; simp [hne]
      · intro K _ hKJ; simp [Pi.single_eq_of_ne hKJ]
      · intro hm; exact absurd (Finset.mem_univ J) hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
    · rintro g (⟨J, a, ha, α, hα, rfl⟩ | ⟨L, hL, u, v, hu, hv, α, hα, rfl⟩)
      · rw [hpush_single]
        let mJ := J.1.min' (Finset.card_pos.mp (by omega)); let I_J : QSet s q := ⟨J.1.erase mJ, by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), J.2]; omega⟩
        by_cases ham : a = mJ
        · have h0 : α * ω a * ω mJ = 0 := by
            rw [ham, mul_assoc, ExtAlg.mul_self_of_isHomog_pos (by omega) (hω mJ), mul_zero]
          change (Pi.single I_J (α * ω a * ω mJ) : QSet s q → ExtAlg N) ∈ _; rw [h0, Pi.single_zero]; exact Submodule.zero_mem _
        · have haI : a ∈ I_J.1 := Finset.mem_erase.mpr ⟨ham, ha⟩
          have hhom : ExtAlg.IsHomog (m - 2) (α * ω mJ) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω mJ)
          have hcomm : α * ω a * ω mJ = (α * ω mJ) * ω a := by ring
          change (Pi.single I_J (α * ω a * ω mJ) : QSet s q → ExtAlg N) ∈ _; rw [hcomm]; exact mem_trivQFold_type1 hm I_J haI hhom
      · rw [pushMin_add, hpush_single, hpush_single]
        let Ju : QSet s (q + 1) := ⟨L.erase u, by rw [Finset.card_erase_of_mem hu, hL]; omega⟩
        let Jv : QSet s (q + 1) := ⟨L.erase v, by rw [Finset.card_erase_of_mem hv, hL]; omega⟩
        by_cases huv : u = v
        · subst huv
          have h0 : ∀ x : QSet s q → ExtAlg N, x + x = 0 := fun x => by funext I; exact ExtAlg.add_self_eq_zero _
          rw [h0]; exact Submodule.zero_mem _
        · let m₁ : Fin s := Ju.1.min' (Finset.card_pos.mp (by omega))
          let m₂ : Fin s := Jv.1.min' (Finset.card_pos.mp (by omega)); have hm₁_mem : m₁ ∈ Ju.1 := Finset.min'_mem _ _
          have hm₂_mem : m₂ ∈ Jv.1 := Finset.min'_mem _ _; have hm₁_L : m₁ ∈ L := Finset.mem_of_mem_erase hm₁_mem
          have hm₂_L : m₂ ∈ L := Finset.mem_of_mem_erase hm₂_mem; have hm₁_ne_u : m₁ ≠ u := Finset.ne_of_mem_erase hm₁_mem
          have hm₂_ne_v : m₂ ≠ v := Finset.ne_of_mem_erase hm₂_mem; let I₁ : QSet s q := ⟨Ju.1.erase m₁, by rw [Finset.card_erase_of_mem hm₁_mem, Ju.2]; omega⟩
          let I₂ : QSet s q := ⟨Jv.1.erase m₂, by rw [Finset.card_erase_of_mem hm₂_mem, Jv.2]; omega⟩
          show (Pi.single I₁ (α * ω u * ω m₁) + Pi.single I₂ (α * ω v * ω m₂) : QSet s q → ExtAlg N) ∈ _
          by_cases hm12 : m₁ = m₂
          · let L' : Finset (Fin s) := L.erase m₁
            have hL' : L'.card = q + 1 := by rw [Finset.card_erase_of_mem hm₁_L, hL]; omega
            have hu' : u ∈ L' := Finset.mem_erase.mpr ⟨Ne.symm hm₁_ne_u, hu⟩; have hv' : v ∈ L' := Finset.mem_erase.mpr ⟨Ne.symm (hm12 ▸ hm₂_ne_v), hv⟩
            have hhom : ExtAlg.IsHomog (m - 2) (α * ω m₁) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω m₁)
            have h1 : I₁ = ⟨L'.erase u, by rw [Finset.card_erase_of_mem hu', hL']; omega⟩ := Subtype.ext Finset.erase_right_comm
            have h2 : I₂ = ⟨L'.erase v, by rw [Finset.card_erase_of_mem hv', hL']; omega⟩ := Subtype.ext (by
              change (L.erase v).erase m₂ = (L.erase m₁).erase v; rw [← hm12, Finset.erase_right_comm])
            have hc1 : α * ω u * ω m₁ = (α * ω m₁) * ω u := by ring
            have hc2 : α * ω v * ω m₂ = (α * ω m₁) * ω v := by rw [← hm12]; ring
            rw [h1, h2, hc1, hc2]; exact mem_trivQFold_type2 hm L' hL' hu' hv' hhom
          · -- Since `m₁ ≠ m₂`, one of `u, v` MUST be `mL = min' L`!
            let mL : Fin s := L.min' (Finset.card_pos.mp (by omega)); have hmL_L : mL ∈ L := Finset.min'_mem L _
            have hmin_eq : ∀ w, ∀ (hw : w ∈ L), mL ≠ w → (L.erase w).min' (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hw, hL]; omega)) = mL := fun w hw hne => by
              apply le_antisymm
              · exact Finset.min'_le _ mL (Finset.mem_erase.mpr ⟨hne, hmL_L⟩)
              · exact Finset.min'_le L _ (Finset.mem_of_mem_erase (Finset.min'_mem _ _))
            have hcase : (u = mL ∧ m₂ = mL) ∨ (v = mL ∧ m₁ = mL) := by
              by_cases hum : u = mL
              · exact Or.inl ⟨hum, hmin_eq v hv (hum ▸ huv)⟩
              · by_cases hvm : v = mL
                · exact Or.inr ⟨hvm, hmin_eq u hu (Ne.symm hum)⟩
                · exfalso; exact hm12 ((hmin_eq u hu (Ne.symm hum)).trans (hmin_eq v hv (Ne.symm hvm)).symm)
            rcases hcase with ⟨hu_mL, hm2_mL⟩ | ⟨hv_mL, hm1_mL⟩
            · have hv_Ju : v ∈ Ju.1 := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
              have hhom : ExtAlg.IsHomog (m - 2) (α * ω u) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω u)
              have hI2 : I₂ = ⟨Ju.1.erase v, by rw [Finset.card_erase_of_mem hv_Ju, Ju.2]; omega⟩ := Subtype.ext (by
                change (L.erase v).erase m₂ = (L.erase u).erase v; rw [hm2_mL, ← hu_mL, Finset.erase_right_comm])
              have hc1 : α * ω u * ω m₁ = (α * ω u) * ω m₁ := rfl; have hc2 : α * ω v * ω m₂ = (α * ω u) * ω v := by rw [hm2_mL, ← hu_mL]; ring
              rw [hI2, hc1, hc2]; exact mem_trivQFold_type2 hm Ju.1 Ju.2 hm₁_mem hv_Ju hhom
            · have hu_Jv : u ∈ Jv.1 := Finset.mem_erase.mpr ⟨huv, hu⟩
              have hhom : ExtAlg.IsHomog (m - 2) (α * ω v) := by rw [← hm_eq]; exact ExtAlg.isHomog_mul hα (hω v)
              have hI1 : I₁ = ⟨Jv.1.erase u, by rw [Finset.card_erase_of_mem hu_Jv, Jv.2]; omega⟩ := Subtype.ext (by
                change (L.erase u).erase m₁ = (L.erase v).erase u; rw [hm1_mL, ← hv_mL, Finset.erase_right_comm])
              have hc1 : α * ω u * ω m₁ = (α * ω v) * ω u := by rw [hm1_mL, ← hv_mL]; ring
              have hc2 : α * ω v * ω m₂ = (α * ω v) * ω m₂ := rfl; rw [hI1, hc1, hc2]; exact mem_trivQFold_type2 hm Jv.1 Jv.2 hu_Jv hm₂_mem hhom
    · have h0 : pushMin ω (0 : QSet s (q + 1) → ExtAlg N) = 0 := by funext I; simp [pushMin]
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [pushMin_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [pushMin_smul]; exact Submodule.smul_mem _ c hx

/-- Any `C : QSet s q → ExtAlg N` whose every coordinate lies in `∑ j, Λ^{m-2} * ω j` can be
shifted by an element `G ∈ trivQFoldSubmodule q m ω` into `pushMin ω F` for some `F : QSet s (q + 1) → Λ^{m-2}`! -/
private lemma exists_triv_shift_to_pushMin {N s q m : ℕ} (hm : 2 ≤ m) {ω : Fin s → ExtAlg N}
    {C : QSet s q → ExtAlg N}
    (hspan : ∀ I : QSet s q, ∃ E : Fin s → ExtAlg N, (∀ j, ExtAlg.IsHomog (m - 2) (E j)) ∧ C I = ∑ j : Fin s, E j * ω j) :
    ∃ G ∈ trivQFoldSubmodule q m ω, ∃ F : QSet s (q + 1) → ExtAlg N,
      (∀ J, ExtAlg.IsHomog (m - 2) (F J)) ∧ C + G = pushMin ω F := by
  classical
  choose E hE_hom hE_eq using hspan
  let G : QSet s q → ExtAlg N := ∑ I : QSet s q, ∑ j : Fin s,
    if hj : j ∈ I.1 then
      Pi.single I (E I j * ω j)
    else
      let J := insert j I.1; have hJ : J.card = q + 1 := by rw [Finset.card_insert_of_notMem hj, I.2]
      let mJ := J.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J := Finset.min'_mem J _
      if j = mJ then 0
      else
        (Pi.single I (E I j * ω j) : QSet s q → ExtAlg N) +
        (Pi.single (⟨J.erase mJ, by rw [Finset.card_erase_of_mem hmJ, hJ]; omega⟩ : QSet s q) (E I j * ω mJ) : QSet s q → ExtAlg N)
  have hG_mem : G ∈ trivQFoldSubmodule q m ω := by
    refine Submodule.sum_mem _ fun I _ => Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hj
    · exact mem_trivQFold_type1 hm I hj (hE_hom I j)
    · dsimp only
      split_ifs with hjm
      · exact Submodule.zero_mem _
      · let J := insert j I.1
        have hJ : J.card = q + 1 := by rw [Finset.card_insert_of_notMem hj, I.2]
        have hjJ : j ∈ J := Finset.mem_insert_self j I.1; let mJ := J.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J := Finset.min'_mem J _
        have hIu : (⟨J.erase j, by rw [Finset.card_erase_of_mem hjJ, hJ]; omega⟩ : QSet s q) = I := Subtype.ext (Finset.erase_insert hj)
        have h := mem_trivQFold_type2 hm (ω := ω) J hJ hjJ hmJ (hE_hom I j)
        rwa [hIu] at h
  let F : QSet s (q + 1) → ExtAlg N := fun J => ∑ I : QSet s q, ∑ j : Fin s, if j ∉ I.1 ∧ insert j I.1 = J.1 then E I j else 0
  have hF_hom : ∀ J, ExtAlg.IsHomog (m - 2) (F J) := fun J =>
    ExtAlg.isHomog_sum _ _ fun I _ => ExtAlg.isHomog_sum _ _ fun j _ => by
      split_ifs; · exact hE_hom I j
      · exact ExtAlg.isHomog_zero _
  refine ⟨G, hG_mem, F, hF_hom, ?_⟩
  -- Compare `(C + G) K` and `pushMin ω F K` term by term!
  have hC_eq : C = ∑ I : QSet s q, ∑ j : Fin s, Pi.single I (E I j * ω j) := by
    funext K; rw [hE_eq K, Finset.sum_apply, Finset.sum_eq_single K]
    · simp only [Finset.sum_apply, Pi.single_eq_same]
    · intro I _ hIK; simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hIK)]
    · intro hm; exact absurd (Finset.mem_univ K) hm
  have hCG : C + G = ∑ I : QSet s q, ∑ j : Fin s, if hj : j ∈ I.1 then (0 : QSet s q → ExtAlg N)
      else
        let J := insert j I.1; have hJ : J.card = q + 1 := by rw [Finset.card_insert_of_notMem hj, I.2]
        let mJ := J.min' (Finset.card_pos.mp (by omega)); have hmJ : mJ ∈ J := Finset.min'_mem J _
        (Pi.single (⟨J.erase mJ, by rw [Finset.card_erase_of_mem hmJ, hJ]; omega⟩ : QSet s q) (E I j * ω mJ) : QSet s q → ExtAlg N) := by
    conv_lhs => rw [hC_eq]
    dsimp only [G]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ I.1
    · simp only [hj, ↓reduceDIte]; funext K; exact ExtAlg.add_self_eq_zero _
    · simp only [hj, ↓reduceDIte]
      split_ifs with hjm
      · rw [add_zero]
        have hI : (⟨(insert j I.1).erase ((insert j I.1).min' (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hj, I.2]; omega))),
            by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_insert_of_notMem hj, I.2]; omega⟩ : QSet s q) = I :=
          Subtype.ext (by change (insert j I.1).erase _ = I.1; rw [← hjm]; exact Finset.erase_insert hj)
        rw [hI, ← hjm]
      · funext K; simp only [Pi.add_apply, ← add_assoc, ExtAlg.add_self_eq_zero, zero_add]
  rw [hCG]
  funext K
  rw [Finset.sum_apply]; simp_rw [Finset.sum_apply]
  have hpush_rhs : pushMin ω F K =
      ∑ I : QSet s q, ∑ j : Fin s, ∑ J : QSet s (q + 1),
        if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
          E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
        else 0 := by
    unfold pushMin F
    calc (∑ J : QSet s (q + 1),
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 then
              (∑ I : QSet s q, ∑ j : Fin s, if j ∉ I.1 ∧ insert j I.1 = J.1 then E I j else 0) * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0)
        = ∑ J : QSet s (q + 1), ∑ I : QSet s q, ∑ j : Fin s,
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
              E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0 := Finset.sum_congr rfl fun J _ => by
              by_cases hK : J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1
              · simp only [hK, true_and, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
              · simp only [hK, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ I : QSet s q, ∑ J : QSet s (q + 1), ∑ j : Fin s,
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
              E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0 := Finset.sum_comm
      _ = ∑ I : QSet s q, ∑ j : Fin s, ∑ J : QSet s (q + 1),
            if J.1.erase (J.1.min' (Finset.card_pos.mp (by omega))) = K.1 ∧ j ∉ I.1 ∧ insert j I.1 = J.1 then
              E I j * ω (J.1.min' (Finset.card_pos.mp (by omega)))
            else 0 := Finset.sum_congr rfl fun I _ => Finset.sum_comm
  rw [hpush_rhs]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ I.1
  · simp only [hj, ↓reduceDIte, Pi.zero_apply]
    symm; exact Finset.sum_eq_zero fun J _ => by simp [hj]
  · simp only [hj, ↓reduceDIte]
    let J₀ : QSet s (q + 1) := ⟨insert j I.1, by rw [Finset.card_insert_of_notMem hj, I.2]⟩
    symm; rw [Finset.sum_eq_single J₀]
    · simp only [J₀, not_false_eq_true, and_self, and_true]
      let K₀ : QSet s q := ⟨(insert j I.1).erase ((insert j I.1).min' (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hj, I.2]; omega))),
        by rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), Finset.card_insert_of_notMem hj, I.2]; omega⟩
      by_cases hK : K = K₀
      · rw [hK]; simp [K₀]
      · have hne : (insert j I.1).erase ((insert j I.1).min' (Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem hj, I.2]; omega))) ≠ K.1 :=
          fun h => hK (Subtype.ext h.symm)
        rw [Pi.single_eq_of_ne hK]; simp [hne]
    · intro J _ hne
      have hne' : insert j I.1 ≠ J.1 := fun h => hne (Subtype.ext h.symm); simp [hne']
    · intro hm; exact absurd (Finset.mem_univ J₀) hm

/-- Complement embedding `Fin (s - 1) ↪ Fin s` avoiding a chosen index `a : Fin s`. -/
private lemma exists_emb_avoiding {s : ℕ} (a : Fin s) :
    ∃ e : Fin (s - 1) ↪ Fin s, (∀ j, e j ≠ a) ∧ (∀ i : Fin s, i ≠ a → ∃ j, e j = i) := by
  have hs : 1 ≤ s := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 a)
  let eqv : Fin s ≃ Fin ((s - 1) + 1) := finCongr (by omega); let a' : Fin ((s - 1) + 1) := eqv a
  let e : Fin (s - 1) ↪ Fin s :=
    ⟨fun j => eqv.symm (a'.succAbove j),
     fun j₁ j₂ h => a'.succAbove_right_injective (eqv.symm.injective h)⟩
  refine ⟨e, fun j h => ?_, fun i hi => ?_⟩
  · have := congrArg eqv h
    change eqv (eqv.symm (a'.succAbove j)) = eqv a at this; rw [Equiv.apply_symm_apply] at this; exact a'.succAbove_ne j this
  · have hne : eqv i ≠ a' := fun h => hi (eqv.injective h)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne; exact ⟨j, by change eqv.symm (a'.succAbove j) = i; rw [hj, Equiv.symm_apply_apply]⟩

/-- Pull back a bilinear form on `Fin (1 + s + M) → ZMod 2` via `padH0 s M` as an `Alt2FormOn (Fin M → ZMod 2)`. -/
def alt2FormH0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s M : ℕ}
    (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2)) (α : Alt2FormOn E) :
    Alt2FormOn (Fin M → ZMod 2) where
  bilin := pullBilinH0 eAdapt α.bilin
  alt x := α.alt (eAdapt.symm (padH0 s M x))

/-- Key bridge: for an adapted equiv `eAdapt`, the `coeffB · ∅` of `toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm (ω i)))`
matches `toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i)))`, and `coeffA · S` is `δ_{S, {i}}`! -/
private lemma adapted_omega_coeffA_coeffB {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {s M : ℕ} (eAdapt : E ≃ₗ[ZMod 2] (Fin (1 + s + M) → ZMod 2))
    (ω : Fin s → Alt2FormOn E)
    (hf : ∀ i j : Fin s,
      (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
        (eAdapt.symm (Pi.single ⟨1 + j.1, by omega⟩ 1)) = if i = j then 1 else 0)
    (hH : ∀ (i : Fin s) (k : Fin M),
      (ω i).bilin (eAdapt.symm (Pi.single ⟨0, by omega⟩ 1))
        (eAdapt.symm (Pi.single ⟨1 + s + k.1, by omega⟩ 1)) = 0) (i : Fin s) :
    (∀ S : Finset (Fin s), coeffA (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) S = if S = {i} then 1 else 0) ∧
    coeffB (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅ =
      toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i))) := by
  refine ⟨fun S => coeffA_adapted_omega (toExtAlg_isHomog _) i (fun j => ?_) (fun k => ?_) S, ?_⟩
  · have hne : (⟨0, by omega⟩ : Fin (1 + s + M)) ≠ embF s M j := fun h => by
      have := congrArg Fin.val h; simp only [embF_val] at this; omega
    rw [toExtAlg_alt2FormOn_pair (pullAlt2 eAdapt.symm.toLinearMap (ω i)) hne]; exact hf i j
  · have hne : (⟨0, by omega⟩ : Fin (1 + s + M)) ≠ embH s M k := fun h => by
      have := congrArg Fin.val h; simp only [embH_val] at this; omega
    rw [toExtAlg_alt2FormOn_pair (pullAlt2 eAdapt.symm.toLinearMap (ω i)) hne]; exact hH i k
  · ext U
    have hL_hom : ExtAlg.IsHomog 2 (coeffB (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅) := by
      simpa using (coeffB_isHomog (toExtAlg_isHomog (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅).2 (by simp)
    have hR_hom : ExtAlg.IsHomog 2 (toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i)))) := toExtAlg_isHomog _
    by_cases hU2 : U.card = 2
    · obtain ⟨k₁, k₂, hne, rfl⟩ := Finset.card_eq_two.mp hU2
      have hne' : embH s M k₁ ≠ embH s M k₂ := fun h => hne ((embH s M).injective h)
      have hset : (∅ : Finset (Fin s)).map (embF s M) ∪ ({k₁, k₂} : Finset (Fin M)).map (embH s M) = {embH s M k₁, embH s M k₂} := by simp
      dsimp only [coeffB]; rw [hset, toExtAlg_alt2FormOn_pair (pullAlt2 eAdapt.symm.toLinearMap (ω i)) hne', toExtAlg_alt2FormOn_pair (alt2FormH0 eAdapt (ω i)) hne]
      have hpad : ∀ k : Fin M, padH0 s M (Pi.single k 1) = Pi.single (embH s M k) 1 := fun k => by
        funext a; dsimp only [padH0, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hge : 1 + s ≤ a.1
        · simp only [hge, ↓reduceDIte]
          by_cases hka : a = embH s M k
          · subst hka; simp only [Pi.single_eq_same, embH_val]
            have : (⟨1 + s + k.1 - (1 + s), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
            rw [this, Pi.single_eq_same]
          · have hne1 : (⟨a.1 - (1 + s), by omega⟩ : Fin M) ≠ k := fun h => hka (Fin.ext (by
              have := congrArg Fin.val h; simp only [embH_val]; dsimp only at this; omega))
            rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hka]
        · simp only [hge, ↓reduceDIte]
          have hka : a ≠ embH s M k := fun h => hge (by have := congrArg Fin.val h; simp only [embH_val] at this; omega); rw [Pi.single_eq_of_ne hka]
      simp [pullAlt2, alt2FormH0, pullBilinH0, hpad]
    · have h1 : (coeffB (toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))) ∅).coeff U = 0 := by
        by_contra hne; exact hU2 (hL_hom U hne)
      have h2 : (toExtAlg (alt2ToAltForm (alt2FormH0 eAdapt (ω i)))).coeff U = 0 := by by_contra hne; exact hU2 (hR_hom U hne)
      rw [h1, h2]

/-- **Master Theorem `Star(q, m)` on `Fin N → ZMod 2` (strong induction on `D = q + m`):**
For ALL `s ≥ 1`, `q ≥ 1`, `m ≥ 0`, if `min_rank(ω) ≥ 2(q + m - 1)s + 2`, then EVERY homogeneous
degree-`m` `q`-fold syzygy `∑_{|I| = q} C_I * ∏_{i ∈ I} ω_i = 0` lies in `trivQFoldSubmodule q m ω`! -/
theorem exterior_qfold_koszul_rigidity_ext_fin :
    ∀ (D : ℕ) {N s q m : ℕ}, 1 ≤ q → q + m ≤ D → ∀ (ω : Fin s → Alt2FormOn (Fin N → ZMod 2)),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * (q + m - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) →
      ∀ (C : QSet s q → ExtAlg N),
      (∀ I, ExtAlg.IsHomog m (C I)) →
      qfoldWedge (fun i => toExtAlg (alt2ToAltForm (ω i))) C = 0 →
      C ∈ trivQFoldSubmodule q m (fun i => toExtAlg (alt2ToAltForm (ω i))) := by
  intro D
  induction D with
  | zero => intro N s q m hq hD; omega
  | succ D ih =>
    intro N s q m hq hD ω hrk C hChom hsyz; let ωN : Fin s → ExtAlg N := fun i => toExtAlg (alt2ToAltForm (ω i)); have hωN_hom : ∀ i, ExtAlg.IsHomog 2 (ωN i) := fun i => toExtAlg_isHomog _
    -- Vacuous if `q > s` (since `QSet s q` is empty!).
    by_cases hqs : s < q
    · have hC0 : C = 0 := funext fun I => absurd I.2 (by
        have hle : I.1.card ≤ s := by simpa using Finset.card_le_univ I.1
        omega)
      rw [hC0]; exact Submodule.zero_mem _
    have hs1 : 1 ≤ s := by omega
    -- Split by `m = 0`, `m = 1`, or `m ≥ 2`!
    rcases m with _ | _ | m'
    · -- **BASE CASE `m = 0` (`min_rank ≥ 2(q - 1)s + 2`):**
      change C ∈ trivQFoldSubmodule q 0 ωN
      unfold trivQFoldSubmodule; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot]
      by_cases hq1 : q = 1
      · -- `q = 1, m = 0`: `∑ i, C {i} • ωN i = 0`, while `min_rank ≥ 2 > 0` forces `c = 0`!
        subst hq1; let c : Fin s → ZMod 2 := fun i => (C ⟨{i}, Finset.card_singleton i⟩).coeff ∅
        have hC_eq : ∀ I : QSet s 1, C I = c (Finset.card_eq_one.mp I.2).choose • (1 : ExtAlg N) := fun I => by
          set a := (Finset.card_eq_one.mp I.2).choose; have hI : I = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec
          ext U; by_cases hU : U = ∅
          · subst hU; simp [c, hI]
          · have h1 : (C I).coeff U = 0 := by by_contra hne; exact hU (Finset.card_eq_zero.mp (hChom I U hne))
            simp [h1, hU]
        have hsum0 : ∑ i : Fin s, c i • (ω i).bilin = 0 := by
          have hsyz' : ∑ i : Fin s, c i • ωN i = 0 := by
            rw [← hsyz]; unfold qfoldWedge; symm
            refine Finset.sum_bij (fun I _ => (Finset.card_eq_one.mp I.2).choose)
              (fun _ _ => Finset.mem_univ _)
              (fun I₁ _ I₂ _ hEq => Subtype.ext (by
                rw [(Finset.card_eq_one.mp I₁.2).choose_spec, (Finset.card_eq_one.mp I₂.2).choose_spec, hEq]))
              (fun i _ => ⟨⟨{i}, Finset.card_singleton i⟩, Finset.mem_univ _, Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm⟩)
              (fun I _ => by
                set a := (Finset.card_eq_one.mp I.2).choose; have hIa : I.1 = {a} := (Finset.card_eq_one.mp I.2).choose_spec
                rw [hC_eq I]; change c a • (1 : ExtAlg N) * ∏ i ∈ I.1, ωN i = c a • ωN a
                rw [hIa, Finset.prod_singleton, ExtAlg.smul_mul_assoc', one_mul])
          -- Any nonzero `c` would give `∑ c_i ω_i = 0`, contradicting `rank ≥ 2`!
          have hcomb : toExtAlg (alt2ToAltForm
              ({ bilin := ∑ i : Fin s, c i • (ω i).bilin
                 alt := fun x => by
                   simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                   exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt x, mul_zero] } : Alt2FormOn (Fin N → ZMod 2))) = 0 := by
            have hlin : toExtAlg (alt2ToAltForm
                ({ bilin := ∑ i : Fin s, c i • (ω i).bilin
                   alt := fun x => by
                     simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                     exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt x, mul_zero] } : Alt2FormOn (Fin N → ZMod 2))) =
                ∑ i : Fin s, c i • ωN i := by
              ext U; simp only [ExtAlg.coeff_sum, ExtAlg.smul_coeff, ωN]; dsimp only [toExtAlg]; split_ifs with hU
              · simp [alt2ToAltForm, smul_eq_mul]
              · simp
            rw [hlin, hsyz']
          have hzero_alt : alt2ToAltForm
              ({ bilin := ∑ i : Fin s, c i • (ω i).bilin
                 alt := fun x => by
                   simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
                   exact Finset.sum_eq_zero fun i _ => by rw [(ω i).alt x, mul_zero] } : Alt2FormOn (Fin N → ZMod 2)) = 0 := by
            have := congrArg (ofExtAlg 2) hcomb; rw [ofExtAlg_toExtAlg] at this; have h0 : ofExtAlg 2 (0 : ExtAlg N) = 0 := by simp [ofExtAlg]
            rwa [h0] at this
          refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
          have := congrArg (fun f : AltFormOn (Fin N → ZMod 2) 2 => f ![x, y]) hzero_alt; simpa [alt2ToAltForm] using this
        have hc0 : c = 0 := by
          by_contra hne
          have hge := hrk c hne; rw [hsum0, LinearMap.range_zero, finrank_bot] at hge; omega
        funext I; rw [hC_eq I, hc0]; simp
      · -- `q ≥ 2, m = 0`: `min_rank ≥ 2(q - 1)s + 2 ≥ 2s + 2` ⇒ pick regular `e`, take `coeffA · {a}`!
        have hq2 : 2 ≤ q := by omega
        obtain ⟨Sreg, hSreg_gt, hSreg⟩ := exists_many_regular_vectors hs1 ω
          (fun c hc => le_trans (by
            have := Nat.mul_le_mul_right s (show 2 ≤ 2 * (q + 0 - 1) by omega); omega) (hrk c hc))
        have hSreg_ne : Sreg.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hSreg_gt); obtain ⟨e₀, he₀⟩ := hSreg_ne
        obtain ⟨M, _, eAdapt, _, hf, hH, hrk_H0⟩ := exists_adapted_equiv_of_regular hs1 ω e₀ (hSreg e₀ he₀)
        let ωE : Fin s → ExtAlg (1 + s + M) := fun i => toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))
        let ω0_alt : Fin s → Alt2FormOn (Fin M → ZMod 2) := fun i => alt2FormH0 eAdapt (ω i); let ω0 : Fin s → ExtAlg M := fun i => toExtAlg (alt2ToAltForm (ω0_alt i))
        have hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0 := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).1
        have hB_om : ∀ i, coeffB (ωE i) ∅ = ω0 i := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).2
        let C' : QSet s q → ExtAlg (1 + s + M) := fun I => mapExt eAdapt 0 (C I); have hC'_hom : ∀ I, ExtAlg.IsHomog 0 (C' I) := fun I => mapExt_isHomog eAdapt 0 (C I)
        have hsyz' : qfoldWedge ωE C' = 0 := by
          have h1 := mapExt_qfoldWedge eAdapt ωN hωN_hom C hChom
          have hωEq : (fun i => mapExt eAdapt 2 (ωN i)) = ωE := funext fun i => by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
          rw [hsyz, mapExt_zero, hωEq] at h1; exact h1.symm
        -- For every `a : Fin s`, `coeffA (qfoldWedge ωE C') {a} = 0` gives a `(q - 1, 0)` syzygy on `Fin (s - 1)`!
        have hC'_zero_of_mem : ∀ (a : Fin s) (I : QSet s q), a ∈ I.1 → C' I = 0 := fun a => by
          obtain ⟨emb, hemb_ne, hemb_surj⟩ := exists_emb_avoiding a; have hC'_A0 : ∀ I S, coeffA (C' I) S = 0 := fun I S => (coeffA_isHomog (hC'_hom I) S).1 (by omega)
          have hC'_B0 : ∀ I T, 0 < T.card → coeffB (C' I) T = 0 := fun I T hT => (coeffB_isHomog (hC'_hom I) T).1 (by omega)
          have hcoeff_a : coeffA (qfoldWedge ωE C') {a} = 0 := by rw [hsyz']; rfl
          unfold qfoldWedge at hcoeff_a; rw [coeffA_sum] at hcoeff_a
          have hterm : ∀ I : QSet s q, coeffA (C' I * ∏ i ∈ I.1, ωE i) {a} =
              if a ∈ I.1 then coeffB (C' I) ∅ * ∏ i ∈ I.1.erase a, ω0 i else 0 := fun I => by
            rw [coeffA_mul_prod_leading ωE hA_om (r := 1) (fun S _ => hC'_A0 I S) (fun T hT => by omega) I {a} (Finset.card_singleton a)]
            rw [hC'_A0 I {a}, zero_mul, zero_add, Finset.sum_singleton, Finset.erase_singleton]
            by_cases haI : a ∈ I.1
            · simp only [haI, ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun i _ => hB_om i
            · simp [haI]
          simp_rw [hterm] at hcoeff_a
          let D0 : QSet (s - 1) (q - 1) → ExtAlg M := fun I' =>
            coeffB (C' ⟨insert a (I'.1.map emb), by
              have hnot : a ∉ I'.1.map emb := fun hm => by
                rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
              rw [Finset.card_insert_of_notMem hnot, Finset.card_map, I'.2]; omega⟩) ∅
          have hD0_hom : ∀ I', ExtAlg.IsHomog 0 (D0 I') := fun I' => by simpa using (coeffB_isHomog (hC'_hom _) ∅).2 (by simp)
          have hD0_syz : qfoldWedge (fun j => ω0 (emb j)) D0 = 0 := by
            rw [← hcoeff_a]; unfold qfoldWedge; symm; rw [← Finset.sum_filter (p := fun I : QSet s q => a ∈ I.1)]
            refine Finset.sum_bij
              (fun I hI =>
                let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
                have hcard : S'.card = q - 1 := by
                  have hmap : S'.map emb = I.1.erase a := by
                    ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                    · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
                  have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_filter.mp hI).2, I.2] at this; exact this
                ⟨S', hcard⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun I₁ hI₁ I₂ hI₂ hEq => Subtype.ext (by
                have ha1 := (Finset.mem_filter.mp hI₁).2; have ha2 := (Finset.mem_filter.mp hI₂).2
                have h12 : ∀ j, emb j ∈ I₁.1 ↔ emb j ∈ I₂.1 := fun j => by
                  have h := congrArg (fun x : QSet (s - 1) (q - 1) => j ∈ x.1) hEq; simpa [Finset.mem_filter] using h
                ext i; by_cases hia : i = a
                · subst hia; exact ⟨fun _ => ha2, fun _ => ha1⟩
                · obtain ⟨j, rfl⟩ := hemb_surj i hia; exact h12 j))
              (fun I' _ => by
                have hnot : a ∉ I'.1.map emb := fun hm => by
                  rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                refine ⟨⟨insert a (I'.1.map emb), by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, I'.2]; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, Subtype.ext ?_⟩
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map]
                constructor
                · rintro (h | ⟨j', hj', he⟩)
                  · exact absurd h (hemb_ne j)
                  · exact (emb.injective he) ▸ hj'
                · intro hj; exact Or.inr ⟨j, hj, rfl⟩)
              (fun I hI => by
                have haI := (Finset.mem_filter.mp hI).2; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
                have hmap : S'.map emb = I.1.erase a := by
                  ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                  · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
                have hins : insert a (S'.map emb) = I.1 := by rw [hmap, Finset.insert_erase haI]
                dsimp only [D0]; have hIeq : (⟨insert a (S'.map emb), by rw [hins]; exact I.2⟩ : QSet s q) = I := Subtype.ext hins
                rw [hIeq]; congr 1
                rw [← hmap, Finset.prod_map])
          have hrk_sub : ∀ c' : Fin (s - 1) → ZMod 2, c' ≠ 0 →
              2 * (q - 1 + 0 - 1) * (s - 1) + 2 ≤
                finrank (ZMod 2) (LinearMap.range (∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin)) := by
            intro c' hc'; let c : Fin s → ZMod 2 := fun i => if h : i = a then 0 else c' (hemb_surj i h).choose
            have hc_emb : ∀ j : Fin (s - 1), c (emb j) = c' j := fun j => by
              dsimp only [c]; simp only [hemb_ne j, ↓reduceDIte]; congr 1; exact emb.injective (hemb_surj (emb j) (hemb_ne j)).choose_spec
            have hc_ne : c ≠ 0 := fun h0 => hc' (funext fun j => by rw [← hc_emb j, h0]; rfl)
            have hsum_eq : ∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin =
                ∑ i : Fin s, c i • (ω0_alt i).bilin := by
              symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
              · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ => by rw [hc_emb j]
              · intro i _ hnot
                have hia : i = a := by
                  by_contra hne; obtain ⟨j, rfl⟩ := hemb_surj i hne
                  exact hnot (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
                subst hia; simp [c]
            rw [hsum_eq]; have h1 := hrk c hc_ne; have h2 := hrk_H0 c
            change finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω i).bilin)) ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω0_alt i).bilin)) + 2 * s at h2
            have hbound : 2 * (q - 1 + 0 - 1) * (s - 1) + 2 + 2 * s ≤ 2 * (q + 0 - 1) * s + 2 := by
              have hle1 : 2 * (q - 1 + 0 - 1) * (s - 1) ≤ 2 * (q - 1 + 0 - 1) * s := Nat.mul_le_mul_left _ (by omega)
              have hle2 : 2 * (q - 1 + 0 - 1) + 2 ≤ 2 * (q + 0 - 1) := by omega
              have hle3 := Nat.mul_le_mul_right s hle2; rw [Nat.add_mul] at hle3; omega
            omega
          have hD0_triv := ih (by omega : 1 ≤ q - 1) (by omega : (q - 1) + 0 ≤ D)
            (fun j => ω0_alt (emb j)) hrk_sub D0 hD0_hom hD0_syz
          unfold trivQFoldSubmodule at hD0_triv; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hD0_triv
          intro I haI; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
          have hmap : S'.map emb = I.1.erase a := by
            ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
            · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
          have hcard : S'.card = q - 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem haI, I.2] at this; exact this
          have hB0 : coeffB (C' I) ∅ = 0 := by
            have h0 := congrFun hD0_triv ⟨S', hcard⟩; dsimp only [D0, Pi.zero_apply] at h0
            have hIeq : (⟨insert a (S'.map emb), by rw [hmap, Finset.insert_erase haI]; exact I.2⟩ : QSet s q) = I :=
              Subtype.ext (by change insert a (S'.map emb) = I.1; rw [hmap, Finset.insert_erase haI])
            rwa [hIeq] at h0
          exact extAlg_eq_zero_of_coeffA_coeffB (fun S => hC'_A0 I S) (fun T => by
            by_cases hT : T = ∅; · subst hT; exact hB0
            · exact hC'_B0 I T (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)))
        have hC'0 : ∀ I, C' I = 0 := fun I => by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [I.2]; omega : 0 < I.1.card); exact hC'_zero_of_mem a I ha
        funext I; rw [← mapExt_symm_mapExt eAdapt (hChom I)]
        change mapExt eAdapt.symm 0 (C' I) = 0; rw [hC'0 I, mapExt_zero]
    · -- **BASE CASE `m = 1` (`min_rank ≥ 2qs + 2 ≥ 2s + 2`):**
      change C ∈ trivQFoldSubmodule q 1 ωN
      unfold trivQFoldSubmodule; simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot]
      have hrk1 : ∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * q * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := fun c hc => by
        simpa [show q + (0 + 1) - 1 = q by omega] using hrk c hc
      obtain ⟨Sreg, hSreg_gt, hSreg⟩ := exists_many_regular_vectors hs1 ω
        (fun c hc => le_trans (by have := Nat.mul_le_mul_right s (show 2 ≤ 2 * q by omega); omega) (hrk1 c hc))
      -- For EVERY regular `v₀ ∈ Sreg`, `(C I)(v₀) = 0` via `m = 0` base case on `H₀`!
      have hvan : ∀ I : QSet s q, ∀ v₀ ∈ Sreg, (ofExtAlg 1 (C I)) ![v₀] = 0 := fun I v₀ hv₀ => by
        obtain ⟨M, _, eAdapt, hev0, hf, hH, hrk_H0⟩ := exists_adapted_equiv_of_regular hs1 ω v₀ (hSreg v₀ hv₀)
        let ωE : Fin s → ExtAlg (1 + s + M) := fun i => toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i)))
        let ω0_alt : Fin s → Alt2FormOn (Fin M → ZMod 2) := fun i => alt2FormH0 eAdapt (ω i); let ω0 : Fin s → ExtAlg M := fun i => toExtAlg (alt2ToAltForm (ω0_alt i))
        have hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0 := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).1
        have hB_om : ∀ i, coeffB (ωE i) ∅ = ω0 i := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).2
        let C' : QSet s q → ExtAlg (1 + s + M) := fun K => mapExt eAdapt 1 (C K); have hC'_hom : ∀ K, ExtAlg.IsHomog 1 (C' K) := fun K => mapExt_isHomog eAdapt 1 (C K)
        have hsyz' : qfoldWedge ωE C' = 0 := by
          have h1 := mapExt_qfoldWedge eAdapt ωN hωN_hom C hChom
          have hωEq : (fun i => mapExt eAdapt 2 (ωN i)) = ωE := funext fun i => by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
          rw [hsyz, mapExt_zero, hωEq] at h1; exact h1.symm
        let A0 : QSet s q → ExtAlg M := fun K => coeffA (C' K) ∅
        have hA0_hom : ∀ K, ExtAlg.IsHomog 0 (A0 K) := fun K => by simpa using (coeffA_isHomog (hC'_hom K) ∅).2 (by simp)
        have hA0_syz : qfoldWedge ω0 A0 = 0 := by
          have h0 : coeffA (qfoldWedge ωE C') ∅ = 0 := by rw [hsyz']; rfl
          unfold qfoldWedge at h0 ⊢; rw [coeffA_sum] at h0; rw [← h0]
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [coeffA_mul_prod_leading ωE hA_om (r := 0) (fun S hS => by omega) (fun T hT => by omega) K.1 ∅ Finset.card_empty]
          simp only [Finset.sum_empty, add_zero, A0]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
        have hrk0 : ∀ c : Fin s → ZMod 2, c ≠ 0 →
            2 * (q + 0 - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω0_alt i).bilin)) := by
          intro c hc; have h1 := hrk1 c hc; have h2 := hrk_H0 c
          change finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω i).bilin)) ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω0_alt i).bilin)) + 2 * s at h2
          have hbound : 2 * (q + 0 - 1) * s + 2 + 2 * s ≤ 2 * q * s + 2 := by
            have := Nat.mul_le_mul_right s (show 2 * (q + 0 - 1) + 2 ≤ 2 * q by omega)
            rw [Nat.add_mul] at this; omega
          omega
        have hA0_triv := ih hq (by omega : q + 0 ≤ D) ω0_alt hrk0 A0 hA0_hom hA0_syz
        unfold trivQFoldSubmodule at hA0_triv; simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hA0_triv
        have hcoeff0 : (A0 I).coeff ∅ = 0 := by rw [hA0_triv]; rfl
        -- Relate `(A0 I).coeff ∅ = (C' I).coeff {0}` to `(ofExtAlg 1 (C I)) ![v₀]`!
        have hrel : (A0 I).coeff ∅ = (ofExtAlg 1 (C I)) ![v₀] := by
          dsimp only [A0, coeffA, C', mapExt]
          have hset : insert (⟨0, by omega⟩ : Fin (1 + s + M)) ((∅ : Finset (Fin s)).map (embF s M) ∪ (∅ : Finset (Fin M)).map (embH s M)) =
              {⟨0, by omega⟩} := by simp
          rw [hset]; dsimp only [toExtAlg]; have hc1 : ({⟨0, by omega⟩} : Finset (Fin (1 + s + M))).card = 1 := Finset.card_singleton _
          simp only [hc1, ↓reduceDIte, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe]; congr 1; funext j; fin_cases j
          have hmem : ({⟨0, by omega⟩} : Finset (Fin (1 + s + M))).orderEmbOfFin hc1 ⟨0, by omega⟩ ∈
              ({⟨0, by omega⟩} : Finset (Fin (1 + s + M))) := Finset.orderEmbOfFin_mem _ _ _
          rw [Finset.mem_singleton] at hmem; dsimp only [Function.comp_apply]; rw [hmem, ← hev0, eAdapt.symm_apply_apply]; rfl
        rw [← hrel, hcoeff0]
      funext I
      let L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v => (ofExtAlg 1 (C I)) ![v]
          map_add' := fun v₁ v₂ => by
            have h1 := (ofExtAlg 1 (C I)).map_update_add ![v₁] 0 v₁ v₂
            have hu1 : Function.update (![v₁] : Fin 1 → Fin N → ZMod 2) 0 (v₁ + v₂) = ![v₁ + v₂] := by funext j; fin_cases j; rfl
            have hu2 : Function.update (![v₁] : Fin 1 → Fin N → ZMod 2) 0 v₁ = ![v₁] := by funext j; fin_cases j; rfl
            have hu3 : Function.update (![v₁] : Fin 1 → Fin N → ZMod 2) 0 v₂ = ![v₂] := by funext j; fin_cases j; rfl
            rwa [hu1, hu2, hu3] at h1
          map_smul' := fun r v => by
            have h1 := (ofExtAlg 1 (C I)).map_update_smul ![v] 0 r v
            have hu1 : Function.update (![v] : Fin 1 → Fin N → ZMod 2) 0 (r • v) = ![r • v] := by funext j; fin_cases j; rfl
            have hu2 : Function.update (![v] : Fin 1 → Fin N → ZMod 2) 0 v = ![v] := by funext j; fin_cases j; rfl
            rwa [hu1, hu2] at h1 }
      have hL0 : L = 0 := linearMap_eq_zero_of_card_vanish_gt_half L Sreg hSreg_gt (hvan I)
      have hof0 : ofExtAlg 1 (C I) = 0 := by
        ext v; have hv : v = ![v 0] := by funext j; fin_cases j; rfl
        rw [hv]; exact LinearMap.congr_fun hL0 (v 0)
      rw [← toExtAlg_ofExtAlg (hChom I), hof0]; ext U; simp [toExtAlg]
    · -- **INDUCTIVE STEP `m = m' + 2 ≥ 2` (`min_rank ≥ 2(q + m' + 1)s + 2 ≥ 4s + 2`):**
      set m : ℕ := m' + 2; have hm2 : 2 ≤ m := by omega
      obtain ⟨Sreg, hSreg_gt, hSreg⟩ := exists_many_regular_vectors hs1 ω
        (fun c hc => le_trans (by
          have := Nat.mul_le_mul_right s (show 2 ≤ 2 * (q + m - 1) by omega); omega) (hrk c hc))
      have hSreg_ne : Sreg.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hSreg_gt); obtain ⟨e₀, he₀⟩ := hSreg_ne
      obtain ⟨M, _, eAdapt, _, hf, hH, hrk_H0⟩ := exists_adapted_equiv_of_regular hs1 ω e₀ (hSreg e₀ he₀)
      let ωE : Fin s → ExtAlg (1 + s + M) := fun i => toExtAlg (alt2ToAltForm (pullAlt2 eAdapt.symm.toLinearMap (ω i))); have hωE_hom : ∀ i, ExtAlg.IsHomog 2 (ωE i) := fun i => toExtAlg_isHomog _
      let ω0_alt : Fin s → Alt2FormOn (Fin M → ZMod 2) := fun i => alt2FormH0 eAdapt (ω i); let ω0 : Fin s → ExtAlg M := fun i => toExtAlg (alt2ToAltForm (ω0_alt i))
      have hω0_hom : ∀ i, ExtAlg.IsHomog 2 (ω0 i) := fun i => toExtAlg_isHomog _; have hA_om : ∀ i S, coeffA (ωE i) S = if S = {i} then 1 else 0 := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).1
      have hB_om : ∀ i, coeffB (ωE i) ∅ = ω0 i := fun i => (adapted_omega_coeffA_coeffB eAdapt ω hf hH i).2
      have htriv_eq : ∀ q₀ m₀, trivQFoldSubmodule q₀ m₀ (fun i => coeffB (ωE i) ∅) = trivQFoldSubmodule q₀ m₀ ω0 := fun q₀ m₀ => by congr 1; funext i; exact hB_om i
      have hrk_H0_all : ∀ {q' m'₀ : ℕ}, 1 ≤ q' → q' + m'₀ ≤ q + m - 1 → ∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * (q' + m'₀ - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω0_alt i).bilin)) := by
        intro q' m'₀ hq' hle c hc; have h1 := hrk c hc; have h2 := hrk_H0 c
        change finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω i).bilin)) ≤ finrank (ZMod 2) (LinearMap.range (∑ i, c i • (ω0_alt i).bilin)) + 2 * s at h2
        have hbound : 2 * (q' + m'₀ - 1) * s + 2 + 2 * s ≤ 2 * (q + m - 1) * s + 2 := by
          have := Nat.mul_le_mul_right s (show 2 * (q' + m'₀ - 1) + 2 ≤ 2 * (q + m - 1) by omega)
          rw [Nat.add_mul] at this; omega
        omega
      let C₀ : QSet s q → ExtAlg (1 + s + M) := fun I => mapExt eAdapt m (C I); have hC₀_hom : ∀ I, ExtAlg.IsHomog m (C₀ I) := fun I => mapExt_isHomog eAdapt m (C I)
      have hC₀_syz : qfoldWedge ωE C₀ = 0 := by
        have h1 := mapExt_qfoldWedge eAdapt ωN hωN_hom C hChom
        have hωEq : (fun i => mapExt eAdapt 2 (ωN i)) = ωE := funext fun i => by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
        rw [hsyz, mapExt_zero, hωEq] at h1; exact h1.symm
      -- **Inner Induction on `r = 0, 1, ..., m + 1`:**
      -- Show `∃ G ∈ trivQFoldSubmodule q m ωE`, `C' := C₀ + G` vanishes on `coeffA · S` (`|S| ≤ r`) and `coeffB · T` (`|T| < r`)!
      have hInv : ∀ r : ℕ, ∃ G ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r → coeffA ((C₀ + G) I) S = 0) ∧
          (∀ I T, T.card < r → coeffB ((C₀ + G) I) T = 0) := by
        intro r
        induction r with
        | zero =>
          -- `r = 0`: kill `coeffA · ∅` via IH `Star(q, m - 1)` and `lift_trivQFold_A` at `S = ∅`!
          let A0 : QSet s q → ExtAlg M := fun I => coeffA (C₀ I) ∅
          have hA0_hom : ∀ I, ExtAlg.IsHomog (m - 1) (A0 I) := fun I => by simpa using (coeffA_isHomog (hC₀_hom I) ∅).2 (by simp; omega)
          have hA0_syz : qfoldWedge ω0 A0 = 0 := by
            have h0 : coeffA (qfoldWedge ωE C₀) ∅ = 0 := by rw [hC₀_syz]; rfl
            unfold qfoldWedge at h0 ⊢; rw [coeffA_sum] at h0; rw [← h0]
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [coeffA_mul_prod_leading ωE hA_om (r := 0) (fun S hS => by omega) (fun T hT => by omega) I.1 ∅ Finset.card_empty]
            simp only [Finset.sum_empty, add_zero, A0]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
          have hA0_triv : A0 ∈ trivQFoldSubmodule q (m - 1 - 0) (fun i => coeffB (ωE i) ∅) := by rw [Nat.sub_zero, htriv_eq]; exact ih hq (by omega) ω0_alt (hrk_H0_all hq (by omega)) A0 hA0_hom hA0_syz
          obtain ⟨G, hG, _, _, hGA⟩ := lift_trivQFold_A ωE ∅ Finset.card_empty (by omega : 0 + 1 ≤ m) hA0_triv
          refine ⟨G, hG, fun I S hS => ?_, fun _ _ hT => by omega⟩
          have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega); subst hS0; simp only [Pi.add_apply, coeffA_add, hGA I ∅ Finset.card_empty, ↓reduceIte]; exact ExtAlg.add_self_eq_zero _
        | succ r' ihr =>
          obtain ⟨G₁, hG₁, hA₁, hB₁⟩ := ihr; let C₁ := C₀ + G₁; have hC₁_hom : ∀ I, ExtAlg.IsHomog m (C₁ I) := fun I => ExtAlg.isHomog_add (hC₀_hom I) ((trivQFold_isHomog_and_syzygy hωE_hom hG₁).1 I)
          have hC₁_syz : qfoldWedge ωE C₁ = 0 := by rw [qfoldWedge_add, hC₀_syz, (trivQFold_isHomog_and_syzygy hωE_hom hG₁).2, add_zero]
          -- **Stage 1: kill `coeffB (C₁ ·) T` for all `|T| = r'` while preserving `hA₁` and `hB₁`!**
          have hStage1 : ∃ G₂ ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r' → coeffA ((C₁ + G₂) I) S = 0) ∧
              (∀ I T, T.card ≤ r' → coeffB ((C₁ + G₂) I) T = 0) := by
            by_cases hr'0 : r' = 0
            · -- **`r' = 0` (the crucial `r = 1` step!):** Kill `coeffB (C₁ ·) ∅`!
              subst hr'0
              -- Step 1a: show EVERY `coeffB (C₁ I) ∅` lies in `∑ j, Λ^{m-2} * ω0 j`!
              have hB0_span : ∀ I : QSet s q, ∃ E : Fin s → ExtAlg M,
                  (∀ j, ExtAlg.IsHomog (m - 2) (E j)) ∧ coeffB (C₁ I) ∅ = ∑ j : Fin s, E j * ω0 j := by
                -- From `coeffA (qfoldWedge ωE C₁) {a} = 0` for any `a : Fin s`:
                have hEq_a : ∀ a : Fin s, (∑ I : QSet s q, if a ∈ I.1 then coeffB (C₁ I) ∅ * ∏ i ∈ I.1.erase a, ω0 i else 0) +
                    (∑ I : QSet s q, coeffA (C₁ I) {a} * ∏ i ∈ I.1, ω0 i) = 0 := fun a => by
                  have h0 : coeffA (qfoldWedge ωE C₁) {a} = 0 := by rw [hC₁_syz]; rfl
                  unfold qfoldWedge at h0; rw [coeffA_sum] at h0
                  trans (∑ I : QSet s q, coeffA (C₁ I * ∏ i ∈ I.1, ωE i) {a})
                  · rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun I _ => ?_
                    rw [coeffA_mul_prod_leading ωE hA_om (r := 1) (fun S hS => hA₁ I S (by omega))
                      (fun T hT => by omega) I.1 {a} (Finset.card_singleton a),
                      Finset.sum_singleton, Finset.erase_singleton]
                    conv_rhs => rw [add_comm]
                    congr 1
                    · by_cases haI : a ∈ I.1
                      · simp only [haI, ↓reduceIte]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
                      · simp only [haI, ↓reduceIte]
                    · congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
                  · exact h0
                by_cases hq1 : q = 1
                · subst hq1; intro I
                  obtain ⟨a, haEq⟩ := Finset.card_eq_one.mp I.2; have hIa : I = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext haEq; have heq := hEq_a a
                  have h1 : (∑ K : QSet s 1, if a ∈ K.1 then coeffB (C₁ K) ∅ * ∏ i ∈ K.1.erase a, ω0 i else 0) =
                      coeffB (C₁ I) ∅ := by
                    rw [Finset.sum_eq_single I]
                    · simp [hIa]
                    · intro K _ hKI
                      have hnot : a ∉ K.1 := fun hm => hKI (Subtype.ext (by
                        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp K.2
                        rw [hb, Finset.mem_singleton] at hm; subst hm; rw [hb, haEq]))
                      simp [hnot]
                    · intro hm; exact absurd (Finset.mem_univ I) hm
                  have h2 : (∑ K : QSet s 1, coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i) =
                      ∑ j : Fin s, coeffA (C₁ ⟨{j}, Finset.card_singleton j⟩) {a} * ω0 j := by
                    refine Finset.sum_bij (fun K _ => (Finset.card_eq_one.mp K.2).choose)
                      (fun _ _ => Finset.mem_univ _)
                      (fun K₁ _ K₂ _ hEq => Subtype.ext (by
                        rw [(Finset.card_eq_one.mp K₁.2).choose_spec, (Finset.card_eq_one.mp K₂.2).choose_spec, hEq]))
                      (fun j _ => ⟨⟨{j}, Finset.card_singleton j⟩, Finset.mem_univ _, Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton j)).choose_spec.symm⟩)
                      (fun K _ => by
                        set j := (Finset.card_eq_one.mp K.2).choose; have hKj : K.1 = {j} := (Finset.card_eq_one.mp K.2).choose_spec
                        have hKeq : K = ⟨{j}, Finset.card_singleton j⟩ := Subtype.ext hKj
                        rw [hKeq, Finset.prod_singleton])
                  rw [h1, h2] at heq
                  refine ⟨fun j => coeffA (C₁ ⟨{j}, Finset.card_singleton j⟩) {a}, fun j => by
                    have h := (coeffA_isHomog (hC₁_hom ⟨{j}, Finset.card_singleton j⟩) {a}).2 (by simp; omega)
                    rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h, ?_⟩
                  have hsum := congrArg (· + ∑ j : Fin s, coeffA (C₁ ⟨{j}, Finset.card_singleton j⟩) {a} * ω0 j) heq; simpa [add_assoc, ExtAlg.add_self_eq_zero] using hsum
                · -- `q ≥ 2`: reduce `hEq_a a` to a `(q - 1, m)` syzygy on `Fin (s - 1)` via `pushMin`!
                  have hq2 : 2 ≤ q := by omega
                  intro I; let a : Fin s := I.1.min' (Finset.card_pos.mp (by omega)); have haI : a ∈ I.1 := Finset.min'_mem I.1 _; obtain ⟨emb, hemb_ne, hemb_surj⟩ := exists_emb_avoiding a
                  let ω0_sub : Fin (s - 1) → ExtAlg M := fun j => ω0 (emb j)
                  let liftIns : QSet (s - 1) (q - 1) → QSet s q := fun I' =>
                    ⟨insert a (I'.1.map emb), by
                      have hnot : a ∉ I'.1.map emb := fun hm => by
                        rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, I'.2]; omega⟩
                  let liftAvoid : QSet (s - 1) ((q - 1) + 1) → QSet s q := fun K' => ⟨K'.1.map emb, by rw [Finset.card_map, K'.2]; omega⟩
                  let D_a : QSet (s - 1) (q - 1) → ExtAlg M := fun I' =>
                    coeffB (C₁ (liftIns I')) ∅ +
                    coeffA (C₁ (liftIns I')) {a} * ω0 a +
                    pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I'
                  have hDa_hom : ∀ I', ExtAlg.IsHomog m (D_a I') := fun I' => by
                    have h1 : ExtAlg.IsHomog m (coeffB (C₁ (liftIns I')) ∅) := by simpa using (coeffB_isHomog (hC₁_hom _) ∅).2 (by simp)
                    have h2 : ExtAlg.IsHomog m (coeffA (C₁ (liftIns I')) {a} * ω0 a) := by
                      have ha' : ExtAlg.IsHomog (m - 2) (coeffA (C₁ (liftIns I')) {a}) := by
                        have h := (coeffA_isHomog (hC₁_hom (liftIns I')) {a}).2 (by simp; omega)
                        rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h
                      have hm' := ExtAlg.isHomog_mul ha' (hω0_hom a); rw [show m - 2 + 2 = m by omega] at hm'; exact hm'
                    have h3 : ExtAlg.IsHomog m (pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I') := by
                      unfold pushMin
                      refine ExtAlg.isHomog_sum _ _ fun K' _ => ?_
                      dsimp only; split_ifs
                      · have ha' : ExtAlg.IsHomog (m - 2) (coeffA (C₁ (liftAvoid K')) {a}) := by
                          have h := (coeffA_isHomog (hC₁_hom (liftAvoid K')) {a}).2 (by simp; omega)
                          rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h
                        have hm' := ExtAlg.isHomog_mul ha' (hω0_hom (emb (K'.1.min' (Finset.card_pos.mp (by omega)))))
                        rw [show m - 2 + 2 = m by omega] at hm'; exact hm'
                      · exact ExtAlg.isHomog_zero m
                    exact ExtAlg.isHomog_add (ExtAlg.isHomog_add h1 h2) h3
                  have hDa_syz : qfoldWedge ω0_sub D_a = 0 := by
                    have h1 : qfoldWedge ω0_sub D_a = qfoldWedge ω0_sub (fun I' => coeffB (C₁ (liftIns I')) ∅) + qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) +
                        qfoldWedge ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) := by
                      rw [← qfoldWedge_pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a})]; unfold qfoldWedge D_a; simp_rw [add_mul, Finset.sum_add_distrib]
                    -- Reindex each of the 3 pieces back to `QSet s q`!
                    have hbij_in : ∀ (f : QSet s q → ExtAlg M), (∑ I' : QSet (s - 1) (q - 1), f (liftIns I') * ∏ j ∈ I'.1, ω0_sub j) =
                        ∑ K : QSet s q, if a ∈ K.1 then f K * ∏ i ∈ K.1.erase a, ω0 i else 0 := fun f => by
                      rw [← Finset.sum_filter (p := fun K : QSet s q => a ∈ K.1)]
                      refine Finset.sum_bij (fun I' _ => liftIns I')
                        (fun I' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
                        (fun I₁ _ I₂ _ hEq => Subtype.ext (by
                          have h1 := congrArg Subtype.val hEq; dsimp only [liftIns] at h1
                          have hnot1 : a ∉ I₁.1.map emb := fun hm => by rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                          have hnot2 : a ∉ I₂.1.map emb := fun hm => by rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                          have hmap := congrArg (fun S => S.erase a) h1; rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at hmap; ext j; constructor <;> intro hj
                          · have : emb j ∈ I₂.1.map emb := hmap ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'
                          · have : emb j ∈ I₁.1.map emb := hmap.symm ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'))
                        (fun K hK => by
                          have haK := (Finset.mem_filter.mp hK).2; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ K.1
                          have hmap : S'.map emb = K.1.erase a := by
                            ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                            constructor
                            · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                            · rintro ⟨hne, hiK⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiK, rfl⟩
                          have hcard : S'.card = q - 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem haK, K.2] at this; exact this
                          exact ⟨⟨S', hcard⟩, Finset.mem_univ _, Subtype.ext (by dsimp only [liftIns]; rw [hmap, Finset.insert_erase haK])⟩)
                        (fun I' _ => by
                          have hnot : a ∉ I'.1.map emb := fun hm => by rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj
                          dsimp only [liftIns]; rw [Finset.erase_insert hnot, Finset.prod_map])
                    have hbij_out : ∀ (f : QSet s q → ExtAlg M), (∑ K' : QSet (s - 1) ((q - 1) + 1), f (liftAvoid K') * ∏ j ∈ K'.1, ω0_sub j) =
                        ∑ K : QSet s q, if a ∉ K.1 then f K * ∏ i ∈ K.1, ω0 i else 0 := fun f => by
                      rw [← Finset.sum_filter (p := fun K : QSet s q => a ∉ K.1)]
                      refine Finset.sum_bij (fun K' _ => liftAvoid K')
                        (fun K' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm => by
                          rcases Finset.mem_map.mp hm with ⟨j, _, hj⟩; exact hemb_ne j hj⟩)
                        (fun K₁ _ K₂ _ hEq => Subtype.ext (by
                          have hmap := congrArg Subtype.val hEq; dsimp only [liftAvoid] at hmap; ext j; constructor <;> intro hj
                          · have : emb j ∈ K₂.1.map emb := hmap ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'
                          · have : emb j ∈ K₁.1.map emb := hmap.symm ▸ Finset.mem_map.mpr ⟨j, hj, rfl⟩
                            rcases Finset.mem_map.mp this with ⟨j', hj', he⟩; exact (emb.injective he) ▸ hj'))
                        (fun K hK => by
                          have hnaK := (Finset.mem_filter.mp hK).2; let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ K.1
                          have hmap : S'.map emb = K.1 := by
                            ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and]
                            constructor
                            · rintro ⟨j, hj, rfl⟩; exact hj
                            · intro hiK; have hne : i ≠ a := fun h => hnaK (h ▸ hiK)
                              obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiK, rfl⟩
                          have hcard : S'.card = (q - 1) + 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, K.2] at this; omega
                          exact ⟨⟨S', hcard⟩, Finset.mem_univ _, Subtype.ext hmap⟩)
                        (fun K' _ => by dsimp only [liftAvoid]; rw [Finset.prod_map])
                    have hp1 : qfoldWedge ω0_sub (fun I' => coeffB (C₁ (liftIns I')) ∅) = ∑ K : QSet s q, if a ∈ K.1 then coeffB (C₁ K) ∅ * ∏ i ∈ K.1.erase a, ω0 i else 0 := hbij_in (fun K => coeffB (C₁ K) ∅)
                    have hp2 : qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) =
                        ∑ K : QSet s q, if a ∈ K.1 then coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i else 0 := by
                      rw [show qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) = ∑ K : QSet s q, if a ∈ K.1 then (coeffA (C₁ K) {a} * ω0 a) * ∏ i ∈ K.1.erase a, ω0 i else 0 from
                        hbij_in (fun K => coeffA (C₁ K) {a} * ω0 a)]
                      refine Finset.sum_congr rfl fun K _ => by
                        by_cases haK : a ∈ K.1
                        · simp only [haK, ↓reduceIte, mul_assoc, Finset.mul_prod_erase K.1 ω0 haK]
                        · simp [haK]
                    have hp3 : qfoldWedge ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) = ∑ K : QSet s q, if a ∉ K.1 then coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i else 0 := hbij_out (fun K => coeffA (C₁ K) {a})
                    have hp23 : qfoldWedge ω0_sub (fun I' => coeffA (C₁ (liftIns I')) {a} * ω0 a) + qfoldWedge ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) =
                        ∑ K : QSet s q, coeffA (C₁ K) {a} * ∏ i ∈ K.1, ω0 i := by
                      rw [hp2, hp3, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun K _ => by by_cases haK : a ∈ K.1 <;> simp [haK]
                    rw [h1, add_assoc, hp1, hp23]; exact hEq_a a
                  have hrk_sub : ∀ c' : Fin (s - 1) → ZMod 2, c' ≠ 0 →
                      2 * (q - 1 + m - 1) * (s - 1) + 2 ≤
                        finrank (ZMod 2) (LinearMap.range (∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin)) := by
                    intro c' hc'; let c : Fin s → ZMod 2 := fun i => if h : i = a then 0 else c' (hemb_surj i h).choose
                    have hc_emb : ∀ j : Fin (s - 1), c (emb j) = c' j := fun j => by
                      dsimp only [c]; simp only [hemb_ne j, ↓reduceDIte]; congr 1; exact emb.injective (hemb_surj (emb j) (hemb_ne j)).choose_spec
                    have hc_ne : c ≠ 0 := fun h0 => hc' (funext fun j => by rw [← hc_emb j, h0]; rfl)
                    have hsum_eq : ∑ j : Fin (s - 1), c' j • (ω0_alt (emb j)).bilin =
                        ∑ i : Fin s, c i • (ω0_alt i).bilin := by
                      symm; rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
                      · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ => by rw [hc_emb j]
                      · intro i _ hnot
                        have hia : i = a := by
                          by_contra hne; obtain ⟨j, rfl⟩ := hemb_surj i hne
                          exact hnot (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
                        subst hia; simp [c]
                    rw [hsum_eq]; have h1 := hrk_H0_all (q' := q - 1) (m'₀ := m) (by omega) (by omega) c hc_ne
                    have hbound : 2 * (q - 1 + m - 1) * (s - 1) + 2 ≤ 2 * (q - 1 + m - 1) * s + 2 := by
                      have := Nat.mul_le_mul_left (2 * (q - 1 + m - 1)) (show s - 1 ≤ s by omega); omega
                    omega
                  have hDa_triv := ih (by omega : 1 ≤ q - 1) (by omega : (q - 1) + m ≤ D)
                    (fun j => ω0_alt (emb j)) hrk_sub D_a hDa_hom hDa_syz
                  -- Now pick `I'` with `liftIns I' = I`!
                  let S' : Finset (Fin (s - 1)) := Finset.univ.filter fun j => emb j ∈ I.1
                  have hmap : S'.map emb = I.1.erase a := by
                    ext i; simp only [Finset.mem_map, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                    constructor
                    · rintro ⟨j, hj, rfl⟩; exact ⟨hemb_ne j, hj⟩
                    · rintro ⟨hne, hiI⟩; obtain ⟨j, rfl⟩ := hemb_surj i hne; exact ⟨j, hiI, rfl⟩
                  have hcard : S'.card = q - 1 := by have := congrArg Finset.card hmap; rw [Finset.card_map, Finset.card_erase_of_mem haI, I.2] at this; exact this
                  let I' : QSet (s - 1) (q - 1) := ⟨S', hcard⟩; have hliftI : liftIns I' = I := Subtype.ext (by dsimp only [liftIns, I']; rw [hmap, Finset.insert_erase haI])
                  obtain ⟨Esub, hEsub_hom, hEsub_eq⟩ := trivQFold_coord_mem_span_omega hm2 hDa_triv I'
                  -- Assemble `E : Fin s → ExtAlg M` combining `Esub`, `coeffA (C₁ I) {a}` at `a`, and `pushMin` terms!
                  let E : Fin s → ExtAlg M := fun i =>
                    if h : i = a then
                      coeffA (C₁ I) {a}
                    else
                      let j := (hemb_surj i h).choose
                      Esub j + ∑ K' : QSet (s - 1) ((q - 1) + 1),
                        if K'.1.erase (K'.1.min' (Finset.card_pos.mp (by omega))) = I'.1 ∧ K'.1.min' (Finset.card_pos.mp (by omega)) = j then
                          coeffA (C₁ (liftAvoid K')) {a}
                        else 0
                  refine ⟨E, fun i => ?_, ?_⟩
                  · dsimp only [E]; split_ifs with h
                    · have h1 := (coeffA_isHomog (hC₁_hom I) {a}).2 (by simp; omega)
                      rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h1
                    · refine ExtAlg.isHomog_add (hEsub_hom _) (ExtAlg.isHomog_sum _ _ fun K' _ => ?_)
                      split_ifs
                      · have h1 := (coeffA_isHomog (hC₁_hom (liftAvoid K')) {a}).2 (by simp; omega)
                        rwa [Finset.card_singleton, show m - 1 - 1 = m - 2 by omega] at h1
                      · exact ExtAlg.isHomog_zero _
                  · -- Show `D_a I' + coeffA (C₁ I) {a} * ω0 a + pushMin ... = coeffB (C₁ I) ∅`!
                    have hchar2 : coeffB (C₁ I) ∅ = D_a I' + coeffA (C₁ I) {a} * ω0 a +
                        pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I' := by
                      dsimp only [D_a]; rw [hliftI]
                      have hadd2 : ∀ x y z : ExtAlg M, (x + y + z) + y + z = x := fun x y z => by
                        calc (x + y + z) + y + z = x + (y + y) + (z + z) := by ring
                        _ = x := by rw [ExtAlg.add_self_eq_zero, ExtAlg.add_self_eq_zero, add_zero, add_zero]
                      exact (hadd2 _ _ _).symm
                    rw [hchar2, hEsub_eq]
                    -- Split `∑ i : Fin s, E i * ω0 i` into `i = a` and `i ∈ range emb`!
                    symm; rw [← Finset.add_sum_erase Finset.univ (fun i => E i * ω0 i) (Finset.mem_univ a)]
                    have hEa : E a * ω0 a = coeffA (C₁ I) {a} * ω0 a := by simp [E]
                    have hrest : (∑ i ∈ Finset.univ.erase a, E i * ω0 i) = (∑ j : Fin (s - 1), Esub j * ω0_sub j) +
                        pushMin ω0_sub (fun K' => coeffA (C₁ (liftAvoid K')) {a}) I' := by
                      have hmap_u : (Finset.univ : Finset (Fin (s - 1))).map emb = Finset.univ.erase a := by
                        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]; exact ⟨fun ⟨j, hj⟩ => hj ▸ hemb_ne j, fun hne => hemb_surj i hne⟩
                      rw [← hmap_u, Finset.sum_map]
                      have hE_emb : ∀ j : Fin (s - 1), E (emb j) * ω0 (emb j) = Esub j * ω0_sub j +
                          ∑ K' : QSet (s - 1) ((q - 1) + 1),
                            if K'.1.erase (K'.1.min' (Finset.card_pos.mp (by omega))) = I'.1 ∧ K'.1.min' (Finset.card_pos.mp (by omega)) = j then
                              coeffA (C₁ (liftAvoid K')) {a} * ω0_sub j
                            else 0 := fun j => by
                        dsimp only [E, ω0_sub]; simp only [hemb_ne j, ↓reduceDIte]; have hch : (hemb_surj (emb j) (hemb_ne j)).choose = j := emb.injective (hemb_surj (emb j) (hemb_ne j)).choose_spec
                        rw [hch, add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun K' _ => by split_ifs <;> simp
                      simp_rw [hE_emb, Finset.sum_add_distrib]
                      congr 1; rw [Finset.sum_comm]; unfold pushMin
                      refine Finset.sum_congr rfl fun K' _ => ?_
                      let mK := K'.1.min' (Finset.card_pos.mp (by omega)); rw [Finset.sum_eq_single mK]
                      · by_cases hK : K'.1.erase mK = I'.1 <;> simp [hK, mK]
                      · intro j _ hne; simp [Ne.symm hne, mK]
                      · intro hm; exact absurd (Finset.mem_univ mK) hm
                    rw [hEa, hrest]; ring
              -- Step 1b: shift `coeffB (C₁ ·) ∅` by `G_a ∈ trivQFold` into `pushMin ω0 F`!
              obtain ⟨Gb0, hGb0_triv, F, hF_hom, hpush_eq⟩ := exists_triv_shift_to_pushMin hm2 hB0_span
              -- Step 1c: take `coeffB (qfoldWedge ωE C₁) ∅ = 0` ⇒ `qfoldWedge ω0 F = 0`!
              have hF_syz : qfoldWedge ω0 F = 0 := by
                rw [← qfoldWedge_pushMin ω0 F, ← hpush_eq, qfoldWedge_add, (trivQFold_isHomog_and_syzygy hω0_hom hGb0_triv).2, add_zero]
                have h0 : coeffB (qfoldWedge ωE C₁) ∅ = 0 := by rw [hC₁_syz]; rfl
                unfold qfoldWedge at h0 ⊢; rw [coeffB_sum] at h0; rw [← h0]
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [coeffB_mul, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, coeffB_prod_empty]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
              -- Step 1d: apply IH `Star(q + 1, m - 2)` to `F`, then `pushMin_mem_trivQFold`!
              have hF_triv : F ∈ trivQFoldSubmodule (q + 1) (m - 2) ω0 :=
                ih (by omega : 1 ≤ q + 1) (by omega : (q + 1) + (m - 2) ≤ D)
                  ω0_alt (hrk_H0_all (q' := q + 1) (m'₀ := m - 2) (by omega) (by omega)) F hF_hom hF_syz
              have hB0_triv : (fun I => coeffB (C₁ I) ∅) ∈ trivQFoldSubmodule q (m - 0) (fun i => coeffB (ωE i) ∅) := by
                rw [Nat.sub_zero, htriv_eq]; have hpush_triv : pushMin ω0 F ∈ trivQFoldSubmodule q m ω0 := pushMin_mem_trivQFold hm2 hω0_hom hF_triv
                have hEq : (fun I => coeffB (C₁ I) ∅) = pushMin ω0 F + Gb0 := by rw [← hpush_eq, add_assoc]; have h0 : Gb0 + Gb0 = 0 := funext fun I => ExtAlg.add_self_eq_zero _; rw [h0, add_zero]
                rw [hEq]; exact Submodule.add_mem _ hpush_triv hGb0_triv
              obtain ⟨G₂, hG₂, hG₂A, _, hG₂B⟩ := lift_trivQFold_B ωE hA_om ∅ Finset.card_empty (by omega) hB0_triv
              refine ⟨G₂, hG₂, fun I S hS => ?_, fun I T hT => ?_⟩
              · rw [Pi.add_apply, coeffA_add, hA₁ I S hS, hG₂A I S hS, add_zero]
              · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
                subst hT0; simp only [Pi.add_apply, coeffB_add, hG₂B I ∅ Finset.card_empty, ↓reduceIte]; exact ExtAlg.add_self_eq_zero _
            · -- **`r' ≥ 1`:** For EVERY `T` with `|T| = r'`, `coeffB (qfoldWedge ωE C₁) T = 0` directly gives a `(q, m - r')` syzygy!
              have hr'_pos : 1 ≤ r' := by omega
              let Tset : Finset (Finset (Fin s)) := Finset.univ.filter fun T : Finset (Fin s) => T.card = r'
              have hLiftT : ∀ T ∈ Tset, ∃ GT ∈ trivQFoldSubmodule q m ωE, (∀ I S, S.card ≤ r' → coeffA (GT I) S = 0) ∧ (∀ I T', T'.card < r' → coeffB (GT I) T' = 0) ∧
                  (∀ I T', T'.card = r' → coeffB (GT I) T' = if T' = T then coeffB (C₁ I) T else 0) := fun T hT => by
                have hTc : T.card = r' := (Finset.mem_filter.mp hT).2
                by_cases hrm : m < r'
                · refine ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun I T' _ => ?_⟩
                  have h0 : coeffB (C₁ I) T = 0 := (coeffB_isHomog (hC₁_hom I) T).1 (by omega); simp [h0]
                · let BT : QSet s q → ExtAlg M := fun I => coeffB (C₁ I) T
                  have hBT_hom : ∀ I, ExtAlg.IsHomog (m - r') (BT I) := fun I => by simpa [hTc] using (coeffB_isHomog (hC₁_hom I) T).2 (by omega)
                  have hBT_syz : qfoldWedge ω0 BT = 0 := by
                    have h0 : coeffB (qfoldWedge ωE C₁) T = 0 := by rw [hC₁_syz]; rfl
                    unfold qfoldWedge at h0 ⊢; rw [coeffB_sum] at h0; rw [← h0]
                    refine Finset.sum_congr rfl fun I _ => ?_
                    rw [coeffB_mul_leading (fun T' hT' => hB₁ I T' hT') T hTc, coeffB_prod_empty]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
                  have hBT_triv : BT ∈ trivQFoldSubmodule q (m - r') (fun i => coeffB (ωE i) ∅) := by rw [htriv_eq]; exact ih hq (by omega) ω0_alt (hrk_H0_all hq (by omega)) BT hBT_hom hBT_syz
                  exact lift_trivQFold_B ωE hA_om T hTc (by omega) hBT_triv
              choose GT hGT_mem hGT_A hGT_B1 hGT_B2 using hLiftT; let G₂ : QSet s q → ExtAlg (1 + s + M) := ∑ T ∈ Tset.attach, GT T.1 T.2
              have hG₂_mem : G₂ ∈ trivQFoldSubmodule q m ωE := Submodule.sum_mem _ fun T _ => hGT_mem T.1 T.2
              refine ⟨G₂, hG₂_mem, fun I S hS => ?_, fun I T' hT' => ?_⟩
              · rw [Pi.add_apply, coeffA_add, hA₁ I S hS, zero_add]
                dsimp only [G₂]; rw [Finset.sum_apply, coeffA_sum]; exact Finset.sum_eq_zero fun T _ => hGT_A T.1 T.2 I S hS
              · by_cases hlt : T'.card < r'
                · rw [Pi.add_apply, coeffB_add, hB₁ I T' hlt, zero_add]
                  dsimp only [G₂]; rw [Finset.sum_apply, coeffB_sum]; exact Finset.sum_eq_zero fun T _ => hGT_B1 T.1 T.2 I T' hlt
                · have hEq : T'.card = r' := by omega
                  have hT'mem : T' ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
                  rw [Pi.add_apply, coeffB_add]; dsimp only [G₂]; rw [Finset.sum_apply, coeffB_sum]; rw [Finset.sum_eq_single ⟨T', hT'mem⟩]
                  · rw [hGT_B2 T' hT'mem I T' hEq]; simp only [↓reduceIte]; exact ExtAlg.add_self_eq_zero _
                  · intro T _ hne
                    have hne' : T' ≠ T.1 := fun h => hne (Subtype.ext h.symm); rw [hGT_B2 T.1 T.2 I T' hEq]; simp [hne']
                  · intro hm; exact absurd (Finset.mem_attach Tset ⟨T', hT'mem⟩) hm
          -- **Stage 2: now `coeffB (C₂ ·) T = 0` for ALL `|T| ≤ r'`, so kill `coeffA (C₂ ·) S` for ALL `|S| = r' + 1`!**
          obtain ⟨G₂, hG₂, hA₂, hB₂⟩ := hStage1; let C₂ := C₁ + G₂; have hC₂_hom : ∀ I, ExtAlg.IsHomog m (C₂ I) := fun I => ExtAlg.isHomog_add (hC₁_hom I) ((trivQFold_isHomog_and_syzygy hωE_hom hG₂).1 I)
          have hC₂_syz : qfoldWedge ωE C₂ = 0 := by rw [qfoldWedge_add, hC₁_syz, (trivQFold_isHomog_and_syzygy hωE_hom hG₂).2, add_zero]
          let Sset : Finset (Finset (Fin s)) := Finset.univ.filter fun S : Finset (Fin s) => S.card = r' + 1
          have hLiftS : ∀ S ∈ Sset, ∃ GS ∈ trivQFoldSubmodule q m ωE, (∀ I T, coeffB (GS I) T = 0) ∧ (∀ I S', S'.card < r' + 1 → coeffA (GS I) S' = 0) ∧
              (∀ I S', S'.card = r' + 1 → coeffA (GS I) S' = if S' = S then coeffA (C₂ I) S else 0) := fun S hS => by
            have hSc : S.card = r' + 1 := (Finset.mem_filter.mp hS).2
            by_cases hrm : m < r' + 2
            · refine ⟨0, Submodule.zero_mem _, fun _ _ => rfl, fun _ _ _ => rfl, fun I S' _ => ?_⟩
              have h0 : coeffA (C₂ I) S = 0 := (coeffA_isHomog (hC₂_hom I) S).1 (by omega); simp [h0]
            · let AS : QSet s q → ExtAlg M := fun I => coeffA (C₂ I) S
              have hAS_hom : ∀ I, ExtAlg.IsHomog (m - 1 - (r' + 1)) (AS I) := fun I => by simpa [hSc] using (coeffA_isHomog (hC₂_hom I) S).2 (by omega)
              have hAS_syz : qfoldWedge ω0 AS = 0 := by
                have h0 : coeffA (qfoldWedge ωE C₂) S = 0 := by rw [hC₂_syz]; rfl
                unfold qfoldWedge at h0 ⊢; rw [coeffA_sum] at h0; rw [← h0]
                refine Finset.sum_congr rfl fun I _ => ?_
                rw [coeffA_mul_prod_leading ωE hA_om (r := r' + 1)
                  (fun S' hS' => hA₂ I S' (by omega)) (fun T hT => hB₂ I T (by omega)) I.1 S hSc]
                have hsum0 : (∑ a ∈ S, if a ∈ I.1 then coeffB (C₂ I) (S.erase a) * ∏ i ∈ I.1.erase a, coeffB (ωE i) ∅ else 0) = 0 :=
                  Finset.sum_eq_zero fun a ha => by
                    have hcard : (S.erase a).card ≤ r' := by rw [Finset.card_erase_of_mem ha, hSc]; omega
                    rw [hB₂ I (S.erase a) hcard, zero_mul]; split_ifs <;> rfl
                rw [hsum0, add_zero]; congr 1; exact Finset.prod_congr rfl fun i _ => (hB_om i).symm
              have hAS_triv : AS ∈ trivQFoldSubmodule q (m - 1 - (r' + 1)) (fun i => coeffB (ωE i) ∅) := by rw [htriv_eq]; exact ih hq (by omega) ω0_alt (hrk_H0_all hq (by omega)) AS hAS_hom hAS_syz
              exact lift_trivQFold_A ωE S hSc (by omega) hAS_triv
          choose GS hGS_mem hGS_B hGS_A1 hGS_A2 using hLiftS; let G₃ : QSet s q → ExtAlg (1 + s + M) := ∑ S ∈ Sset.attach, GS S.1 S.2
          have hG₃_mem : G₃ ∈ trivQFoldSubmodule q m ωE := Submodule.sum_mem _ fun S _ => hGS_mem S.1 S.2
          refine ⟨G₁ + G₂ + G₃, Submodule.add_mem _ (Submodule.add_mem _ hG₁ hG₂) hG₃_mem, fun I S' hS' => ?_, fun I T' hT' => ?_⟩
          · have hCeq : C₀ + (G₁ + G₂ + G₃) = C₂ + G₃ := by dsimp only [C₂, C₁]; abel
            rw [hCeq, Pi.add_apply, coeffA_add]
            by_cases hlt : S'.card < r' + 1
            · rw [hA₂ I S' (by omega), zero_add]
              dsimp only [G₃]; rw [Finset.sum_apply, coeffA_sum]; exact Finset.sum_eq_zero fun S _ => hGS_A1 S.1 S.2 I S' hlt
            · have hEq : S'.card = r' + 1 := by omega
              have hS'mem : S' ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩; dsimp only [G₃]; rw [Finset.sum_apply, coeffA_sum, Finset.sum_eq_single ⟨S', hS'mem⟩]
              · rw [hGS_A2 S' hS'mem I S' hEq]; simp only [↓reduceIte]; exact ExtAlg.add_self_eq_zero _
              · intro S _ hne
                have hne' : S' ≠ S.1 := fun h => hne (Subtype.ext h.symm); rw [hGS_A2 S.1 S.2 I S' hEq]; simp [hne']
              · intro hm; exact absurd (Finset.mem_attach Sset ⟨S', hS'mem⟩) hm
          · have hCeq : C₀ + (G₁ + G₂ + G₃) = C₂ + G₃ := by dsimp only [C₂, C₁]; abel
            rw [hCeq, Pi.add_apply, coeffB_add, hB₂ I T' (by omega), zero_add]; dsimp only [G₃]; rw [Finset.sum_apply, coeffB_sum]; exact Finset.sum_eq_zero fun S _ => hGS_B S.1 S.2 I T'
      -- Apply `hInv (m + 1)`: then `(C₀ + G) I` vanishes on EVERY `coeffA` and `coeffB` ⇒ `C₀ = G`!
      obtain ⟨G, hG, hGA, hGB⟩ := hInv (m + 1); have hCG_hom : ∀ I, ExtAlg.IsHomog m ((C₀ + G) I) := fun I => ExtAlg.isHomog_add (hC₀_hom I) ((trivQFold_isHomog_and_syzygy hωE_hom hG).1 I)
      have hC₀_eq_G : C₀ = G := by
        have hzero : ∀ I, (C₀ + G) I = 0 := fun I =>
          extAlg_eq_zero_of_coeffA_coeffB
            (fun S => if hS : S.card ≤ m + 1 then hGA I S hS else (coeffA_isHomog (hCG_hom I) S).1 (by omega))
            (fun T => if hT : T.card < m + 1 then hGB I T hT else (coeffB_isHomog (hCG_hom I) T).1 (by omega))
        funext I
        have h0 := congrArg (· + G I) (hzero I); simpa [Pi.add_apply, add_assoc, ExtAlg.add_self_eq_zero] using h0
      have hC₀_triv : C₀ ∈ trivQFoldSubmodule q m ωE := hC₀_eq_G ▸ hG
      -- Transport `C₀ ∈ trivQFoldSubmodule q m ωE` back to `C ∈ trivQFoldSubmodule q m ωN` via `mapExt eAdapt.symm`!
      have hback := mapExt_trivQFold eAdapt.symm ωE hωE_hom hC₀_triv; have hC_back : (fun I => mapExt eAdapt.symm m (C₀ I)) = C := funext fun I => mapExt_symm_mapExt eAdapt (hChom I)
      have hω_back : (fun i => mapExt eAdapt.symm 2 (ωE i)) = ωN := funext fun i => by
        have h := mapExt_symm_mapExt eAdapt (hωN_hom i)
        have h1 : mapExt eAdapt 2 (ωN i) = ωE i := by dsimp only [ωN, ωE]; rw [mapExt_toExtAlg, alt2ToAltForm_pullAlt2]
        rwa [h1] at h
      rwa [hC_back, hω_back] at hback

/-- `toExtAlg` is invariant under `domDomCongr (finCongr h)`. -/
lemma toExtAlg_domDomCongr {N m₁ m₂ : ℕ} (h : m₁ = m₂) (f : AltFormOn (Fin N → ZMod 2) m₁) :
    toExtAlg (f.domDomCongr (finCongr h)) = toExtAlg f := by
  subst h; ext U; dsimp only [toExtAlg]; split_ifs with hU
  · simp [AlternatingMap.domDomCongr_apply, finCongr]
  · rfl

/-- `AltFormOn E m` is finite-dimensional whenever `E` is finite-dimensional over `𝔽₂`. -/
lemma finiteDimensional_altFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) :
    FiniteDimensional (ZMod 2) (AltFormOn E m) := by
  let N := finrank (ZMod 2) E; let eE : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let eAlt : AltFormOn E m ≃ₗ[ZMod 2] AltFormOn (Fin N → ZMod 2) m :=
    { toFun := fun τ => τ.compLinearMap eE.symm.toLinearMap
      invFun := fun σ => σ.compLinearMap eE.toLinearMap
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl
      left_inv := fun τ => by ext v; simp
      right_inv := fun σ => by ext v; simp }
  let S_m := { S : Finset (Fin N) // S.card = m }
  let eS : ExtAlg.homogSubmodule N m ≃ₗ[ZMod 2] (S_m → ZMod 2) :=
    { toFun := fun f S => f.1.coeff S.1
      invFun := fun g =>
        ⟨⟨fun S => if h : S.card = m then g ⟨S, h⟩ else 0⟩, fun S hS => by
          by_contra hne; exact hS (by simp [hne])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; ext S
        change (if h : S.card = m then f.coeff S else 0) = f.coeff S
        by_cases hS : S.card = m
        · simp [hS]
        · simp only [hS, ↓reduceDIte]; symm; by_contra hne; exact hS (hf S hne)
      right_inv := fun g => funext fun ⟨S, hS⟩ => by simp [hS] }
  exact Module.Finite.equiv ((eAlt.trans (altFormEquivExtHomog N m)).trans eS).symm

/-- **Front A Master Theorem — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2`):**
Over `𝔽₂`, for EVERY `s ≥ 1`, EVERY `k ≥ 1`, and ANY `s` alternating 2-forms `ω_0, …, ω_{s-1}` on
a finite-dimensional `𝔽₂`-vector space `E` satisfying
`∀ c ≠ 0, 2 * k * s + 2 ≤ sympRank(∑ i, c i • ω_i)`:
every `k`-form syzygy `∑ i, ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)` is **100% Koszul-trivial**:
- For `k = 1`: `τ_i = 0` for all `i`.
- For `k ≥ 2`: there exist symmetric `(k - 2)`-forms `A : Fin s → Fin s → AltFormOn E (k - 2)`
  (`A i j = A j i`) such that `τ_i = ∑ j, A i j ∧ ω_j` (with `A i j ∧ ω_j` transported along `k - 2 + 2 = k`). -/
theorem exterior_kform_koszul_rigidity_all_s_k
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s k : ℕ} (_hs : 1 ≤ s) (hk : 1 ≤ k)
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (τ : Fin s → AltFormOn E k)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    (k = 1 → ∀ i, τ i = 0) ∧
    (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2), (∀ i j, A i j = A j i) ∧
      ∀ i : Fin s, τ i =
        (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega))) := by
  let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  -- Transport `ω` and `τ` to `Fin N → ZMod 2` via `e.symm`.
  let ωF : Fin s → Alt2FormOn (Fin N → ZMod 2) := fun i => pullAlt2 e.symm.toLinearMap (ω i); let τF : Fin s → AltFormOn (Fin N → ZMod 2) k := fun i => (τ i).compLinearMap e.symm.toLinearMap
  have hrkF : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * (1 + k - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωF i).bilin)) := by
    intro c hc; have h1 := hrk c hc
    have hfin : finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωF i).bilin)) =
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := by
      let eDual : (E →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun φ => φ.comp e.symm.toLinearMap
          invFun := fun ψ => ψ.comp e.toLinearMap
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
          left_inv := fun φ => LinearMap.ext fun x => by simp
          right_inv := fun ψ => LinearMap.ext fun y => by simp }
      have hrg : (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)).map eDual.toLinearMap =
          LinearMap.range (∑ i : Fin s, c i • (ωF i).bilin) := by
        ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          exact ⟨e x, LinearMap.ext fun y => by simp [eDual, ωF, pullAlt2]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨(∑ i : Fin s, c i • (ω i).bilin) (e.symm x), ⟨e.symm x, rfl⟩,
            LinearMap.ext fun y => by simp [eDual, ωF, pullAlt2]⟩
      rw [← hrg, eDual.finrank_map_eq]
    rw [hfin]; simpa [show 1 + k - 1 = k by omega] using h1
  let ωN : Fin s → ExtAlg N := fun i => toExtAlg (alt2ToAltForm (ωF i)); let C : QSet s 1 → ExtAlg N := fun I => toExtAlg (τF (Finset.card_eq_one.mp I.2).choose)
  have hC_hom : ∀ I, ExtAlg.IsHomog k (C I) := fun I => toExtAlg_isHomog _
  have hC_syz : qfoldWedge ωN C = 0 := by
    have hsyzF : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωF i)) (τF i) = 0 := by
      ext v; have h0 := congrArg (fun f : AltFormOn E (2 + k) => f (e.symm ∘ v)) hsyz; simp only [altFormOn_sum_apply, zero_apply] at h0 ⊢; rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
      have hw := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (2 + k) => f v)
        (wedgeAlt_compLinearMap e.symm.toLinearMap (alt2ToAltForm (ω i)) (τ i))
      simpa [ωF, τF, alt2ToAltForm_pullAlt2, Function.comp_def] using hw.symm
    have hsum_ext : ∑ i : Fin s, toExtAlg (τF i) * ωN i = 0 := by
      have h0 : toExtAlg (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωF i)) (τF i)) = 0 := by rw [hsyzF]; ext U; simp [toExtAlg]
      rw [toExtAlg_sum] at h0; rw [← h0]
      refine Finset.sum_congr rfl fun i _ => by rw [toExtAlg_wedgeAlt, mul_comm]
    rw [← hsum_ext]; unfold qfoldWedge
    refine Finset.sum_bij (fun I _ => (Finset.card_eq_one.mp I.2).choose)
      (fun _ _ => Finset.mem_univ _)
      (fun I₁ _ I₂ _ hEq => Subtype.ext (by
        rw [(Finset.card_eq_one.mp I₁.2).choose_spec, (Finset.card_eq_one.mp I₂.2).choose_spec, hEq]))
      (fun i _ => ⟨⟨{i}, Finset.card_singleton i⟩, Finset.mem_univ _, Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm⟩)
      (fun I _ => by
        set i := (Finset.card_eq_one.mp I.2).choose; have hIi : I.1 = {i} := (Finset.card_eq_one.mp I.2).choose_spec
        rw [hIi, Finset.prod_singleton])
  have hC_triv := exterior_qfold_koszul_rigidity_ext_fin (1 + k) (by omega) (le_refl _) ωF hrkF C hC_hom hC_syz
  have hC_sing : ∀ i : Fin s, C ⟨{i}, Finset.card_singleton i⟩ = toExtAlg (τF i) := fun i => by
    dsimp only [C]; have : (Finset.card_eq_one.mp (Finset.card_singleton i)).choose = i := Finset.singleton_injective (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec.symm; rw [this]
  refine ⟨fun hk1 i => ?_, fun hk2 => ?_⟩
  · subst hk1
    unfold trivQFoldSubmodule at hC_triv; simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, Submodule.mem_bot] at hC_triv
    have h0 : toExtAlg (τF i) = 0 := by rw [← hC_sing i, hC_triv]; rfl
    have hτF0 : τF i = 0 := by
      have := congrArg (ofExtAlg 1) h0; rw [ofExtAlg_toExtAlg] at this; have hof0 : ofExtAlg 1 (0 : ExtAlg N) = 0 := by simp [ofExtAlg]
      rwa [hof0] at this
    ext v; have h1 := congrArg (fun f : AltFormOn (Fin N → ZMod 2) 1 => f (e ∘ v)) hτF0; simpa [τF, Function.comp_def] using h1
  · -- Extract symmetric `A : Fin s → Fin s → AltFormOn E (k - 2)` from `C ∈ trivQFoldSubmodule 1 k ωN`!
    unfold trivQFoldSubmodule at hC_triv; simp only [show ¬ k < 2 by omega, ↓reduceIte] at hC_triv
    have hSym : ∀ g ∈ Submodule.span (ZMod 2)
        ({ g : QSet s 1 → ExtAlg N |
            ∃ (I : QSet s 1) (a : Fin s) (_ : a ∈ I.1) (α : ExtAlg N), ExtAlg.IsHomog (k - 2) α ∧ g = Pi.single I (α * ωN a) } ∪
         { g : QSet s 1 → ExtAlg N |
            ∃ (J : Finset (Fin s)) (hJ : J.card = 1 + 1) (u v : Fin s) (hu : u ∈ J) (hv : v ∈ J) (α : ExtAlg N), ExtAlg.IsHomog (k - 2) α ∧
              g = Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]⟩ : QSet s 1) (α * ωN u) +
                  Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]⟩ : QSet s 1) (α * ωN v) }),
        ∃ A : Fin s → Fin s → ExtAlg N, (∀ i j, ExtAlg.IsHomog (k - 2) (A i j)) ∧ (∀ i j, A i j = A j i) ∧
          ∀ i : Fin s, g ⟨{i}, Finset.card_singleton i⟩ = ∑ j : Fin s, A i j * ωN j := by
      intro g hg
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro g (⟨I, a, ha, α, hα, rfl⟩ | ⟨J, hJ, u, v, hu, hv, α, hα, rfl⟩)
        · have hIa : I = ⟨{a}, Finset.card_singleton a⟩ := Subtype.ext (by
            obtain ⟨b, hb⟩ := Finset.card_eq_one.mp I.2
            rw [hb, Finset.mem_singleton] at ha; subst ha; exact hb)
          let A0 : Fin s → Fin s → ExtAlg N := fun i j => if i = a ∧ j = a then α else 0
          refine ⟨A0, fun i j => ?_, fun i j => by dsimp only [A0]; split_ifs <;> tauto, fun i => ?_⟩
          · dsimp only [A0]; split_ifs
            · exact hα
            · exact ExtAlg.isHomog_zero _
          · rw [hIa]
            by_cases hia : i = a
            · rcases hia with rfl; simp only [Pi.single_eq_same]
              rw [Finset.sum_eq_single i]; · simp [A0]
              · intro j _ hja; simp [A0, hja]
              · intro hm; exact absurd (Finset.mem_univ i) hm
            · have hne : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{a}, Finset.card_singleton a⟩ :=
                fun h => hia (Finset.singleton_injective (congrArg Subtype.val h))
              rw [Pi.single_eq_of_ne hne]; simp [A0, hia]
        · by_cases huv : u = v
          · rcases huv with rfl
            refine ⟨0, fun _ _ => ExtAlg.isHomog_zero _, fun _ _ => rfl, fun i => ?_⟩
            simp only [Pi.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; exact ExtAlg.add_self_eq_zero _
          · have hJuv : J = {u, v} := by
              have hsub : ({u, v} : Finset (Fin s)) ⊆ J := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hJ])).symm
            have hJu : (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]⟩ : QSet s 1) = ⟨{v}, Finset.card_singleton v⟩ := by
              apply Subtype.ext; change J.erase u = {v}; rw [hJuv]
              exact Finset.erase_insert (by simp [huv])
            have hJv : (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]⟩ : QSet s 1) = ⟨{u}, Finset.card_singleton u⟩ := by
              apply Subtype.ext; change J.erase v = {u}; rw [hJuv, Finset.pair_comm]
              exact Finset.erase_insert (by simp [Ne.symm huv])
            let A0 : Fin s → Fin s → ExtAlg N := fun i j => if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then α else 0
            refine ⟨A0, fun i j => ?_, fun i j => by dsimp only [A0]; split_ifs <;> tauto, fun i => ?_⟩
            · dsimp only [A0]; split_ifs
              · exact hα
              · exact ExtAlg.isHomog_zero _
            · simp only [Pi.add_apply, hJu, hJv]
              by_cases hiu : i = u
              · rcases hiu with rfl
                have hne : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{v}, Finset.card_singleton v⟩ := fun h => huv (Finset.singleton_injective (congrArg Subtype.val h))
                rw [Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_add, Finset.sum_eq_single v]
                · simp [A0]
                · intro j _ hjv; simp [A0, hjv, huv]
                · intro hm; exact absurd (Finset.mem_univ v) hm
              · by_cases hiv : i = v
                · rcases hiv with rfl
                  have hne : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{u}, Finset.card_singleton u⟩ := fun h => hiu (Finset.singleton_injective (congrArg Subtype.val h))
                  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero, Finset.sum_eq_single u]
                  · simp [A0]
                  · intro j _ hju; simp [A0, hju, hiu]
                  · intro hm; exact absurd (Finset.mem_univ u) hm
                · have hne1 : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{v}, Finset.card_singleton v⟩ :=
                    fun h => hiv (Finset.singleton_injective (congrArg Subtype.val h))
                  have hne2 : (⟨{i}, Finset.card_singleton i⟩ : QSet s 1) ≠ ⟨{u}, Finset.card_singleton u⟩ := fun h => hiu (Finset.singleton_injective (congrArg Subtype.val h))
                  rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, add_zero]; symm; exact Finset.sum_eq_zero fun j _ => by simp [A0, hiu, hiv]
      · exact ⟨0, fun _ _ => ExtAlg.isHomog_zero _, fun _ _ => rfl, fun _ => by simp⟩
      · rintro x y _ _ ⟨Ax, hAx1, hAx2, hAx3⟩ ⟨Ay, hAy1, hAy2, hAy3⟩
        exact ⟨fun i j => Ax i j + Ay i j,
          fun i j => ExtAlg.isHomog_add (hAx1 i j) (hAy1 i j),
          fun i j => by dsimp only; rw [hAx2 i j, hAy2 i j],
          fun i => by simp [Pi.add_apply, hAx3 i, hAy3 i, add_mul, Finset.sum_add_distrib]⟩
      · rintro c x _ ⟨Ax, hAx1, hAx2, hAx3⟩
        exact ⟨fun i j => c • Ax i j,
          fun i j => ExtAlg.isHomog_smul c (hAx1 i j),
          fun i j => by dsimp only; rw [hAx2 i j],
          fun i => by simp [Pi.smul_apply, hAx3 i, ExtAlg.smul_mul_assoc', Finset.smul_sum]⟩
    obtain ⟨Aext, hAext_hom, hAext_sym, hAext_eq⟩ := hSym C hC_triv; let AF : Fin s → Fin s → AltFormOn (Fin N → ZMod 2) (k - 2) := fun i j => ofExtAlg (k - 2) (Aext i j)
    let A : Fin s → Fin s → AltFormOn E (k - 2) := fun i j => (AF i j).compLinearMap e.toLinearMap
    refine ⟨A, fun i j => by simp only [A, AF, hAext_sym i j], fun i => ?_⟩
    have hk_eq : k - 2 + 2 = k := by omega
    have hEqF : τF i = (∑ j : Fin s, wedgeAlt (AF i j) (alt2ToAltForm (ωF j))).domDomCongr (finCongr hk_eq) := by
      have hEq_ext : toExtAlg (τF i) =
          toExtAlg ((∑ j : Fin s, wedgeAlt (AF i j) (alt2ToAltForm (ωF j))).domDomCongr (finCongr hk_eq)) := by
        rw [toExtAlg_domDomCongr hk_eq, toExtAlg_sum, ← hC_sing i, hAext_eq i]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [toExtAlg_wedgeAlt, toExtAlg_ofExtAlg (hAext_hom i j)]
      have hof := congrArg (ofExtAlg k) hEq_ext
      rwa [ofExtAlg_toExtAlg, ofExtAlg_toExtAlg] at hof
    ext v; have hv := congrArg (fun f : AltFormOn (Fin N → ZMod 2) k => f (e ∘ v)) hEqF
    simp only [τF, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe, AlternatingMap.domDomCongr_apply, altFormOn_sum_apply, Function.comp_apply, LinearEquiv.symm_apply_apply] at hv ⊢; rw [hv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw := congrArg (fun f : AltFormOn E (k - 2 + 2) => f (v ∘ (finCongr hk_eq)))
      (wedgeAlt_compLinearMap e.toLinearMap (AF i j) (alt2ToAltForm (ωF j)))
    have hcomp2 : (alt2ToAltForm (ωF j)).compLinearMap e.toLinearMap = alt2ToAltForm (ω j) := by ext w; simp [ωF, pullAlt2, alt2ToAltForm]
    simpa [A, hcomp2, Function.comp_def] using hw

/-! ### 2.4 Exact `s = 1` Koszul Complex Exactness & Alternating Kernel Dimension Formula -/

/-- Left exterior multiplication by a 2-form `ω`: `τ ↦ ω ∧ τ : AltFormOn E k →ₗ AltFormOn E (2 + k)`. -/
def wedgeLeftAlt2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ) : AltFormOn E k →ₗ[ZMod 2] AltFormOn E (2 + k) where
  toFun τ := wedgeAlt (alt2ToAltForm ω) τ
  map_add' τ₁ τ₂ := wedgeAlt_add_right _ τ₁ τ₂
  map_smul' c τ := wedgeAlt_smul_right c _ τ

/-- Commutativity of `wedgeAlt` up to `domDomCongr (finCongr (add_comm p q))` over `𝔽₂`. -/
lemma wedgeAlt_comm_domDomCongr {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) :
    (wedgeAlt α β).domDomCongr (finCongr (add_comm p q)) = wedgeAlt β α := by
  let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun; let αF := α.compLinearMap e.symm.toLinearMap; let βF := β.compLinearMap e.symm.toLinearMap
  have hF : (wedgeAlt αF βF).domDomCongr (finCongr (add_comm p q)) = wedgeAlt βF αF := by
    have hext : toExtAlg ((wedgeAlt αF βF).domDomCongr (finCongr (add_comm p q))) = toExtAlg (wedgeAlt βF αF) := by rw [toExtAlg_domDomCongr (add_comm p q), toExtAlg_wedgeAlt, toExtAlg_wedgeAlt, mul_comm]
    have := congrArg (ofExtAlg (q + p)) hext
    rwa [ofExtAlg_toExtAlg, ofExtAlg_toExtAlg] at this
  ext v; have hv := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (q + p) => f (e ∘ v)) hF; simp only [AlternatingMap.domDomCongr_apply] at hv ⊢
  have h1 := congrArg (fun f : AltFormOn E (p + q) => f (v ∘ finCongr (add_comm p q)))
    (wedgeAlt_compLinearMap e.toLinearMap αF βF)
  have h2 := congrArg (fun f : AltFormOn E (q + p) => f v) (wedgeAlt_compLinearMap e.toLinearMap βF αF)
  have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
  have hβ : βF.compLinearMap e.toLinearMap = β := by ext w; simp [βF]
  rw [hα, hβ] at h1 h2
  have hL : (wedgeAlt αF βF) ((e ∘ v) ∘ finCongr (add_comm p q)) = (wedgeAlt α β) (v ∘ finCongr (add_comm p q)) := by simpa [Function.comp_def] using h1
  have hR : (wedgeAlt βF αF) (e ∘ v) = (wedgeAlt β α) v := by simpa [Function.comp_def] using h2
  rw [hL, hR] at hv; exact hv

/-- Exactness recurrence at `s = 1`: when `2 * (k + 2) + 2 ≤ sympRank ω`,
`dim ker(ω ∧ · on Λ^{k+2}) + dim ker(ω ∧ · on Λ^k) = C(dim E, k)`. -/
theorem finrank_ker_wedgeLeftAlt2_add_two
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ)
    (hrk : 2 * (k + 2) + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin)) :
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω (k + 2))) +
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) =
      Nat.choose (finrank (ZMod 2) E) k := by
  have : FiniteDimensional (ZMod 2) (AltFormOn E k) := finiteDimensional_altFormOn k
  let eDom : AltFormOn E (2 + k) ≃ₗ[ZMod 2] AltFormOn E (k + 2) :=
    { toFun := fun f => f.domDomCongr (finCongr (add_comm 2 k))
      invFun := fun f => f.domDomCongr (finCongr (add_comm k 2))
      map_add' := fun _ _ => by ext v; rfl
      map_smul' := fun _ _ => by ext v; rfl
      left_inv := fun f => by ext v; simp [AlternatingMap.domDomCongr_apply, Function.comp_def]
      right_inv := fun f => by ext v; simp [AlternatingMap.domDomCongr_apply, Function.comp_def] }
  have hker_eq : LinearMap.ker (wedgeLeftAlt2 ω (k + 2)) =
      (LinearMap.range (wedgeLeftAlt2 ω k)).map eDom.toLinearMap := by
    ext τ; simp only [LinearMap.mem_ker, Submodule.mem_map, LinearMap.mem_range]
    constructor
    · intro hτ
      have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
          2 * (k + 2) * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin)) := by
        intro c hc; have hc0 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by fin_cases i; exact h0)
        have hsum : (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin) = ω.bilin := by rw [Fin.sum_univ_one, hc0, one_smul]
        rw [hsum]; simpa using hrk
      have hsyz : ∑ i : Fin 1, wedgeAlt (alt2ToAltForm ((fun _ : Fin 1 => ω) i)) ((fun _ : Fin 1 => τ) i) = 0 := by simpa [wedgeLeftAlt2] using hτ
      have hrig := (exterior_kform_koszul_rigidity_all_s_k (by omega : 1 ≤ 1) (by omega : 1 ≤ k + 2)
        (fun _ : Fin 1 => ω) hrk1 (fun _ : Fin 1 => τ) hsyz).2 (by omega)
      obtain ⟨A, _, hA⟩ := hrig
      refine ⟨wedgeAlt (alt2ToAltForm ω) (A 0 0), ⟨A 0 0, rfl⟩, ?_⟩
      have h0 := hA 0; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h0
      rw [h0]; have hcomm := wedgeAlt_comm_domDomCongr (alt2ToAltForm ω) (A 0 0); ext v; have hEq := congrArg (fun f : AltFormOn E (k + 2) => f v) hcomm
      dsimp only [eDom, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; simpa [AlternatingMap.domDomCongr_apply, finCongr] using hEq
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      -- Show `ω ∧ (ω ∧ α) = 0` via `toExtAlg`!
      let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
      let ωF := (alt2ToAltForm ω).compLinearMap e.symm.toLinearMap; let αF := α.compLinearMap e.symm.toLinearMap
      have h0F : wedgeAlt ωF ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k))) = 0 := by
        have hext : toExtAlg (wedgeAlt ωF ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k)))) = 0 := by
          rw [toExtAlg_wedgeAlt, toExtAlg_domDomCongr (add_comm 2 k), toExtAlg_wedgeAlt, ← mul_assoc, ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog ωF), zero_mul]
        have := congrArg (ofExtAlg (2 + (k + 2))) hext; rw [ofExtAlg_toExtAlg] at this; have hof0 : ofExtAlg (2 + (k + 2)) (0 : ExtAlg N) = 0 := by simp [ofExtAlg]
        rwa [hof0] at this
      ext v; have hv := congrArg (fun f : AltFormOn (Fin N → ZMod 2) (2 + (k + 2)) => f (e ∘ v)) h0F
      have hpull : (wedgeAlt ωF ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k)))).compLinearMap e.toLinearMap =
          wedgeAlt (alt2ToAltForm ω) ((wedgeAlt (alt2ToAltForm ω) α).domDomCongr (finCongr (add_comm 2 k))) := by
        rw [wedgeAlt_compLinearMap]; have hω : ωF.compLinearMap e.toLinearMap = alt2ToAltForm ω := by ext w; simp [ωF]
        have hα : αF.compLinearMap e.toLinearMap = α := by ext w; simp [αF]
        have hdomc : ((wedgeAlt ωF αF).domDomCongr (finCongr (add_comm 2 k))).compLinearMap e.toLinearMap =
            (wedgeAlt (alt2ToAltForm ω) α).domDomCongr (finCongr (add_comm 2 k)) := by
          ext w
          have hw := congrArg (fun f : AltFormOn E (2 + k) => f (w ∘ finCongr (add_comm 2 k)))
            (wedgeAlt_compLinearMap e.toLinearMap ωF αF)
          rw [hω, hα] at hw; simpa [AlternatingMap.domDomCongr_apply, Function.comp_def] using hw
        rw [hω, hdomc]
      have hLHS := congrArg (fun f : AltFormOn E (2 + (k + 2)) => f v) hpull; simpa [wedgeLeftAlt2, eDom, Function.comp_def] using hLHS.symm.trans hv
  rw [hker_eq, eDom.finrank_map_eq, LinearMap.finrank_range_add_finrank_ker, finrank_altFormOn]

/-- **Closed-Form All-`k` Alternating Kernel Dimension Formula (`s = 1`):**
Whenever `sympRank(ω) ≥ 2k + 2`, the `k`-form syzygy kernel `ker(τ ↦ ω ∧ τ)` has exact dimension
`∑_{j = 1}^{⌊k/2⌋} (-1)^{j - 1} C(dim E, k - 2j)`. -/
theorem finrank_ker_wedgeLeftAlt2_eq_alt_sum
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) :
    ∀ k : ℕ, 2 * k + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) →
      (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) : ℤ) =
        ∑ j ∈ Finset.Icc 1 (k / 2), (-1 : ℤ) ^ (j - 1) * (Nat.choose (finrank (ZMod 2) E) (k - 2 * j) : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hrk; rcases k with _ | _ | k'
    · -- `k = 0`: `ω ≠ 0` so `ker = ⊥`, `Icc 1 0 = ∅`!
      have hker0 : LinearMap.ker (wedgeLeftAlt2 ω 0) = ⊥ := by
        rw [eq_bot_iff]; intro τ hτ; rw [Submodule.mem_bot]
        by_contra hne
        have hτ1 : τ Fin.elim0 = 1 := (zmod2_eq_zero_or_one (τ Fin.elim0)).resolve_left fun h0 => hne (by ext v; have : v = Fin.elim0 := funext fun i => Fin.elim0 i; rw [this, h0]; rfl)
        have hω0 : alt2ToAltForm ω = 0 := by
          ext v; have hv := congrArg (fun f : AltFormOn E (2 + 0) => f v) hτ; simp only [wedgeLeftAlt2, LinearMap.coe_mk, AddHom.coe_mk, wedgeAlt_apply, zero_apply] at hv
          let uS : { S // S ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin (2 + 0))) } :=
            ⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
          rw [Finset.sum_eq_single uS] at hv
          · have hcomp0 : (fun b : Fin 0 => v ((uS.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp uS.2).2)) b)) = Fin.elim0 := funext fun i => Fin.elim0 i
            have hord : uS.1.orderEmbOfFin (Finset.mem_powersetCard.mp uS.2).2 = OrderIso.refl (Fin 2) :=
              (Finset.orderEmbOfFin_unique' (f := (OrderIso.refl (Fin 2)).toOrderEmbedding) _ fun _ => Finset.mem_univ _).symm
            rw [hcomp0, hτ1, mul_one, hord] at hv; exact hv
          · intro S _ hne; exfalso; apply hne
            exact Subtype.ext (Finset.eq_univ_of_card S.1 (by simpa using (Finset.mem_powersetCard.mp S.2).2))
          · intro hm; exact absurd (Finset.mem_attach _ uS) hm
        have hbil0 : ω.bilin = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by
          have := congrArg (fun f : AltFormOn E 2 => f ![x, y]) hω0; simpa [alt2ToAltForm] using this
        rw [hbil0, LinearMap.range_zero, finrank_bot] at hrk; omega
      rw [hker0]; simp
    · -- `k = 1`: `ker = ⊥` by `exterior_kform_koszul_rigidity_all_s_k` at `s = 1, k = 1`!
      have hker1 : LinearMap.ker (wedgeLeftAlt2 ω 1) = ⊥ := by
        rw [eq_bot_iff]; intro τ hτ; rw [Submodule.mem_bot]
        have hrk1 : ∀ c : Fin 1 → ZMod 2, c ≠ 0 →
            2 * 1 * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin)) := by
          intro c hc; have hc0 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by fin_cases i; exact h0)
          have hsum : (∑ i : Fin 1, c i • ((fun _ : Fin 1 => ω) i).bilin) = ω.bilin := by rw [Fin.sum_univ_one, hc0, one_smul]
          rw [hsum]; simpa using hrk
        exact (exterior_kform_koszul_rigidity_all_s_k (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
          (fun _ : Fin 1 => ω) hrk1 (fun _ : Fin 1 => τ) (by simpa [wedgeLeftAlt2] using hτ)).1 rfl 0
      rw [hker1]; simp
    · -- `k = k' + 2`: recurrence + IH on `k'`!
      have hrec := finrank_ker_wedgeLeftAlt2_add_two ω k' hrk; have hih := ih k' (by omega) (by omega)
      have hrecZ : (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω (k' + 2))) : ℤ) = (Nat.choose (finrank (ZMod 2) E) k' : ℤ) -
          (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k')) : ℤ) := by omega
      rw [hrecZ, hih]; have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
      rw [hdiv]
      have hsplit : Finset.Icc 1 (k' / 2 + 1) = insert 1 ((Finset.Icc 1 (k' / 2)).image (· + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hj1 : j = 1
          · exact Or.inl hj1
          · exact Or.inr ⟨j - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j', ⟨h1, h2⟩, rfl⟩) <;> omega
      have hnot : (1 : ℕ) ∉ (Finset.Icc 1 (k' / 2)).image (· + 1) := by simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]; omega
      rw [hsplit, Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Nat.add_sub_cancel, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1; have hsub : k' + 2 - 2 * (j + 1) = k' - 2 * j := by omega
      have hpow : (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      rw [hsub, hpow]; ring

/-! ### 2.5 Pointwise-Sharp Galois Obstruction Family `𝔽_{2^s}^{2k}` (`min_rank = 2ks`) & Exact Dichotomy -/

/-- Coordinate-free universal Galois obstruction on `K^{2k}` (`[K : 𝔽₂] = s`, `s ≥ 1, k ≥ 1`):
`Ω = ∑_{j=0}^{k-1} X_{2j} ∧ X_{2j+1}` (exact rank `2ks` on every nonzero `𝔽₂`-linear combination)
and `Τ = X_0 ∧ X_2 ∧ ⋯ ∧ X_{2k-2}` (`Matrix.detRowAlternating` on the `k` even coordinates) yield
a genuine NON-KOSZUL `k`-form syzygy `∑_i ω_i ∧ τ_i = 0`! -/
private lemma galois_kform_obstruction_on_field_space
    (K : Type*) [Field K] [CharP K 2] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hdim : finrank (ZMod 2) K = s) :
    ∃ (ωV : Fin s → Alt2FormOn (Fin (2 * k) → K)) (τV : Fin s → AltFormOn (Fin (2 * k) → K) k), (∀ c : Fin s → ZMod 2, c ≠ 0 → finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωV i)) (τV i) = 0) ∧
      (k = 1 → ∃ i, τV i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k) → K) (k - 2),
        ∀ i : Fin s, τV i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ωV j))).domDomCongr (finCongr (by omega))) := by
  let V := Fin (2 * k) → K; let b : Module.Basis (Fin s) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hdim); let k₀ : Fin s := ⟨0, hs⟩; let tr : K →ₗ[ZMod 2] ZMod 2 := b.coord k₀
  have hV_dim : finrank (ZMod 2) V = 2 * k * s := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim]
  -- Symplectic 2-form `Ω` over `K` on `V = K^{2k}`.
  let Ω : V → V → K := fun x y =>
    ∑ j : Fin k, (x ⟨2 * j.1, by omega⟩ * y ⟨2 * j.1 + 1, by omega⟩ +
                  x ⟨2 * j.1 + 1, by omega⟩ * y ⟨2 * j.1, by omega⟩)
  have hΩa1 : ∀ x₁ x₂ y, Ω (x₁ + x₂) y = Ω x₁ y + Ω x₂ y := fun x₁ x₂ y => by
    dsimp only [Ω]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by change (x₁ _ + x₂ _) * y _ + (x₁ _ + x₂ _) * y _ = _; ring
  have hΩa2 : ∀ x y₁ y₂, Ω x (y₁ + y₂) = Ω x y₁ + Ω x y₂ := fun x y₁ y₂ => by
    dsimp only [Ω]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by change x _ * (y₁ _ + y₂ _) + x _ * (y₁ _ + y₂ _) = _; ring
  have hΩs1 : ∀ (c : ZMod 2) x y, Ω (c • x) y = c • Ω x y := fun c _ _ => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, Ω]; exact Finset.sum_eq_zero fun _ _ => by change (0 : K) * _ + (0 : K) * _ = 0; ring
    · simp [Ω]
  have hΩs2 : ∀ (c : ZMod 2) x y, Ω x (c • y) = c • Ω x y := fun c _ _ => by
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, Ω]; exact Finset.sum_eq_zero fun _ _ => by change _ * (0 : K) + _ * (0 : K) = 0; ring
    · simp [Ω]
  have hΩ_alt : ∀ x, Ω x x = 0 := fun x =>
    Finset.sum_eq_zero fun j _ => by
      have h : x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ + x ⟨2 * j.1 + 1, by omega⟩ * x ⟨2 * j.1, by omega⟩ =
          x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ + x ⟨2 * j.1, by omega⟩ * x ⟨2 * j.1 + 1, by omega⟩ := by ring
      rw [h]; exact CharTwo.add_self_eq_zero _
  let ωV : Fin s → Alt2FormOn V := fun i =>
    { bilin :=
        { toFun := fun x =>
            { toFun := fun y => b.coord i (Ω x y)
              map_add' := fun _ _ => by rw [hΩa2, map_add]
              map_smul' := fun _ _ => by rw [hΩs2, map_smul]; rfl }
          map_add' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩa1, map_add]; rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => by change b.coord i (Ω _ _) = _; rw [hΩs1, map_smul]; rfl }
      alt := fun x => by change b.coord i (Ω x x) = 0; rw [hΩ_alt, map_zero] }
  -- Primitive Lagrangian `k`-form `Τ_K = X_0 ∧ X_2 ∧ ⋯ ∧ X_{2k-2}` over `K` via `Matrix.detRowAlternating`!
  let projEven : V →ₗ[K] (Fin k → K) :=
    { toFun := fun v j => v ⟨2 * j.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Τ_K : AlternatingMap K V K (Fin k) := (Matrix.detRowAlternating (R := K) (n := Fin k)).compLinearMap projEven
  let τV : Fin s → AltFormOn V k := fun i =>
    { toFun := fun v => tr (b i * Τ_K v)
      map_update_add' := @fun inst v a x y => by
        cases Subsingleton.elim inst (instDecidableEqFin k)
        rw [Τ_K.map_update_add, mul_add, map_add]
      map_update_smul' := @fun inst v a r x => by
        cases Subsingleton.elim inst (instDecidableEqFin k)
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · have h0 : (0 : ZMod 2) • x = (0 : K) • x := by simp
          rw [h0, Τ_K.map_update_smul, zero_smul, mul_zero, map_zero]; simp
        · simp
      map_eq_zero_of_eq' := fun v a₁ a₂ hv hne => by
        rw [Τ_K.map_eq_zero_of_eq v hv hne, mul_zero, map_zero] }
  -- 1. Full symplectic rank `2ks` on every nonzero `𝔽₂`-linear combination!
  have hrkV : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)) = 2 * k * s := fun c hc => by
    let φ : K →ₗ[ZMod 2] ZMod 2 := ∑ i : Fin s, c i • b.coord i; have ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := by by_contra h; push Not at h; exact hc (funext h)
    have hz : φ (b i₀) = 1 := by
      dsimp only [φ]; rw [LinearMap.sum_apply, Finset.sum_eq_single i₀]
      · simp [b.coord_apply, (zmod2_eq_zero_or_one (c i₀)).resolve_left hi₀]
      · intro j _ hji; simp [b.coord_apply, b.repr_self, Ne.symm hji]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    have hker_bot : LinearMap.ker (∑ i : Fin s, c i • (ωV i).bilin) = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      have hx0 : ∀ y : V, φ (Ω x y) = 0 := fun y => by
        have h := LinearMap.congr_fun hx y; simpa [φ, ωV, LinearMap.sum_apply, LinearMap.smul_apply] using h
      let mate : Fin (2 * k) → Fin (2 * k) := fun idx => if h : idx.1 % 2 = 0 then ⟨idx.1 + 1, by omega⟩ else ⟨idx.1 - 1, by omega⟩
      have hΩ_single : ∀ (idx : Fin (2 * k)) (a : K), Ω x (Pi.single (mate idx) a) = x idx * a := fun idx a => by
        let j₀ : Fin k := ⟨idx.1 / 2, by omega⟩
        dsimp only [Ω]; rw [Finset.sum_eq_single j₀]
        · dsimp only [mate]; by_cases hev : idx.1 % 2 = 0
          · simp only [hev, ↓reduceDIte]
            have h0 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) = idx := Fin.ext (by dsimp only [j₀]; omega)
            have h1 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) = ⟨idx.1 + 1, by omega⟩ := Fin.ext (by dsimp only [j₀]; omega)
            have hne : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) ≠ ⟨idx.1 + 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only [j₀] at this; omega
            rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne hne, h0, mul_zero, add_zero]
          · simp only [hev, ↓reduceDIte]
            have h0 : (⟨2 * j₀.1, by omega⟩ : Fin (2 * k)) = ⟨idx.1 - 1, by omega⟩ := Fin.ext (by dsimp only [j₀]; omega)
            have h1 : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) = idx := Fin.ext (by dsimp only [j₀]; omega)
            have hne : (⟨2 * j₀.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨idx.1 - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only [j₀] at this; omega
            rw [h0, Pi.single_eq_same, Pi.single_eq_of_ne hne, h1, mul_zero, zero_add]
        · intro j _ hj
          have hne1 : (⟨2 * j.1, by omega⟩ : Fin (2 * k)) ≠ mate idx := fun h => hj (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only [mate] at hv; dsimp only [j₀]
            split_ifs at hv <;> (dsimp only at hv; omega)))
          have hne2 : (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) ≠ mate idx := fun h => hj (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only [mate] at hv; dsimp only [j₀]
            split_ifs at hv <;> (dsimp only at hv; omega)))
          rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, mul_zero, mul_zero, add_zero]
        · intro hm; exact absurd (Finset.mem_univ j₀) hm
      funext idx; by_contra hne
      have h := hx0 (Pi.single (mate idx) ((x idx)⁻¹ * b i₀)); rw [hΩ_single idx, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, hz] at h; exact one_ne_zero h
    have hrn := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin s, c i • (ωV i).bilin); rw [hker_bot, finrank_bot, add_zero, hV_dim] at hrn; exact hrn
  -- 2. Exact `(2 + k)`-form syzygy `∑ i, ωV i ∧ τV i = 0` via repeated-column `(k + 1) × (k + 1)` determinant!
  have hprod_id : ∀ a d : K, ∑ i : Fin s, b.coord i a * tr (b i * d) = tr (a * d) := fun a d => by
    conv_rhs => rw [← b.sum_repr a, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]; rfl
  have hsyzV : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ωV i)) (τV i) = 0 := by
    ext v; simp only [altFormOn_sum_apply, wedgeAlt_apply, zero_apply]; rw [Finset.sum_comm]
    have hstep1' : (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
        ∑ i : Fin s, (alt2ToAltForm (ωV i)) (fun a => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 a)) *
          (τV i) (fun b => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2) b))) =
        tr (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
          Ω (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0))
            (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1)) *
          Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ⟨S, hS⟩ _ => hprod_id _ _
    rw [hstep1']
    suffices hK0 : (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
        Ω (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0))
          (v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1)) *
        Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) = 0 by
      rw [hK0, map_zero]
    -- Expand `Ω = ∑_{j : Fin k} Ω_j` and show EACH `j` vanishes via `(k + 1) × (k + 1)` determinant with column `0` = column `j.succ`!
    dsimp only [Ω]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    -- Re-express sum over unordered 2-sets `{a, b}` as sum over ordered pairs `a ≠ b`:
    let p : Fin (2 + k) → K := fun a => v a ⟨2 * j.1, by omega⟩
    let q : Fin (2 + k) → K := fun a => v a ⟨2 * j.1 + 1, by omega⟩
    have hpair_eq : (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach,
        (p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) * q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1) + q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) *
         p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1)) *
        Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) =
        ∑ b : Fin (2 + k), q b *
          ∑ a ∈ (Finset.univ.erase b).attach,
            p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
              (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2)))) := by
      -- Split ordered pairs `(a, b)` with `a ≠ b` into `a < b` and `b < a`!
      have hord_sum : (∑ b : Fin (2 + k), q b *
            ∑ a ∈ (Finset.univ.erase b).attach,
              p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
                (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2))))) =
          (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach, p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) * q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1) *
            Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) +
          (∑ S ∈ ((Finset.univ : Finset (Fin (2 + k))).powersetCard 2).attach, q (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0) * p (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 1) *
            Τ_K (v ∘ S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.mem_powersetCard.mp S.2).2))) := by
        simp_rw [Finset.mul_sum]
        have hflat : (∑ b : Fin (2 + k), ∑ a ∈ (Finset.univ.erase b).attach,
              q b * (p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
                (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2)))))) =
            ∑ ab ∈ ((Finset.univ : Finset (Fin (2 + k) × Fin (2 + k))).filter fun ab => ab.1 ≠ ab.2).attach,
              p ab.1.1 * q ab.1.2 * Τ_K (v ∘ ({ab.1.1, ab.1.2} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
                (card_compl_of_card_eq (Finset.card_pair (Finset.mem_filter.mp ab.2).2))) := by
          rw [Finset.sum_sigma']
          refine Finset.sum_bij
            (fun ⟨b, a⟩ _ => ⟨(a.1, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ne_of_mem_erase a.2⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ hEq => by
              have h1 := congrArg (fun x => x.1.1) hEq; have h2 := congrArg (fun x => x.1.2) hEq
              dsimp only at h1 h2; subst h2; congr 1; exact Subtype.ext h1)
            (fun ⟨⟨a, b⟩, hab⟩ _ => ⟨⟨b, ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hab).2, Finset.mem_univ _⟩⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩, Subtype.ext rfl⟩)
            (fun ⟨b, a⟩ _ => by ring)
        rw [hflat]; let P := (Finset.univ : Finset (Fin (2 + k) × Fin (2 + k))).filter fun ab => ab.1 ≠ ab.2
        have hsplitP : P.attach =
            (P.attach.filter fun ab => ab.1.1 < ab.1.2) ∪ (P.attach.filter fun ab => ab.1.2 < ab.1.1) := by
          ext ⟨⟨a, b⟩, hab⟩; simp only [Finset.mem_attach, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; exact lt_or_gt_of_ne (Finset.mem_filter.mp hab).2
        have hdisjP : Disjoint (P.attach.filter fun ab => ab.1.1 < ab.1.2) (P.attach.filter fun ab => ab.1.2 < ab.1.1) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [hsplitP, Finset.sum_union hdisjP]; congr 1
        · refine Finset.sum_bij
            (fun ab hab => ⟨{ab.1.1, ab.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp ab.2).2⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun ab₁ hab₁ ab₂ hab₂ hEq => by
              have hlt1 := (Finset.mem_filter.mp hab₁).2; have hlt2 := (Finset.mem_filter.mp hab₂).2; have hset : ({ab₁.1.1, ab₁.1.2} : Finset (Fin (2 + k))) = {ab₂.1.1, ab₂.1.2} := congrArg Subtype.val hEq
              have h1 : ab₁.1.1 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_self _ _
              have h2 : ab₁.1.2 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _); simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              exact Subtype.ext (Prod.ext (by omega) (by omega)))
            (fun ⟨S, hS⟩ _ => by
              have hSc := (Finset.mem_powersetCard.mp hS).2; let a := S.orderEmbOfFin hSc 0; let b := S.orderEmbOfFin hSc 1
              have hlt : a < b := (S.orderEmbOfFin hSc).strictMono (by decide); have hne : a ≠ b := ne_of_lt hlt
              have hS_eq : ({a, b} : Finset (Fin (2 + k))) = S := by
                have hsub : ({a, b} : Finset (Fin (2 + k))) ⊆ S := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact S.orderEmbOfFin_mem hSc _
                exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hSc])
              refine ⟨⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩, Subtype.ext hS_eq⟩)
            (fun ab hab => by
              have hlt := (Finset.mem_filter.mp hab).2; have hcard := Finset.card_pair (ne_of_lt hlt)
              have h0 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 = ab.1.1 := by
                have hm0 := Finset.orderEmbOfFin_mem _ hcard 0; have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1; rcases hm0 with h | h <;> rcases hm1 with h' | h' <;> omega
              have h1 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 = ab.1.2 := by
                have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                rw [h0] at ho; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; rcases hm1 with h' | h' <;> omega
              simp only [h0, h1])
        · refine Finset.sum_bij
            (fun ab hab => ⟨{ab.1.1, ab.1.2}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp ab.2).2⟩⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun ab₁ hab₁ ab₂ hab₂ hEq => by
              have hlt1 := (Finset.mem_filter.mp hab₁).2; have hlt2 := (Finset.mem_filter.mp hab₂).2; have hset : ({ab₁.1.1, ab₁.1.2} : Finset (Fin (2 + k))) = {ab₂.1.1, ab₂.1.2} := congrArg Subtype.val hEq
              have h1 : ab₁.1.1 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_self _ _
              have h2 : ab₁.1.2 ∈ ({ab₂.1.1, ab₂.1.2} : Finset (Fin (2 + k))) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _); simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              exact Subtype.ext (Prod.ext (by omega) (by omega)))
            (fun ⟨S, hS⟩ _ => by
              have hSc := (Finset.mem_powersetCard.mp hS).2; let a := S.orderEmbOfFin hSc 0; let b := S.orderEmbOfFin hSc 1
              have hlt : a < b := (S.orderEmbOfFin hSc).strictMono (by decide); have hne : b ≠ a := (ne_of_lt hlt).symm
              have hS_eq : ({b, a} : Finset (Fin (2 + k))) = S := by
                have hsub : ({b, a} : Finset (Fin (2 + k))) ⊆ S := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> exact S.orderEmbOfFin_mem hSc _
                exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hSc])
              refine ⟨⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩, Subtype.ext hS_eq⟩)
            (fun ab hab => by
              have hlt := (Finset.mem_filter.mp hab).2; have hcard := Finset.card_pair (ne_of_lt hlt).symm
              have h0 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 = ab.1.2 := by
                have hm0 := Finset.orderEmbOfFin_mem _ hcard 0; have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1; rcases hm0 with h | h <;> rcases hm1 with h' | h' <;> omega
              have h1 : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 = ab.1.1 := by
                have hm1 := Finset.orderEmbOfFin_mem _ hcard 1
                have ho : ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 0 < ({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard 1 :=
                  (({ab.1.1, ab.1.2} : Finset (Fin (2 + k))).orderEmbOfFin hcard).strictMono (by decide)
                rw [h0] at ho; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1; rcases hm1 with h' | h' <;> omega
              simp only [h0, h1]; ring)
      rw [hord_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpair_eq]
    refine Finset.sum_eq_zero fun b _ => ?_
    -- Show `∑ a ≠ b, p a * Τ_K (v ∘ {a, b}ᶜ.orderEmb) = 0` via repeated-column `(k + 1) × (k + 1)` determinant!
    suffices hinner : (∑ a ∈ (Finset.univ.erase b).attach,
        p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
          (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2))))) = 0 by
      rw [hinner, mul_zero]
    have hBcard : (Finset.univ.erase b : Finset (Fin (2 + k))).card = k + 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]; omega
    let embB : Fin (k + 1) ↪o Fin (2 + k) := (Finset.univ.erase b).orderEmbOfFin hBcard
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun r c => Fin.cases (p (embB r)) (fun c' => v (embB r) ⟨2 * c'.1, by omega⟩) c
    have hM_det : M.det = 0 := Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm (fun r => rfl); rw [Matrix.det_succ_column_zero] at hM_det
    have hM_eq : (∑ r : Fin (k + 1), (-1 : K) ^ (r : ℕ) * M r 0 * (M.submatrix r.succAbove Fin.succ).det) =
        ∑ a ∈ (Finset.univ.erase b).attach,
          p a.1 * Τ_K (v ∘ ({a.1, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
            (card_compl_of_card_eq (Finset.card_pair (Finset.ne_of_mem_erase a.2)))) := by
      refine Finset.sum_bij (fun r _ => ⟨embB r, (Finset.univ.erase b).orderEmbOfFin_mem hBcard r⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun r₁ _ r₂ _ hEq => embB.injective (congrArg Subtype.val hEq))
        (fun ⟨a, ha⟩ _ => ⟨((Finset.univ.erase b).orderIsoOfFin hBcard).symm ⟨a, ha⟩, Finset.mem_univ _,
          Subtype.ext (congrArg Subtype.val (((Finset.univ.erase b).orderIsoOfFin hBcard).apply_symm_apply ⟨a, ha⟩))⟩)
        (fun r _ => by
          have hneg1 : (-1 : K) = 1 := by have := CharTwo.neg_eq (1 : K); exact this
          rw [hneg1, one_pow, one_mul]; have hMr0 : M r 0 = p (embB r) := rfl; rw [hMr0]; congr 1; have hne_rb : embB r ≠ b := Finset.ne_of_mem_erase ((Finset.univ.erase b).orderEmbOfFin_mem hBcard r)
          have hEmb_eq : (Fin.succAboveOrderEmb r).trans embB =
              ({embB r, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin (card_compl_of_card_eq (Finset.card_pair hne_rb)) := by
            refine Finset.orderEmbOfFin_unique' _ (fun r' => ?_)
            change embB (r.succAbove r') ∈ ({embB r, b} : Finset (Fin (2 + k)))ᶜ; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => r.succAbove_ne r' (embB.injective h), Finset.ne_of_mem_erase ((Finset.univ.erase b).orderEmbOfFin_mem hBcard _)⟩
          change (M.submatrix r.succAbove Fin.succ).det = (Matrix.of fun a c => v ((({embB r, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin _) a) ⟨2 * c.1, by omega⟩).det
          congr 1; ext a c
          have ha_eq : embB (r.succAbove a) = ({embB r, b} : Finset (Fin (2 + k)))ᶜ.orderEmbOfFin
              (card_compl_of_card_eq (Finset.card_pair hne_rb)) a :=
            congrArg (fun g : Fin k ↪o Fin (2 + k) => g a) hEmb_eq
          simp [M, ha_eq])
    rw [← hM_eq, hM_det]
  -- 3. Non-Koszulness via the Lagrangian `k`-tuple `lag a = e_{2a}`!
  let lag : Fin k → V := fun a => Pi.single ⟨2 * a.1, by omega⟩ (1 : K)
  have hΤ_lag : Τ_K lag = 1 := by
    change (Matrix.of fun a c : Fin k => lag a ⟨2 * c.1, by omega⟩).det = 1
    have h1 : (Matrix.of fun a c : Fin k => lag a ⟨2 * c.1, by omega⟩) = (1 : Matrix (Fin k) (Fin k) K) := by
      ext a c; simp only [Matrix.of_apply, Matrix.one_apply, lag]
      by_cases hac : a = c
      · subst hac; simp
      · have hne : (⟨2 * c.1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.1, by omega⟩ := fun h => hac (Fin.ext (by
          have := congrArg Fin.val h; dsimp only at this; omega))
        simp [hac, Pi.single_eq_of_ne hne]
    rw [h1, Matrix.det_one]
  have hτ_lag : τV k₀ lag = 1 := by change tr (b k₀ * Τ_K lag) = 1; rw [hΤ_lag, mul_one]; simp [tr]
  have hΩ_lag : ∀ a c : Fin k, Ω (lag a) (lag c) = 0 := fun a c =>
    Finset.sum_eq_zero fun r _ => by
      have hne1 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      have hne2 : (⟨2 * r.1 + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * c.1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      dsimp only [lag]; rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, mul_zero, zero_mul, add_zero]
  refine ⟨ωV, τV, hrkV, hsyzV, fun _ => ⟨k₀, fun h0 => one_ne_zero (by rw [← hτ_lag, h0]; rfl)⟩, ?_⟩
  intro hk2 ⟨A, hA⟩; have heval := congrArg (fun f : AltFormOn V k => f lag) (hA k₀); rw [hτ_lag] at heval
  have hRHS0 : ((∑ j : Fin s, wedgeAlt (A k₀ j) (alt2ToAltForm (ωV j))).domDomCongr (finCongr (by omega))) lag = 0 := by
    simp only [AlternatingMap.domDomCongr_apply, altFormOn_sum_apply, wedgeAlt_apply]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun S _ => ?_
    exact mul_eq_zero_of_right _ (by change b.coord j (Ω (lag _) (lag _)) = 0; rw [hΩ_lag, map_zero])
  exact one_ne_zero (heval.trans hRHS0)

/-- **Universal Sharp Galois Obstruction Family for EVERY `s ≥ 1` AND EVERY `k ≥ 1` (`min_rank = 2ks`):**
On `𝔽₂^{2ks}`, there exist `s` alternating 2-forms `ω_i` whose EVERY nonzero `𝔽₂`-linear combination
has EXACT symplectic rank `2ks`, and `s` alternating `k`-forms `τ_i` forming a genuine NON-KOSZUL
`(k + 2)`-form syzygy `∑ i, ω_i ∧ τ_i = 0`! -/
theorem galois_kform_obstruction_family_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; have hK_dim : finrank (ZMod 2) (GaloisField 2 s) = s := GaloisField.finrank 2 (by omega)
  have hV_dim : finrank (ZMod 2) (Fin (2 * k) → GaloisField 2 s) = 2 * k * s := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_dim]
  obtain ⟨ωV, τV, hrkV, hsyzV, hnk1, hnk2⟩ := galois_kform_obstruction_on_field_space (GaloisField 2 s) s k hs hk hK_dim
  let eV : (Fin (2 * k) → GaloisField 2 s) ≃ₗ[ZMod 2] (Fin (2 * k * s) → ZMod 2) :=
    (Module.finBasis (ZMod 2) (Fin (2 * k) → GaloisField 2 s)).equivFun.trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hV_dim).symm)
  let ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2) := fun i => pullAlt2 eV.symm.toLinearMap (ωV i)
  let τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k := fun i => (τV i).compLinearMap eV.symm.toLinearMap
  refine ⟨ω, τ, ?_, ?_, ?_, ?_⟩
  · intro c hc
    let eDual : ((Fin (2 * k) → GaloisField 2 s) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] ((Fin (2 * k * s) → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun φ => φ.comp eV.symm.toLinearMap
        invFun := fun ψ => ψ.comp eV.toLinearMap
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl
        left_inv := fun φ => LinearMap.ext fun x => by simp
        right_inv := fun ψ => LinearMap.ext fun y => by simp }
    have hrg : (LinearMap.range (∑ i : Fin s, c i • (ωV i).bilin)).map eDual.toLinearMap =
        LinearMap.range (∑ i : Fin s, c i • (ω i).bilin) := by
      ext ψ; simp only [Submodule.mem_map, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨eV x, LinearMap.ext fun y => by simp [eDual, ω, pullAlt2]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨(∑ i : Fin s, c i • (ωV i).bilin) (eV.symm x), ⟨eV.symm x, rfl⟩,
          LinearMap.ext fun y => by simp [eDual, ω, pullAlt2]⟩
    rw [← hrg, eDual.finrank_map_eq]; exact hrkV c hc
  · ext v
    have h0 := congrArg (fun f : AltFormOn (Fin (2 * k) → GaloisField 2 s) (2 + k) => f (eV.symm ∘ v)) hsyzV; simp only [altFormOn_sum_apply, zero_apply] at h0 ⊢
    rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
    have hw := congrArg (fun f : AltFormOn (Fin (2 * k * s) → ZMod 2) (2 + k) => f v)
      (wedgeAlt_compLinearMap eV.symm.toLinearMap (alt2ToAltForm (ωV i)) (τV i))
    simpa [ω, τ, alt2ToAltForm_pullAlt2, Function.comp_def] using hw.symm
  · intro hk1; obtain ⟨i, hi⟩ := hnk1 hk1
    refine ⟨i, fun h0 => hi ?_⟩
    ext v; have := congrArg (fun f : AltFormOn (Fin (2 * k * s) → ZMod 2) k => f (eV ∘ v)) h0; simpa [τ, Function.comp_def] using this
  · intro hk2 ⟨A, hA⟩
    refine hnk2 hk2 ⟨fun i j => (A i j).compLinearMap eV.toLinearMap, fun i => ?_⟩
    ext v; have hv := congrArg (fun f : AltFormOn (Fin (2 * k * s) → ZMod 2) k => f (eV ∘ v)) (hA i)
    simp only [τ, AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe, AlternatingMap.domDomCongr_apply, altFormOn_sum_apply, Function.comp_apply, LinearEquiv.symm_apply_apply] at hv ⊢
    rw [hv]; refine Finset.sum_congr rfl fun j _ => ?_
    have hw := congrArg (fun f : AltFormOn (Fin (2 * k) → GaloisField 2 s) (k - 2 + 2) => f (v ∘ finCongr (by omega)))
      (wedgeAlt_compLinearMap eV.toLinearMap (A i j) (alt2ToAltForm (ω j)))
    have hωj : (alt2ToAltForm (ω j)).compLinearMap eV.toLinearMap = alt2ToAltForm (ωV j) := by ext w; simp [ω, pullAlt2, alt2ToAltForm]
    simpa [hωj, Function.comp_def] using hw

/-- **HEADLINE FRONT A — Universal Pointwise-Sharp All-`(s, k)` Exterior Symplectic Koszul Dichotomy (`2ks + 2` vs `2ks`):**
For EVERY `s ≥ 1` and EVERY `k ≥ 1`:
1. (**Positive Rigidity at `2ks + 2`**) On ANY finite-dimensional `𝔽₂`-space `E`, if every nonzero
   `𝔽₂`-linear combination of `ω_0, …, ω_{s-1}` has symplectic rank `≥ 2ks + 2`, then EVERY `k`-form
   syzygy `∑_i ω_i ∧ τ_i = 0` is 100% Koszul-trivial (`τ_i = 0` for `k = 1`; `τ_i = ∑_j A_{ij} ∧ ω_j`
   with symmetric `A_{ij} = A_{ji} ∈ Λ^{k-2}` for `k ≥ 2`).
2. (**Pointwise Sharpness at `2ks`**) At rank `2ks` (just `2` below `2ks + 2`, the smallest possible
   drop for an alternating 2-form!), there exists an explicit Galois obstruction on `(GaloisField 2 s)^{2k} ≅ 𝔽₂^{2ks}`
   whose every nonzero `𝔽₂`-linear combination has EXACT rank `2ks` with a genuine NON-KOSZUL syzygy! -/
theorem exterior_kform_koszul_exact_dichotomy_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (∀ {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (ω : Fin s → Alt2FormOn E)
      (_hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
      (τ : Fin s → AltFormOn E k)
      (_hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0),
      (k = 1 → ∀ i, τ i = 0) ∧
      (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2), (∀ i j, A i j = A j i) ∧ ∀ i : Fin s, τ i = (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega)))) ∧
    (∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 → finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i = (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (by omega)))) :=
  ⟨fun ω hrk τ hsyz => exterior_kform_koszul_rigidity_all_s_k hs hk ω hrk τ hsyz, galois_kform_obstruction_family_all_s_k s k hs hk⟩

end FrontAAllSKKoszul

/-! ============================================================================
    SECTION 3 (FRONT B): ALL-DEGREE BOOLEAN DERIVATIVE BRIDGE & CONSTANT-DEGREE-D
    UNSTRUCTURED `(2, d - 2)` KOSZUL PEELING FOR `MM_n` AND `f2MatSq n`
    ============================================================================ -/

section FrontBConstDegDPeeling

/-! ### 3.1 Exact All-Degree Boolean Derivative Bridge (`f2DerivIter (p + q) (f * g) = top_p f ∧ top_q g`) -/

def linToAlt1 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) : AltFormOn E 1 where
  toFun v := L (v 0)
  map_update_add' := fun v i x y => by have hi : i = 0 := Fin.eq_zero i; subst hi; simp
  map_update_smul' := fun v i c x => by have hi : i = 0 := Fin.eq_zero i; subst hi; simp
  map_eq_zero_of_eq' := fun _ {i j} _ hne => absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hne

private lemma fin_succ_succAbove_zero {k : ℕ} (j : Fin (k + 1)) : j.succ.succAbove 0 = 0 := by
  unfold Fin.succAbove; split_ifs with h
  · rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_succ] at h; omega

private lemma fin_succ_succAbove_succ {k : ℕ} (j : Fin (k + 1)) (r : Fin k) :
    j.succ.succAbove r.succ = (j.succAbove r).succ := by
  unfold Fin.succAbove; split_ifs with h1 h2 h2
  · exact Fin.ext rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  · exact Fin.ext rfl

/-- Pulling the `i`-th direction out to the front of an iterated `𝔽₂` directional derivative. -/
lemma f2DerivIter_eq_f2Deriv_succAbove {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ} (i : Fin (k + 1)) (dirs : Fin (k + 1) → E) (f : E → ZMod 2), f2DerivIter dirs f = f2Deriv (dirs i) (f2DerivIter (dirs ∘ i.succAbove) f)
  | 0, i, _, _ => by have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
  | k + 1, i, dirs, f => by
      refine Fin.cases rfl (fun j => ?_) i
      change f2Deriv (dirs 0) (f2DerivIter (fun r => dirs r.succ) f) =
        f2Deriv (dirs j.succ) (f2Deriv (dirs (j.succ.succAbove 0))
          (f2DerivIter (fun r => dirs (j.succ.succAbove r.succ)) f))
      have hs : (fun r : Fin k => dirs (j.succ.succAbove r.succ)) = (fun r : Fin (k + 1) => dirs r.succ) ∘ j.succAbove := funext fun r => congrArg dirs (fin_succ_succAbove_succ j r)
      rw [fin_succ_succAbove_zero j, hs, f2Deriv_comm, ← f2DerivIter_eq_f2Deriv_succAbove j (fun r => dirs r.succ) f]

/-- Iterated `𝔽₂` directional derivative is invariant under arbitrary reindexing of directions. -/
lemma f2DerivIter_comp_equiv {E : Type*} [AddCommGroup E] : ∀ {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) (dirs : Fin k₂ → E) (f : E → ZMod 2), f2DerivIter (dirs ∘ e) f = f2DerivIter dirs f
  | 0, k₂, e, _, _ => by
      have hk : k₂ = 0 := by have h := Fintype.card_congr e; simp at h; exact h.symm
      subst hk; rfl
  | k₁ + 1, k₂, e, dirs, f => by
      cases k₂ with
      | zero => exact Fin.elim0 (e 0)
      | succ k₂' =>
          have hcard : k₁ = k₂' := by have h := Fintype.card_congr e; simp at h; omega
          let i : Fin (k₂' + 1) := e 0; have hsub : ∀ r : Fin k₁, ∃ r' : Fin k₂', i.succAbove r' = e r.succ := fun r => Fin.exists_succAbove_eq (fun h => Fin.succ_ne_zero r (e.injective h))
          choose g hg using hsub; have hg_inj : Function.Injective g := fun r₁ r₂ h => Fin.succ_injective _ (e.injective (by rw [← hg r₁, ← hg r₂, h]))
          have hg_bij : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [hcard]⟩
          let e' : Fin k₁ ≃ Fin k₂' := Equiv.ofBijective g hg_bij; change f2Deriv (dirs i) (f2DerivIter (fun r => dirs (e r.succ)) f) = _; rw [f2DerivIter_eq_f2Deriv_succAbove i dirs f]
          have hfn : (fun r : Fin k₁ => dirs (e r.succ)) = (dirs ∘ i.succAbove) ∘ e' :=
            funext fun r => by dsimp only [Function.comp_apply, e', Equiv.ofBijective_apply]; rw [hg r]
          rw [hfn, f2DerivIter_comp_equiv e' (dirs ∘ i.succAbove) f]

lemma f2DerivIter_eq_zero_of_isDegLe_lt {E : Type*} [AddCommGroup E] {d : ℕ}
    {f : E → ZMod 2} (hf : IsDegLe d f) :
    ∀ {k : ℕ}, d < k → ∀ (dirs : Fin k → E) (x : E), f2DerivIter dirs f x = 0
  | 0, hk, _, _ => by omega
  | k + 1, hk, dirs, x => by
      by_cases hkd : k = d
      · subst hkd; exact hf dirs x
      · change f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f) x = 0
        dsimp only [f2Deriv]; rw [f2DerivIter_eq_zero_of_isDegLe_lt hf (by omega), f2DerivIter_eq_zero_of_isDegLe_lt hf (by omega), add_zero]

lemma f2DerivIter_base_indep {E : Type*} [AddCommGroup E] {k : ℕ}
    {f : E → ZMod 2} (hf : IsDegLe k f) (dirs : Fin k → E) (x : E) :
    f2DerivIter dirs f x = f2DerivIter dirs f 0 := by
  have h0 : f2Deriv x (f2DerivIter dirs f) 0 = 0 := hf (Fin.cons x dirs) 0; simp only [f2Deriv, zero_add] at h0
  calc f2DerivIter dirs f x
      = (f2DerivIter dirs f x + f2DerivIter dirs f 0) + f2DerivIter dirs f 0 := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = f2DerivIter dirs f 0 := by rw [h0, zero_add]

private lemma f2Deriv_add_dir {E : Type*} [AddCommGroup E] (u v : E) (g : E → ZMod 2) (x : E) :
    f2Deriv (u + v) g x = f2Deriv u g x + f2Deriv v g x + f2Deriv u (f2Deriv v g) x := by
  simp only [f2Deriv]; have h1 : x + (u + v) = x + u + v := (add_assoc x u v).symm; rw [h1]
  calc g (x + u + v) + g x
      = g (x + u + v) + g x + (g (x + u) + g (x + u)) + (g (x + v) + g (x + v)) + (g x + g x) := by simp [zmod2_add_self]
    _ = g (x + u) + g x + (g (x + v) + g x) + (g (x + u + v) + g (x + u) + (g (x + v) + g x)) := by ring

/-- Top-degree alternating `k`-form `v ↦ (Δ_v f)(0)` attached to any `f ∈ IsDegLe k`. -/
def topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (k : ℕ) (f : E → ZMod 2) (hf : IsDegLe k f) : AltFormOn E k where
  toFun := fun dirs => f2DerivIter dirs f 0
  map_update_add' := fun dirs i u v => by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k' =>
        have hsucc : ∀ w : E, Function.update dirs i w ∘ i.succAbove = dirs ∘ i.succAbove := fun w => funext fun r => by simp
        rw [f2DerivIter_eq_f2Deriv_succAbove i (Function.update dirs i (u + v)) f, f2DerivIter_eq_f2Deriv_succAbove i (Function.update dirs i u) f,
            f2DerivIter_eq_f2Deriv_succAbove i (Function.update dirs i v) f]
        simp only [Function.update_self, hsucc, f2Deriv_add_dir]
        have h0 : f2Deriv u (f2Deriv v (f2DerivIter (dirs ∘ i.succAbove) f)) 0 = 0 := hf (Fin.cons u (Fin.cons v (dirs ∘ i.succAbove))) 0; rw [h0, add_zero]
  map_update_smul' := fun dirs i c u => by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k' =>
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, map_zero]
          rw [f2DerivIter_eq_f2Deriv_succAbove i (Function.update dirs i 0) f]; simp only [Function.update_self, f2Deriv, add_zero, zmod2_add_self]
        · simp only [one_smul, map_one]
  map_eq_zero_of_eq' := fun dirs {i j} heq hne => by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k' =>
        cases k' with
        | zero => exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hne
        | succ k'' =>
            obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne.symm; rw [f2DerivIter_eq_f2Deriv_succAbove i dirs f, f2DerivIter_eq_f2Deriv_succAbove j' (dirs ∘ i.succAbove) f]
            change f2Deriv (dirs i) (f2Deriv (dirs (i.succAbove j')) _) 0 = 0; rw [hj', ← heq, f2Deriv_self]; rfl

lemma topFormOn_apply {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (k : ℕ) (f : E → ZMod 2) (hf : IsDegLe k f) (dirs : Fin k → E) :
    topFormOn k f hf dirs = f2DerivIter dirs f 0 := rfl

lemma topFormOn_two_eq {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (q : E → ZMod 2) (hq : IsDegLe 2 q) (B : Alt2FormOn E)
    (hB : ∀ x y, B.bilin x y = polarForm q x y) :
    topFormOn 2 q hq = alt2ToAltForm B := by
  ext v; change f2Deriv (v 0) (f2Deriv (v 1) q) 0 = B.bilin (v 0) (v 1); rw [f2Deriv_two_eq, hB]; simp [polarForm]

lemma topFormOn_one_eq_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (h : IsDegLe 1 (fun x => L x + c)) :
    topFormOn 1 (fun x => L x + c) h = linToAlt1 L := by
  ext v; change f2Deriv (v 0) (fun x => L x + c) 0 = L (v 0); simp only [f2Deriv, zero_add, map_zero, zero_add]; rw [add_assoc, zmod2_add_self, add_zero]

private lemma orderEmbOfFin_eq_comp_finCongr {α : Type*} [LinearOrder α] {S : Finset α} {k : ℕ}
    (h : S.card = k) (r : Fin k) : S.orderEmbOfFin h r = S.orderEmbOfFin rfl (finCongr h.symm r) := by
  subst h; rfl

/-- Exact all-order Boolean Leibniz expansion of `f2DerivIter dirs (f * g)` with NO degree assumptions. -/
lemma f2DerivIter_mul_sum {E : Type*} [AddCommGroup E] :
    ∀ {n : ℕ} (dirs : Fin n → E) (f g : E → ZMod 2) (x : E),
      f2DerivIter dirs (fun z => f z * g z) x = ∑ S : Finset (Fin n), f2DerivIter (dirs ∘ S.orderEmbOfFin rfl) f x * f2DerivIter (dirs ∘ Sᶜ.orderEmbOfFin rfl) g (x + ∑ i ∈ S, dirs i)
  | 0, dirs, f, g, x => by
      have h0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim S ∅
      have h1 : (∅ : Finset (Fin 0))ᶜ = ∅ := Subsingleton.elim _ _; rw [h0, Finset.sum_singleton, h1]; simp [f2DerivIter]
  | n + 1, dirs, f, g, x => by
      let dirs' : Fin n → E := fun i => dirs i.succ
      have hIH : f2DerivIter dirs' (fun z => f z * g z) = fun y =>
          ∑ T : Finset (Fin n), f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f y * f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (y + ∑ j ∈ T, dirs' j) :=
        funext fun y => f2DerivIter_mul_sum dirs' f g y
      change f2Deriv (dirs 0) (f2DerivIter dirs' (fun z => f z * g z)) x = _; rw [hIH]
      have hsum_d : f2Deriv (dirs 0) (fun y => ∑ T : Finset (Fin n), f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f y * f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (y + ∑ j ∈ T, dirs' j)) x =
          (∑ T : Finset (Fin n), f2Deriv (dirs 0) (f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f) x * f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (x + dirs 0 + ∑ j ∈ T, dirs' j)) +
          (∑ T : Finset (Fin n), f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f x *
            f2Deriv (dirs 0) (f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g) (x + ∑ j ∈ T, dirs' j)) := by
        dsimp only [f2Deriv]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hshift : x + dirs 0 + ∑ j ∈ T, dirs' j = (x + ∑ j ∈ T, dirs' j) + dirs 0 := by abel
        have hm := f2Deriv_mul (dirs 0)
          (f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) f)
          (fun y => f2DerivIter (dirs' ∘ Tᶜ.orderEmbOfFin rfl) g (y + ∑ j ∈ T, dirs' j)) x
        simp only [f2Deriv] at hm; rw [hshift] at hm ⊢; exact hm
      rw [hsum_d]
      have hsplit : (Finset.univ : Finset (Finset (Fin (n + 1)))) = (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S) ∪
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S) := by ext S; simp [em]
      have hdisj : Disjoint (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ S)
          (Finset.univ.filter fun S : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ S) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hsplit, Finset.sum_union hdisj]
      have hmap_equiv : ∀ (T : Finset (Fin n)) (U : Finset (Fin (n + 1))), U = T.map (Fin.succEmb n) →
          ∀ h : E → ZMod 2, f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) h = f2DerivIter (dirs ∘ U.orderEmbOfFin rfl) h := by
        intro T U hU h; subst hU; let succOrd : Fin n ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)
        let emb : Fin T.card ↪o Fin (n + 1) := (T.orderEmbOfFin rfl).trans succOrd; have hcard : (T.map (Fin.succEmb n)).card = T.card := Finset.card_map _
        have hEq : emb = (T.map (Fin.succEmb n)).orderEmbOfFin hcard := Finset.orderEmbOfFin_unique' _ fun i => Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem rfl i, rfl⟩
        have hcast : ∀ (r : Fin T.card), emb r = (T.map (Fin.succEmb n)).orderEmbOfFin rfl (finCongr hcard.symm r) := fun r => by
          rw [congrArg (fun φ : Fin T.card ↪o Fin (n + 1) => φ r) hEq]; exact orderEmbOfFin_eq_comp_finCongr hcard r
        have hfun : dirs' ∘ T.orderEmbOfFin rfl = (dirs ∘ (T.map (Fin.succEmb n)).orderEmbOfFin rfl) ∘ finCongr hcard.symm := funext fun r => congrArg dirs (hcast r); rw [hfun, f2DerivIter_comp_equiv]
      have hins_equiv : ∀ (T : Finset (Fin n)) (U : Finset (Fin (n + 1))), U = insert 0 (T.map (Fin.succEmb n)) →
          ∀ h : E → ZMod 2,
            f2Deriv (dirs 0) (f2DerivIter (dirs' ∘ T.orderEmbOfFin rfl) h) =
              f2DerivIter (dirs ∘ U.orderEmbOfFin rfl) h := by
        intro T U hU h; subst hU; have h0_not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
        have hcard : (insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n))).card = T.card + 1 := by rw [Finset.card_insert_of_notMem h0_not, Finset.card_map]
        let fEmb : Fin (T.card + 1) → Fin (n + 1) := Fin.cons 0 (Fin.succ ∘ T.orderEmbOfFin rfl)
        have hfMono : StrictMono fEmb := fun a b hab => by
          revert hab
          refine Fin.cases (fun h => by
              revert h; refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun _ _ => Fin.succ_pos _) b)
            (fun a' h => by
              revert h; refine Fin.cases (fun h => absurd h (not_lt.mpr (Fin.zero_le _)))
                (fun b' h => Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp h))) b) a
        let emb : Fin (T.card + 1) ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono fEmb hfMono
        have hEq : emb = (insert 0 (T.map (Fin.succEmb n))).orderEmbOfFin hcard :=
          Finset.orderEmbOfFin_unique' _ fun r => Fin.cases (Finset.mem_insert_self _ _)
            (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem rfl r', rfl⟩)) r
        have hcast : ∀ (r : Fin (T.card + 1)), emb r = (insert 0 (T.map (Fin.succEmb n))).orderEmbOfFin rfl (finCongr hcard.symm r) := fun r => by
          rw [congrArg (fun φ : Fin (T.card + 1) ↪o Fin (n + 1) => φ r) hEq]; exact orderEmbOfFin_eq_comp_finCongr hcard r
        have hfun : dirs ∘ fEmb = (dirs ∘ (insert 0 (T.map (Fin.succEmb n))).orderEmbOfFin rfl) ∘ finCongr hcard.symm := funext fun r => congrArg dirs (hcast r)
        change f2DerivIter (dirs ∘ fEmb) h = _; rw [hfun, f2DerivIter_comp_equiv]
      congr 1
      · refine Finset.sum_bij (fun T _ => insert 0 (T.map (Fin.succEmb n)))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
          (fun T₁ _ T₂ _ hEq => by
            ext j; have hmem : j.succ ∈ insert (0 : Fin (n + 1)) (T₁.map (Fin.succEmb n)) ↔
              j.succ ∈ insert (0 : Fin (n + 1)) (T₂.map (Fin.succEmb n)) := by rw [hEq]
            simpa [Fin.succ_ne_zero] using hmem)
          (fun S hS => ⟨Finset.univ.filter fun j : Fin n => j.succ ∈ S, Finset.mem_univ _, by
            ext i; refine Fin.cases (by simp [(Finset.mem_filter.mp hS).2]) (fun j => by simp [Fin.succ_ne_zero]) i⟩)
          (fun T _ => by
            have hcompl : (insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)))ᶜ = Tᶜ.map (Fin.succEmb n) := by
              ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) i
            have h0_not : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb n) := by simp
            have hsum_eq : ∑ i ∈ insert (0 : Fin (n + 1)) (T.map (Fin.succEmb n)), dirs i = dirs 0 + ∑ j ∈ T, dirs' j := by rw [Finset.sum_insert h0_not, Finset.sum_map]; rfl
            rw [hins_equiv T _ rfl f, congrFun (hmap_equiv Tᶜ _ hcompl g) _, hsum_eq, add_assoc])
      · refine Finset.sum_bij (fun T _ => T.map (Fin.succEmb n))
          (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun T₁ _ T₂ _ hEq => by ext j; have := congrArg (fun U => j.succ ∈ U) hEq; simpa using this)
          (fun S hS => ⟨Finset.univ.filter fun j : Fin n => j.succ ∈ S, Finset.mem_univ _, by
            ext i; refine Fin.cases (by simp [(Finset.mem_filter.mp hS).2]) (fun j => by simp) i⟩)
          (fun T _ => by
            have hcompl : (T.map (Fin.succEmb n))ᶜ = insert 0 (Tᶜ.map (Fin.succEmb n)) := by
              ext i; refine Fin.cases (by simp) (fun j => by simp [Fin.succ_ne_zero]) i
            have hsum_eq : ∑ i ∈ T.map (Fin.succEmb n), dirs i = ∑ j ∈ T, dirs' j := by rw [Finset.sum_map]; rfl
            rw [congrFun (hmap_equiv T _ rfl f) x, hins_equiv Tᶜ _ hcompl g, hsum_eq])

/-- **Universal All-`(p, q)` Boolean Derivative Product Law:**
For ANY `p, q : ℕ`, `f ∈ IsDegLe p`, `g ∈ IsDegLe q`, and `dirs : Fin (p + q) → E`:
$$(\Delta_{\mathrm{dirs}}(f \cdot g))(x) = (\mathrm{topForm}_p(f) \wedge \mathrm{topForm}_q(g))(\mathrm{dirs}).$$ -/
theorem f2DerivIter_mul_eq_wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {p q : ℕ} {f g : E → ZMod 2} (hf : IsDegLe p f) (hg : IsDegLe q g)
    (dirs : Fin (p + q) → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x =
      wedgeAlt (topFormOn p f hf) (topFormOn q g hg) dirs := by
  rw [f2DerivIter_mul_sum dirs f g x, wedgeAlt_apply]
  have hsub : (∑ S : Finset (Fin (p + q)), f2DerivIter (dirs ∘ S.orderEmbOfFin rfl) f x * f2DerivIter (dirs ∘ Sᶜ.orderEmbOfFin rfl) g (x + ∑ i ∈ S, dirs i)) =
      ∑ S ∈ (Finset.univ : Finset (Fin (p + q))).powersetCard p, f2DerivIter (dirs ∘ S.orderEmbOfFin rfl) f x *
        f2DerivIter (dirs ∘ Sᶜ.orderEmbOfFin rfl) g (x + ∑ i ∈ S, dirs i) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_; have hne : S.card ≠ p := fun h => hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩); rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcq : q < Sᶜ.card := by have := Finset.card_compl S; simp at this; omega
      rw [f2DerivIter_eq_zero_of_isDegLe_lt hg hcq, mul_zero]
    · rw [f2DerivIter_eq_zero_of_isDegLe_lt hf hgt, zero_mul]
  rw [hsub, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hSc : S.1.card = p := (Finset.mem_powersetCard.mp S.2).2; have hScc : S.1ᶜ.card = q := card_compl_of_card_eq hSc
  have hcast : ∀ {a : ℕ} (U : Finset (Fin (p + q))) (hab : U.card = a) (h : E → ZMod 2) (y : E),
      f2DerivIter (dirs ∘ U.orderEmbOfFin rfl) h y =
        f2DerivIter (dirs ∘ U.orderEmbOfFin hab) h y := fun U hab h y => by
    subst hab; rfl
  rw [hcast S.1 hSc f x, hcast S.1ᶜ hScc g _, f2DerivIter_base_indep hf _ x, f2DerivIter_base_indep hg _ _]; rfl

/-- All-degree ANF realization: EVERY alternating `m`-form on a finite-dimensional `𝔽₂`-space `E`
is realized as `topFormOn m f hf` of an explicit Boolean polynomial `f : E → ZMod 2` of degree `≤ m`. -/
theorem exists_isDegLe_with_topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) (A : AltFormOn E m) :
    ∃ (f : E → ZMod 2) (hf : IsDegLe m f), topFormOn m f hf = A := by
  let N := finrank (ZMod 2) E; let e : E ≃ₗ[ZMod 2] (Fin N → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun
  let AF : AltFormOn (Fin N → ZMod 2) m := A.compLinearMap e.symm.toLinearMap; let mon : Finset (Fin N) → (Fin N → ZMod 2) → ZMod 2 := fun S x => ∏ i ∈ S, x i
  have hmon_deg : ∀ (k : ℕ) (S : Finset (Fin N)), S.card = k → IsDegLe k (mon S) := by
    intro k; induction k with
    | zero => intro S hS; have hSe := Finset.card_eq_zero.mp hS; subst hSe; simpa [mon] using isDegLe_const 0 (1 : ZMod 2)
    | succ k ih =>
        intro S hS; obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S' := S.erase a; have hS'c : S'.card = k := by rw [Finset.card_erase_of_mem ha, hS]; omega
        rw [show mon S = fun x => x a * mon S' x from funext fun x => (Finset.mul_prod_erase S x ha).symm]
        have hlin : IsDegLe 1 (fun x : Fin N → ZMod 2 => x a) := isDegLe_linear 1 (le_refl 1) (coordLin a); have hm := isDegLe_mul hlin (ih S' hS'c); rwa [add_comm] at hm
  have hmon_top : ∀ (k : ℕ) (S : Finset (Fin N)) (hS : S.card = k),
      toExtAlg (topFormOn k (mon S) (hmon_deg k S hS)) = ExtAlg.basisElem S := by
    intro k; induction k with
    | zero =>
        intro S hS; have hSe := Finset.card_eq_zero.mp hS; subst hSe; ext U; simp only [toExtAlg, ExtAlg.basisElem, topFormOn, f2DerivIter, mon, Finset.prod_empty]
        by_cases hU : U = ∅
        · subst hU; simp
        · have hc : U.card ≠ 0 := fun h => hU (Finset.card_eq_zero.mp h); simp [hU, hc]
    | succ k ih =>
        intro S hS; obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        let S' := S.erase a; have hS'c : S'.card = k := by rw [Finset.card_erase_of_mem ha, hS]; omega
        have ha_not : a ∉ S' := Finset.notMem_erase a S; have hEq : mon S = fun x => x a * mon S' x := funext fun x => (Finset.mul_prod_erase S x ha).symm
        have hlin : IsDegLe 1 (fun x : Fin N → ZMod 2 => x a) := isDegLe_linear 1 (le_refl 1) (coordLin a)
        have htop_eq : topFormOn (k + 1) (mon S) (hmon_deg (k + 1) S hS) =
            (wedgeAlt (topFormOn 1 (fun x : Fin N → ZMod 2 => x a) hlin)
              (topFormOn k (mon S') (hmon_deg k S' hS'c))).domDomCongr (finCongr (by omega)) := by
          ext dirs; simp only [AlternatingMap.domDomCongr_apply, topFormOn_apply]; rw [hEq, ← f2DerivIter_mul_eq_wedgeAlt hlin (hmon_deg k S' hS'c) (dirs ∘ finCongr (by omega)) 0, f2DerivIter_comp_equiv]
        rw [htop_eq, toExtAlg_domDomCongr, toExtAlg_wedgeAlt, ih S' hS'c]
        have h1 : toExtAlg (topFormOn 1 (fun x : Fin N → ZMod 2 => x a) hlin) = ExtAlg.basisElem ({a} : Finset (Fin N)) := by
          ext U; simp only [toExtAlg, ExtAlg.basisElem, topFormOn, f2DerivIter, f2Deriv]
          by_cases hU : U = {a}
          · subst hU; have hc : ({a} : Finset (Fin N)).card = 1 := Finset.card_singleton a
            simp [hc]
          · simp only [hU, ↓reduceIte]; split_ifs with hc
            · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc
              have hba : b ≠ a := fun h => hU (by rw [h]); simp [Pi.single_eq_of_ne hba.symm]
            · rfl
        rw [h1, ExtAlg.basisElem_mul_basisElem]; simp only [Finset.disjoint_singleton_left, ha_not, not_false_eq_true, ↓reduceIte, Finset.singleton_union]; dsimp only [S']; rw [Finset.insert_erase ha]
  let fF : (Fin N → ZMod 2) → ZMod 2 := fun x => ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard m, (toExtAlg AF).coeff S * mon S x
  have hfF : IsDegLe m fF := isDegLe_sum _ _ fun S hS => isDegLe_smul _ (hmon_deg m S (Finset.mem_powersetCard.mp hS).2)
  have htopF : topFormOn m fF hfF = AF := by
    have hExt : toExtAlg (topFormOn m fF hfF) = toExtAlg AF := by
      have hsum_top : topFormOn m fF hfF =
          ∑ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).attach,
            (toExtAlg AF).coeff S.1 • topFormOn m (mon S.1) (hmon_deg m S.1 (Finset.mem_powersetCard.mp S.2).2) := by
        ext dirs; simp only [topFormOn_apply, altFormOn_sum_apply, smul_apply, smul_eq_mul]; dsimp only [fF]; rw [f2DerivIter_sum, ← Finset.sum_attach]
        refine Finset.sum_congr rfl fun S _ => by rw [f2DerivIter_smul]
      rw [hsum_top, toExtAlg_sum]; ext U; rw [ExtAlg.coeff_sum]
      have hterm : ∀ S ∈ ((Finset.univ : Finset (Fin N)).powersetCard m).attach,
          (toExtAlg ((toExtAlg AF).coeff S.1 • topFormOn m (mon S.1) (hmon_deg m S.1 (Finset.mem_powersetCard.mp S.2).2))).coeff U =
            if U = S.1 then (toExtAlg AF).coeff S.1 else 0 := fun S _ => by
        rw [toExtAlg_smul, hmon_top m S.1 (Finset.mem_powersetCard.mp S.2).2]; change (toExtAlg AF).coeff S.1 * (if U = S.1 then 1 else 0) = _
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_attach (f := fun S => if U = S then (toExtAlg AF).coeff S else 0)]
      by_cases hU : U.card = m
      · rw [Finset.sum_eq_single U]
        · simp
        · intro S _ hSU; simp [Ne.symm hSU]
        · intro hm; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU⟩) hm
      · rw [Finset.sum_eq_zero fun S hS => by
          have : U ≠ S := fun h => hU (h ▸ (Finset.mem_powersetCard.mp hS).2)
          simp [this]]
        symm; by_contra hne; exact hU (toExtAlg_isHomog AF U hne)
    rw [← ofExtAlg_toExtAlg (topFormOn m fF hfF), hExt, ofExtAlg_toExtAlg]
  refine ⟨fun x => fF (e x), isDegLe_comp_linear e.toLinearMap hfF, ?_⟩
  ext v; change f2DerivIter v (fun x => fF (e x)) 0 = A v; rw [f2DerivIter_comp_add (fun x => e x) (fun x y => map_add e x y) v fF 0, map_zero]
  have := congrArg (fun B : AltFormOn (Fin N → ZMod 2) m => B (fun i => e (v i))) htopF; simpa [topFormOn_apply, AF, Function.comp_def] using this

/-! ### 3.2 Zero-Cut Downward Koszul Collapse to Degree `≤ 3` -/

lemma linear_quad_sum_unique {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2)
    (h0 : ∀ x : E, ∑ i : Fin s, (L i x + d i) * q i x = 0) :
    (∀ i, L i = 0) ∧ (∀ i, d i = 0) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hL_deg2 : IsDegLe 2 (fun x => ∑ i : Fin s, L i x * q i x) := by
    have heq : (fun x => ∑ i : Fin s, L i x * q i x) = fun x => ∑ i : Fin s, d i * q i x := funext fun x => by
      have hx := h0 x
      have hsp : ∑ i : Fin s, (L i x + d i) * q i x = (∑ i, L i x * q i x) + (∑ i, d i * q i x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsp] at hx
      calc ∑ i, L i x * q i x = (∑ i, L i x * q i x + ∑ i, d i * q i x) + ∑ i, d i * q i x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hx, zero_add]
    rw [heq]; exact isDegLe_sum Finset.univ _ fun i _ => isDegLe_smul (d i) (hq i)
  have hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (linToAlt1 (L i)) = 0 := by
    ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]
    have h3 : f2DerivIter dirs (fun x => ∑ i : Fin s, q i x * L i x) 0 = 0 := by
      rw [show (fun x => ∑ i : Fin s, q i x * L i x) = fun x => ∑ i : Fin s, L i x * q i x from
        funext fun x => Finset.sum_congr rfl fun i _ => mul_comm _ _]; exact hL_deg2 dirs 0
    rw [f2DerivIter_sum] at h3; rw [← h3]; refine Finset.sum_congr rfl fun i _ => ?_; have hLi1 : IsDegLe 1 (fun x => L i x + 0) := isDegLe_add (isDegLe_linear 1 (le_refl 1) (L i)) (isDegLe_const 1 0)
    rw [show (fun x => q i x * L i x) = fun x => q i x * (L i x + 0) from funext fun x => by simp,
        f2DerivIter_mul_eq_wedgeAlt (hq i) hLi1 dirs 0, topFormOn_two_eq (q i) (hq i) (ω i) (hω i),
        topFormOn_one_eq_linear (L i) 0 hLi1]
  have hL0_alt := (exterior_kform_koszul_rigidity_all_s_k (k := 1) hs (le_refl 1) ω (by simpa using hrk)
    (fun i => linToAlt1 (L i)) hsyz).1 rfl
  have hL0 : ∀ i, L i = 0 := fun i => LinearMap.ext fun x => by
    have := congrArg (fun f : AltFormOn E 1 => f ![x]) (hL0_alt i); simpa [linToAlt1] using this
  have hd0 : ∀ i, d i = 0 := by
    by_contra hne; push Not at hne
    have hdn0 : d ≠ 0 := fun h => by obtain ⟨i, hi⟩ := hne; exact hi (congrFun h i)
    have hsum0 : (fun x => ∑ i : Fin s, d i * q i x) = 0 := funext fun x => by simpa [hL0] using h0 x
    have hbilin0 : ∑ i : Fin s, d i • (ω i).bilin = 0 := by
      ext x y; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply, hω]
      have hpf : (∑ i : Fin s, d i * polarForm (q i) x y) = polarForm (fun z => ∑ i : Fin s, d i * q i z) x y := by
        rw [polarForm_sum_fn]; exact Finset.sum_congr rfl fun i _ => (polarForm_smul_fn (d i) (q i) x y).symm
      rw [hpf, hsum0]; exact polarForm_const 0 x y
    have hrk_pos := hrk d hdn0; rw [hbilin0, LinearMap.range_zero, finrank_bot] at hrk_pos; omega
  exact ⟨hL0, hd0⟩

/-- **Zero-Cut Inductive Downward Koszul Collapse (`D → D - 1 → ⋯ → 3`):** -/
theorem downward_koszul_collapse_to_deg3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s D : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * (D - 2) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    ∀ (k : ℕ), k ≤ D - 2 →
      ∀ (P : Fin s → E → ZMod 2), (∀ i, IsDegLe k (P i)) → IsDegLe 3 (fun x => ∑ i : Fin s, q i x * P i x) →
        ∃ (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2),
          ∀ x : E, ∑ i : Fin s, q i x * P i x = ∑ i : Fin s, (L i x + d i) * q i x := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro hkD P hP hdeg3; rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact ⟨Fin.elim0, Fin.elim0, fun _ => rfl⟩
      by_cases hk1 : k ≤ 1
      · choose L d hLd using fun i => (isDegLe_one_iff_affine (P i)).mp (isDegLe_mono hk1 (hP i))
        exact ⟨L, d, fun x => Finset.sum_congr rfl fun i _ => by rw [hLd i x, mul_comm]⟩
      · have hk2 : 2 ≤ k := by omega
        have hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (topFormOn k (P i) (hP i)) = 0 := by
          ext dirs; rw [altFormOn_sum_apply]; simp only [zero_apply]; have h0 : f2DerivIter dirs (fun x => ∑ i : Fin s, q i x * P i x) 0 = 0 := f2DerivIter_eq_zero_of_isDegLe_lt hdeg3 (by omega) dirs 0
          rw [f2DerivIter_sum] at h0; rw [← h0]
          refine Finset.sum_congr rfl fun i _ => by rw [f2DerivIter_mul_eq_wedgeAlt (hq i) (hP i) dirs 0, topFormOn_two_eq (q i) (hq i) (ω i) (hω i)]
        have hrk_k : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) := fun c hc =>
          le_trans (by have := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hkD); omega) (hrk c hc)
        obtain ⟨A, hAsym, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k hs (by omega : 1 ≤ k) ω hrk_k
          (fun i => topFormOn k (P i) (hP i)) hsyz).2 hk2
        choose fRaw hfRaw_deg hfRaw_top using fun (i j : Fin s) => exists_isDegLe_with_topFormOn (k - 2) (A i j)
        let f : Fin s → Fin s → E → ZMod 2 := fun i j => if i ≤ j then fRaw i j else fRaw j i
        have hf_sym : ∀ i j, f i j = f j i := fun i j => by
          dsimp only [f]; by_cases hij : i ≤ j
          · by_cases hji : j ≤ i
            · have heq := le_antisymm hij hji; subst heq; simp
            · simp [hij, hji]
          · simp [hij, le_of_not_ge hij]
        have hf_deg : ∀ i j, IsDegLe (k - 2) (f i j) := fun i j => by dsimp only [f]; split_ifs <;> exact hfRaw_deg _ _
        have hf_top : ∀ i j, topFormOn (k - 2) (f i j) (hf_deg i j) = A i j := fun i j => by
          dsimp only [f]; split_ifs with hij
          · exact hfRaw_top i j
          · rw [hfRaw_top j i, hAsym j i]
        let P' : Fin s → E → ZMod 2 := fun i x => P i x + (∑ j : Fin s, f i j x * q j x) + f i i x
        have hsum_eq : ∀ x : E, ∑ i : Fin s, q i x * P' i x = ∑ i : Fin s, q i x * P i x := fun x => by
          have hexp : ∑ i : Fin s, q i x * P' i x = (∑ i, q i x * P i x) +
              ((∑ i, ∑ j, f i j x * (q i x * q j x)) + ∑ i, f i i x * q i x) := by
            have hstep : ∀ i : Fin s, q i x * P' i x =
                q i x * P i x + ((∑ j : Fin s, f i j x * (q i x * q j x)) + f i i x * q i x) := fun i => by
              dsimp only [P']; rw [mul_add, mul_add, Finset.mul_sum, add_assoc]; congr 1; congr 1; · exact Finset.sum_congr rfl fun j _ => by ring
              · ring
            simp_rw [hstep, Finset.sum_add_distrib]
          rw [hexp]
          have hsplit : ∑ i : Fin s, ∑ j : Fin s, f i j x * (q i x * q j x) =
              (∑ i, f i i x * q i x) + ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≠ p.2),
                f p.1 p.2 x * (q p.1 x * q p.2 x) := by
            rw [← Finset.sum_product', Finset.univ_product_univ]
            have hu : (Finset.univ : Finset (Fin s × Fin s)) = (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2) ∪
                (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) := by ext p; simp [em]
            have hd : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 = p.2)
                (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
            conv_lhs => rw [hu]
            rw [Finset.sum_union hd]; congr 1
            refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h (by rw [← (Finset.mem_filter.mp hp₁).2, ← (Finset.mem_filter.mp hp₂).2, h]))
              (fun i _ => ⟨(i, i), by simp, rfl⟩)
              (fun p hp => by
                rw [(Finset.mem_filter.mp hp).2]; have hsq : q p.2 x * q p.2 x = q p.2 x := by rcases zmod2_eq_zero_or_one (q p.2 x) with h | h <;> simp [h]
                rw [hsq])
          have hoff0 : ∑ p ∈ (Finset.univ : Finset (Fin s × Fin s)).filter (fun p => p.1 ≠ p.2),
              f p.1 p.2 x * (q p.1 x * q p.2 x) = 0 := by
            have hu : (Finset.univ.filter fun p : Fin s × Fin s => p.1 ≠ p.2) = (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2) ∪
                (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; exact ne_iff_lt_or_gt
            have hd : Disjoint (Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2)
                (Finset.univ.filter fun p : Fin s × Fin s => p.2 < p.1) :=
              Finset.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            rw [hu, Finset.sum_union hd]
            have hsw : ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.2 < p.1), f p.1 p.2 x * (q p.1 x * q p.2 x) =
                ∑ p ∈ Finset.univ.filter (fun p : Fin s × Fin s => p.1 < p.2), f p.1 p.2 x * (q p.1 x * q p.2 x) :=
              Finset.sum_bij (fun p _ => (p.2, p.1))
                (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
                (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
                (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
                (fun p _ => by dsimp only; rw [hf_sym p.1 p.2, mul_comm (q p.1 x) (q p.2 x)])
            rw [hsw, zmod2_add_self]
          rw [hsplit, hoff0, add_zero, zmod2_add_self, add_zero]
        have hP'_deg_k : ∀ i, IsDegLe k (P' i) := fun i =>
          isDegLe_add (isDegLe_add (hP i) (isDegLe_sum Finset.univ _ fun j _ => by
            simpa [Nat.sub_add_cancel hk2] using isDegLe_mul (hf_deg i j) (hq j)))
            (isDegLe_mono (by omega) (hf_deg i i))
        have hP'_drop : ∀ i, IsDegLe (k - 1) (P' i) := fun i => by
          have hk_eq : k - 1 + 1 = k := by omega
          have htop0 : topFormOn k (P' i) (hP'_deg_k i) = 0 := by
            ext dirs; simp only [topFormOn_apply, zero_apply]
            have hadd : f2DerivIter dirs (P' i) 0 = f2DerivIter dirs (P i) 0 +
                (∑ j : Fin s, f2DerivIter dirs (fun x => f i j x * q j x) 0) + f2DerivIter dirs (f i i) 0 := by
              change f2DerivIter dirs ((P i + fun x => ∑ j, f i j x * q j x) + f i i) 0 = _; rw [f2DerivIter_add, f2DerivIter_add, Pi.add_apply, Pi.add_apply, f2DerivIter_sum]
            rw [hadd, f2DerivIter_eq_zero_of_isDegLe_lt (hf_deg i i) (by omega), add_zero]; have hPi_val := congrArg (fun B : AltFormOn E k => B dirs) (hA i)
            rw [topFormOn_apply] at hPi_val; rw [hPi_val, AlternatingMap.domDomCongr_apply, altFormOn_sum_apply]
            have hsum_eq' : ∑ j : Fin s, f2DerivIter dirs (fun x => f i j x * q j x) 0 = ∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j)) (dirs ∘ finCongr (by omega)) :=
              Finset.sum_congr rfl fun j _ => by
                rw [← f2DerivIter_comp_equiv (finCongr (by omega : k - 2 + 2 = k)) dirs, f2DerivIter_mul_eq_wedgeAlt (hf_deg i j) (hq j), hf_top i j, topFormOn_two_eq (q j) (hq j) (ω j) (hω j)]
            rw [hsum_eq', zmod2_add_self]
          intro dirs x; have h1 := congrArg (fun B : AltFormOn E k => B (dirs ∘ finCongr hk_eq.symm)) htop0
          simp only [topFormOn_apply, zero_apply] at h1; rw [congrFun (f2DerivIter_comp_equiv (finCongr hk_eq.symm) dirs (P' i)) 0] at h1
          have h2 := f2DerivIter_base_indep (hP'_deg_k i) (dirs ∘ finCongr hk_eq.symm) x
          rw [congrFun (f2DerivIter_comp_equiv (finCongr hk_eq.symm) dirs (P' i)) x, congrFun (f2DerivIter_comp_equiv (finCongr hk_eq.symm) dirs (P' i)) 0] at h2; rw [h2, h1]
        have hdeg3' : IsDegLe 3 (fun x => ∑ i : Fin s, q i x * P' i x) := by
          rwa [show (fun x => ∑ i, q i x * P' i x) = fun x => ∑ i, q i x * P i x from funext hsum_eq]
        obtain ⟨L, d, hLd⟩ := ih (k - 1) (by omega) (by omega) P' hP'_drop hdeg3'; exact ⟨L, d, fun x => by rw [← hsum_eq x, hLd x]⟩

/-! ### 3.3 Arbitrary Constant-Degree-`D` Unstructured `(2, d - 2)` Circuit Collapse & Headlines -/

/-- A gate `g` is a *good degree-`≤ 3` gate* if its output AND both affine operands have `IsDegLe 3`. -/
def IsGoodDeg3Gate {N m : ℕ} (P : MCProgram N m) (g : Fin m) : Prop :=
  ∃ L₁ L₂ : MCAffine (N + g.1),
    (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
      (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
      (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) ∧
    IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
    IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)

open Classical in
/-- Count of gates in `P` that are NOT good degree-`≤ 3` gates. -/
noncomputable def nonDeg3GateCount {N m : ℕ} (P : MCProgram N m) : ℕ := (Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g).card

private lemma card_filter_not_good_eq {N m : ℕ} (P : MCProgram N m)
    [DecidablePred fun g : Fin m => ¬ IsGoodDeg3Gate P g] :
    (Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g).card = nonDeg3GateCount P := by
  unfold nonDeg3GateCount; congr 1; ext g; simp

/-- Constant-degree-`D` unstructured `(2, d - 2)` program: EVERY gate is either a good degree-`≤ 3` gate
OR an arbitrary-rank product `q · p` with `deg q ≤ 2` and `deg p ≤ D - 2` (ZERO rank cap on either operand!). -/
def IsDeg3OrUnstructured2DProgram (D : ℕ) {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ g : Fin m, IsGoodDeg3Gate P g ∨
    ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe (D - 2) (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe (D - 2) (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))

private def IsGoodWire {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) : Prop := if _ : j.1 < N then True else IsGoodDeg3Gate P ⟨j.1 - N, by omega⟩

private lemma isGoodWire_deg3 {N m : ℕ} (P : MCProgram N m) (j : Fin (N + m)) (hj : IsGoodWire P j) :
    IsDegLe 3 (P.wireZ2 j) := by
  dsimp only [IsGoodWire] at hj; split_ifs at hj with h
  · rw [show P.wireZ2 j = coordLin ⟨j.1, h⟩ from funext fun x => mcProgram_input_wire_eq P ⟨j.1, h⟩ x]
    exact isDegLe_linear 3 (by omega) _
  · obtain ⟨_, _, _, h3, _, _⟩ := hj
    have hj_eq : j = ⟨N + (j.1 - N), by omega⟩ := Fin.ext (by dsimp only; omega)
    rwa [hj_eq]

private lemma build_wire_rep_on_W1 {N m D K s : ℕ} (P : MCProgram N m)
    (W₁ : Submodule (ZMod 2) (Fin N → ZMod 2))
    (G_hi : Finset (Fin m)) (hG_mem : ∀ g : Fin m, g ∈ G_hi ↔ ¬ IsGoodDeg3Gate P g)
    (eG : Fin K ↪o Fin m) (hG_surj : ∀ g ∈ G_hi, ∃ κ, eG κ = g)
    (Lp : ∀ κ : Fin K, MCAffine (N + (eG κ).1))
    (qOp pOp : Fin K → (Fin N → ZMod 2) → ZMod 2)
    (hpOp_def : ∀ κ x, pOp κ x = boolToZ2 (Lp κ).const + ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)
    (hgate_hi : ∀ κ x, P.wireZ2 ⟨N + (eG κ).1, by omega⟩ x = qOp κ x * pOp κ x)
    (hp_deg : ∀ κ, IsDegLe (D - 2) (pOp κ))
    (J : Finset (Fin K)) (eJ : Fin s ≃ J) (qJ : Fin s → W₁ → ZMod 2) (hqJ : ∀ r x, qJ r x = qOp (eJ r).1 x.1)
    (ctail : Fin K → ZMod 2) (lam : Fin K → Fin K → ZMod 2)
    (hlam_supp : ∀ κ a, a ∈ J → lam κ a ≠ 0 → a ≤ κ)
    (hq_W₁ : ∀ κ (x : W₁), qOp κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * qOp a x.1) :
    ∀ (idx : ℕ) (hidx : idx < N + m),
      ∃ (rc : ZMod 2) (rvec : Fin (N + m) → ZMod 2) (Pmat : Fin s → W₁ → ZMod 2), (∀ i, rvec i ≠ 0 → i.1 ≤ idx ∧ IsGoodWire P i) ∧ (∀ r, IsDegLe (D - 2) (Pmat r)) ∧
        (∀ r, idx < N + (eG (eJ r).1).1 → Pmat r = 0) ∧ (IsGoodWire P ⟨idx, hidx⟩ → ∀ r, Pmat r = 0) ∧
        (∀ x : W₁, P.wireZ2 ⟨idx, hidx⟩ x.1 = rc + (∑ i, rvec i * P.wireZ2 i x.1) + ∑ r, qJ r x * Pmat r x) := by
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx; by_cases hgd : IsGoodWire P ⟨idx, hidx⟩
      · exact ⟨0, Pi.single ⟨idx, hidx⟩ 1, fun _ _ => 0,
          fun i hi => by have heq : i = ⟨idx, hidx⟩ := by by_contra hne; exact hi (Pi.single_eq_of_ne hne 1)
                         subst heq; exact ⟨le_refl _, hgd⟩,
          fun _ => isDegLe_const _ 0, fun _ _ => rfl, fun _ _ => rfl, fun x => by simp [Pi.single_apply]⟩
      · have hgeN : ¬ idx < N := fun h => hgd (by simp [IsGoodWire, h])
        let g : Fin m := ⟨idx - N, by omega⟩
        have hg_mem : g ∈ G_hi := (hG_mem g).mpr fun hg => hgd (by simp [IsGoodWire, hgeN, g, hg]); obtain ⟨κ, hκ_eq⟩ := hG_surj g hg_mem; have hκ_val : (eG κ).1 = idx - N := congrArg Fin.val hκ_eq
        have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + (eG κ).1, by omega⟩ := Fin.ext (by dsimp only; omega)
        choose rcj rvj pmj hrvj hpmj_deg hpmj_supp _ hwirej using
          fun j : Fin (N + (eG κ).1) => ih j.1 (by have := j.isLt; omega) (by omega)
        refine ⟨ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j),
          fun i => ctail κ * ∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i,
          fun r x => ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) + lam κ (eJ r).1 * pOp κ x.1,
          ?_, ?_, ?_, fun h => absurd h hgd, ?_⟩
        · intro i hi
          have hsum_ne : ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * rvj j i ≠ 0 := fun h0 => hi (by dsimp only; rw [h0, mul_zero])
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne; obtain ⟨hle, hgi⟩ := hrvj j i (fun h0 => hj (by rw [h0, mul_zero])); exact ⟨by have := j.isLt; omega, hgi⟩
        · intro r
          exact isDegLe_add (isDegLe_smul _ (isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmj_deg j r)))
            (isDegLe_smul _ (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hp_deg κ)))
        · intro r hlt; funext x
          have hj0 : ∀ j : Fin (N + (eG κ).1), pmj j r x = 0 := fun j => congrFun (hpmj_supp j r (by have := j.isLt; omega)) x
          have hlam0 : lam κ (eJ r).1 = 0 := by
            by_contra hne; have hle_g : (eG (eJ r).1).1 ≤ (eG κ).1 := eG.monotone (hlam_supp κ (eJ r).1 (eJ r).2 hne)
            omega
          simp [hj0, hlam0]
        · intro x; rw [hidx_eq, hgate_hi κ x.1, hq_W₁ κ x, add_mul, Finset.sum_mul]
          have hsumJ : ∑ a ∈ J, lam κ a * qOp a x.1 * pOp κ x.1 = ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1) := by
            rw [← Finset.sum_attach J]; exact (Fintype.sum_equiv eJ _ _ fun r => by rw [hqJ]; ring).symm
          have hp_exp : pOp κ x.1 = (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) + (∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
              (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) := by
            rw [hpOp_def κ x.1]
            have hw : ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
                (∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ j, ∑ i, boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) +
                (∑ j, ∑ r, boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) := by
              have hterm : ∀ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
                  (boolToZ2 ((Lp κ).mask j) * rcj j + ∑ i, boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) +
                  ∑ r, boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x) := fun j => by
                rw [hwirej j x, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
              simp_rw [hterm, Finset.sum_add_distrib]
            rw [hw, Finset.sum_comm (f := fun j i => boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)),
                Finset.sum_comm (f := fun j r => boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x))]
            have hrv_pull : (∑ i : Fin (N + m), ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * (rvj j i * P.wireZ2 i x.1)) = ∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1 :=
              Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
            have hq_pull : (∑ r : Fin s, ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * (qJ r x * pmj j r x)) = ∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x :=
              Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            rw [hrv_pull, hq_pull]; ring
          rw [hsumJ]; conv_lhs => arg 1; rw [hp_exp]
          have hcomb : ctail κ * (∑ r : Fin s, qJ r x * ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * pmj j r x) + (∑ r : Fin s, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)) =
              ∑ r : Fin s, qJ r x * (ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) + lam κ (eJ r).1 * pOp κ x.1) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
          calc ctail κ * ((boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) +
                (∑ i, (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
                ∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
                ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)
              = ctail κ * (boolToZ2 (Lp κ).const + ∑ j, boolToZ2 ((Lp κ).mask j) * rcj j) + (∑ i, ctail κ * (∑ j, boolToZ2 ((Lp κ).mask j) * rvj j i) * P.wireZ2 i x.1) +
                (ctail κ * (∑ r, qJ r x * ∑ j, boolToZ2 ((Lp κ).mask j) * pmj j r x) +
                  ∑ r, qJ r x * (lam κ (eJ r).1 * pOp κ x.1)) := by
                  rw [mul_add, mul_add, Finset.mul_sum]; simp_rw [← mul_assoc]; ring
            _ = _ := by rw [hcomb]

private structure WireRepW1 {N m : ℕ} (D t : ℕ) (P : MCProgram N m) where
  W₁ : Submodule (ZMod 2) (Fin N → ZMod 2)
  s : ℕ
  gIdx : Fin s → Fin m
  qJ : Fin s → W₁ → ZMod 2
  ωJ : Fin s → Alt2FormOn W₁
  LqJ : ∀ r : Fin s, MCAffine (N + (gIdx r).1)
  rcW : Fin (N + m) → ZMod 2
  rvW : Fin (N + m) → Fin (N + m) → ZMod 2
  pmW : Fin (N + m) → Fin s → W₁ → ZMod 2
  hcod : N - finrank (ZMod 2) W₁ ≤ (D - 2) * (t * (t + 1) / 2) + t ^ 2 + t
  hs_le : s ≤ t
  hqJ_deg : ∀ r, IsDegLe 2 (qJ r)
  hqJ_aff : ∀ r (x : W₁), qJ r x = boolToZ2 (LqJ r).const + ∑ j : Fin (N + (gIdx r).1), boolToZ2 ((LqJ r).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1
  hωJ_eq : ∀ r (x y : W₁), (ωJ r).bilin x y = polarForm (qJ r) x y
  hrk_W₁ : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * (D - 2) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin))
  hrvW_supp : ∀ j i, rvW j i ≠ 0 → i.1 ≤ j.1 ∧ IsGoodWire P i
  hpmW_deg : ∀ j r, IsDegLe (D - 2) (pmW j r)
  hpmW_supp : ∀ j r, j.1 < N + (gIdx r).1 → pmW j r = 0
  hpmW_good : ∀ j, IsGoodWire P j → ∀ r, pmW j r = 0
  hwireW : ∀ j (x : W₁), P.wireZ2 j x.1 = rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) + ∑ r, qJ r x * pmW j r x

/-- Helper 1 (Steps 1–3): Peel quadratic operands and construct the chronological wire representation on `W₁`. -/
private lemma unstructured_2D_wire_rep_on_W1 {N m D t : ℕ} (P : MCProgram N m)
    (h2D : IsDeg3OrUnstructured2DProgram D P) (hcnt : nonDeg3GateCount P ≤ t) :
    Nonempty (WireRepW1 D t P) := by
  classical
  let G_hi : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g; have hG_card : G_hi.card ≤ t := by rw [card_filter_not_good_eq]; exact hcnt
  let eG : Fin G_hi.card ↪o Fin m := G_hi.orderEmbOfFin rfl
  have hhi_ops : ∀ κ : Fin G_hi.card, ∃ (Lq Lp : MCAffine (N + (eG κ).1)),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + (eG κ).1, by omega⟩ x =
        (boolToZ2 Lq.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lq.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 Lp.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lp.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 2 (fun x => boolToZ2 Lq.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lq.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe (D - 2) (fun x => boolToZ2 Lp.const + ∑ j : Fin (N + (eG κ).1), boolToZ2 (Lp.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) := fun κ => by
    rcases (h2D (eG κ)).resolve_left (Finset.mem_filter.mp (G_hi.orderEmbOfFin_mem rfl κ)).2 with ⟨L₁, L₂, hgt, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨L₁, L₂, hgt, h1, h2⟩
    · exact ⟨L₂, L₁, fun x => by rw [hgt x, mul_comm], h2, h1⟩
  choose Lq Lp hgate_hi hq_deg hp_deg using hhi_ops
  let qOp : Fin G_hi.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lq κ).const + ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lq κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  let pOp : Fin G_hi.card → (Fin N → ZMod 2) → ZMod 2 := fun κ x =>
    boolToZ2 (Lp κ).const + ∑ j : Fin (N + (eG κ).1), boolToZ2 ((Lp κ).mask j) * P.wireZ2 ⟨j.1, by omega⟩ x
  choose BopRaw hBopRaw using fun κ : Fin G_hi.card => polarForm_bilinear (hq_deg κ)
  let Bop : Fin G_hi.card → Alt2FormOn (Fin N → ZMod 2) := fun κ => ⟨BopRaw κ, fun x => by rw [hBopRaw κ x x, polarForm_self]⟩
  let s₀ := finrank (ZMod 2) (Submodule.span (ZMod 2)
    (Set.range fun κ : Fin G_hi.card => ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin))
  have hs₀_le : s₀ ≤ t :=
    le_trans (finrank_span_range_le_card (fun κ : Fin G_hi.card =>
      ((Bop κ).restrict (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2))).bilin)) hG_card
  obtain ⟨Vstar, _, hVstar_codim, hVstar_min⟩ := peel_alt2_span_to_min_rank_add Bop (D - 2) t s₀ ⊤ rfl; rw [finrank_top, Module.finrank_fin_fun] at hVstar_codim
  obtain ⟨J, hJ_li, hJ_span, hJ_card⟩ := chronological_basis_subset (K := ZMod 2) (fun κ : Fin G_hi.card => ((Bop κ).restrict Vstar).bilin)
  choose lam hlam_supp hlam_eq using hJ_span
  have hex_aff : ∀ κ : Fin G_hi.card, ∃ (L : Vstar →ₗ[ZMod 2] ZMod 2) (c : ZMod 2),
      ∀ z : Vstar, qOp κ z.1 = L z + c + ∑ a ∈ J, lam κ a * qOp a z.1 := fun κ => by
    let diff : Vstar → ZMod 2 := fun z => qOp κ z.1 + ∑ a ∈ J, lam κ a * qOp a z.1
    obtain ⟨L, c, hLc⟩ := (polarForm_eq_zero_iff_affine diff).mp fun x y => by
      have h1 : polarForm diff x y = polarForm (fun z : Vstar => qOp κ z.1) x y + ∑ a ∈ J, lam κ a * polarForm (fun z : Vstar => qOp a z.1) x y := by
        change polarForm ((fun z : Vstar => qOp κ z.1) + fun z : Vstar => ∑ a ∈ J, lam κ a * qOp a z.1) x y = _
        rw [polarForm_add_fn, polarForm_sum_fn]; congr 1; exact Finset.sum_congr rfl fun a _ => polarForm_smul_fn _ _ _ _
      rw [h1]; simp_rw [show ∀ k, polarForm (fun z : Vstar => qOp k z.1) x y = ((Bop k).restrict Vstar).bilin x y from fun k => (hBopRaw k x.1 y.1).symm]
      have hl := LinearMap.congr_fun (LinearMap.congr_fun (hlam_eq κ) x) y; simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hl; rw [hl, zmod2_add_self]
    exact ⟨L, c, fun z => by
      have hz := hLc z; dsimp only [diff] at hz
      calc qOp κ z.1 = (qOp κ z.1 + ∑ a ∈ J, lam κ a * qOp a z.1) + ∑ a ∈ J, lam κ a * qOp a z.1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hz]⟩
  choose Ltail ctail htail using hex_aff; let W1_V : Submodule (ZMod 2) Vstar := ⨅ κ : Fin G_hi.card, LinearMap.ker (Ltail κ)
  let W₁ : Submodule (ZMod 2) (Fin N → ZMod 2) := W1_V.map Vstar.subtype; have hW₁_le : W₁ ≤ Vstar := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₁_codim : finrank (ZMod 2) Vstar - finrank (ZMod 2) W₁ ≤ G_hi.card := by
    rw [Submodule.finrank_map_subtype_eq Vstar W1_V]
    let φ : Vstar →ₗ[ZMod 2] (Fin G_hi.card → ZMod 2) :=
      { toFun := fun z κ => Ltail κ z, map_add' := fun x y => funext fun κ => map_add _ x y,
        map_smul' := fun c x => funext fun κ => map_smul _ c x }
    have hker : LinearMap.ker φ = W1_V := by ext z; simp [W1_V, φ, Submodule.mem_iInf, funext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ; rw [hker] at hrn
    have hrg : finrank (ZMod 2) (LinearMap.range φ) ≤ G_hi.card := by have := Submodule.finrank_le (LinearMap.range φ); rwa [Module.finrank_fin_fun] at this
    omega
  have hq_W₁ : ∀ (κ : Fin G_hi.card) (x : W₁), qOp κ x.1 = ctail κ + ∑ a ∈ J, lam κ a * qOp a x.1 := fun κ x => by
    rcases x.2 with ⟨z, hz, hzx⟩; have h := htail κ z; have hL0 : Ltail κ z = 0 := (Submodule.mem_iInf _).mp hz κ; have hzx' : z.1 = x.1 := hzx; rw [hL0, zero_add, hzx'] at h; exact h
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (by simp)).symm; let qJ : Fin J.card → W₁ → ZMod 2 := fun r x => qOp (eJ r).1 x.1
  let ωJ : Fin J.card → Alt2FormOn W₁ := fun r => (Bop (eJ r).1).restrict W₁
  have hrk_W₁ : ∀ c : Fin J.card → ZMod 2, c ≠ 0 →
      2 * (D - 2) * J.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin)) := fun c hc => by
    let ΩV := ∑ r : Fin J.card, c r • ((Bop (eJ r).1).restrict Vstar).bilin
    have hΩV_ne : ΩV ≠ 0 := fun h0 => hc (funext fun r => by
      have hlin := Fintype.linearIndependent_iff.mp hJ_li (fun a : J => c (eJ.symm a))
      simpa using hlin (by rw [← h0]; exact Fintype.sum_equiv eJ.symm _ _ fun r => by simp) (eJ r))
    have hminV := hVstar_min ΩV (Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eJ r).1, rfl⟩)) hΩV_ne; rw [← hJ_card] at hminV
    let eW : W1_V ≃ₗ[ZMod 2] W₁ := Submodule.equivMapOfInjective Vstar.subtype Subtype.val_injective W1_V
    have hrk_eq : finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin)) =
        finrank (ZMod 2) (LinearMap.range (restrictBilin ΩV W1_V)) := by
      let Φ : (W₁ →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (W1_V →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun f => f.comp eW.toLinearMap, invFun := fun g => g.comp eW.symm.toLinearMap,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          left_inv := fun f => LinearMap.ext fun x => by simp,
          right_inv := fun g => LinearMap.ext fun x => by simp }
      have hmap : (LinearMap.range (∑ r, c r • (ωJ r).bilin)).map Φ.toLinearMap =
          LinearMap.range (restrictBilin ΩV W1_V) := by
        ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
        constructor
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; refine ⟨eW.symm x, LinearMap.ext fun y => ?_⟩
          have hx : (eW.symm x).1.1 = x.1 := congrArg Subtype.val (eW.apply_symm_apply x); simp [Φ, ΩV, ωJ, Alt2FormOn.restrict, restrictBilin, hx]; rfl
        · rintro ⟨x, rfl⟩; refine ⟨(∑ r, c r • (ωJ r).bilin) (eW x), ⟨eW x, rfl⟩, LinearMap.ext fun y => ?_⟩
          simp [Φ, ΩV, ωJ, Alt2FormOn.restrict, restrictBilin]; rfl
      rw [← hmap, Φ.finrank_map_eq]
    have hdrop := finrank_range_restrict_ge ΩV W1_V; have hdim_eq : finrank (ZMod 2) W₁ = finrank (ZMod 2) W1_V := Submodule.finrank_map_subtype_eq Vstar W1_V
    have hmul : 2 * ((D - 2) * J.card) = 2 * (D - 2) * J.card := by ring
    rw [hrk_eq]; omega
  have hrep := build_wire_rep_on_W1 P W₁ G_hi (fun g => by simp [G_hi]) eG
    (fun g hg => ⟨(G_hi.orderIsoOfFin rfl).symm ⟨g, hg⟩, Subtype.ext_iff.mp ((G_hi.orderIsoOfFin rfl).apply_symm_apply ⟨g, hg⟩)⟩)
    Lp qOp pOp (fun _ _ => rfl) hgate_hi hp_deg J eJ qJ (fun _ _ => rfl) ctail lam (fun κ a _ h => (hlam_supp κ a h).2) hq_W₁
  choose rcW rvW pmW hrvW_supp hpmW_deg hpmW_supp hpmW_good hwireW using fun j : Fin (N + m) => hrep j.1 j.isLt
  have hcod_tot : N - finrank (ZMod 2) W₁ ≤ (D - 2) * (t * (t + 1) / 2) + t ^ 2 + t := by
    have htri := Nat.mul_le_mul_left (D - 2) (Nat.div_le_div_right (c := 2) (Nat.mul_le_mul hs₀_le (by omega) : s₀ * (s₀ + 1) ≤ t * (t + 1)))
    have hts : t * s₀ ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left t hs₀_le
    have h1 : finrank (ZMod 2) Vstar ≤ N := by have := Submodule.finrank_le Vstar; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₁ ≤ finrank (ZMod 2) Vstar := Submodule.finrank_mono hW₁_le; omega
  have hJ_le : J.card ≤ t := le_trans (by have := Finset.card_le_univ J; simpa using this) hG_card
  exact ⟨⟨W₁, J.card, fun r => eG (eJ r).1, qJ, ωJ, fun r => Lq (eJ r).1, rcW, rvW, pmW, hcod_tot, hJ_le, fun r => isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (hq_deg (eJ r).1),
    fun _ _ => rfl, fun r x y => hBopRaw (eJ r).1 x.1 y.1, hrk_W₁,
    hrvW_supp, hpmW_deg, hpmW_supp, hpmW_good, hwireW⟩⟩

/-- Helper 2 (Steps 4–5): Cut `W₂ ≤ W₁` (`codim ≤ t²`) killing all Koszul linear terms and prove chronological elimination! -/
private lemma unstructured_2D_chron_elim_on_W2 {N m D t : ℕ} (hD : 4 ≤ D) (P : MCProgram N m)
    (hcnt : nonDeg3GateCount P ≤ t) (R : WireRepW1 D t P) :
    ∃ W₂ : Submodule (ZMod 2) (Fin N → ZMod 2), W₂ ≤ R.W₁ ∧ finrank (ZMod 2) R.W₁ - finrank (ZMod 2) W₂ ≤ t ^ 2 ∧
      ∀ (idx : ℕ), idx ≤ N + m → ∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2), (∀ j, α j ≠ 0 → j.1 < idx) → IsDegLe 3 (fun x : R.W₁ => c₀ + ∑ j, α j * P.wireZ2 j x.1) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2), (∀ j, β j ≠ 0 → j.1 < idx ∧ IsGoodWire P j) ∧
          ∀ x : W₂, c₀ + ∑ j, α j * P.wireZ2 j x.1 = c' + ∑ j, β j * P.wireZ2 j x.1 := by
  classical
  rcases R with ⟨W₁, s, gIdx, qJ, ωJ, LqJ, rcW, rvW, pmW, _, hs_le, hqJ_deg, hqJ_aff, hωJ_eq, hrk_W₁, hrvW_supp, hpmW_deg, hpmW_supp, hpmW_good, hwireW⟩
  let Kdeg3 : Submodule (ZMod 2) (Fin (N + m) → ZMod 2) :=
    { carrier := {α | IsDegLe 3 (fun x : W₁ => ∑ j : Fin (N + m), α j * P.wireZ2 j x.1)}
      zero_mem' := by simpa using isDegLe_const 3 (0 : ZMod 2)
      add_mem' := fun {α β} hα hβ => by
        change IsDegLe 3 (fun x : W₁ => ∑ j, (α + β) j * P.wireZ2 j x.1)
        rw [show (fun x : W₁ => ∑ j, (α + β) j * P.wireZ2 j x.1) = (fun x => ∑ j, α j * P.wireZ2 j x.1) +
          (fun x => ∑ j, β j * P.wireZ2 j x.1) from funext fun x => by simp [add_mul, Finset.sum_add_distrib]]
        exact isDegLe_add hα hβ
      smul_mem' := fun c {α} hα => by
        change IsDegLe 3 (fun x : W₁ => ∑ j, (c • α) j * P.wireZ2 j x.1)
        rw [show (fun x : W₁ => ∑ j, (c • α) j * P.wireZ2 j x.1) = fun x => c * ∑ j, α j * P.wireZ2 j x.1 from
          funext fun x => by simp [Finset.mul_sum, mul_assoc]]
        exact isDegLe_smul c hα }
  have hcollapse_K : ∀ α : Kdeg3, ∃ (L : Fin s → W₁ →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2),
      ∀ x : W₁, ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x) = ∑ r, (L r x + d r) * qJ r x := fun α => by
    have hsum_deg3 : IsDegLe 3 (fun x : W₁ => ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x)) := by
      rw [show (fun x : W₁ => ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x)) = (fun x : W₁ => ∑ j, α.1 j * P.wireZ2 j x.1) +
          (fun x : W₁ => (∑ j, α.1 j * rcW j) + ∑ j, ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) from funext fun x => by
        have h1 : ∑ j, α.1 j * P.wireZ2 j x.1 = ((∑ j, α.1 j * rcW j) + ∑ j, ∑ i, (α.1 j * rvW j i) * P.wireZ2 i x.1) +
            (∑ r, qJ r x * ∑ j, α.1 j * pmW j r x) := by
          calc ∑ j, α.1 j * P.wireZ2 j x.1 = ∑ j, α.1 j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) + ∑ r, qJ r x * pmW j r x) :=
                Finset.sum_congr rfl fun j _ => by rw [hwireW j x]
            _ = _ := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]; congr 1
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
        dsimp only [Pi.add_apply]; rw [h1, add_comm _ (∑ r, _), add_assoc, zmod2_add_self, add_zero]]
      refine isDegLe_add α.2 (isDegLe_add (isDegLe_const 3 _) (isDegLe_sum Finset.univ _ fun j _ =>
        isDegLe_sum Finset.univ _ fun i _ => ?_))
      by_cases hrv : rvW j i = 0
      · simp [hrv, isDegLe_const 3 0]
      · exact isDegLe_smul _ (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) (isGoodWire_deg3 P i (hrvW_supp j i hrv).2))
    exact downward_koszul_collapse_to_deg3 qJ hqJ_deg ωJ hωJ_eq hrk_W₁ (D - 2) (le_refl _)
      (fun r x => ∑ j, α.1 j * pmW j r x) (fun r => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmW_deg j r)) hsum_deg3
  choose LK dK hLK using hcollapse_K
  have hrk_2s : ∀ c : Fin s → ZMod 2, c ≠ 0 → 2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ r, c r • (ωJ r).bilin)) := fun c hc => by
    have h1 := hrk_W₁ c hc
    have h2 : 2 * s ≤ 2 * (D - 2) * s := by
      calc 2 * s = 2 * 1 * s := by ring
        _ ≤ 2 * (D - 2) * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (by omega))
    omega
  have hLK_uniq : ∀ (α : Kdeg3) (L' : Fin s → W₁ →ₗ[ZMod 2] ZMod 2) (d' : Fin s → ZMod 2), (∀ x : W₁, ∑ r, qJ r x * (∑ j, α.1 j * pmW j r x) = ∑ r, (L' r x + d' r) * qJ r x) →
      (∀ r, L' r = LK α r) ∧ (∀ r, d' r = dK α r) := fun α L' d' h' => by
    have hdiff := linear_quad_sum_unique qJ hqJ_deg ωJ hωJ_eq hrk_2s (fun r => L' r + LK α r) (fun r => d' r + dK α r) fun x => by
      have h1 : ∑ r, (L' r x + LK α r x + (d' r + dK α r)) * qJ r x = (∑ r, (L' r x + d' r) * qJ r x) + (∑ r, (LK α r x + dK α r) * qJ r x) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      change ∑ r, (L' r x + LK α r x + (d' r + dK α r)) * qJ r x = 0; rw [h1, ← h' x, ← hLK α x, zmod2_add_self]
    refine ⟨fun r => LinearMap.ext fun x => ?_, fun r => ?_⟩
    · have h0 := LinearMap.congr_fun (hdiff.1 r) x; simp only [LinearMap.add_apply, LinearMap.zero_apply] at h0
      calc L' r x = (L' r x + LK α r x) + LK α r x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h0, zero_add]
    · have h0 := hdiff.2 r
      calc d' r = (d' r + dK α r) + dK α r := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [h0, zero_add]
  let ΦL : Fin s → Kdeg3 →ₗ[ZMod 2] (W₁ →ₗ[ZMod 2] ZMod 2) := fun r =>
    { toFun := fun α => LK α r
      map_add' := fun α β => (hLK_uniq (α + β) (fun r' => LK α r' + LK β r') (fun r' => dK α r' + dK β r') fun x => by
        have hL : ∑ r', qJ r' x * ∑ j, (α + β).1 j * pmW j r' x =
            (∑ r', qJ r' x * ∑ j, α.1 j * pmW j r' x) + (∑ r', qJ r' x * ∑ j, β.1 j * pmW j r' x) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r' _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]; refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_); change (α.1 j + β.1 j) * pmW j r' x = _; ring
        rw [hL, hLK α x, hLK β x, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r' _ => by simp only [LinearMap.add_apply]; ring).1 r |>.symm
      map_smul' := fun c α => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp only [zero_smul, map_zero]; exact ((hLK_uniq 0 (fun _ => 0) (fun _ => 0) fun x => by simp).1 r).symm
        · simp }
  let G_hi : Finset (Fin m) := Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g; have hG_card : G_hi.card ≤ t := by rw [card_filter_not_good_eq]; exact hcnt
  let projHi : Kdeg3 →ₗ[ZMod 2] (G_hi → ZMod 2) := { toFun := fun α g => α.1 ⟨N + g.1.1, by omega⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker_le : ∀ r : Fin s, LinearMap.ker projHi ≤ LinearMap.ker (ΦL r) := fun r α hα => by
    have hpm0 : ∀ r' x, ∑ j, α.1 j * pmW j r' x = 0 := fun r' x => Finset.sum_eq_zero fun j _ => by
      by_cases hgd : IsGoodWire P j
      · rw [hpmW_good j hgd r']; simp
      · have hgeN : ¬ j.1 < N := fun h => hgd (by simp [IsGoodWire, h])
        let g : Fin m := ⟨j.1 - N, by omega⟩
        have hg_mem : g ∈ G_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hg => hgd (by simp [IsGoodWire, hgeN, g, hg])⟩
        have hα0 : α.1 j = 0 := by rw [show j = ⟨N + g.1, by omega⟩ from Fin.ext (by dsimp only [g]; omega)]; exact congrFun hα ⟨g, hg_mem⟩
        rw [hα0, zero_mul]
    exact ((hLK_uniq α (fun _ => 0) (fun _ => 0) fun x => by simp [hpm0]).1 r).symm
  let d := finrank (ZMod 2) (LinearMap.range projHi)
  have hd_le : d ≤ t := by
    have h1 : d ≤ G_hi.card := by have := Submodule.finrank_le (LinearMap.range projHi); rw [Module.finrank_pi_fintype] at this; simpa [d] using this
    exact le_trans h1 hG_card
  let bRange := Module.finBasis (ZMod 2) (LinearMap.range projHi); choose αBasis hαBasis using fun i : Fin d => (LinearMap.mem_range.mp (bRange i).2)
  let evalBasis : W₁ →ₗ[ZMod 2] (Fin s × Fin d → ZMod 2) :=
    { toFun := fun z p => ΦL p.1 (αBasis p.2) z
      map_add' := fun x y => funext fun p => map_add _ x y
      map_smul' := fun c x => funext fun p => map_smul _ c x }
  let W₂ : Submodule (ZMod 2) (Fin N → ZMod 2) := (LinearMap.ker evalBasis).map W₁.subtype; have hW₂_le : W₂ ≤ W₁ := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hW₂_codim : finrank (ZMod 2) W₁ - finrank (ZMod 2) W₂ ≤ t ^ 2 := by
    rw [Submodule.finrank_map_subtype_eq W₁ (LinearMap.ker evalBasis)]; have hrn := LinearMap.finrank_range_add_finrank_ker evalBasis
    have hrg : finrank (ZMod 2) (LinearMap.range evalBasis) ≤ s * d := by have := Submodule.finrank_le (LinearMap.range evalBasis); rw [Module.finrank_pi_fintype] at this; simpa using this
    have hsd : s * d ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs_le hd_le
    omega
  have hLK_W₂ : ∀ (α : Kdeg3) (r : Fin s) (x : W₂), LK α r ⟨x.1, hW₂_le x.2⟩ = 0 := fun α r x => by
    rcases x.2 with ⟨z, hz, hzx⟩; rw [show (⟨x.1, hW₂_le x.2⟩ : W₁) = z from Subtype.ext hzx.symm]; let y : LinearMap.range projHi := ⟨projHi α, ⟨α, rfl⟩⟩; let c : Fin d → ZMod 2 := bRange.repr y
    have hy_eq : projHi α = ∑ i : Fin d, c i • projHi (αBasis i) := by
      have h1 := congrArg Subtype.val (bRange.sum_repr y).symm; simp only [y, Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
      rw [h1]; exact Finset.sum_congr rfl fun i _ => by rw [hαBasis i]
    have hker_diff : α + ∑ i : Fin d, c i • αBasis i ∈ LinearMap.ker projHi := by
      change projHi (α + ∑ i, c i • αBasis i) = 0; rw [map_add, map_sum]; simp_rw [map_smul]; rw [← hy_eq]; exact funext fun g => zmod2_add_self _
    have hΦ_diff : ΦL r (α + ∑ i : Fin d, c i • αBasis i) = 0 := hker_le r hker_diff; rw [map_add, map_sum] at hΦ_diff; simp_rw [map_smul] at hΦ_diff
    have hev := LinearMap.congr_fun hΦ_diff z; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hev
    have hzero : ∀ i : Fin d, ΦL r (αBasis i) z = 0 := fun i => congrFun hz (r, i); simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero] at hev; exact hev
  refine ⟨W₂, hW₂_le, hW₂_codim, ?_⟩
  intro idx; induction idx using Nat.strong_induction_on with
  | ind idx ih =>
      intro hidx c₀ α hα_supp hα_deg3
      have hα_mem : α ∈ Kdeg3 := by
        rw [show α ∈ Kdeg3 ↔ IsDegLe 3 (fun x : W₁ => ∑ j, α j * P.wireZ2 j x.1) from Iff.rfl,
            show (fun x : W₁ => ∑ j, α j * P.wireZ2 j x.1) = (fun _ => c₀) + fun x => c₀ + ∑ j, α j * P.wireZ2 j x.1 from
              funext fun x => by dsimp only [Pi.add_apply]; rw [← add_assoc, zmod2_add_self, zero_add]]
        exact isDegLe_add (isDegLe_const 3 c₀) hα_deg3
      let αK : Kdeg3 := ⟨α, hα_mem⟩; let Rlt : Finset (Fin s) := Finset.univ.filter fun r => N + (gIdx r).1 < idx
      have hpm_lt : ∀ r ∉ Rlt, ∀ x : W₁, ∑ j, α j * pmW j r x = 0 := fun r hr x => Finset.sum_eq_zero fun j _ => by
        by_cases hαj : α j = 0
        · rw [hαj, zero_mul]
        · have hjlt := hα_supp j hαj
          have hnot : ¬ N + (gIdx r).1 < idx := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩); rw [hpmW_supp j r (by omega)]; simp
      let eR : Fin Rlt.card ≃ Rlt := (Fintype.equivFinOfCardEq (by simp)).symm
      have hrk_R : ∀ c : Fin Rlt.card → ZMod 2, c ≠ 0 →
          2 * (D - 2) * Rlt.card + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ u, c u • (ωJ (eR u).1).bilin)) := fun c hc => by
        let cExt : Fin s → ZMod 2 := fun r => if h : r ∈ Rlt then c (eR.symm ⟨r, h⟩) else 0
        have hcExt : cExt ≠ 0 := fun h0 => hc (funext fun u => by have := congrFun h0 (eR u).1; simp [cExt, (eR u).2] at this; exact this)
        have hsum_eq : ∑ u, c u • (ωJ (eR u).1).bilin = ∑ r, cExt r • (ωJ r).bilin := by
          symm; calc ∑ r, cExt r • (ωJ r).bilin = ∑ r ∈ Rlt, cExt r • (ωJ r).bilin := by symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [cExt, hr]
            _ = ∑ r ∈ Rlt.attach, c (eR.symm r) • (ωJ r.1).bilin := by rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ => by simp [cExt, r.2]
            _ = _ := (Fintype.sum_equiv eR _ _ fun u => by simp).symm
        rw [hsum_eq]; have hRle : Rlt.card ≤ s := by have := Finset.card_le_univ Rlt; simpa using this
        have := hrk_W₁ cExt hcExt; have := Nat.mul_le_mul_left (2 * (D - 2)) hRle; omega
      have hsum_R : ∀ x : W₁, ∑ u : Fin Rlt.card, qJ (eR u).1 x * (∑ j, α j * pmW j (eR u).1 x) = ∑ r, qJ r x * (∑ j, α j * pmW j r x) := fun x => by
        symm; calc ∑ r, qJ r x * (∑ j, α j * pmW j r x) = ∑ r ∈ Rlt, qJ r x * (∑ j, α j * pmW j r x) := by symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by rw [hpm_lt r hr x, mul_zero]
          _ = ∑ r ∈ Rlt.attach, qJ r.1 x * (∑ j, α j * pmW j r.1 x) := (Finset.sum_attach _ _).symm
          _ = _ := (Fintype.sum_equiv eR _ _ fun _ => rfl).symm
      obtain ⟨LR, dR, hLR⟩ := downward_koszul_collapse_to_deg3 (fun u => qJ (eR u).1) (fun u => hqJ_deg _)
        (fun u => ωJ (eR u).1) (fun u => hωJ_eq _) hrk_R (D - 2) (le_refl _)
        (fun u x => ∑ j, α j * pmW j (eR u).1 x) (fun u => isDegLe_sum Finset.univ _ fun j _ => isDegLe_smul _ (hpmW_deg j _))
        (by rw [show (fun x : W₁ => ∑ u : Fin Rlt.card, qJ (eR u).1 x * (∑ j, α j * pmW j (eR u).1 x)) =
              fun x : W₁ => ∑ r, (LK αK r x + dK αK r) * qJ r x from funext fun x => by rw [hsum_R x, hLK αK x]]
            exact isDegLe_sum Finset.univ _ fun r _ => isDegLe_mul (isDegLe_add (isDegLe_linear 1 (le_refl 1) (LK αK r)) (isDegLe_const 1 _)) (hqJ_deg r))
      let Lext : Fin s → W₁ →ₗ[ZMod 2] ZMod 2 := fun r => if h : r ∈ Rlt then LR (eR.symm ⟨r, h⟩) else 0; let dext : Fin s → ZMod 2 := fun r => if h : r ∈ Rlt then dR (eR.symm ⟨r, h⟩) else 0
      have hdK_eq : ∀ r, dext r = dK αK r := (hLK_uniq αK Lext dext fun x => by
        rw [← hsum_R x, hLR x]; symm
        calc ∑ r, (Lext r x + dext r) * qJ r x = ∑ r ∈ Rlt, (Lext r x + dext r) * qJ r x := by symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by simp [Lext, dext, hr]
          _ = ∑ r ∈ Rlt.attach, (LR (eR.symm r) x + dR (eR.symm r)) * qJ r.1 x := by rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun r _ => by simp [Lext, dext, r.2]
          _ = _ := (Fintype.sum_equiv eR _ _ fun u => by simp).symm).2
      have hq_elim : ∀ r : Rlt, ∃ (cq : ZMod 2) (βq : Fin (N + m) → ZMod 2), (∀ j, βq j ≠ 0 → j.1 < idx ∧ IsGoodWire P j) ∧
          ∀ x : W₂, qJ r.1 ⟨x.1, hW₂_le x.2⟩ = cq + ∑ j, βq j * P.wireZ2 j x.1 := fun r => by
        have hlt : N + (gIdx r.1).1 < idx := (Finset.mem_filter.mp r.2).2; let αq : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + (gIdx r.1).1 then boolToZ2 ((LqJ r.1).mask ⟨j.1, h⟩) else 0
        have hq_eq : ∀ x : W₁, qJ r.1 x = boolToZ2 (LqJ r.1).const + ∑ j, αq j * P.wireZ2 j x.1 := fun x => by
          rw [hqJ_aff r.1 x]; congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + (gIdx r.1).1), αq j * P.wireZ2 j x.1 := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αq, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αq, (Finset.mem_filter.mp hj).2])
        obtain ⟨cq, βq, hβs, hβeq⟩ := ih (N + (gIdx r.1).1) hlt (by omega) (boolToZ2 (LqJ r.1).const) αq
          (fun j hj => by by_contra hge; exact hj (by simp [αq, hge]))
          (by rw [show (fun x : W₁ => boolToZ2 (LqJ r.1).const + ∑ j, αq j * P.wireZ2 j x.1) = qJ r.1 from funext fun x => (hq_eq x).symm]
              exact isDegLe_mono (by omega : 2 ≤ 3) (hqJ_deg r.1))
        exact ⟨cq, βq, fun j hj => ⟨lt_trans (hβs j hj).1 hlt, (hβs j hj).2⟩, fun x => by rw [hq_eq ⟨x.1, hW₂_le x.2⟩, hβeq x]⟩
      choose cq βq hβq_s hβq_eq using hq_elim
      refine ⟨c₀ + (∑ j, α j * rcW j) + ∑ r : Rlt, dK αK r.1 * cq r,
        fun i => (∑ j, α j * rvW j i) + ∑ r : Rlt, dK αK r.1 * βq r i, ?_, ?_⟩
      · intro i hi
        have hne_or : (∑ j, α j * rvW j i) ≠ 0 ∨ (∑ r : Rlt, dK αK r.1 * βq r i) ≠ 0 := by
          by_contra h; push Not at h; exact hi (by dsimp only; rw [h.1, h.2, add_zero])
        rcases hne_or with h1 | h2
        · obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
          exact ⟨lt_of_le_of_lt (hrvW_supp j i (fun h => hj (by simp [h]))).1 (hα_supp j (fun h => hj (by simp [h]))), (hrvW_supp j i (fun h => hj (by simp [h]))).2⟩
        · obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2; exact hβq_s r i fun h => hr (by simp [h])
      · intro x
        have hstep1 : c₀ + ∑ j, α j * P.wireZ2 j x.1 = (c₀ + ∑ j, α j * rcW j) +
            (∑ i, (∑ j, α j * rvW j i) * P.wireZ2 i x.1) + ∑ r, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ := by
          calc c₀ + ∑ j, α j * P.wireZ2 j x.1
              = c₀ + ∑ j, α j * (rcW j + (∑ i, rvW j i * P.wireZ2 i x.1) + ∑ r, qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩) := by
                  congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hwireW j ⟨x.1, hW₂_le x.2⟩]
            _ = (c₀ + ∑ j, α j * rcW j) + (∑ i, (∑ j, α j * rvW j i) * P.wireZ2 i x.1) +
                ∑ r, qJ r ⟨x.1, hW₂_le x.2⟩ * ∑ j, α j * pmW j r ⟨x.1, hW₂_le x.2⟩ := by
                  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  rw [Finset.sum_comm (f := fun j i => α j * (rvW j i * P.wireZ2 i x.1)),
                      Finset.sum_comm (f := fun j r => α j * (qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩))]
                  simp_rw [show ∀ r, ∑ j, α j * (qJ r ⟨x.1, hW₂_le x.2⟩ * pmW j r ⟨x.1, hW₂_le x.2⟩) =
                    ∑ j, qJ r ⟨x.1, hW₂_le x.2⟩ * (α j * pmW j r ⟨x.1, hW₂_le x.2⟩) from fun r => Finset.sum_congr rfl fun j _ => by ring]; ring
            _ = _ := by congr 1; rw [hLK αK ⟨x.1, hW₂_le x.2⟩]; exact Finset.sum_congr rfl fun r _ => by rw [hLK_W₂ αK r x, zero_add]
        have hsumR : ∑ r, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ = ∑ r : Rlt, dK αK r.1 * (cq r + ∑ i, βq r i * P.wireZ2 i x.1) := by
          calc ∑ r, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ = ∑ r ∈ Rlt, dK αK r * qJ r ⟨x.1, hW₂_le x.2⟩ := by
                symm; exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by rw [← hdK_eq r]; simp [dext, hr]
            _ = ∑ r ∈ Rlt.attach, dK αK r.1 * qJ r.1 ⟨x.1, hW₂_le x.2⟩ := (Finset.sum_attach _ _).symm
            _ = _ := Finset.sum_congr rfl fun r _ => by rw [← hβq_eq r x]
        rw [hstep1, hsumR]; simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm (f := fun (r : Rlt) (i : Fin (N + m)) => dK αK r.1 * (βq r i * P.wireZ2 i x.1))]; ring

/-- **Master Constant-Degree-`D` Unstructured `(2, d - 2)` Collapse to Pure Degree-`≤ 3`:** -/
theorem unstructured_const_deg_D_collapse_to_deg3 {N m D t : ℕ} (hD : 4 ≤ D)
    (P : MCProgram N m) (h2D : IsDeg3OrUnstructured2DProgram D P) (hcnt : nonDeg3GateCount P ≤ t) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m), N - finrank (ZMod 2) W₂ ≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t ∧ (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2), IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  classical
  obtain ⟨R⟩ := unstructured_2D_wire_rep_on_W1 P h2D hcnt; obtain ⟨W₂, hW₂_le, hW₂_cod, hchron_elim⟩ := unstructured_2D_chron_elim_on_W2 hD P hcnt R; let W₁ := R.W₁; have hW₁_cod := R.hcod
  have hgate_rebuild : ∀ (g : ℕ) (hg : g < m), ∃ gate' : MCGate N g,
      (IsGoodDeg3Gate P ⟨g, hg⟩ →
        (∀ j : Fin (N + g), gate'.lhs.mask j = true → IsGoodWire P ⟨j.1, by omega⟩) ∧
        (∀ j : Fin (N + g), gate'.rhs.mask j = true → IsGoodWire P ⟨j.1, by omega⟩) ∧
        ∀ x : W₂, P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 gate'.lhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.lhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 gate'.rhs.const + ∑ j : Fin (N + g), boolToZ2 (gate'.rhs.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      (¬ IsGoodDeg3Gate P ⟨g, hg⟩ → gate' = ⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩) := fun g hg => by
    by_cases hgd : IsGoodDeg3Gate P ⟨g, hg⟩
    · have ⟨L₁, L₂, hgt, _, hu3, hv3⟩ := hgd
      have elimAff : ∀ (L : MCAffine (N + g)),
          IsDegLe 3 (fun x : Fin N → ZMod 2 => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) →
          ∃ L' : MCAffine (N + g), (∀ j : Fin (N + g), L'.mask j = true → IsGoodWire P ⟨j.1, by omega⟩) ∧
            ∀ x : W₂, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 =
              boolToZ2 L'.const + ∑ j : Fin (N + g), boolToZ2 (L'.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 := fun L hL3 => by
        let αL : Fin (N + m) → ZMod 2 := fun j => if h : j.1 < N + g then boolToZ2 (L.mask ⟨j.1, h⟩) else 0
        have hL_eq : ∀ x : Fin N → ZMod 2, boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x =
            boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x := fun x => by
          congr 1; symm
          calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), αL j * P.wireZ2 j x := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; simp [αL, hj]
            _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
                (fun j hj => by simp [αL, (Finset.mem_filter.mp hj).2])
        obtain ⟨c', β', hβs, hβeq⟩ := hchron_elim (N + g) (by omega) (boolToZ2 L.const) αL
          (fun j hj => by by_contra hge; exact hj (by simp [αL, hge]))
          (by rw [show (fun x : W₁ => boolToZ2 L.const + ∑ j, αL j * P.wireZ2 j x.1) =
              fun x : W₁ => boolToZ2 L.const + ∑ j : Fin (N + g), boolToZ2 (L.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1 from funext fun x => (hL_eq x.1).symm]
              exact isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) hL3)
        refine ⟨⟨z2ToBool c', fun j => z2ToBool (β' ⟨j.1, by omega⟩)⟩,
          fun j hj => (hβs ⟨j.1, by omega⟩ (fun h0 => by simp [h0, z2ToBool] at hj)).2, fun x => ?_⟩
        rw [hL_eq x.1, hβeq x, boolToZ2_z2ToBool]; congr 1
        calc _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + m) => j.1 < N + g), β' j * P.wireZ2 j x.1 := by
              symm; exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [show β' j = 0 by by_contra hne; exact hj (hβs j hne).1, zero_mul]
          _ = _ := Finset.sum_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.1, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩)
              (fun _ _ => by simp [boolToZ2_z2ToBool])
      obtain ⟨L₁', h1m, h1e⟩ := elimAff L₁ hu3; obtain ⟨L₂', h2m, h2e⟩ := elimAff L₂ hv3
      exact ⟨⟨L₁', L₂'⟩, fun _ => ⟨h1m, h2m, fun x => by rw [hgt x.1, h1e x, h2e x]⟩, fun h => absurd hgd h⟩
    · exact ⟨⟨⟨false, fun _ => false⟩, ⟨false, fun _ => false⟩⟩, fun h => absurd h hgd, fun _ => rfl⟩
  choose gates' hg_good hg_bad using hgate_rebuild; let P' : MCProgram N m := mkMCProgram m gates'
  have hP'_wires : ∀ (idx : ℕ) (hidx : idx < N + m) (x : W₂), (IsGoodWire P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = P.wireZ2 ⟨idx, hidx⟩ x.1) ∧
      (¬ IsGoodWire P ⟨idx, hidx⟩ → P'.wireZ2 ⟨idx, hidx⟩ x.1 = 0) := by
    intro idx; induction idx using Nat.strong_induction_on with
    | ind idx ih =>
        intro hidx x; by_cases hin : idx < N
        · exact ⟨fun _ => by rw [mcProgram_input_wire_eq P' ⟨idx, hin⟩ x.1, mcProgram_input_wire_eq P ⟨idx, hin⟩ x.1],
            fun h => absurd (by simp [IsGoodWire, hin]) h⟩
        · let g : ℕ := idx - N; have hg : g < m := by omega
          have hidx_eq : (⟨idx, hidx⟩ : Fin (N + m)) = ⟨N + g, by omega⟩ := Fin.ext (by dsimp only [g]; omega)
          rw [hidx_eq, show IsGoodWire P ⟨N + g, by omega⟩ ↔ IsGoodDeg3Gate P ⟨g, hg⟩ by simp [IsGoodWire]]
          constructor
          · intro hgd; obtain ⟨h1m, h2m, hgt⟩ := hg_good g hg hgd
            rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hgt x]; congr 1 <;> (congr 1; refine Finset.sum_congr rfl fun j _ => ?_)
            · cases hm : (gates' g hg).lhs.mask j; · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (h1m j hm)]
            · cases hm : (gates' g hg).rhs.mask j; · simp [boolToZ2]
              · rw [(ih j.1 (by omega) (by omega) x).1 (h2m j hm)]
          · intro hbad; rw [mkMCProgram_gate_wire_eq m gates' g hg x.1, hg_bad g hg hbad]; simp [boolToZ2]
  have hP'_eq0 : ∀ i, (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0) := fun i =>
    if h : IsGoodWire P i then Or.inl fun x => (hP'_wires i.1 i.isLt x).1 h else Or.inr fun x => (hP'_wires i.1 i.isLt x).2 h
  have hP'_deg3 : ∀ i, IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1) := fun i => by
    by_cases h : IsGoodWire P i
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun x => P.wireZ2 i x.1 from funext fun x => (hP'_wires i.1 i.isLt x).1 h]
      exact isDegLe_comp_add (fun x : W₂ => x.1) (fun _ _ => rfl) (isGoodWire_deg3 P i h)
    · rw [show (fun x : W₂ => P'.wireZ2 i x.1) = fun _ => 0 from funext fun x => (hP'_wires i.1 i.isLt x).2 h]
      exact isDegLe_const 3 0
  have hW₂_tot : N - finrank (ZMod 2) W₂ ≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t := by
    have h1 : finrank (ZMod 2) W₁ ≤ N := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  have hdim_le : degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 := by
    let res : ((⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) → ZMod 2) →ₗ[ZMod 2] (W₂ → ZMod 2) :=
      { toFun := fun f x => f ⟨x.1, trivial⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let qMap := Submodule.mapQ (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2) (degLeSubmodule W₂ 2) res
      (fun f hf => isDegLe_comp_add (fun x : W₂ => (⟨x.1, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)))) (fun _ _ => rfl) hf)
    have hle : Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) => (degLeSubmodule W₂ 2).mkQ (fun x : W₂ => P'.wireZ2 i x.1)) ≤
        Submodule.map qMap (Submodule.span (ZMod 2) (Set.range fun i : Fin (N + m) =>
          (degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) 2).mkQ (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1))) := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
      rcases hP'_eq0 i with heq | hzero
      · exact ⟨_, Submodule.subset_span ⟨i, rfl⟩, congrArg (degLeSubmodule W₂ 2).mkQ (funext fun x => (heq x).symm)⟩
      · dsimp only; rw [show (fun x : W₂ => P'.wireZ2 i x.1) = 0 from funext hzero, map_zero]; exact Submodule.zero_mem _
    exact le_trans (Submodule.finrank_mono hle) (Submodule.finrank_map_le qMap _)
  refine ⟨W₂, P', hW₂_tot, hP'_deg3, hP'_eq0, hdim_le, fun c₀ α h3 => ?_⟩
  obtain ⟨c', β, hβs, hβeq⟩ := hchron_elim (N + m) (le_refl _) c₀ α (fun j _ => j.isLt)
    (isDegLe_comp_add (fun x : W₁ => x.1) (fun _ _ => rfl) h3)
  exact ⟨c', β, fun x => by
    rw [hβeq x]; congr 1; exact Finset.sum_congr rfl fun j _ => by
      by_cases hβj : β j = 0; · simp [hβj]
      · rw [(hP'_wires j.1 j.isLt x).1 (hβs j hβj).2]⟩

/-- **`[FRONT B HEADLINE 1 — CONSTANT-DEGREE-D UNSTRUCTURED (2, d - 2) MM_n VIA degQuotDim 2]`:** -/
theorem track39_const_deg_D_unstructured_mm {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ := unstructured_const_deg_D_collapse_to_deg3 hD C.program h2D hcnt
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ := deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n + n * n - finrank (ZMod 2) W₂ ≤ degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n + n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_outputs_on_subspace_tensor_rank_le W₂ hW₂_tot G H fun i j => ?_
  have hout_eq : ∀ x : Fin (n * n + n * n) → ZMod 2,
      (((packMatPair n).symm x).1 * ((packMatPair n).symm x).2) i j =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    have h1 := boolToZ2_f2MM_packMatPair ((packMatPair n).symm x).1 ((packMatPair n).symm x).2 i j; rw [LinearEquiv.apply_symm_apply] at h1; rw [← h1, ← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]
    change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _; simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MM_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => (((packMatPair n).symm z.1).1 * ((packMatPair n).symm z.1).2) i j) = (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
      funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) := Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- **`[FRONT B HEADLINE 2 — CONSTANT-DEGREE-D UNSTRUCTURED (2, d - 2) MATRIX SQUARING AT SHARP 5/4 n²]`:** -/
theorem track39_const_deg_D_unstructured_matsq_quarter_nsq {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize := by
  obtain ⟨W₁, P', hW₁_codim, hP'_deg3, _, hP'_dim, helim⟩ := unstructured_const_deg_D_collapse_to_deg3 hD C.program h2D hcnt
  obtain ⟨W₂, hW₂_le, hW₂_codim, G, H, hspan⟩ := deg3_non_erasure_one_cut_peeling P' (degQuotDimOn P' 2 W₁) W₁ rfl hP'_deg3
  have hW₂_tot : n * n - finrank (ZMod 2) W₂ ≤ degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t) := by
    have h1 : finrank (ZMod 2) W₁ ≤ n * n := by have := Submodule.finrank_le W₁; rwa [Module.finrank_fin_fun] at this
    have h2 : finrank (ZMod 2) W₂ ≤ finrank (ZMod 2) W₁ := Submodule.finrank_mono hW₂_le; omega
  refine separable_polarForm_matsq_outputs_tensor_rank_le W₂ hW₂_tot G H (fun i j => ?_)
    (fun U hU => offdiag_diagonal_extraction_beyond_nsq U hU)
  have hout_eq : ∀ x : Fin (n * n) → ZMod 2,
      boolToZ2 (f2MatSq n (fun k => z2ToBool (x k)) (matIdx i j)) =
        boolToZ2 (C.outputs (matIdx i j)).const +
          ∑ w : Fin (n * n + C.mcSize), boolToZ2 ((C.outputs (matIdx i j)).mask w) * C.program.wireZ2 w x := fun x => by
    rw [← congrFun (hcomp (fun k => z2ToBool (x k))) (matIdx i j)]; change boolToZ2 ((C.outputs (matIdx i j)).eval (C.program.allWires (fun k => z2ToBool (x k)))) = _
    simp only [MCAffine.eval, boolToZ2_z2ToBool, MCAffine.evalZ2, MCProgram.wireZ2]
  obtain ⟨c', β, hβ_W₁⟩ := helim _ _ (f2MatSq_output_isDegLe3 C hcomp i j); choose wcoeff hwcoeff using hspan
  refine ⟨fun r => ∑ w, β w * wcoeff w r, fun x y => ?_⟩
  rw [show (fun z : W₂ => boolToZ2 (f2MatSq n (fun k => z2ToBool (z.1 k)) (matIdx i j))) = (fun _ : W₂ => c') + (fun z : W₂ => ∑ w, β w * P'.wireZ2 w z.1) from
      funext fun z => by rw [hout_eq z.1]; exact hβ_W₁ ⟨z.1, hW₂_le z.2⟩,
      polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
  calc ∑ w, polarForm (fun z : W₂ => β w * P'.wireZ2 w z.1) x y
      = ∑ w, β w * ∑ r : Fin (3150 * C.mcSize), wcoeff w r * (G r x * H r y) := Finset.sum_congr rfl fun w _ => by rw [polarForm_smul_fn, hwcoeff w x y]
    _ = _ := by simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

end FrontBConstDegDPeeling

/-! ============================================================================
    SECTION 4 (FRONT C): CUBIC × CUBIC DEGREE-6 RIGIDITY (`Λ³ ∧ Λ³ → Λ⁶`),
    UNIVERSAL `4 ≤ N ≤ 9` IMPOSSIBILITY WALL, `AG(2, 3)` 4-DIM CARTAN SUBSPACE,
    CONTRACTION-RANK RIGIDITY AT `22`, AND INFINITE GALOIS `tr(det)` FAMILY
    ============================================================================ -/

section FrontCCubicWedgeCubic

/-- **Exact `(3, 3)` Cubic × Cubic Degree-6 Boolean Derivative Bridge:** -/
theorem f2DerivIter_six_cubic_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : E → ZMod 2} (hf : IsDegLe 3 f) (hg : IsDegLe 3 g) (dirs : Fin 6 → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x = wedgeAlt (topFormOn 3 f hf) (topFormOn 3 g hg) dirs :=
  f2DerivIter_mul_eq_wedgeAlt (p := 3) (q := 3) hf hg dirs x

/-- Left exterior multiplication `u ↦ τ ∧ u` from `Λ³(E)` to `Λ⁶(E)`. -/
def wedgeLeftAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 3) : AltFormOn E 3 →ₗ[ZMod 2] AltFormOn E 6 where
  toFun u := wedgeAlt τ u
  map_add' u₁ u₂ := wedgeAlt_add_right τ u₁ u₂
  map_smul' c u := wedgeAlt_smul_right c τ u

private lemma alt3_add_0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (v₁ v₂ x y : E) :
    τ ![v₁ + v₂, x, y] = τ ![v₁, x, y] + τ ![v₂, x, y] := by
  have h := τ.map_update_add ![v₁, x, y] 0 v₁ v₂
  have h1 : Function.update ![v₁, x, y] 0 (v₁ + v₂) = ![v₁ + v₂, x, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![v₁, x, y] 0 v₁ = ![v₁, x, y] := by ext i; fin_cases i <;> rfl
  have h3 : Function.update ![v₁, x, y] 0 v₂ = ![v₂, x, y] := by ext i; fin_cases i <;> rfl
  rw [h1, h2, h3] at h; exact h

private lemma alt3_zero_0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (x y : E) :
    τ ![0, x, y] = 0 := by
  have h := τ.map_update_smul ![0, x, y] 0 0 0
  have h1 : Function.update ![0, x, y] 0 ((0 : ZMod 2) • (0 : E)) = ![0, x, y] := by ext i; fin_cases i <;> simp
  have h2 : Function.update ![0, x, y] 0 0 = ![0, x, y] := by ext i; fin_cases i <;> simp
  rw [h1, h2, zero_smul] at h; exact h

/-- Interior contraction `ι_v τ : Alt2FormOn E` (`(x, y) ↦ τ(v, x, y)`) of a 3-form `τ`. -/
def contractAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (v : E) : Alt2FormOn E where
  bilin :=
    { toFun := fun x =>
        { toFun := fun y => τ ![v, x, y]
          map_add' := fun y₁ y₂ => by
            have h := τ.map_update_add ![v, x, y₁] 2 y₁ y₂
            have h1 : Function.update ![v, x, y₁] 2 (y₁ + y₂) = ![v, x, y₁ + y₂] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![v, x, y₁] 2 y₁ = ![v, x, y₁] := by ext i; fin_cases i <;> rfl
            have h3 : Function.update ![v, x, y₁] 2 y₂ = ![v, x, y₂] := by ext i; fin_cases i <;> rfl
            rw [h1, h2, h3] at h; exact h
          map_smul' := fun c y => by
            have h := τ.map_update_smul ![v, x, y] 2 c y
            have h1 : Function.update ![v, x, y] 2 (c • y) = ![v, x, c • y] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![v, x, y] 2 y = ![v, x, y] := by ext i; fin_cases i <;> rfl
            rw [h1, h2] at h; exact h }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        have h := τ.map_update_add ![v, x₁, y] 1 x₁ x₂
        have h1 : Function.update ![v, x₁, y] 1 (x₁ + x₂) = ![v, x₁ + x₂, y] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![v, x₁, y] 1 x₁ = ![v, x₁, y] := by ext i; fin_cases i <;> rfl
        have h3 : Function.update ![v, x₁, y] 1 x₂ = ![v, x₂, y] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h3] at h; exact h
      map_smul' := fun c x => LinearMap.ext fun y => by
        have h := τ.map_update_smul ![v, x, y] 1 c x
        have h1 : Function.update ![v, x, y] 1 (c • x) = ![v, c • x, y] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![v, x, y] 1 x = ![v, x, y] := by ext i; fin_cases i <;> rfl
        rw [h1, h2] at h; exact h }
  alt := fun x => τ.map_eq_zero_of_eq ![v, x, x] (i := (1 : Fin 3)) (j := (2 : Fin 3)) rfl (by decide)

lemma wedgeAlt_self_three {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) : wedgeAlt τ τ = 0 := by
  let e : E ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) E) → ZMod 2) := (Module.finBasis (ZMod 2) E).equivFun; let τF := τ.compLinearMap e.symm.toLinearMap
  have h0 : wedgeAlt τF τF = 0 := by
    have hE : toExtAlg (wedgeAlt τF τF) = 0 := by rw [toExtAlg_wedgeAlt]; exact ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog τF)
    rw [← ofExtAlg_toExtAlg (wedgeAlt τF τF), hE]; ext v; simp [ofExtAlg]
  ext v; have h1 := congrArg (fun f : AltFormOn E 6 => f v) (wedgeAlt_compLinearMap e.toLinearMap τF τF)
  have hτF : τF.compLinearMap e.toLinearMap = τ := by ext w; simp [τF]
  rw [hτF, h0] at h1; simpa using h1.symm

/-- **FRONT C WALL — Universal `4 ≤ N ≤ 9` Impossibility Wall (`dim ker(τ ∧ ·) ≥ 2`):**
For EVERY `4 ≤ N ≤ 9` and EVERY nonzero 3-form `τ ∈ Λ³(𝔽₂^N)`, `ker(τ ∧ · : Λ³ → Λ⁶)` has dimension `≥ 2`
(combinatorial `C(N,3) - C(N,6) ≥ 2` for `4 ≤ N ≤ 8`; alternating 9-form pairing parity on `𝔽₂^9` for `N = 9`)!
(Note: at `N = 3`, `dim Λ³(𝔽₂^3) = 1` so `ker = Λ³` has dim `1` trivially; for `N ≤ 2`, `Λ³ = 0`.) -/
theorem cubic_wedge_cubic_wall_4_to_9 {N : ℕ} (hN4 : 4 ≤ N) (hN9 : N ≤ 9)
    (τ : AltFormOn (Fin N → ZMod 2) 3) (hτ : τ ≠ 0) :
    2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) := by
  have : FiniteDimensional (ZMod 2) (AltFormOn (Fin N → ZMod 2) 3) := finiteDimensional_altFormOn 3; have : FiniteDimensional (ZMod 2) (AltFormOn (Fin N → ZMod 2) 6) := finiteDimensional_altFormOn 6
  have hdim3 : finrank (ZMod 2) (AltFormOn (Fin N → ZMod 2) 3) = Nat.choose N 3 := by rw [finrank_altFormOn, Module.finrank_fin_fun]
  have hdim6 : finrank (ZMod 2) (AltFormOn (Fin N → ZMod 2) 6) = Nat.choose N 6 := by rw [finrank_altFormOn, Module.finrank_fin_fun]
  by_cases h9 : N = 9
  · subst h9
    let B : AltFormOn (Fin 9 → ZMod 2) 3 →ₗ[ZMod 2] AltFormOn (Fin 9 → ZMod 2) 3 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun u =>
          { toFun := fun v => (toExtAlg τ * toExtAlg u * toExtAlg v).coeff Finset.univ
            map_add' := fun v₁ v₂ => by rw [toExtAlg_add, mul_add]; rfl
            map_smul' := fun c v => by rw [toExtAlg_smul, ExtAlg.mul_smul_comm']; rfl }
        map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
          change (toExtAlg τ * toExtAlg (u₁ + u₂) * toExtAlg v).coeff Finset.univ = (toExtAlg τ * toExtAlg u₁ * toExtAlg v).coeff Finset.univ + (toExtAlg τ * toExtAlg u₂ * toExtAlg v).coeff Finset.univ
          rw [toExtAlg_add, mul_add, ExtAlg.add_mul']; rfl
        map_smul' := fun c u => LinearMap.ext fun v => by
          change (toExtAlg τ * toExtAlg (c • u) * toExtAlg v).coeff Finset.univ = c * (toExtAlg τ * toExtAlg u * toExtAlg v).coeff Finset.univ
          rw [toExtAlg_smul, ExtAlg.mul_smul_comm', ExtAlg.smul_mul_assoc']; rfl }
    have hBalt : ∀ u, B u u = 0 := fun u => by
      change (toExtAlg τ * toExtAlg u * toExtAlg u).coeff Finset.univ = 0; rw [ExtAlg.mul_assoc', ExtAlg.mul_self_of_isHomog_pos (by omega) (toExtAlg_isHomog u), mul_zero]; rfl
    have hker_eq : LinearMap.ker B = LinearMap.ker (wedgeLeftAlt3 τ) := by
      ext u; simp only [LinearMap.mem_ker, wedgeLeftAlt3, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hBu
        have hExt0 : toExtAlg (wedgeAlt τ u) = 0 := by
          ext S; by_cases hSc : S.card = 6
          · let v : AltFormOn (Fin 9 → ZMod 2) 3 := ofExtAlg 3 (ExtAlg.basisElem Sᶜ)
            have hScc : Sᶜ.card = 3 := by have := Finset.card_compl S; simp at this; omega
            have hv : toExtAlg v = ExtAlg.basisElem Sᶜ := toExtAlg_ofExtAlg (by rw [← hScc]; exact ExtAlg.isHomog_basisElem Sᶜ)
            have h0 : (toExtAlg τ * toExtAlg u * ExtAlg.basisElem Sᶜ).coeff Finset.univ = 0 := by rw [← hv]; exact LinearMap.congr_fun hBu v
            have hsdiff : Finset.univ \ Sᶜ = S := by ext i; simp
            rw [toExtAlg_wedgeAlt]
            have hcoeff : (toExtAlg τ * toExtAlg u * ExtAlg.basisElem Sᶜ).coeff Finset.univ = (toExtAlg τ * toExtAlg u).coeff S := by rw [ExtAlg.mul_comm', ExtAlg.basisElem_mul_coeff]; simp [hsdiff]
            rwa [hcoeff] at h0
          · by_contra hne; exact hSc (toExtAlg_isHomog (wedgeAlt τ u) S hne)
        rw [← ofExtAlg_toExtAlg (wedgeAlt τ u), hExt0]; ext v; simp [ofExtAlg]
      · intro h0; ext v; change (toExtAlg τ * toExtAlg u * toExtAlg v).coeff Finset.univ = 0
        rw [← toExtAlg_wedgeAlt, h0, show toExtAlg (0 : AltFormOn (Fin 9 → ZMod 2) 6) = 0 from by ext U; simp [toExtAlg], zero_mul]; rfl
    have h84 : Nat.choose 9 3 = 84 := by decide
    have heven_rg : Even (finrank (ZMod 2) (LinearMap.range B)) := even_finrank_range_alternating 84 (by rw [hdim3, h84]) B hBalt
    have hrn := LinearMap.finrank_range_add_finrank_ker B; rw [hdim3, h84, hker_eq] at hrn
    have hpos : 0 < finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨(⟨τ, wedgeAlt_self_three τ⟩ : LinearMap.ker (wedgeLeftAlt3 τ)), fun h => hτ (congrArg Subtype.val h)⟩
    rcases heven_rg with ⟨k, hk⟩; omega
  · have hrn := LinearMap.finrank_range_add_finrank_ker (wedgeLeftAlt3 τ)
    have hrg : finrank (ZMod 2) (LinearMap.range (wedgeLeftAlt3 τ)) ≤ Nat.choose N 6 := le_trans (Submodule.finrank_le _) (le_of_eq hdim6)
    have hN8 : N ≤ 8 := by omega
    clear hN9 h9
    have hgap : Nat.choose N 6 + 2 ≤ Nat.choose N 3 := by interval_cases N <;> decide
    omega

private def ag23Lines : Fin 4 → Fin 3 → Finset (Fin 9) := ![![{0, 1, 2}, {3, 4, 5}, {6, 7, 8}], ![{0, 3, 6}, {1, 4, 7}, {2, 5, 8}], ![{0, 4, 8}, {1, 5, 6}, {2, 3, 7}], ![{0, 5, 7}, {1, 3, 8}, {2, 4, 6}]]

/-- **FRONT C EXPLICIT WITNESS — 4-Dimensional `AG(2, 3)` Cartan Isotropic Subspace in `Λ³(𝔽₂^9)`:** -/
theorem ag23_cartan_isotropic_4dim_f2_9 :
    ∃ τ : Fin 4 → AltFormOn (Fin 9 → ZMod 2) 3,
      LinearIndependent (ZMod 2) τ ∧ ∀ a b : Fin 4, wedgeAlt (τ a) (τ b) = 0 := by
  have hcard : ∀ a r, (ag23Lines a r).card = 3 := by decide
  have hhom : ∀ a, ExtAlg.IsHomog 3 (∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r)) := fun a =>
    ExtAlg.isHomog_sum Finset.univ _ fun r _ => by rw [← hcard a r]; exact ExtAlg.isHomog_basisElem (ag23Lines a r)
  let τ : Fin 4 → AltFormOn (Fin 9 → ZMod 2) 3 := fun a => ofExtAlg 3 (∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r))
  have hto : ∀ a, toExtAlg (τ a) = ∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r) := fun a => toExtAlg_ofExtAlg (hhom a)
  have hsum_id : ∀ a b : Fin 4, (∑ r : Fin 3, (ExtAlg.basisElem (ag23Lines a r)).coeff (ag23Lines b 0)) = if a = b then 1 else 0 := by decide
  have hnd : ∀ a b : Fin 4, a ≠ b → ∀ r₁ r₂ : Fin 3, ¬ Disjoint (ag23Lines a r₁) (ag23Lines b r₂) := by decide
  refine ⟨τ, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc b
    have hcoeff := congrArg (fun f : AltFormOn (Fin 9 → ZMod 2) 3 => (toExtAlg f).coeff (ag23Lines b 0)) hc
    rw [toExtAlg_sum, ExtAlg.coeff_sum, show (toExtAlg (0 : AltFormOn (Fin 9 → ZMod 2) 3)).coeff (ag23Lines b 0) = 0 from by simp [toExtAlg]] at hcoeff
    have hdiag : ∀ a : Fin 4, (toExtAlg (c a • τ a)).coeff (ag23Lines b 0) = if a = b then c a else 0 := fun a => by
      rw [toExtAlg_smul, hto a]; change c a * (∑ r : Fin 3, ExtAlg.basisElem (ag23Lines a r)).coeff (ag23Lines b 0) = _; rw [ExtAlg.coeff_sum, hsum_id a b]; split_ifs <;> simp
    simp_rw [hdiag] at hcoeff; simpa using hcoeff
  · intro a b
    have hExt : toExtAlg (wedgeAlt (τ a) (τ b)) = 0 := by
      rw [toExtAlg_wedgeAlt, hto a, hto b]
      by_cases hab : a = b
      · subst hab; exact ExtAlg.mul_self_of_isHomog_pos (by omega) (hhom a)
      · rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun r₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun r₂ _ => ?_; rw [ExtAlg.basisElem_mul_basisElem]; simp [hnd a b hab r₁ r₂]
    rw [← ofExtAlg_toExtAlg (wedgeAlt (τ a) (τ b)), hExt]; ext v; simp [ofExtAlg]

private lemma orderEmbOfFin_eq_of_strictMono {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k)
    (f : Fin k → Fin n) (hf : StrictMono f) (hmem : ∀ i, f i ∈ S) (i : Fin k) :
    S.orderEmbOfFin hS i = f i :=
  congrArg (fun φ : Fin k ↪o Fin n => φ i)
    (Finset.orderEmbOfFin_unique' hS (f := OrderEmbedding.ofStrictMono f hf) hmem).symm

private lemma sm1 {n : ℕ} (a : Fin n) : StrictMono ![a] :=
  fun i j h => by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)

private lemma sm2 {n : ℕ} {a b : Fin n} (h : a < b) : StrictMono ![a, b] :=
  fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h

private lemma sm3 {n : ℕ} {a b c : Fin n} (h1 : a < b) (h2 : b < c) : StrictMono ![a, b, c] :=
  fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h1 | exact h2 | exact lt_trans h1 h2

private lemma alt3_cons_insert0 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (v : E) (w : Fin 5 → E) (T : Finset (Fin 5)) (hT : T.card = 2)
    (hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3) (A : AltFormOn E 3) :
    A (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w ((insert 0 (T.map (Fin.succEmb 5))).orderEmbOfFin hI a)) =
      (alt2ToAltForm (contractAlt3 A v)) (fun a : Fin 2 => w (T.orderEmbOfFin hT a)) := by
  let fEmb : Fin 3 → Fin 6 := Fin.cons 0 (Fin.succ ∘ T.orderEmbOfFin hT)
  have hfMono : StrictMono fEmb := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact Fin.succ_pos _
            | exact Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hT).strictMono (by decide))
  have hmem : ∀ r : Fin 3, fEmb r ∈ insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := fun r => by
    refine Fin.cases (Finset.mem_insert_self _ _) (fun r' => Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨_, T.orderEmbOfFin_mem hT r', rfl⟩)) r
  have hfun : (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w ((insert 0 (T.map (Fin.succEmb 5))).orderEmbOfFin hI a)) =
      ![v, w (T.orderEmbOfFin hT 0), w (T.orderEmbOfFin hT 1)] := by
    funext a; rw [orderEmbOfFin_eq_of_strictMono hI fEmb hfMono hmem a]; fin_cases a <;> rfl
  rw [hfun]; rfl

private lemma alt3_cons_mapSucc {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (v : E) (w : Fin 5 → E) (U : Finset (Fin 5)) (hU : U.card = 3)
    (hM : (U.map (Fin.succEmb 5)).card = 3) (A : AltFormOn E 3) :
    A (fun a : Fin 3 => Fin.cons (α := fun _ => E) v w ((U.map (Fin.succEmb 5)).orderEmbOfFin hM a)) =
      A (fun a : Fin 3 => w (U.orderEmbOfFin hU a)) := by
  have hfMono : StrictMono (Fin.succ ∘ U.orderEmbOfFin hU) := fun _ _ h => Fin.succ_lt_succ_iff.mpr ((U.orderEmbOfFin hU).strictMono h)
  have hmem : ∀ r : Fin 3, (Fin.succ ∘ U.orderEmbOfFin hU) r ∈ U.map (Fin.succEmb 5) := fun r => Finset.mem_map.mpr ⟨_, U.orderEmbOfFin_mem hU r, rfl⟩
  exact congrArg A (funext fun a => by rw [orderEmbOfFin_eq_of_strictMono hM _ hfMono hmem a]; rfl)

private lemma orderEmbOfFin_congr {n k : ℕ} {S T : Finset (Fin n)} (hEq : S = T) (hS : S.card = k) (hT : T.card = k) (a : Fin k) :
    S.orderEmbOfFin hS a = T.orderEmbOfFin hT a := by subst hEq; rfl

private lemma fin5_insert0_compl (T : Finset (Fin 5)) :
    (insert (0 : Fin 6) (T.map (Fin.succEmb 5)))ᶜ = Tᶜ.map (Fin.succEmb 5) := by
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl; ext i; refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Finset.mem_compl, Finset.mem_insert, true_or, not_true_eq_false, Finset.mem_map, hse, Fin.succ_ne_zero, and_false, exists_false]
  · simp only [Finset.mem_compl, Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right]

private lemma fin5_mapSucc_compl (T : Finset (Fin 5)) :
    (Tᶜ.map (Fin.succEmb 5))ᶜ = insert (0 : Fin 6) (T.map (Fin.succEmb 5)) := by
  rw [← fin5_insert0_compl T, compl_compl]

private lemma sum_wedge33_in {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (v : E) (w : Fin 5 → E) :
    (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      if h : T.card = 2 then
        (alt2ToAltForm (contractAlt3 τ v)) (fun a => w (T.orderEmbOfFin h a)) *
        u (fun b => w (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) b))
      else 0) =
    ∑ S ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun S => (0 : Fin 6) ∈ S),
      if h : S.card = 3 then
        τ (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
        u (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
      else 0 := by
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl
  have hnotmem : ∀ T : Finset (Fin 5), (0 : Fin 6) ∉ T.map (Fin.succEmb 5) := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  refine Finset.sum_bij (fun T _ => insert (0 : Fin 6) (T.map (Fin.succEmb 5)))
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, (Finset.mem_powersetCard.mp hT).2]⟩, Finset.mem_insert_self _ _⟩)
    (fun T₁ _ T₂ _ hEq => by
      ext j; have := congrArg (fun S => j.succ ∈ S) hEq; simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right] at this
      exact eq_iff_iff.mp this)
    (fun S hS => by
      let T := Finset.univ.filter fun j : Fin 5 => j.succ ∈ S
      have hST : insert (0 : Fin 6) (T.map (Fin.succEmb 5)) = S := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Finset.mem_insert, true_or, true_iff]; exact (Finset.mem_filter.mp hS).2
        · simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, T, Finset.mem_filter, Finset.mem_univ, true_and]
      have hTc : T.card = 2 := by have := congrArg Finset.card hST; rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at this; omega
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
    (fun T hT => by
      have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2
      have hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3 := by rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, hTc]
      have hTcc : Tᶜ.card = 3 := card_compl_of_card_eq (p := 2) (q := 3) hTc
      have hM : (Tᶜ.map (Fin.succEmb 5)).card = 3 := by rw [Finset.card_map, hTcc]
      simp only [hTc, hI, ↓reduceDIte]; rw [alt3_cons_insert0 v w T hTc hI τ]; congr 1; rw [← alt3_cons_mapSucc v w Tᶜ hTcc hM u]
      exact congrArg u (funext fun a => congrArg (Fin.cons (α := fun _ => E) v w)
        (orderEmbOfFin_congr (fin5_insert0_compl T).symm hM (card_compl_of_card_eq (p := 3) (q := 3) hI) a)))

private lemma sum_wedge33_out {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (v : E) (w : Fin 5 → E) :
    (∑ T ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2,
      if h : T.card = 2 then
        (alt2ToAltForm (contractAlt3 u v)) (fun a => w (T.orderEmbOfFin h a)) *
        τ (fun b => w (Tᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) b))
      else 0) =
    ∑ S ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun S => (0 : Fin 6) ∉ S),
      if h : S.card = 3 then
        τ (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
        u (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
      else 0 := by
  have hse : ∀ a : Fin 5, Fin.succEmb 5 a = a.succ := fun _ => rfl
  have hnotmem : ∀ T : Finset (Fin 5), (0 : Fin 6) ∉ T.map (Fin.succEmb 5) := fun T h => by
    rcases Finset.mem_map.mp h with ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
  refine Finset.sum_bij (fun T _ => Tᶜ.map (Fin.succEmb 5))
    (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_map]; exact card_compl_of_card_eq (p := 2) (q := 3) (Finset.mem_powersetCard.mp hT).2⟩, hnotmem Tᶜ⟩)
    (fun T₁ _ T₂ _ hEq => by
      ext j; have := congrArg (fun S => j.succ ∈ S) hEq; simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, Finset.mem_compl] at this
      exact not_iff_not.mp (eq_iff_iff.mp this))
    (fun S hS => by
      let T := Finset.univ.filter fun j : Fin 5 => j.succ ∉ S
      have hST : Tᶜ.map (Fin.succEmb 5) = S := by
        ext i; refine Fin.cases ?_ (fun j => ?_) i
        · exact iff_of_false (hnotmem Tᶜ) (Finset.mem_filter.mp hS).2
        · simp only [Finset.mem_map, hse, Fin.succ_inj, exists_eq_right, Finset.mem_compl, T, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      have hTc : T.card = 2 := by
        have h1 := congrArg Finset.card hST; rw [Finset.card_map, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at h1; have h2 := Finset.card_compl T; rw [Fintype.card_fin] at h2; omega
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hST⟩)
    (fun T hT => by
      have hTc : T.card = 2 := (Finset.mem_powersetCard.mp hT).2; have hTcc : Tᶜ.card = 3 := card_compl_of_card_eq (p := 2) (q := 3) hTc
      have hM : (Tᶜ.map (Fin.succEmb 5)).card = 3 := by rw [Finset.card_map, hTcc]
      have hI : (insert (0 : Fin 6) (T.map (Fin.succEmb 5))).card = 3 := by rw [Finset.card_insert_of_notMem (hnotmem T), Finset.card_map, hTc]
      simp only [hTc, hM, ↓reduceDIte]; rw [mul_comm, alt3_cons_mapSucc v w Tᶜ hTcc hM τ]; congr 1; rw [← alt3_cons_insert0 v w T hTc hI u]
      exact congrArg u (funext fun a => congrArg (Fin.cons (α := fun _ => E) v w)
        (orderEmbOfFin_congr (fin5_mapSucc_compl T).symm hI (card_compl_of_card_eq (p := 3) (q := 3) hM) a)))

/-- Interior contraction identity for `(3, 3)` syzygies: `τ ∧ u = 0 ⇒ (ι_v τ) ∧ u + (ι_v u) ∧ τ = 0`. -/
lemma contractAlt3_wedge33_eq_zero {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ u : AltFormOn E 3) (h0 : wedgeAlt τ u = 0) (v : E) :
    wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u + wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ = 0 := by
  ext w; have hev : wedgeAlt τ u (Fin.cons (α := fun _ => E) v w) = 0 := congrArg (fun f : AltFormOn E 6 => f (Fin.cons (α := fun _ => E) v w)) h0
  rw [wedgeAlt_apply] at hev; let P6 := (Finset.univ : Finset (Fin 6)).powersetCard 3; let P5 := (Finset.univ : Finset (Fin 5)).powersetCard 2
  let t6 : Finset (Fin 6) → ZMod 2 := fun S =>
    if h : S.card = 3 then
      τ (fun a => Fin.cons (α := fun _ => E) v w (S.orderEmbOfFin h a)) *
      u (fun b => Fin.cons (α := fun _ => E) v w (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 3) (q := 3) h) b))
    else 0
  have h6 : ∑ S ∈ P6, t6 S = 0 := by
    rw [← hev, ← Finset.sum_attach P6 t6]
    exact Finset.sum_congr rfl fun S _ => by simp only [t6, (Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte]
  have h5a : wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u w =
      ∑ S ∈ P6.filter (fun S => (0 : Fin 6) ∈ S), t6 S := by
    rw [← sum_wedge33_in τ u v w, wedgeAlt_apply, ← Finset.sum_attach P5]
    exact Finset.sum_congr rfl fun T _ => by simp only [(Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
  have h5b : wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ w =
      ∑ S ∈ P6.filter (fun S => (0 : Fin 6) ∉ S), t6 S := by
    rw [← sum_wedge33_out τ u v w, wedgeAlt_apply, ← Finset.sum_attach P5]
    exact Finset.sum_congr rfl fun T _ => by simp only [(Finset.mem_powersetCard.mp T.2).2, ↓reduceDIte]
  have hsplit : P6 = P6.filter (fun S => (0 : Fin 6) ∈ S) ∪ P6.filter (fun S => (0 : Fin 6) ∉ S) := by ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (P6.filter fun S => (0 : Fin 6) ∈ S) (P6.filter fun S => (0 : Fin 6) ∉ S) := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  change wedgeAlt (alt2ToAltForm (contractAlt3 τ v)) u w + wedgeAlt (alt2ToAltForm (contractAlt3 u v)) τ w = 0; rw [h5a, h5b, ← Finset.sum_union hdisj, ← hsplit, h6]

private lemma wedge12_apply_three {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ℓ : E →ₗ[ZMod 2] ZMod 2) (ω : Alt2FormOn E) (a₀ a₁ a₂ : E) :
    wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω) ![a₀, a₁, a₂] =
      ℓ a₀ * ω.bilin a₁ a₂ + ℓ a₁ * ω.bilin a₀ a₂ + ℓ a₂ * ω.bilin a₀ a₁ := by
  rw [wedgeAlt_apply]
  have hP : (Finset.univ : Finset (Fin 3)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  let t : Finset (Fin 3) → ZMod 2 := fun S =>
    if h : S.card = 1 then ℓ (![a₀, a₁, a₂] (S.orderEmbOfFin h 0)) *
      ω.bilin (![a₀, a₁, a₂] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := 2) h) 0))
        (![a₀, a₁, a₂] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := 2) h) 1)) else 0
  have hE : (∑ S ∈ ((Finset.univ : Finset (Fin 3)).powersetCard 1).attach, (linToAlt1 ℓ) (fun i => ![a₀, a₁, a₂] (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
        (alt2ToAltForm ω) (fun j => ![a₀, a₁, a₂] (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 1) (q := 2) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard 1, t S := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp [t, (Finset.mem_powersetCard.mp S.2).2, linToAlt1, alt2ToAltForm]
  rw [hE, hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have ht : ∀ (i j k : Fin 3) (hjk : j < k) (h : ({i} : Finset (Fin 3)).card = 1), (∀ r : Fin 1, ![i] r ∈ ({i} : Finset (Fin 3))) → (∀ r : Fin 2, ![j, k] r ∈ ({i} : Finset (Fin 3))ᶜ) →
      t {i} = ℓ (![a₀, a₁, a₂] i) * ω.bilin (![a₀, a₁, a₂] j) (![a₀, a₁, a₂] k) := fun i j k hjk h h1 h2 => by
    have e0 := orderEmbOfFin_eq_of_strictMono h ![i] (sm1 i) h1 0; have c0 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 1) (q := 2) h) ![j, k] (sm2 hjk) h2 0
    have c1 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 1) (q := 2) h) ![j, k] (sm2 hjk) h2 1; simp only [t, h, ↓reduceDIte, e0, c0, c1]; rfl
  rw [ht 0 1 2 (by decide) (by decide) (by decide) (by decide), ht 1 0 2 (by decide) (by decide) (by decide) (by decide), ht 2 0 1 (by decide) (by decide) (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma wedge22_apply_four {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A B : Alt2FormOn E) (a₀ a₁ a₂ a₃ : E) :
    wedgeAlt (alt2ToAltForm A) (alt2ToAltForm B) ![a₀, a₁, a₂, a₃] = A.bilin a₀ a₁ * B.bilin a₂ a₃ + A.bilin a₀ a₂ * B.bilin a₁ a₃ + A.bilin a₀ a₃ * B.bilin a₁ a₂ +
      A.bilin a₁ a₂ * B.bilin a₀ a₃ + A.bilin a₁ a₃ * B.bilin a₀ a₂ + A.bilin a₂ a₃ * B.bilin a₀ a₁ := by
  rw [wedgeAlt_apply]
  have hP : (Finset.univ : Finset (Fin 4)).powersetCard 2 = {{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}} := by decide
  let t : Finset (Fin 4) → ZMod 2 := fun S =>
    if h : S.card = 2 then A.bilin (![a₀, a₁, a₂, a₃] (S.orderEmbOfFin h 0)) (![a₀, a₁, a₂, a₃] (S.orderEmbOfFin h 1)) *
      B.bilin (![a₀, a₁, a₂, a₃] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) 0))
        (![a₀, a₁, a₂, a₃] (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) h) 1)) else 0
  have hE : (∑ S ∈ ((Finset.univ : Finset (Fin 4)).powersetCard 2).attach, (alt2ToAltForm A) (fun i => ![a₀, a₁, a₂, a₃] (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
        (alt2ToAltForm B) (fun j => ![a₀, a₁, a₂, a₃] (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 2) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, t S := by
    conv_rhs => rw [← Finset.sum_attach]
    exact Finset.sum_congr rfl fun S _ => by simp [t, (Finset.mem_powersetCard.mp S.2).2, alt2ToAltForm]
  rw [hE, hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have ht : ∀ (i j k l : Fin 4) (hij : i < j) (hkl : k < l) (h : ({i, j} : Finset (Fin 4)).card = 2),
      (∀ r : Fin 2, ![i, j] r ∈ ({i, j} : Finset (Fin 4))) → (∀ r : Fin 2, ![k, l] r ∈ ({i, j} : Finset (Fin 4))ᶜ) →
      t {i, j} = A.bilin (![a₀, a₁, a₂, a₃] i) (![a₀, a₁, a₂, a₃] j) * B.bilin (![a₀, a₁, a₂, a₃] k) (![a₀, a₁, a₂, a₃] l) :=
    fun i j k l hij hkl h h1 h2 => by
      have e0 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 0; have e1 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 1
      have c0 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 2) h) ![k, l] (sm2 hkl) h2 0
      have c1 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 2) h) ![k, l] (sm2 hkl) h2 1; simp only [t, h, ↓reduceDIte, e0, e1, c0, c1]; rfl
  rw [ht 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide), ht 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma wedge23_apply_five {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (A : Alt2FormOn E) (B : AltFormOn E 3) (a₀ a₁ a₂ a₃ a₄ : E) :
    wedgeAlt (alt2ToAltForm A) B ![a₀, a₁, a₂, a₃, a₄] = A.bilin a₀ a₁ * B ![a₂, a₃, a₄] + A.bilin a₀ a₂ * B ![a₁, a₃, a₄] + A.bilin a₀ a₃ * B ![a₁, a₂, a₄] +
      A.bilin a₀ a₄ * B ![a₁, a₂, a₃] + A.bilin a₁ a₂ * B ![a₀, a₃, a₄] + A.bilin a₁ a₃ * B ![a₀, a₂, a₄] +
      A.bilin a₁ a₄ * B ![a₀, a₂, a₃] + A.bilin a₂ a₃ * B ![a₀, a₁, a₄] + A.bilin a₂ a₄ * B ![a₀, a₁, a₃] +
      A.bilin a₃ a₄ * B ![a₀, a₁, a₂] := by
  rw [wedgeAlt_apply]
  have hP : (Finset.univ : Finset (Fin 5)).powersetCard 2 = {{0,1}, {0,2}, {0,3}, {0,4}, {1,2}, {1,3}, {1,4}, {2,3}, {2,4}, {3,4}} := by decide
  let v := ![a₀, a₁, a₂, a₃, a₄]
  let t : Finset (Fin 5) → ZMod 2 := fun S =>
    if h : S.card = 2 then A.bilin (v (S.orderEmbOfFin h 0)) (v (S.orderEmbOfFin h 1)) *
      B ![v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) 0),
          v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) 1),
          v (Sᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) h) 2)] else 0
  have hE : (∑ S ∈ ((Finset.univ : Finset (Fin 5)).powersetCard 2).attach, (alt2ToAltForm A) (fun i => v (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) *
        B (fun j => v (S.1ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 2) (q := 3) (Finset.mem_powersetCard.mp S.2).2) j))) =
      ∑ S ∈ (Finset.univ : Finset (Fin 5)).powersetCard 2, t S := by
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [t, (Finset.mem_powersetCard.mp S.2).2, ↓reduceDIte, alt2ToAltForm, AlternatingMap.coe_mk]
    congr 1; exact congrArg B (funext fun j => by fin_cases j <;> rfl)
  rw [hE, hP, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have ht : ∀ (i j k l m : Fin 5) (hij : i < j) (hkl : k < l) (hlm : l < m) (h : ({i, j} : Finset (Fin 5)).card = 2),
      (∀ r : Fin 2, ![i, j] r ∈ ({i, j} : Finset (Fin 5))) → (∀ r : Fin 3, ![k, l, m] r ∈ ({i, j} : Finset (Fin 5))ᶜ) →
      t {i, j} = A.bilin (v i) (v j) * B ![v k, v l, v m] := fun i j k l m hij hkl hlm h h1 h2 => by
    have e0 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 0; have e1 := orderEmbOfFin_eq_of_strictMono h ![i, j] (sm2 hij) h1 1
    have c0 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 3) h) ![k, l, m] (sm3 hkl hlm) h2 0
    have c1 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 3) h) ![k, l, m] (sm3 hkl hlm) h2 1
    have c2 := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 2) (q := 3) h) ![k, l, m] (sm3 hkl hlm) h2 2; simp only [t, h, ↓reduceDIte, e0, e1, c0, c1, c2]; rfl
  rw [ht 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 0 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 0 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 2 0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 3 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 1 4 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 2 3 0 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 2 4 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ht 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  dsimp only [v]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring

private lemma finrank_range_contract_wedge12_le_two {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (ℓ : E →ₗ[ZMod 2] ZMod 2) (ω : Alt2FormOn E) (w : E) (hw : ℓ w = 0) :
    finrank (ZMod 2) (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω)) w).bilin) ≤ 2 := by
  have hle : LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω)) w).bilin ≤
      Submodule.span (ZMod 2) (Set.range ![ω.bilin w, ℓ]) := by
    rintro _ ⟨x, rfl⟩
    have hfn : (contractAlt3 (wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω)) w).bilin x = ℓ x • (ω.bilin w) + ω.bilin w x • ℓ :=
      LinearMap.ext fun y => by
        change wedgeAlt (linToAlt1 ℓ) (alt2ToAltForm ω) ![w, x, y] = ℓ x * ω.bilin w y + ω.bilin w x * ℓ y; rw [wedge12_apply_three, hw, zero_mul, zero_add]; ring
    rw [hfn]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact le_trans (Submodule.finrank_mono hle) (finrank_span_range_le_card ![ω.bilin w, ℓ])

private lemma cubic_wedge_cubic_low_rank_contra {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ u' : AltFormOn E 3) (hu' : wedgeAlt τ u' = 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin))
    (v : E) (hv : v ≠ 0) (hηne : (contractAlt3 u' v).bilin ≠ 0)
    (hηlt : finrank (ZMod 2) (LinearMap.range (contractAlt3 u' v).bilin) < 14) : False := by
  let ω := contractAlt3 τ v; let η := contractAlt3 u' v; change finrank (ZMod 2) (LinearMap.range η.bilin) < 14 at hηlt
  have hωrk : 22 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) := hrk v hv; rcases even_finrank_range_alternating (finrank (ZMod 2) E) rfl η.bilin η.alt with ⟨r, hr⟩
  have hr_pos : 1 ≤ r := by
    by_contra h0; push Not at h0
    have hbot : LinearMap.range η.bilin = ⊥ := Submodule.finrank_eq_zero.mp (by omega); exact hηne (LinearMap.ext fun x => (Submodule.mem_bot (ZMod 2)).mp (hbot ▸ ⟨x, rfl⟩))
  have hr_le : r ≤ 6 := by omega
  obtain ⟨I, hI_codim, hI_iso⟩ := alternating_exists_isotropic_codim_le r η.bilin η.alt (by omega)
  have hη_symm : ∀ a b : E, η.bilin a b = η.bilin b a := fun a b => by
    have h0 := η.alt (a + b); simp only [map_add, LinearMap.add_apply, η.alt, zero_add, add_zero] at h0
    calc η.bilin a b = (η.bilin a b + η.bilin b a) + η.bilin b a := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = η.bilin b a := by rw [add_comm (η.bilin a b), h0, zero_add]
  have hI_not_ker : ∃ b₀ ∈ I, η.bilin b₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := Submodule.finrank_mono (show I ≤ LinearMap.ker η.bilin from fun x hx => hall x hx); have hrn := LinearMap.finrank_range_add_finrank_ker η.bilin; omega
  obtain ⟨b₀, hb₀I, hb₀ne⟩ := hI_not_ker
  have hex_y₀ : ∃ y₀ : E, η.bilin y₀ b₀ = 1 := by
    by_contra h0; push Not at h0; exact hb₀ne (LinearMap.ext fun y => by
      rcases zmod2_eq_zero_or_one (η.bilin y b₀) with h | h
      · rw [hη_symm, h]; rfl
      · exact absurd h (h0 y))
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  let φ : E →ₗ[ZMod 2] (I →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => (ω.bilin x).comp I.subtype, map_add' := fun _ _ => LinearMap.ext fun _ => by simp [map_add],
      map_smul' := fun _ _ => LinearMap.ext fun _ => by simp [map_smul] }
  let ψ0 : I →ₗ[ZMod 2] ZMod 2 := (η.bilin y₀).comp I.subtype
  have hex_z : ∃ z ∈ LinearMap.ker η.bilin, φ (y₀ + z) ≠ 0 ∧ φ (y₀ + z) ≠ ψ0 := by
    by_contra hall; push Not at hall
    have hspan : ∀ z ∈ LinearMap.ker η.bilin, φ z ∈ Submodule.span (ZMod 2) ({ψ0} : Set (I →ₗ[ZMod 2] ZMod 2)) := fun z hz => by
      have h1 : φ (y₀ + z) ∈ Submodule.span (ZMod 2) ({ψ0} : Set _) := (Classical.em (φ (y₀ + z) = 0)).elim (fun h => h ▸ Submodule.zero_mem _) (fun h => hall z hz h ▸ Submodule.subset_span rfl)
      have h2 : φ y₀ ∈ Submodule.span (ZMod 2) ({ψ0} : Set _) :=
        (Classical.em (φ y₀ = 0)).elim (fun h => h ▸ Submodule.zero_mem _) (fun h => by
          have := hall 0 (Submodule.zero_mem _); rw [add_zero] at this; exact this h ▸ Submodule.subset_span rfl)
      have hadd : φ z = φ (y₀ + z) + φ y₀ := by rw [map_add]; ext b; simp only [LinearMap.add_apply]; rw [add_comm (φ y₀ b), add_assoc, zmod2_add_self, add_zero]
      rw [hadd]; exact Submodule.add_mem _ h1 h2
    have hrg_ker : finrank (ZMod 2) (LinearMap.range (φ.comp (LinearMap.ker η.bilin).subtype)) ≤ 1 := by
      have hle : LinearMap.range (φ.comp (LinearMap.ker η.bilin).subtype) ≤ Submodule.span (ZMod 2) ({ψ0} : Set _) := by
        rintro _ ⟨z, rfl⟩; exact hspan z.1 z.2
      exact le_trans (Submodule.finrank_mono hle) ((finrank_span_le_card ({ψ0} : Set _)).trans (by simp))
    have hrn_sub := LinearMap.finrank_range_add_finrank_ker (φ.comp (LinearMap.ker η.bilin).subtype)
    have hker_dim : finrank (ZMod 2) (LinearMap.ker η.bilin) - 1 ≤ finrank (ZMod 2) (LinearMap.ker φ) := by
      have h1 := Submodule.finrank_mono (show (LinearMap.ker (φ.comp (LinearMap.ker η.bilin).subtype)).map (LinearMap.ker η.bilin).subtype ≤ LinearMap.ker φ from by rintro _ ⟨z, hz, rfl⟩; exact hz)
      rw [Submodule.finrank_map_subtype_eq] at h1; omega
    let resI : (E →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (I →ₗ[ZMod 2] ZMod 2) :=
      { toFun := fun f => f.comp I.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hres_ker : finrank (ZMod 2) (LinearMap.ker resI) ≤ r := by
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl I
      let toC : LinearMap.ker resI →ₗ[ZMod 2] (C →ₗ[ZMod 2] ZMod 2) :=
        { toFun := fun f => f.1.comp C.subtype, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective toC := by
        rw [injective_iff_map_eq_zero]; intro f hf; ext x
        rcases Submodule.mem_sup.mp (show x ∈ I ⊔ C by rw [hC.sup_eq_top]; trivial) with ⟨a, ha, b, hb, rfl⟩
        change f.1 (a + b) = 0; rw [map_add, show f.1 a = 0 from LinearMap.congr_fun f.2 ⟨a, ha⟩, show f.1 b = 0 from LinearMap.congr_fun hf ⟨b, hb⟩, add_zero]
      have h1 := LinearMap.finrank_le_finrank_of_injective hinj; let eC := (Module.finBasis (ZMod 2) C).equivFun
      let ΦC : (C →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (Fin (finrank (ZMod 2) C) → ZMod 2) :=
        { toFun := fun g i => g (eC.symm (Pi.single i 1))
          invFun := fun c =>
            { toFun := fun x => ∑ i, c i * eC x i
              map_add' := fun x₁ x₂ => by simp [map_add, mul_add, Finset.sum_add_distrib]
              map_smul' := fun s x => by simp [map_smul, Finset.mul_sum, mul_left_comm] }
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun g => LinearMap.ext fun x => by
            have hx : x = ∑ i, eC x i • eC.symm (Pi.single i 1) := by
              apply eC.injective; ext j; simp [map_sum, map_smul, Pi.single_apply]
            conv_rhs => rw [hx]
            simp [map_sum, map_smul, mul_comm]
          right_inv := fun c => funext fun i => by simp [Pi.single_apply] }
      have h2 : finrank (ZMod 2) (C →ₗ[ZMod 2] ZMod 2) = finrank (ZMod 2) C := by rw [ΦC.finrank_eq, Module.finrank_fin_fun]
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq I C; rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h3; omega
    have hφ_rg : finrank (ZMod 2) (LinearMap.range ω.bilin) - r ≤ finrank (ZMod 2) (LinearMap.range φ) := by
      have hr1 := LinearMap.finrank_range_add_finrank_ker (ω.bilin.domRestrict (LinearMap.ker φ))
      have hrg_le : LinearMap.range (ω.bilin.domRestrict (LinearMap.ker φ)) ≤ LinearMap.ker resI := by
        rintro _ ⟨x, rfl⟩; exact x.2
      have hker_eq : (LinearMap.ker (ω.bilin.domRestrict (LinearMap.ker φ))).map (LinearMap.ker φ).subtype = LinearMap.ker ω.bilin := by
        ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply]
        exact ⟨fun ⟨z, hz, hzx⟩ => hzx ▸ hz, fun hx => ⟨⟨x, LinearMap.ext fun b => by change ω.bilin x b.1 = 0; rw [hx]; rfl⟩, hx, rfl⟩⟩
      have hk1 : finrank (ZMod 2) (LinearMap.ker (ω.bilin.domRestrict (LinearMap.ker φ))) = finrank (ZMod 2) (LinearMap.ker ω.bilin) := by rw [← hker_eq, Submodule.finrank_map_subtype_eq]
      have hr2 := Submodule.finrank_mono hrg_le; have hrnφ := LinearMap.finrank_range_add_finrank_ker φ; have hrnω := LinearMap.finrank_range_add_finrank_ker ω.bilin; omega
    have hrnφ := LinearMap.finrank_range_add_finrank_ker φ; have hrnη := LinearMap.finrank_range_add_finrank_ker η.bilin; omega
  obtain ⟨z, hzker, hφne0, hφneψ⟩ := hex_z; let y : E := y₀ + z
  have hηy : ∀ x : E, η.bilin y x = η.bilin y₀ x := fun x => by
    dsimp only [y]; rw [map_add, LinearMap.add_apply, LinearMap.congr_fun hzker x]; simp
  have hex_z₀ : ∃ z₀ : I, ω.bilin y z₀.1 = 0 ∧ η.bilin y z₀.1 = 1 := by
    by_contra hnone; push Not at hnone
    have hker_sub : LinearMap.ker (φ y) ≤ LinearMap.ker ψ0 := fun b hb => (zmod2_eq_zero_or_one (ψ0 b)).elim id fun h => absurd (by rw [hηy b.1]; exact h) (hnone b hb)
    have hφ_dim : finrank (ZMod 2) (LinearMap.range (φ y)) = 1 := by
      have hle : finrank (ZMod 2) (LinearMap.range (φ y)) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range (φ y)); rwa [Module.finrank_self] at this
      have hpos : 0 < finrank (ZMod 2) (LinearMap.range (φ y)) := by
        by_contra h0; have : LinearMap.range (φ y) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        exact hφne0 (LinearMap.ext fun b => (Submodule.mem_bot (ZMod 2)).mp (this ▸ ⟨b, rfl⟩))
      omega
    have hψ_dim : finrank (ZMod 2) (LinearMap.range ψ0) = 1 := by
      have hle : finrank (ZMod 2) (LinearMap.range ψ0) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ψ0); rwa [Module.finrank_self] at this
      have hpos : 0 < finrank (ZMod 2) (LinearMap.range ψ0) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨ψ0 ⟨b₀, hb₀I⟩, ⟨⟨b₀, hb₀I⟩, rfl⟩⟩, fun h => by
          have := congrArg Subtype.val h; change η.bilin y₀ b₀ = 0 at this; rw [hy₀] at this; exact one_ne_zero this⟩
      omega
    have hker_eq : LinearMap.ker (φ y) = LinearMap.ker ψ0 := by
      have hr1 := LinearMap.finrank_range_add_finrank_ker (φ y); have hr2 := LinearMap.finrank_range_add_finrank_ker ψ0; exact Submodule.eq_of_le_of_finrank_eq hker_sub (by omega)
    exact hφneψ (LinearMap.ext fun b => by
      rcases zmod2_eq_zero_or_one (φ y b) with h1 | h1 <;> rcases zmod2_eq_zero_or_one (ψ0 b) with h2 | h2
      · rw [h1, h2]
      · exfalso; have : b ∈ LinearMap.ker ψ0 := hker_eq ▸ h1; change ψ0 b = 0 at this; rw [h2] at this; exact one_ne_zero this
      · exfalso; have : b ∈ LinearMap.ker (φ y) := hker_eq.symm ▸ h2; change φ y b = 0 at this; rw [h1] at this; exact one_ne_zero this
      · rw [h1, h2])
  obtain ⟨z₀, hz₀ω, hz₀η⟩ := hex_z₀; let J : Submodule (ZMod 2) E := I ⊓ (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y))
  have hJ_codim : finrank (ZMod 2) E - finrank (ZMod 2) J ≤ r + 2 := by
    have h1 : finrank (ZMod 2) E - finrank (ZMod 2) (LinearMap.ker (ω.bilin y)) ≤ 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (ω.bilin y)
      have hrg : finrank (ZMod 2) (LinearMap.range (ω.bilin y)) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range (ω.bilin y)); rwa [Module.finrank_self] at this
      omega
    have h2 : finrank (ZMod 2) E - finrank (ZMod 2) (LinearMap.ker (η.bilin y)) ≤ 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (η.bilin y)
      have hrg : finrank (ZMod 2) (LinearMap.range (η.bilin y)) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range (η.bilin y)); rwa [Module.finrank_self] at this
      omega
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (ω.bilin y)) (LinearMap.ker (η.bilin y))
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq I (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y)); have h5 := Submodule.finrank_le (LinearMap.ker (ω.bilin y) ⊔ LinearMap.ker (η.bilin y))
    have h6 := Submodule.finrank_le (I ⊔ (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y)))
    have h7 : finrank (ZMod 2) J = finrank (ZMod 2) (I ⊓ (LinearMap.ker (ω.bilin y) ⊓ LinearMap.ker (η.bilin y)) : Submodule (ZMod 2) E) := rfl
    have h8 := Submodule.finrank_le I; have h9 := Submodule.finrank_le J; omega
  have h5 : wedgeAlt (alt2ToAltForm ω) u' + wedgeAlt (alt2ToAltForm η) τ = 0 := contractAlt3_wedge33_eq_zero τ u' hu' v
  have hsyz_J : ∑ _i : Fin 1, wedgeAlt (alt2ToAltForm (ω.restrict J)) (alt2ToAltForm ((contractAlt3 u' y).restrict J)) = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]; ext x
    have hx4 : x = ![x 0, x 1, x 2, x 3] := by ext i; fin_cases i <;> rfl
    have h0 := congrArg (fun f : AltFormOn E 5 => f ![y, (x 0).1, (x 1).1, (x 2).1, (x 3).1]) h5; simp only [add_apply, zero_apply, wedge23_apply_five] at h0
    have hω0 : ∀ i : Fin 4, ω.bilin y (x i).1 = 0 := fun i => (x i).2.2.1; have hη0 : ∀ i : Fin 4, η.bilin y (x i).1 = 0 := fun i => (x i).2.2.2
    have hηI : ∀ i j : Fin 4, η.bilin (x i).1 (x j).1 = 0 := fun i j => hI_iso (x i).1 (x i).2.1 (x j).1 (x j).2.1
    simp only [hω0, hη0, hηI, zero_mul, zero_add, add_zero] at h0; rw [hx4, wedge22_apply_four]; exact h0
  have hrk_J : ∀ c : Fin 1 → ZMod 2, c ≠ 0 → 2 * 2 * 1 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 1, c i • (ω.restrict J).bilin)) := fun c hc => by
    have hc1 : c 0 = 1 := (zmod2_eq_zero_or_one (c 0)).resolve_left fun h0 => hc (funext fun i => by rw [Fin.eq_zero i]; exact h0)
    have hsum1 : (∑ i : Fin 1, c i • (ω.restrict J).bilin) = restrictBilin ω.bilin J := by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hc1, one_smul]; rfl
    rw [hsum1]; have hdrop := finrank_range_restrict_ge ω.bilin J; omega
  obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (s := 1) (k := 2) (le_refl 1) (by omega)
    (fun _ => ω.restrict J) hrk_J (fun _ => alt2ToAltForm ((contractAlt3 u' y).restrict J)) hsyz_J).2 (le_refl 2)
  let cJ : ZMod 2 := A 0 0 Fin.elim0
  have hu'_J : ∀ x₁ x₂ : J, u' ![y, x₁.1, x₂.1] = cJ * ω.bilin x₁.1 x₂.1 := fun x₁ x₂ => by
    have h := congrArg (fun f : AltFormOn J 2 => f ![x₁, x₂]) (hA 0); simp only [AlternatingMap.domDomCongr_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, wedgeAlt_apply] at h
    have hP0 : (Finset.univ : Finset (Fin 2)).powersetCard 0 = {∅} := by decide
    have hE0 : ((Finset.univ : Finset (Fin 2)).powersetCard 0).attach = {⟨∅, by simp [hP0]⟩} := by
      ext ⟨S, hS⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]; exact Finset.mem_singleton.mp (hP0 ▸ hS)
    rw [hE0, Finset.sum_singleton] at h; have hfun0 : (fun a : Fin 0 => (![x₁, x₂] ∘ finCongr rfl) ((∅ : Finset (Fin 2)).orderEmbOfFin Finset.card_empty a)) = Fin.elim0 := funext fun a => Fin.elim0 a
    have hfun2 : (fun b : Fin 2 => (![x₁, x₂] ∘ finCongr rfl) ((∅ : Finset (Fin 2))ᶜ.orderEmbOfFin (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) b)) = ![x₁, x₂] :=
      funext fun b => by
        have h0c := orderEmbOfFin_eq_of_strictMono (card_compl_of_card_eq (p := 0) (q := 2) Finset.card_empty) id strictMono_id (fun _ => by simp) b
        simp only [Function.comp_apply, finCongr_refl, Equiv.refl_apply, h0c, id_eq]
    rw [hfun0, hfun2] at h; exact h
  let ℓJ : J →ₗ[ZMod 2] ZMod 2 := ((contractAlt3 u' y).bilin z₀.1 + cJ • ω.bilin z₀.1).comp J.subtype
  have hτ_J : τ.compLinearMap J.subtype = wedgeAlt (linToAlt1 ℓJ) (alt2ToAltForm (ω.restrict J)) := by
    ext x; have hx3 : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    have h0 := congrArg (fun f : AltFormOn E 5 => f ![y, z₀.1, (x 0).1, (x 1).1, (x 2).1]) h5; simp only [add_apply, zero_apply, wedge23_apply_five] at h0
    have hω0 : ∀ i : Fin 3, ω.bilin y (x i).1 = 0 := fun i => (x i).2.2.1; have hη0 : ∀ i : Fin 3, η.bilin y (x i).1 = 0 := fun i => (x i).2.2.2
    have hηz : ∀ i : Fin 3, η.bilin z₀.1 (x i).1 = 0 := fun i => hI_iso z₀.1 z₀.2 (x i).1 (x i).2.1
    have hηI : ∀ i j : Fin 3, η.bilin (x i).1 (x j).1 = 0 := fun i j => hI_iso (x i).1 (x i).2.1 (x j).1 (x j).2.1
    simp only [hz₀ω, hz₀η, hω0, hη0, hηz, hηI, zero_mul, one_mul, zero_add, add_zero] at h0; rw [hu'_J (x 1) (x 2), hu'_J (x 0) (x 2), hu'_J (x 0) (x 1)] at h0
    have hf3 : (fun i : Fin 3 => (![x 0, x 1, x 2] i).1) = ![(x 0).1, (x 1).1, (x 2).1] := by ext i; fin_cases i <;> rfl
    rw [hx3, wedge12_apply_three]; change τ (fun i => (![x 0, x 1, x 2] i).1) = _; rw [hf3]; have hℓ_def : ∀ i : Fin 3, ℓJ (x i) = u' ![y, z₀.1, (x i).1] + cJ * ω.bilin z₀.1 (x i).1 := fun _ => rfl
    have h0' : (ℓJ (x 0) * ω.bilin (x 1).1 (x 2).1 + ℓJ (x 1) * ω.bilin (x 0).1 (x 2).1 + ℓJ (x 2) * ω.bilin (x 0).1 (x 1).1) +
        τ ![(x 0).1, (x 1).1, (x 2).1] = 0 := by simp_rw [hℓ_def]; rw [← h0]; ring
    have hrearr : ∀ a b : ZMod 2, a + b = 0 → b = a := fun a b h => by
      calc b = (a + b) + a := by rw [add_comm a b, add_assoc, zmod2_add_self, add_zero]
        _ = a := by rw [h, zero_add]
    exact hrearr _ _ h0'
  have hE_ge : 22 ≤ finrank (ZMod 2) E := le_trans hωrk (by have := LinearMap.finrank_range_add_finrank_ker ω.bilin; omega)
  have hkerℓ_pos : 0 < finrank (ZMod 2) (LinearMap.ker ℓJ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ℓJ
    have hrg : finrank (ZMod 2) (LinearMap.range ℓJ) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ℓJ); rwa [Module.finrank_self] at this
    omega
  obtain ⟨w, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkerℓ_pos; have hw_ne : w.1.1 ≠ 0 := fun h0 => hwne (Subtype.ext (Subtype.ext h0))
  have hrk_w_J : finrank (ZMod 2) (LinearMap.range (restrictBilin (contractAlt3 τ w.1.1).bilin J)) ≤ 2 := by
    have hEq : restrictBilin (contractAlt3 τ w.1.1).bilin J =
        (contractAlt3 (wedgeAlt (linToAlt1 ℓJ) (alt2ToAltForm (ω.restrict J))) w.1).bilin := by
      ext a b; have h := congrArg (fun f : AltFormOn J 3 => f ![w.1, a, b]) hτ_J
      have hf : (fun i : Fin 3 => (![w.1, a, b] i).1) = ![w.1.1, a.1, b.1] := by ext i; fin_cases i <;> rfl
      change τ ![w.1.1, a.1, b.1] = wedgeAlt (linToAlt1 ℓJ) (alt2ToAltForm (ω.restrict J)) ![w.1, a, b]; rw [← hf]; exact h
    rw [hEq]; exact finrank_range_contract_wedge12_le_two ℓJ (ω.restrict J) w.1 w.2
  have hdrop_w := finrank_range_restrict_ge (contractAlt3 τ w.1.1).bilin J; have hrk_w := hrk w.1.1 hw_ne; omega

/-- **FRONT C HEADLINE — Universal Cubic × Cubic Contraction-Rank Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`):**
On ANY finite-dimensional `𝔽₂`-space `E`, if a nonzero 3-form `τ ∈ Λ³(E)` satisfies
`∀ v ≠ 0, 22 ≤ sympRank(ι_v τ)`, then EVERY degree-6 syzygy `τ ∧ u = 0` (`u ∈ Λ³(E)`) is
100% Koszul-trivial (`u = 0 ∨ u = τ`, hence `dim ker(τ ∧ ·) = 1`)! -/
theorem cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  have : FiniteDimensional (ZMod 2) (AltFormOn E 3) := finiteDimensional_altFormOn 3
  have hmain : ∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ := fun u hu => by
    have hloc : ∀ v : E, (contractAlt3 u v).bilin = 0 ∨ (contractAlt3 u v).bilin = (contractAlt3 τ v).bilin := fun v => by
      by_cases hv : v = 0
      · subst hv; left; ext x y; exact alt3_zero_0 u x y
      · by_contra hboth; push Not at hboth; rcases hboth with ⟨hηne, hηneω⟩
        let ω := contractAlt3 τ v; let η := contractAlt3 u v
        by_cases h1 : finrank (ZMod 2) (LinearMap.range η.bilin) < 14
        · exact cubic_wedge_cubic_low_rank_contra τ u hu hrk v hv hηne h1
        · by_cases h2 : finrank (ZMod 2) (LinearMap.range (ω.bilin + η.bilin)) < 14
          · have hsum_eq : (contractAlt3 (u + τ) v).bilin = ω.bilin + η.bilin := by
              ext x y; change u ![v, x, y] + τ ![v, x, y] = τ ![v, x, y] + u ![v, x, y]; ring
            have hsum_ne : (contractAlt3 (u + τ) v).bilin ≠ 0 := fun h0 => hηneω (LinearMap.ext fun x => LinearMap.ext fun y => by
              have hxy : η.bilin x y + ω.bilin x y = 0 := LinearMap.congr_fun (LinearMap.congr_fun h0 x) y
              calc η.bilin x y = (η.bilin x y + ω.bilin x y) + ω.bilin x y := by rw [add_assoc, zmod2_add_self, add_zero]
                _ = ω.bilin x y := by rw [hxy, zero_add])
            exact cubic_wedge_cubic_low_rank_contra τ (u + τ) (by rw [wedgeAlt_add_right, hu, wedgeAlt_self_three, add_zero])
              hrk v hv hsum_ne (by rwa [hsum_eq])
          · have hsyz2 : ∑ i : Fin 2, wedgeAlt (alt2ToAltForm (![ω, η] i)) (![u, τ] i) = 0 := by
              rw [Fin.sum_univ_two]; exact contractAlt3_wedge33_eq_zero τ u hu v
            have hrk2 : ∀ c : Fin 2 → ZMod 2, c ≠ 0 → 2 * 3 * 2 + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin 2, c i • (![ω, η] i).bilin)) := fun c hc => by
              rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;> rcases zmod2_eq_zero_or_one (c 1) with h1' | h1'
              · exact absurd (funext fun i => by fin_cases i <;> assumption) hc
              · have hs : (∑ i : Fin 2, c i • (![ω, η] i).bilin) = η.bilin := by rw [Fin.sum_univ_two, h0, h1', zero_smul, one_smul, zero_add]; rfl
                rw [hs]; omega
              · have hs : (∑ i : Fin 2, c i • (![ω, η] i).bilin) = ω.bilin := by rw [Fin.sum_univ_two, h0, h1', zero_smul, one_smul, add_zero]; rfl
                have hωrk : 22 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) := hrk v hv; rw [hs]; omega
              · have hs : (∑ i : Fin 2, c i • (![ω, η] i).bilin) = ω.bilin + η.bilin := by rw [Fin.sum_univ_two, h0, h1', one_smul, one_smul]; rfl
                rw [hs]; omega
            obtain ⟨A, _, hA⟩ := (exterior_kform_koszul_rigidity_all_s_k (s := 2) (k := 3) (by omega) (by omega)
              ![ω, η] hrk2 ![u, τ] hsyz2).2 (by omega)
            let mkLin : AltFormOn E 1 → (E →ₗ[ZMod 2] ZMod 2) := fun f =>
              { toFun := fun x => f ![x]
                map_add' := fun x y => by
                  have h := f.map_update_add ![x] 0 x y
                  have h1 : Function.update ![x] 0 (x + y) = ![x + y] := by ext i; rw [Fin.eq_zero i]; rfl
                  have h2 : Function.update ![x] 0 x = ![x] := by ext i; rw [Fin.eq_zero i]; rfl
                  have h3 : Function.update ![x] 0 y = ![y] := by ext i; rw [Fin.eq_zero i]; rfl
                  rw [h1, h2, h3] at h; exact h
                map_smul' := fun c x => by
                  have h := f.map_update_smul ![x] 0 c x
                  have h1 : Function.update ![x] 0 (c • x) = ![c • x] := by ext i; rw [Fin.eq_zero i]; rfl
                  have h2 : Function.update ![x] 0 x = ![x] := by ext i; rw [Fin.eq_zero i]; rfl
                  rw [h1, h2] at h; exact h }
            let ℓ₀ := mkLin (A 1 0); let ℓ₁ := mkLin (A 1 1); have hω_ge : 22 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) := hrk v hv
            have hE_ge : 22 ≤ finrank (ZMod 2) E := le_trans hω_ge (by have := LinearMap.finrank_range_add_finrank_ker ω.bilin; omega)
            have hker_pos : 0 < finrank (ZMod 2) (LinearMap.ker ℓ₀ ⊓ LinearMap.ker ℓ₁ : Submodule (ZMod 2) E) := by
              have h1 := LinearMap.finrank_range_add_finrank_ker ℓ₀; have h2 := LinearMap.finrank_range_add_finrank_ker ℓ₁
              have hr1 : finrank (ZMod 2) (LinearMap.range ℓ₀) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ℓ₀); rwa [Module.finrank_self] at this
              have hr2 : finrank (ZMod 2) (LinearMap.range ℓ₁) ≤ 1 := by have := Submodule.finrank_le (LinearMap.range ℓ₁); rwa [Module.finrank_self] at this
              have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker ℓ₀) (LinearMap.ker ℓ₁); have h4 := Submodule.finrank_le (LinearMap.ker ℓ₀ ⊔ LinearMap.ker ℓ₁); omega
            obtain ⟨w, hwne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
            have hτ_eq : τ = wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω) + wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η) := by
              have h := hA 1; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h; ext x; have hx := congrArg (fun f : AltFormOn E 3 => f x) h
              have hA0 : A 1 0 = linToAlt1 ℓ₀ := by ext a; change A 1 0 a = A 1 0 ![a 0]; congr 1; ext i; rw [Fin.eq_zero i]; rfl
              have hA1 : A 1 1 = linToAlt1 ℓ₁ := by ext a; change A 1 1 a = A 1 1 ![a 0]; congr 1; ext i; rw [Fin.eq_zero i]; rfl
              simpa [hA0, hA1] using hx
            have hcw_eq : (contractAlt3 τ w.1).bilin = (contractAlt3 (wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω)) w.1).bilin +
                (contractAlt3 (wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η)) w.1).bilin := by
              ext x y; change τ ![w.1, x, y] = _; rw [hτ_eq]; rfl
            have hrg_le : LinearMap.range (contractAlt3 τ w.1).bilin ≤ LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω)) w.1).bilin ⊔
                LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η)) w.1).bilin := by
              rintro _ ⟨x, rfl⟩; rw [hcw_eq]; exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
            have hsup := Submodule.finrank_sup_add_finrank_inf_eq
              (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₀) (alt2ToAltForm ω)) w.1).bilin)
              (LinearMap.range (contractAlt3 (wedgeAlt (linToAlt1 ℓ₁) (alt2ToAltForm η)) w.1).bilin)
            have hr0 := finrank_range_contract_wedge12_le_two ℓ₀ ω w.1 w.2.1; have hr1 := finrank_range_contract_wedge12_le_two ℓ₁ η w.1 w.2.2
            have hrw := hrk w.1 (fun h0 => hwne (Subtype.ext h0)); have hmono := Submodule.finrank_mono hrg_le; omega
    have hT_ne : ∀ v : E, v ≠ 0 → (contractAlt3 τ v).bilin ≠ 0 := fun v hv h0 => by
      have := hrk v hv; rw [h0, LinearMap.range_zero, finrank_bot] at this; omega
    have hU_add : ∀ v₁ v₂ : E, (contractAlt3 u (v₁ + v₂)).bilin = (contractAlt3 u v₁).bilin + (contractAlt3 u v₂).bilin := fun v₁ v₂ => LinearMap.ext fun x => LinearMap.ext fun y => alt3_add_0 u v₁ v₂ x y
    have hT_add : ∀ v₁ v₂ : E, (contractAlt3 τ (v₁ + v₂)).bilin = (contractAlt3 τ v₁).bilin + (contractAlt3 τ v₂).bilin := fun v₁ v₂ => LinearMap.ext fun x => LinearMap.ext fun y => alt3_add_0 τ v₁ v₂ x y
    by_cases hE0 : ∀ v : E, v = 0
    · left; ext w; have hw3 : w = ![0, w 1, w 2] := by ext i; fin_cases i; exact hE0 (w 0); rfl; rfl
      rw [hw3]; exact alt3_zero_0 u (w 1) (w 2)
    · push Not at hE0; obtain ⟨v₁, hv₁⟩ := hE0
      rcases hloc v₁ with h1 | h1
      · left; ext w
        have hEq : (contractAlt3 u (w 0)).bilin = 0 := by
          rcases hloc (w 0) with h2 | h2
          · exact h2
          · by_cases hw0 : w 0 = 0
            · rw [hw0]; ext x y; exact alt3_zero_0 u x y
            · exfalso; rcases hloc (v₁ + w 0) with h3 | h3
              · rw [hU_add, h1, h2, zero_add] at h3; exact hT_ne (w 0) hw0 h3
              · rw [hU_add, h1, h2, zero_add, hT_add] at h3
                exact hT_ne v₁ hv₁ (LinearMap.ext fun x => LinearMap.ext fun y => by
                  have hxy := LinearMap.congr_fun (LinearMap.congr_fun h3 x) y; simp only [LinearMap.add_apply] at hxy
                  calc (contractAlt3 τ v₁).bilin x y = ((contractAlt3 τ v₁).bilin x y + (contractAlt3 τ (w 0)).bilin x y) + (contractAlt3 τ (w 0)).bilin x y := by rw [add_assoc, zmod2_add_self, add_zero]
                    _ = 0 := by rw [← hxy, zmod2_add_self])
        have hw3 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
        rw [hw3]; exact LinearMap.congr_fun (LinearMap.congr_fun hEq (w 1)) (w 2)
      · right; ext w
        have hEq : (contractAlt3 u (w 0)).bilin = (contractAlt3 τ (w 0)).bilin := by
          rcases hloc (w 0) with h2 | h2
          · by_cases hw0 : w 0 = 0
            · rw [hw0]; ext x y; change u ![0, x, y] = τ ![0, x, y]; rw [alt3_zero_0, alt3_zero_0]
            · exfalso; rcases hloc (v₁ + w 0) with h3 | h3
              · rw [hU_add, h1, h2, add_zero] at h3; exact hT_ne v₁ hv₁ h3
              · rw [hU_add, h1, h2, add_zero, hT_add] at h3
                exact hT_ne (w 0) hw0 (LinearMap.ext fun x => LinearMap.ext fun y => by
                  have hxy := LinearMap.congr_fun (LinearMap.congr_fun h3 x) y; simp only [LinearMap.add_apply] at hxy
                  calc (contractAlt3 τ (w 0)).bilin x y = ((contractAlt3 τ v₁).bilin x y + (contractAlt3 τ (w 0)).bilin x y) + (contractAlt3 τ v₁).bilin x y := by rw [add_comm ((contractAlt3 τ v₁).bilin x y), add_assoc, zmod2_add_self, add_zero]
                    _ = 0 := by rw [← hxy, zmod2_add_self])
          · exact h2
        have hw3 : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
        rw [hw3]; exact LinearMap.congr_fun (LinearMap.congr_fun hEq (w 1)) (w 2)
  refine ⟨hmain, ?_⟩
  have hker_eq : LinearMap.ker (wedgeLeftAlt3 τ) = Submodule.span (ZMod 2) ({τ} : Set (AltFormOn E 3)) := by
    ext u; simp only [LinearMap.mem_ker, wedgeLeftAlt3, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_span_singleton]
    exact ⟨fun hu => (hmain u hu).elim (fun h => ⟨0, by rw [h, zero_smul]⟩) (fun h => ⟨1, by rw [h, one_smul]⟩),
      fun ⟨c, hc⟩ => by rw [← hc, wedgeAlt_smul_right, wedgeAlt_self_three, smul_zero]⟩
  rw [hker_eq, finrank_span_singleton hτ]

/-- Boolean degree-6 cubic × cubic corollary: on any finite-dimensional `𝔽₂`-space `E`, if `c₁, c₂ ∈ IsDegLe 3`
with `c₁` having contraction rank `≥ 22` everywhere nonzero, then `IsDegLe 5 (c₁ * c₂) → IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) := by
  have hwedge : wedgeAlt (topFormOn 3 c₁ hc₁) (topFormOn 3 c₂ hc₂) = 0 := by ext v; rw [← f2DerivIter_six_cubic_mul_cubic hc₁ hc₂ v 0]; exact h5 v 0
  rcases (cubic_wedge_cubic_koszul_rigidity (topFormOn 3 c₁ hc₁) hτne hrk).1 (topFormOn 3 c₂ hc₂) hwedge with h0 | hEq
  · left; intro d x
    rw [f2DerivIter_base_indep hc₂ d x]; exact congrArg (fun f : AltFormOn E 3 => f d) h0
  · right; intro d x
    have h1 : f2DerivIter d c₂ 0 = f2DerivIter d c₁ 0 := congrArg (fun f : AltFormOn E 3 => f d) hEq; change f2DerivIter d (c₁ + c₂) x = 0
    rw [f2DerivIter_add, Pi.add_apply, f2DerivIter_base_indep hc₁ d x, f2DerivIter_base_indep hc₂ d x, h1, zmod2_add_self]

/-- **FRONT C INFINITE REALIZATION FAMILY — Galois `tr(det)` on `(𝔽_{2^m})^3 ≅ 𝔽₂^{3m}`:** -/
theorem galois_det3_contraction_rank_exact (m : ℕ) (hm : 1 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; let K := GaloisField 2 m; have hK_dim : finrank (ZMod 2) K = m := GaloisField.finrank 2 (by omega); let V := Fin 3 → K
  have hV_dim : finrank (ZMod 2) V = 3 * m := by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_dim]
  let b : Module.Basis (Fin m) (ZMod 2) K := (Module.finBasis (ZMod 2) K).reindex (finCongr hK_dim); let tr : K →ₗ[ZMod 2] ZMod 2 := b.coord ⟨0, hm⟩
  have htr1 : tr (b ⟨0, hm⟩) = 1 := by simp [tr]
  let detK : V [⋀^Fin 3]→ₗ[K] K := Matrix.detRowAlternating
  let τV : AltFormOn V 3 :=
    { toFun := fun v => tr (detK v)
      map_update_add' := fun v i x y => by rw [detK.map_update_add, map_add]
      map_update_smul' := fun v i c x => by
        have hsm : (c : ZMod 2) • x = (algebraMap (ZMod 2) K c) • x := (algebraMap_smul K c x).symm; rw [hsm, detK.map_update_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]; rfl
      map_eq_zero_of_eq' := fun v {i j} heq hne => by rw [detK.map_eq_zero_of_eq v heq hne, map_zero] }
  have hrkV : ∀ v : V, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τV v).bilin) = 2 * m := fun v hv => by
    let f : K →ₗ[ZMod 2] V :=
      { toFun := fun a => a • v, map_add' := fun a₁ a₂ => add_smul a₁ a₂ v,
        map_smul' := fun c a => funext fun i => by
          change (c • a) * v i = c • (a * v i); rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def] }
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]; intro a ha
      by_contra ha0; exact hv (funext fun i => (smul_eq_zero.mp (congrFun ha i)).resolve_left ha0)
    have hline_dim : finrank (ZMod 2) (LinearMap.range f) = m := by rw [LinearMap.finrank_range_of_inj hinj, hK_dim]
    have hker_eq : LinearMap.ker (contractAlt3 τV v).bilin = LinearMap.range f := by
      ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range, f, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hx; by_contra hnot
        obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
        let α : K := x i₀ * (v i₀)⁻¹; let x' : V := x - α • v
        have hx'i : x' i₀ = 0 := by change x i₀ - (x i₀ * (v i₀)⁻¹) * v i₀ = 0; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one, sub_self]
        have hx'ne : x' ≠ 0 := fun h0 => hnot ⟨α, (sub_eq_zero.mp h0).symm⟩
        obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 3, x' j ≠ 0 := by by_contra h; push Not at h; exact hx'ne (funext h)
        have hij : j₀ ≠ i₀ := fun h => hj₀ (h ▸ hx'i)
        obtain ⟨k₀, hki, hkj⟩ : ∃ k₀ : Fin 3, k₀ ≠ i₀ ∧ k₀ ≠ j₀ := by fin_cases i₀ <;> fin_cases j₀ <;> first | contradiction | decide
        let e_k : V := Pi.single k₀ (1 : K)
        have hdet_eq : detK ![v, x, e_k] = detK ![v, x', e_k] := by
          have h1 : x = x' + α • v := by simp [x']
          have hupd := detK.map_update_add ![v, x', e_k] 1 x' (α • v); have hsm := detK.map_update_smul ![v, v, e_k] 1 α v
          have hzero : detK ![v, v, e_k] = 0 := detK.map_eq_zero_of_eq ![v, v, e_k] (i := 0) (j := 1) rfl (by decide)
          have h2 : Function.update ![v, x', e_k] 1 (x' + α • v) = ![v, x, e_k] := by ext r; fin_cases r <;> simp [h1]
          have h3 : Function.update ![v, x', e_k] 1 x' = ![v, x', e_k] := by ext r; fin_cases r <;> simp
          have h4 : Function.update ![v, x', e_k] 1 (α • v) = Function.update ![v, v, e_k] 1 (α • v) := by ext r; fin_cases r <;> simp
          have h5 : Function.update ![v, v, e_k] 1 v = ![v, v, e_k] := by ext r; fin_cases r <;> simp
          rw [h2, h3, h4, hsm, h5, hzero, smul_zero, add_zero] at hupd; exact hupd
        have hdet_ne : detK ![v, x, e_k] ≠ 0 := by
          rw [hdet_eq]; change (Matrix.of ![v, x', e_k]).det ≠ 0; rw [Matrix.det_fin_three]
          fin_cases i₀ <;> fin_cases j₀ <;> fin_cases k₀ <;> simp_all [e_k, Matrix.of_apply]
        let y : V := ((detK ![v, x, e_k])⁻¹ * b ⟨0, hm⟩) • e_k
        have hdet_y : detK ![v, x, y] = b ⟨0, hm⟩ := by
          have h1 := detK.map_update_smul ![v, x, e_k] 2 ((detK ![v, x, e_k])⁻¹ * b ⟨0, hm⟩) e_k
          have h2 : Function.update ![v, x, e_k] 2 (((detK ![v, x, e_k])⁻¹ * b ⟨0, hm⟩) • e_k) = ![v, x, y] := by ext r; fin_cases r <;> simp [y]
          have h3 : Function.update ![v, x, e_k] 2 e_k = ![v, x, e_k] := by ext r; fin_cases r <;> simp
          rw [h2, h3, smul_eq_mul] at h1; rw [h1]; field_simp
        have h0 := LinearMap.congr_fun hx y; change tr (detK ![v, x, y]) = 0 at h0; rw [hdet_y, htr1] at h0; exact one_ne_zero h0
      · rintro ⟨a, rfl⟩; refine LinearMap.ext fun y => ?_
        change tr (detK ![v, a • v, y]) = 0; have hsm := detK.map_update_smul ![v, v, y] 1 a v; have hzero : detK ![v, v, y] = 0 := detK.map_eq_zero_of_eq ![v, v, y] (i := 0) (j := 1) rfl (by decide)
        have h1 : Function.update ![v, v, y] 1 (a • v) = ![v, a • v, y] := by ext r; fin_cases r <;> simp
        have h2 : Function.update ![v, v, y] 1 v = ![v, v, y] := by ext r; fin_cases r <;> simp
        rw [h1, h2, hzero, smul_zero] at hsm; rw [hsm, map_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (contractAlt3 τV v).bilin
    rw [hV_dim, hker_eq, hline_dim] at hrn; omega
  let eV : V ≃ₗ[ZMod 2] (Fin (3 * m) → ZMod 2) := (Module.finBasis (ZMod 2) V).equivFun.trans (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (finCongr hV_dim).symm)
  refine ⟨τV.compLinearMap eV.symm.toLinearMap, fun v hv => ?_⟩
  have hev_ne : eV.symm v ≠ 0 := fun h0 => hv (by rw [← eV.apply_symm_apply v, h0, map_zero])
  have hpull : (contractAlt3 (τV.compLinearMap eV.symm.toLinearMap) v).bilin = (pullAlt2 eV.symm.toLinearMap (contractAlt3 τV (eV.symm v))).bilin :=
    LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [contractAlt3, pullAlt2, AlternatingMap.compLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg τV (funext fun i => by fin_cases i <;> rfl)
  rw [hpull]
  let Φ : ((Fin (3 * m) → ZMod 2) →ₗ[ZMod 2] ZMod 2) ≃ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun f => f.comp eV.toLinearMap, invFun := fun g => g.comp eV.symm.toLinearMap,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun f => LinearMap.ext fun x => by simp, right_inv := fun g => LinearMap.ext fun x => by simp }
  have hmap : (LinearMap.range (pullAlt2 eV.symm.toLinearMap (contractAlt3 τV (eV.symm v))).bilin).map Φ.toLinearMap =
      LinearMap.range (contractAlt3 τV (eV.symm v)).bilin := by
    ext f; simp only [Submodule.mem_map, LinearMap.mem_range]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hfx⟩ => ⟨eV.symm x, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩,
      fun ⟨x, hfx⟩ => ⟨_, ⟨eV x, rfl⟩, by rw [← hfx]; exact LinearMap.ext fun y => by simp [Φ, pullAlt2]⟩⟩
  rw [← Φ.finrank_map_eq, hmap]; exact hrkV (eV.symm v) hev_ne

/-- Infinite non-vacuous witness corollary: for EVERY `m ≥ 11`, `τ_m ∈ Λ³(𝔽₂^{3m})` has `dim ker(τ_m ∧ ·) = 1`! -/
theorem galois_det3_koszul_rigidity_all_m_ge_11 (m : ℕ) (hm : 11 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3, (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 → finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  obtain ⟨τ, hrk⟩ := galois_det3_contraction_rank_exact m (by omega)
  have hτ_ne : τ ≠ 0 := fun h0 => by
    have h1 := hrk (Pi.single ⟨0, by omega⟩ 1) (by intro h; have := congrFun h ⟨0, by omega⟩; simp at this)
    have h2 : (contractAlt3 τ (Pi.single ⟨0, by omega⟩ 1)).bilin = 0 := LinearMap.ext fun x => LinearMap.ext fun y => by rw [h0]; rfl
    rw [h2, LinearMap.range_zero, finrank_bot] at h1; omega
  obtain ⟨h1, h2⟩ := cubic_wedge_cubic_koszul_rigidity τ hτ_ne fun v hv => by rw [hrk v hv]; omega
  exact ⟨τ, hrk, h1, h2⟩

end FrontCCubicWedgeCubic

end RhoFloor.Frontier.Track39
