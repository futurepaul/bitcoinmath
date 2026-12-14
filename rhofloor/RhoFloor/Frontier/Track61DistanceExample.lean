module

public import RhoFloor.Frontier.Track58GrassmannianBorderDC

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

namespace Distance
open Polynomial
abbrev Points := Fin 7 ⊕ Fin 10
abbrev Polys (k : ℕ) := degreeLT ℂ (k+1)

def word (k l : ℕ) : (Polys k × Polys l) →ₗ[ℂ] (Points → ℂ) where
  toFun z := Sum.elim (fun i => z.1.val.eval (i.val : ℂ)) (fun i => z.2.val.eval (i.val : ℂ))
  map_add' := by intros; funext x; cases x <;> simp
  map_smul' := by intros; funext x; cases x <;> simp

def code (k l : ℕ) := (word k l).range

variable {n k l r s : ℕ}

theorem degree_bound (p : Polys k) : p.val.natDegree ≤ k := by
  by_cases h : p.val = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp p.property))

theorem support_bound (p : Polys k) (h : p ≠ 0) (n : ℕ) :
    n ≤ k + (univ.filter fun i : Fin n => p.val.eval (i.val : ℂ) ≠ 0).card := by
  let f : Fin n → ℂ := fun i => i.val
  have hi : Function.Injective f := fun i j he =>
    Fin.ext (Nat.cast_injective (R := ℂ) he)
  let S := univ.filter fun i : Fin n => p.val.eval (i.val : ℂ) = 0
  have hh : (S.image f).val ⊆ p.val.roots := by
    intro a ha
    change a ∈ S.image f at ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_roots (show p.val ≠ 0 from fun h' => h (Subtype.ext h'))).mpr (mem_filter.mp hi).2
  have he := (card_le_degree_of_subset_roots hh).trans (degree_bound p)
  rw [card_image_of_injective _ hi] at he
  have hc := card_filter_add_card_filter_not (s := univ) (fun i : Fin n => p.val.eval (i.val : ℂ) = 0)
  rw [card_univ,Fintype.card_fin] at hc
  exact hc.symm.le.trans (Nat.add_le_add_right he _)

theorem detect (p : Polys k) (hn : k < n) (h : ∀ i : Fin n, p.val.eval (i.val : ℂ) = 0) :
    p = 0 := by
  by_contra he
  have hh := support_bound p he n
  simp [h] at hh
  omega

theorem code_dimension (hk : k < 7) (hl : l < 10) : finrank ℂ (code k l) = k+1+(l+1) := by
  have hi : (word k l).ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have h := LinearMap.mem_ker.mp hz
    exact Prod.ext (detect z.1 hk (fun i => congrFun h (.inl i)))
      (detect z.2 hl (fun i => congrFun h (.inr i)))
  unfold code
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hi),Module.finrank_prod,
    (degreeLTEquiv ℂ (k+1)).finrank_eq,(degreeLTEquiv ℂ (l+1)).finrank_eq,
    Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]

theorem code_distance (x : Points → ℂ) (hx : x ∈ code 1 5) (hne : x ≠ 0) :
    5 ≤ (univ.filter fun i => x i ≠ 0).card := by
  obtain ⟨⟨p,q⟩,rfl⟩ := hx
  by_cases h : p = 0
  · have hq : q ≠ 0 := by
      rintro rfl
      exact hne (by rw [h]; exact map_zero _)
    have hs := support_bound q hq 10
    refine le_trans (by omega : 5 ≤ (univ.filter fun i : Fin 10 => q.val.eval (i.val : ℂ) ≠ 0).card) ?_
    exact card_le_card_of_injOn Sum.inr (fun i hi => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hi).2⟩) (fun _ _ _ _ he => Sum.inr.inj he)
  have hs := support_bound p h 7
  refine le_trans (by omega : 5 ≤ (univ.filter fun i : Fin 7 => p.val.eval (i.val : ℂ) ≠ 0).card) ?_
  exact card_le_card_of_injOn Sum.inl (fun i hi => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hi).2⟩) (fun _ _ _ _ he => Sum.inl.inj he)

def times (p : Polys k) (q : Polys r) : Polys (k+r) :=
  ⟨p.val*q.val,mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by
    exact_mod_cast Nat.lt_succ_of_le (natDegree_mul_le.trans (Nat.add_le_add
      (degree_bound p) (degree_bound q)))))⟩

theorem code_mul : code k l * code r s ≤ code (k+r) (l+s) := by
  rw [Submodule.mul_le]
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  refine ⟨(times u.1 v.1,times u.2 v.2),?_⟩
  funext i
  cases i <;> simp [word,times]

def first : ℂ[X] →ₗ[ℂ] (Points → ℂ) where
  toFun p := Sum.elim (fun i => p.eval (i.val : ℂ)) (fun _ => 0)
  map_add' := by intros; funext x; cases x <;> simp
  map_smul' := by intros; funext x; cases x <;> simp

def last : ℂ[X] →ₗ[ℂ] (Points → ℂ) where
  toFun p := Sum.elim (fun _ => 0) (fun i => p.eval (i.val : ℂ))
  map_add' := by intros; funext x; cases x <;> simp
  map_smul' := by intros; funext x; cases x <;> simp

theorem cubic_span (L : ℂ[X] →ₗ[ℂ] (Points → ℂ)) (hm : ∀ x y, L (x*y) = L x * L y)
    (h : ∀ p : Polys k, L p.val ∈ code 1 5)
    (p : Polys r) (hr : r ≤ 3*k) : L p.val ∈ code 1 5 ^ 3 := by
  have hl (j : ℕ) (hj : j ≤ k) : L (X^j) ∈ code 1 5 := by
    apply h ⟨_,mem_degreeLT.mpr ?_⟩
    rw [degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hj
  have he := p.val.as_sum_range_C_mul_X_pow
  rw [he,map_sum]
  apply Submodule.sum_mem
  intro i hi
  have := mem_range.mp hi
  have := degree_bound p
  let u := min i k
  let v := min (i-k) k
  let w := i-2*k
  have he' : i = u+v+w := by unfold u v w; omega
  rw [← Polynomial.smul_eq_C_mul,map_smul]
  apply smul_mem
  rw [he',pow_add,pow_add,hm,hm,pow_succ,sq]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (hl u (min_le_right _ _))
    (hl v (min_le_right _ _))) (hl w (by unfold w; omega))

theorem cubic_exact : code 1 5 ^ 3 = code 3 9 := by
  apply le_antisymm
  · rw [pow_succ,sq,Submodule.mul_le]
    intro x hx y hy
    obtain ⟨a,ha⟩ := code_mul hx
    obtain ⟨b,hb⟩ := hy
    let p := times a.1 b.1
    let z : Fin 10 → ℂ := fun i => x (.inr i) * y (.inr i)
    let L : Polys 9 →ₗ[ℂ] (Fin 10 → ℂ) := {
      toFun := fun q i => q.val.eval (i.val : ℂ)
      map_add' := by intros; funext i; simp
      map_smul' := by intros; funext i; simp }
    have hi : L.ker = ⊥ := by
      apply eq_bot_iff.mpr
      intro q hq
      exact detect q (by decide : 9 < 10) (fun i => congrFun (LinearMap.mem_ker.mp hq) i)
    have ht : L.range = ⊤ := eq_of_le_of_finrank_le le_top (by
      rw [finrank_top,LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hi),
        (degreeLTEquiv ℂ (9+1)).finrank_eq,Module.finrank_pi])
    obtain ⟨q,hq⟩ := LinearMap.range_eq_top.mp ht z
    refine ⟨(p,q),?_⟩
    funext i
    cases i with
    | inl i => rw [← ha,← hb]; simp [p,word,times]
    | inr i => exact congrFun hq i
  · rintro _ ⟨⟨p,q⟩,rfl⟩
    have h₁ : first p.val ∈ code 1 5 ^ 3 := cubic_span first
      (by intros; funext x; cases x <;> simp [first])
      (fun z : Polys 1 => ⟨(z,0),by funext i; cases i <;> simp [first,word]⟩) p le_rfl
    have h₂ : last q.val ∈ code 1 5 ^ 3 := cubic_span last
      (by intros; funext x; cases x <;> simp [last])
      (fun z : Polys 5 => ⟨(0,z),by funext i; cases i <;> simp [last,word]⟩) q (by decide)
    rw [show word 3 9 (p,q) = first p.val + last q.val by
      funext i; cases i <;> simp [first,last,word]]
    exact add_mem h₁ h₂


theorem distance_counterexample :
    Fintype.card Points = 17 ∧ finrank ℂ (code 1 5) = 8 ∧
    (∀ x ∈ code 1 5, x ≠ 0 → 5 ≤ (univ.filter fun i => x i ≠ 0).card) ∧
    finrank ℂ (code 1 5 ^ 3 : Space Points) = 14 ∧
    finrank ℂ (code 1 5 ^ 3 : Space Points) < min (Fintype.card Points) (2*finrank ℂ (code 1 5)) := by
  have h := code_dimension (by decide : 1 < 7) (by decide : 5 < 10)
  have hc : finrank ℂ (code 1 5 ^ 3 : Space Points) = 14 :=
    cubic_exact ▸ code_dimension (by decide : 3 < 7) (by decide : 9 < 10)
  refine ⟨by simp [Points],h,code_distance,hc,?_⟩
  rw [hc,h]; simp [Points]

end Distance

end
end RhoFloor.Track61
