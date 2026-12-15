import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Murnaghan–Nakayama for hooks and the cyclic projection. -/
noncomputable section
namespace RhoFloor.Track75
open Equiv Equiv.Perm Finset

/-- The remaining fixed points at the end contribute the hook dimension.
The two recursive calls remove a horizontal strip or a vertical strip. -/
def hookMN (n k : ℕ) : List ℕ → ℚ
  | [] => ((n-1).choose k : ℚ)
  | d :: ds =>
    if d = n then (-1)^k
    else (if d+k < n then hookMN (n-d) k ds else 0) +
      (if d ≤ k then (-1)^(d-1) * hookMN (n-d) (k-d) ds else 0)

theorem hook_row (n : ℕ) (ds : List ℕ) (hs : ds.sum ≤ n) (hp : ∀ d ∈ ds, 0 < d) :
    hookMN n 0 ds = 1 := by
  induction ds generalizing n with
  | nil => simp [hookMN]
  | cons d ds ih =>
    have h := hp d (List.mem_cons_self ..)
    simp only [List.sum_cons] at hs
    rw [hookMN]
    split
    · simp
    · have lt : d + 0 < n := by omega
      have e := ih (n-d) (by omega) (fun j hj => hp j (List.mem_cons_of_mem _ hj))
      simp [show d < n by omega,h.not_ge,e]

variable {a k : ℕ}

/-- Evaluate the hook character, removing a k-cycle first if present. -/
def hookChar (a k : ℕ) (σ : Perm (Fin a ⊕ Fin k)) : ℚ :=
  let ds := σ.cycleType
  hookMN (a+k) k (if k ∈ ds then k :: (ds.erase k).toList else ds.toList)

private theorem cycles_sum (σ : Perm (Fin a)) (τ : Perm (Fin k)) :
    (σ.sumCongr τ).cycleType = σ.cycleType + τ.cycleType := by
  classical
  let L : Fin a ↪ Fin a ⊕ Fin k := Function.Embedding.inl
  let R : Fin k ↪ Fin a ⊕ Fin k := Function.Embedding.inr
  let l := σ.extendDomain L.toEquivRange
  let r := τ.extendDomain R.toEquivRange
  have ll (i : Fin a) : l (.inl i) = .inl (σ i) :=
    σ.extendDomain_apply_image L.toEquivRange i
  have rr (j : Fin k) : r (.inr j) = .inr (τ j) :=
    τ.extendDomain_apply_image R.toEquivRange j
  have lr (j : Fin k) : l (.inr j) = .inr j := by
    apply extendDomain_apply_not_subtype
    rintro ⟨i,e⟩
    cases e
  have rl (i : Fin a) : r (.inl i) = .inl i := by
    apply extendDomain_apply_not_subtype
    rintro ⟨j,e⟩
    cases e
  have hd : l.Disjoint r := by
    rintro (i|j)
    · exact Or.inr (rl i)
    · exact Or.inl (lr j)
  have he : σ.sumCongr τ = l*r := by
    apply Equiv.ext
    rintro (i|j) <;> simp [rl,ll,rr,lr]
  rw [he,hd.cycleType_mul,cycleType_extendDomain,cycleType_extendDomain]

theorem hook_cycle (ha : 1 ≤ a) (hak : a ≤ k) (σ : Perm (Fin a)) :
    hookChar a k (σ.sumCongr (finRotate k)) = (-1)^(k-1) := by
  by_cases hk : 2 ≤ k
  · have hs := σ.sum_cycleType_le
    rw [Fintype.card_fin] at hs
    have h := hook_row a σ.cycleType.toList (by simpa using hs) (by
      intro d hd
      have := one_lt_of_mem_cycleType (Multiset.mem_toList.mp hd)
      omega)
    simp only [hookChar,cycles_sum,cycleType_finRotate_of_le hk]
    rw [add_comm σ.cycleType, Multiset.singleton_add, ite_eq_left (Multiset.mem_cons_self _ _),
      Multiset.erase_cons_head,hookMN]
    simp [show a ≠ 0 by omega,show ¬ k+k < a+k by omega,h]
  · have ha' : a = 1 := by omega
    have hk' : k = 1 := by omega
    subst a k
    have e : σ = 1 := Subsingleton.elim _ _
    have r : finRotate 1 = 1 := Subsingleton.elim _ _
    simp [hookChar,e,r,hookMN]

def cyclicBlock (A : Matrix (Fin a) (Fin a) ℚ) (k : ℕ) :
    Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) ℚ :=
  Matrix.of fun x y => match x,y with
    | .inl i,.inl j => A i j
    | .inr i,.inr j => if finRotate k i = j then 1 else 0
    | _,_ => 0

def hookImm (M : Matrix (Fin a ⊕ Fin k) (Fin a ⊕ Fin k) ℚ) : ℚ :=
  ∑ σ : Perm (Fin a ⊕ Fin k), hookChar a k σ * ∏ i, M i (σ i)

def permanent (A : Matrix (Fin a) (Fin a) ℚ) : ℚ := ∑ σ : Perm (Fin a), ∏ i, A i (σ i)

theorem hook_projection (ha : 1 ≤ a) (hak : a ≤ k) (A : Matrix (Fin a) (Fin a) ℚ) :
    hookImm (cyclicBlock A k) = (-1)^(k-1) * permanent A := by
  let e := fun σ : Perm (Fin a) => σ.sumCongr (finRotate k)
  have he : Function.Injective e := by
    intro σ τ h
    exact Equiv.ext fun i => Sum.inl.inj (Equiv.congr_fun h (.inl i))
  unfold permanent hookImm
  rw [Finset.mul_sum,eq_comm]
  apply Fintype.sum_of_injective e he
  · intro σ hn
    apply mul_eq_zero_of_right
    by_contra h
    have nz (i) : cyclicBlock A k i (σ i) ≠ 0 :=
      fun z => h (prod_eq_zero (mem_univ i) z)
    have l (i : Fin a) : ∃ j, σ (.inl i) = .inl j := by
      have hh := nz (.inl i)
      cases h' : σ (.inl i) with
      | inl j => exact ⟨j,rfl⟩
      | inr j => simp [h',cyclicBlock] at hh
    choose f hf using l
    have inj : Function.Injective f := fun i j h' => Sum.inl.inj (σ.injective
      ((hf i).trans ((congrArg Sum.inl h').trans (hf j).symm)))
    let τ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
    apply hn
    refine ⟨τ, Equiv.ext ?_⟩
    rintro (i|j)
    · exact (hf i).symm
    · have hh := nz (.inr j)
      change Sum.inr (finRotate k j) = σ (.inr j)
      cases h' : σ (.inr j) with
      | inl i => simp [h',cyclicBlock] at hh
      | inr i =>
        simp [h',cyclicBlock] at hh
        exact congrArg Sum.inr (by simpa using hh)
  · intro σ
    unfold e
    rw [hook_cycle ha hak,Fintype.prod_sum_type]
    simp [cyclicBlock]

end RhoFloor.Track75
