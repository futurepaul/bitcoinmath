module

public import RhoFloor.Frontier.Track93Geometry
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

open Equiv
variable {α : Type} [DecidableEq α] [Fintype α]

theorem swap_change (P : Perm α) (a b : α) (f h : Word α) :
    moment f (h ∘ (P * swap a b)) + moment f (h ∘ P) =
    (f a + f b) * (h (P a) + h (P b)) := by
  by_cases he : a = b
  · subst b; simp
  change (∑ i, f i * h (P (swap a b i))) + (∑ i, f i * h (P i)) = _
  rw [← sum_add_distrib, ← sum_subset (subset_univ ({a,b} : Finset α)) (by
    intro x _ hx
    simp at hx
    rw [swap_apply_of_ne_of_ne hx.1 hx.2, twice])]
  rw [sum_pair he,swap_apply_left,swap_apply_right,add_mul,mul_add,mul_add]
  ac_rfl

theorem cycle_change (L : List α) (hl : L.Nodup) (f h : Word α) :
    moment f (h ∘ L.formPerm) + moment f h =
      ∑ i ∈ L.toFinset.attach, f i * (h i + h (L.next i (List.mem_toFinset.mp i.property))) := by
  change (∑ i, f i * h (L.formPerm i)) + (∑ i, f i * h i) = _
  rw [← sum_add_distrib, ← sum_subset (subset_univ L.toFinset) (by
    intro x _ hx
    rw [List.formPerm_apply_of_notMem (mt List.mem_toFinset.mpr hx),twice])]
  conv_lhs => rw [← Finset.sum_attach]
  apply sum_congr rfl
  intro x _
  rw [List.formPerm_apply_mem_eq_next hl _ (List.mem_toFinset.mp x.property),mul_add,add_comm]

theorem cycle_sign {L : List α} (hl : L.Nodup) (hn : 2 ≤ L.length) :
    Perm.sign L.formPerm = -(-1)^L.length := by
  rw [(List.isCycle_formPerm hl hn).sign,
    L.support_formPerm_of_nodup hl (by intro x h; simp [h] at hn),
    List.toFinset_card_of_nodup hl]

def finish (L : List α) (z x y : α) : Perm α :=
  if Even (L ++ [z,x,y]).length then (L ++ [z]).formPerm * swap x y
  else (L ++ [z,x,y]).formPerm

theorem split_even {L : List α} {z x y : α} (hl : (L ++ [z]).Nodup)
    (hn : 2 ≤ (L ++ [z]).length) (fresh : x ∉ L ++ [z]) (last : y ∉ L ++ [z,x]) :
    Perm.sign (finish L z x y) = 1 ∧
    ∀ a, a ≠ z → a ≠ y → finish L z x y a = (L ++ [z,x,y]).formPerm a := by
  have ne : x ≠ y := by intro e; subst y; simp at last
  have hz : z ≠ x := by intro e; subst x; simp at fresh
  have hy : z ≠ y := by intro e; subst y; simp at last
  have e : (L ++ [z,x,y]).formPerm = (L ++ [z]).formPerm * swap z x * swap x y := by
    rw [show L ++ [z,x,y] = (L ++ [z]) ++ [x,y] by simp,List.formPerm_append_pair,
      show (L ++ [z]) ++ [x] = L ++ [z,x] by simp,List.formPerm_append_pair]
  have len : (L ++ [z,x,y]).length = (L ++ [z]).length + 2 := by simp
  unfold finish
  split
  next he =>
    rw [len,Nat.even_add] at he
    have ev := he.mpr (by decide)
    refine ⟨by rw [map_mul,cycle_sign hl hn,ev.neg_one_pow,Perm.sign_swap ne,neg_mul_neg,one_mul],?_⟩
    intro a ha hb
    rw [e,Perm.mul_apply,Perm.mul_apply,Perm.mul_apply]
    by_cases ax : a = x
    · rw [ax,swap_apply_left,swap_apply_of_ne_of_ne hy.symm ne.symm]
    rw [swap_apply_of_ne_of_ne ax hb,swap_apply_of_ne_of_ne ha ax]
  next he =>
    have odd := Nat.not_even_iff_odd.mp he
    rw [len,Nat.odd_add] at odd
    have ho := odd.mpr (by decide)
    refine ⟨?_,fun _ _ _ => rfl⟩
    rw [e,map_mul,map_mul,cycle_sign hl hn,ho.neg_one_pow,Perm.sign_swap ne,Perm.sign_swap hz]
    simp

variable {n k r : ℕ}

theorem no_returns {X H : Finset (Cube n)} {P : Perm (Cube n)}
    (fix : ∀ a, a ∉ X → a ∉ H → P a = a)
    {f h : Word (Cube n)} (hf : f ∈ Poly n r) (hh : h ∈ Poly n (k+1))
    (hr : r+k+1 < n) (hz : ∀ x ∈ H, f x = 0) :
    moment f (h ∘ P) = ∑ x ∈ X, f x * (h x + h (P x)) := by
  have idzero := low_moment hf hh (by rw [Fintype.card_fin]; omega)
  rw [sum_subset (subset_univ X) (by
    intro x _ hx
    by_cases hm : x ∈ H
    · rw [hz x hm,zero_mul]
    rw [fix x hx hm,twice,mul_zero])]
  simp only [mul_add,sum_add_distrib]
  change _ = moment f h + moment f (h ∘ P)
  rw [idzero,zero_add]

end RhoFloor.Track93
