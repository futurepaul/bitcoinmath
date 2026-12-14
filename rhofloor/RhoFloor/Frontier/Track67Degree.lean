module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Square-free degree and the parity pairing

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {X I J : Type} {d k : ℕ}
abbrev Layer (I : Type) (d : ℕ) := ↥(Set.powersetCard I d)

def mon (v : I → Word X) (s : Finset I) : Word X := ∏ i ∈ s, v i

@[simp] theorem mon_apply (v : I → Word X) (s : Finset I) (x : X) :
    mon v s x = ∏ i ∈ s, v i x := by simp [mon]

theorem mon_mem (v : I → Word X) {s : Finset I} (hs : s.card ≤ d) :
    mon v s ∈ aff v ^ d := by
  classical
  apply pow_up (aff_one v) hs
  clear hs
  induction s using Finset.induction_on with
  | empty => simp [mon,one_le.mp]
  | @insert i s hi ih =>
    rw [mon, prod_insert hi, card_insert_of_notMem hi, pow_succ']
    exact mul_mem_mul (aff_mem v i) ih

theorem mon_insert (v : I → Word X) (i : I) (s : Finset I) [DecidableEq I] :
    mon v (insert i s) = v i * mon v s := by
  by_cases h : i ∈ s
  · rw [insert_eq_of_mem h, mon, ← mul_prod_erase _ _ h, ← mul_assoc, idem]
  · exact prod_insert h

theorem mon_image [DecidableEq I] (v : I → Word X) (g : J → I) (s : Finset J) :
    mon v (s.image g) = ∏ i ∈ s, v (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mon]
  | @insert i s hi ih => rw [image_insert, mon_insert, ih, prod_insert hi]

theorem degree_induction {v : I → Word X} {f : Word X} (hf : f ∈ aff v ^ d)
    {C : Word X → Prop} (zero : C 0) (add : ∀ a b, C a → C b → C (a+b))
    (base : ∀ s : Finset I, s.card ≤ d → C (mon v s)) : C f := by
  classical
  induction d generalizing C f with
  | zero =>
    rw [pow_zero] at hf
    rcases const_cases hf with rfl|rfl
    · exact zero
    · simpa [mon] using base ∅ (by simp)
  | succ d ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) add
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp ha
    have sub (s : Finset I) (hs : s.card ≤ d) : C (mon v s) := base _ (hs.trans (Nat.le_succ _))
    rw [add_mul]
    apply add
    · rcases const_cases hy with rfl|rfl
      · simpa using zero
      · rw [one_mul]; exact ih hb zero add sub
    clear ha
    unfold lin at hz
    induction hz using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      refine ih (C := fun b => C (v i * b)) hb (by simpa using zero)
        (fun _ _ hu hv => by rw [mul_add]; exact add _ _ hu hv) ?_
      intro s hs
      rw [← mon_insert]
      exact base _ ((card_insert_le ..).trans (by omega))
    | zero => simpa using zero
    | add a b _ _ hu hv => rw [add_mul]; exact add _ _ hu hv
    | smul c a _ hu => rcases bit c with rfl|rfl
                       · simpa using zero
                       · simpa using hu

theorem degree_split [Finite I] {v : I → Word X} {f : Word X} (hf : f ∈ aff v ^ (d+1)) :
    f ∈ aff v ^ d ⊔ lin (fun s : Layer I (d+1) => mon v s.val) := by
  refine degree_induction hf (zero_mem _) (fun _ _ => add_mem) ?_
  intro s hs
  rcases Nat.eq_or_lt_of_le hs with he|hl
  · exact mem_sup_right (lin_mem (fun s : Layer I (d+1) => mon v s.val) ⟨s,he⟩)
  · exact mem_sup_left (mon_mem _ (by omega))

def moment [Fintype X] (a : Word X) : Word X →ₗ[B] B where
  toFun f := ∑ x, a x * f x
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by rcases bit c with rfl|rfl <;> simp

variable [DecidableEq I]
theorem missing_sum [Fintype I] (s : Finset I) (hs : s.card < Fintype.card I) :
    ∑ x : Word I, ∏ i ∈ s, x i = 0 := by
  classical
  obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card (t := univ) (by simpa using hs)
  let e : Word I := Pi.single i 1
  apply sum_involution (fun x _ => x + e)
  · intro x _
    have eq : ∏ j ∈ s, (x + e) j = ∏ j ∈ s, x j := by
      apply prod_congr rfl
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact hi.2 hj
      simp [e,ne]
    rw [eq,twice]
  · intro x _ _ h
    have he : e = 0 := add_left_cancel (h.trans (add_zero x).symm)
    simpa [e] using congrFun he i
  · intros; exact mem_univ _
  · intros; simp [add_assoc]

theorem low_sum [Fintype I] {f : Word (Word I)} (hf : f ∈ aff (coords id) ^ d)
    (hd : d < Fintype.card I) : ∑ x, f x = 0 := by
  refine degree_induction (C := fun f => ∑ x, f x = 0) hf (by simp)
    (fun a b ha hb => by simp [sum_add_distrib,ha,hb]) ?_
  intro s hs
  simpa [coords] using missing_sum s (hs.trans_lt hd)

theorem low_moment [Fintype I] {a f : Word (Word I)}
    (ha : a ∈ aff (coords id) ^ k) (hf : f ∈ aff (coords id) ^ d)
    (hd : k + d < Fintype.card I) : moment a f = 0 := by
  exact low_sum (f := a * f) (by rw [pow_add]; exact mul_mem_mul ha hf) hd

end RhoFloor.Track67
