module

public import RhoFloor.Frontier.Track95Coefficient
public import RhoFloor.Frontier.Track95Phase

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n q : ℕ}

def weight (f : Cube n → F) := ∑ x, if f x = 0 then (0:ℕ) else 1

theorem support_bound {B : Finset ℕ} (f : Cube n → F)
    (h : ∀ y : Cube n, top B (fun a => f (unheap (y+toggleSet a))) = 1) :
    2^n ≤ 2^B.card * weight f := by
  let w := fun x => if f x = 0 then (0:ℕ) else 1
  have e (a : Finset ℕ) : ∑ y, w (unheap (y+toggleSet a)) = weight f :=
    Equiv.sum_comp ((Equiv.addRight (toggleSet a)).trans (heap n).symm) w
  calc
    _ = ∑ _y : Cube n, (1:ℕ) := by simp
    _ ≤ ∑ y : Cube n, ∑ a ∈ B.powerset, w (unheap (y+toggleSet a)) := by
      apply sum_le_sum
      intro y _
      obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero ((h y).trans_ne one_ne_zero)
      exact le_trans (by simp [w,he]) (single_le_sum (f := fun a => w (unheap (y+toggleSet a)))
        (fun _ _ => Nat.zero_le _) ha)
    _ = _ := by rw [sum_comm]; simp [e,card_powerset]

theorem difference_cost (v : Fin q → Cube n) (f g : Cube n → F)
    (hg : ∀ x, multi v g x = 0) :
    weight (multi v f) ≤ 2^q*weight (fun x => f x+g x) := by
  let w := fun x => if f x+g x = 0 then (0:ℕ) else 1
  have e (t) : ∑ x, w (x+blend v t) = weight (fun x => f x+g x) :=
    Equiv.sum_comp (Equiv.addRight (blend v t)) w
  refine le_trans (b := ∑ x, ∑ t, w (x+blend v t)) ?_ (by rw [sum_comm]; simp [e])
  apply sum_le_sum
  intro x _
  split
  · exact Nat.zero_le _
  next hn =>
    have he : ∑ t, (f (x+blend v t)+g (x+blend v t)) ≠ 0 := by
      rw [sum_add_distrib,← multi,← multi,hg,add_zero]; exact hn
    obtain ⟨t,ht,h⟩ := exists_ne_zero_of_sum_ne_zero he
    exact le_trans (by simp [w,h]) (single_le_sum (f := fun t => w (x+blend v t))
      (fun _ _ => Nat.zero_le _) ht)

theorem heap_obstruction (hq : 0 < q) (U : Fin q → Submodule F (Cube n))
    (large : ∀ i, q*(height n+3)+1 ≤ Module.finrank F (U i)) :
    ∃ v : Fin q → Cube n, (∀ i, v i ∈ U i) ∧
      2^n ≤ 2^(q*height n)*weight (multi v rootBit) ∧
      ∀ g : Cube n → F, (∀ x, multi v g x = 0) →
        2^n ≤ 2^(q*height n)*2^q*weight (fun x => rootBit x+g x) := by
  obtain ⟨p,v,h,ha⟩ := pivot_selection U large
  obtain ⟨B,hb,he⟩ := full_coefficient hq v p
    (fun i => ⟨(h i).1,(h i).2.1,(h i).2.2.2⟩) ha
  have e := (support_bound _ he).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))
  refine ⟨v,fun i => (h i).2.2.1,e,fun g hg => e.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (difference_cost _ _ _ hg)

theorem multi_succ (v : Fin (q+1) → Cube n) (f : Cube n → F) (x : Cube n) :
    multi v f x = multi (fun i => v i.succ) (diff f (v 0)) x := by
  rw [multi,cube_sum,add_comm,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have e (a : F) : blend v (push a t) = a • v 0 + blend (fun i => v i.succ) t := by
    rw [blend,Fin.sum_univ_succ]
    simp [push,blend]
  rw [e,e,zero_smul,one_smul,zero_add,diff,← add_assoc,add_right_comm x (v 0)]

theorem multi_zero (v : Fin 0 → Cube n) (f : Cube n → F) (x : Cube n) :
    multi v f x = f x := by simp [multi,blend]

theorem quadratic_distance (U : Submodule F (Cube n))
    (large : 3*(height n+3)+1 ≤ Module.finrank F U)
    (g : Cube n → F) (piece : ∀ x, Deg 2 (fun u : U => g (x+u.val))) :
    2^n ≤ 2^(3*height n)*8*weight (fun x => rootBit x+g x) := by
  obtain ⟨v,hv,_,he⟩ := heap_obstruction (by decide : 0 < 3) (fun _ => U) (fun _ => large)
  refine he g (fun x => ?_)
  have t := piece x ⟨v 0,hv 0⟩ ⟨v 1,hv 1⟩ ⟨v 2,hv 2⟩ 0
  rw [multi_succ,multi_succ,multi_succ,multi_zero]
  simp only [diff,Submodule.coe_add,Submodule.coe_zero,add_zero,← add_assoc x] at t ⊢
  exact (congrArg (fun a => a + _) t).trans (twice _)

theorem direct_distance {r s : ℕ} (a : Cube n →ₗ[F] Cube r) (b : Cube n →ₗ[F] Cube s)
    (ha : 4*(height n+3)+1 ≤ Module.finrank F a.ker)
    (hb : 4*(height n+3)+1 ≤ Module.finrank F b.ker)
    (c : Cube r) (d : Cube s) (f : Cube r → Cube s → F) (hf : direct f) :
    2^n ≤ 2^(4*height n)*16*weight (fun x => rootBit x+f (a x+c) (b x+d)) := by
  let U := fun i : Fin 4 => if i.val < 2 then a.ker else b.ker
  obtain ⟨v,hv,_,he⟩ := heap_obstruction (by decide : 0 < 4) U
    (fun i => by fin_cases i <;> first | exact ha | exact hb)
  refine he (fun x => f (a x+c) (b x+d)) (fun x => ?_)
  have a0 : a (v 0) = 0 := LinearMap.mem_ker.mp (show v 0 ∈ a.ker from hv 0)
  have a1 : a (v 1) = 0 := LinearMap.mem_ker.mp (show v 1 ∈ a.ker from hv 1)
  have b2 : b (v 2) = 0 := LinearMap.mem_ker.mp (show v 2 ∈ b.ker from hv 2)
  have b3 : b (v 3) = 0 := LinearMap.mem_ker.mp (show v 3 ∈ b.ker from hv 3)
  have h := (fourth_criterion f).mp hf (a (v 2)) (a (v 3)) (b (v 0)) (b (v 1))
    (a x+c) (b x+d)
  rw [multi_succ,multi_succ,multi_succ,multi_succ,multi_zero]
  change diff (diff (diff (diff (fun z => f (a z+c) (b z+d)) (v 0)) (v 1)) (v 2)) (v 3) x = 0
  simp only [second,diff,map_add,a0,a1,b2,b3,add_zero,add_right_comm _ _ c,
    add_right_comm _ _ d] at h ⊢
  exact h

end RhoFloor.Track95
