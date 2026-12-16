module

public import RhoFloor.Frontier.Track95Pivots

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n : ℕ}

def moved (y v : Cube n) (i : ℕ) :=
  if i = 1 then node y 2 * node y 3 + rootBit (unheap y+v) else node (heap n (unheap y+v)) i

theorem delta_equation (y v : Cube n) (i : ℕ) (hi : 1 ≤ i) (hm : i ≤ 2*(n/2)+1) :
    moved y v i = node y i + rawBit v i +
      node y (2*i) * node y (2*i+1) + moved y v (2*i) * moved y v (2*i+1) := by
  by_cases h : i = 1
  · subst i
    simp [moved,rootBit,node,rawBit]
  let z := heap n (unheap y+v)
  have e := heap_equation z i (by omega)
  rw [show unheap z = unheap y+v from (heap n).symm_apply_apply _,raw_add,
    heap_equation y i (by omega)] at e
  simp only [moved,show 2*i ≠ 1 by omega,show 2*i+1 ≠ 1 by omega,h,ite_false]
  change node z i = _ + node z (2*i)*node z (2*i+1)
  rw [show node z i = rawBit z i by simp [node,hm],show node y i = rawBit y i by simp [node,hm]]
  rw [add_right_comm (rawBit y i),e,cancel]

theorem subtree_local (y z v w : Cube n) (i : ℕ) (hi : 1 ≤ i)
    (hy : ∀ j, below i j → node y j = node z j)
    (hv : ∀ j, below i j → rawBit v j = rawBit w j) :
    moved y v i = moved z w i := by
  by_cases hm : i ≤ 2*(n/2)+1
  · have E (j) (hj : below i j) (lt : i < j) : moved y v j = moved z w j :=
      subtree_local y z v w j (by omega)
        (fun k hk => hy k (below_trans hj hk)) (fun k hk => hv k (below_trans hj hk))
    rw [delta_equation _ _ i hi hm,delta_equation z w i hi hm,hy i (self_below i),
      hv i (self_below i),hy _ (left_below i),hy _ (right_below i),
      E _ (left_below i) (by omega),E _ (right_below i) (by omega)]
  simp [moved,node,hm,show i ≠ 1 by omega]
termination_by 2*(n/2)+2-i

def toggleSet (s : Finset ℕ) : Cube n := fun i => if i.val+2 ∈ s then 1 else 0

theorem toggle_node (y : Cube n) (s : Finset ℕ) {i : ℕ}
    (hi : 2 ≤ i) (hm : i ≤ 2*(n/2)+1) :
    node (y+toggleSet s) i = node y i + if i ∈ s then 1 else 0 := by
  have hin : i ≤ n+1 := by omega
  simp [node,rawBit,hi,hm,hin,toggleSet,Nat.sub_add_cancel hi]

theorem toggle_outside (y : Cube n) (a b : Finset ℕ) (j : ℕ) (hj : j ∉ b) :
    node (y+toggleSet (a ∪ b)) j = node (y+toggleSet a) j := by
  unfold node rawBit
  split
  · split
    next h => simp [toggleSet,Nat.sub_add_cancel h.1,hj]
    rfl
  rfl

theorem boundary_flip (y v : Cube n) {i : ℕ} (hi : 2 ≤ i) (hm : i ≤ 2*(n/2)+1) :
    moved (y+toggleSet {i}) v i = moved y v i + 1 := by
  have e (j : ℕ) (hj : i < j) : node (y+toggleSet {i}) j = node y j := by
    simpa [show (toggleSet ∅ : Cube n) = 0 by ext; simp [toggleSet]] using
      toggle_outside y ∅ {i} j (by simp [hj.ne'])
  have eq (j) (hj : i < j) : moved (y+toggleSet {i}) v j = moved y v j :=
    subtree_local _ _ _ _ _ (by omega) (fun _ h => e _ (hj.trans_le (below_le h))) (fun _ _ => rfl)
  rw [delta_equation _ _ i (by omega) hm,delta_equation y v i (by omega) hm,
    toggle_node _ _ hi hm,e (2*i) (by omega),e (2*i+1) (by omega),
    eq (2*i) (by omega),eq (2*i+1) (by omega),ite_eq_left (mem_singleton_self i)]
  ac_rfl

def top (B : Finset ℕ) (f : Finset ℕ → F) := ∑ t ∈ B.powerset, f t

theorem top_add (B : Finset ℕ) (f g : Finset ℕ → F) :
    top B (fun t => f t + g t) = top B f + top B g := sum_add_distrib

theorem top_const {B : Finset ℕ} (h : B.Nonempty) (a : F) : top B (fun _ => a) = 0 := by
  rw [top,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,
    show ((2:ℕ) : F) = 0 by decide,zero_pow (card_pos.mpr h).ne',zero_mul]

theorem top_product {A B : Finset ℕ} (hd : Disjoint A B) (f g : Finset ℕ → F)
    (sep : ∀ a ⊆ A, ∀ b ⊆ B, f (a ∪ b) = f a ∧ g (a ∪ b) = g b) :
    top (A ∪ B) (fun t => f t*g t) = top A f * top B g := by
  rw [top,top,top,sum_mul_sum,← sum_product']
  symm
  refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun s _ => (s ∩ A,s ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product,mem_powerset] at hp
    exact mem_powerset.mpr (union_subset_union hp.1 hp.2)
  · intro s _
    simp only [mem_product,mem_powerset]
    exact ⟨inter_subset_right,inter_subset_right⟩
  · rintro ⟨a,b⟩ h
    simp only [mem_product,mem_powerset] at h
    have ha := disjoint_iff_inter_eq_empty.mp (hd.mono_left h.1)
    have hb := disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h.2)
    simp [union_inter_distrib_right,ha,hb,inter_eq_left.mpr h.1,inter_eq_left.mpr h.2]
  · intro s hs
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hs)]
  · rintro ⟨a,b⟩ h
    simp only [mem_product,mem_powerset] at h
    rw [(sep a h.1 b h.2).1,(sep a h.1 b h.2).2]

end RhoFloor.Track95
