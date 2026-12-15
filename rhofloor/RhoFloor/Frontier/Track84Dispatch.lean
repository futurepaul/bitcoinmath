module

public import RhoFloor.Frontier.Track84Parity

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {s : ℕ} {a : Fin s} {f : Bool → Fin s → Word (Word (Target s))}

def routed (f : Bool → Fin s → Word (Word (Target s))) (y : Word (Target s)) (l : Bool) (i : Fin s) :=
  checkBit i y + f l i y

theorem routed_parity (h : Routes s f) (y : Word (Target s)) (l : Bool) :
    ∑ i, routed f y l i = ∑ i, y (.inl (l,i)) := by
  have he := congrFun (h.1 l) y
  simp only [charge,Pi.add_apply,Finset.sum_apply] at he
  simp only [routed,sum_add_distrib,he,add_left_comm (∑ i, checkBit i y),twice,add_zero]
  rfl

theorem routed_product (h : Routes s f) (x : Word (Domain a)) (i : Fin s) :
    let y := parityMap a x
    routed f y false i * routed f y true i = checkBit i y := by
  let y := parityMap a x
  have he (l : Bool) (hn : f l i y ≠ 0) : checkBit i y = 0 := by
    obtain ⟨hc,hh⟩ := h.2 l i y hn
    by_contra hne
    have ho (j : Fin s) : checkBit j y = 1 :=
      (bit _).resolve_left (fun e => hne (hh j e).1)
    apply hc
    rw [charge_at x i (fun j _ => ho j),supplied x i (ho i) l,ho i,twice]
  dsimp only
  change (checkBit i y + f false i y) * (checkBit i y + f true i y) = checkBit i y
  by_cases h0 : f false i y = 0
  · by_cases h1 : f true i y = 0
    · rw [h0,h1,add_zero]; exact (show ∀ b : B, b*b = b by decide) _
    rw [h0,he _ h1,zero_add,zero_mul]
  by_cases h1 : f true i y = 0
  · rw [h1,he _ h0,add_zero,mul_zero]
  have hj (j : Fin s) (hne : j ≠ i) : checkBit j y = 1 := by
    apply (bit _).resolve_left
    intro e
    exact hne (le_antisymm ((h.2 true i y h1).2 j e).2 ((h.2 false i y h0).2 j e).2)
  have hl (l : Bool) (hn : f l i y ≠ 0) : lane x l i = 1 := by
    have hh := (h.2 l i y hn).1
    rw [charge_at x i hj l,he _ hn,add_zero] at hh
    exact (bit _).resolve_left hh
  have hh := he false h0
  change lane x false i * lane x true i = 0 at hh
  rw [hl _ h0,hl _ h1,one_mul] at hh
  contradiction

theorem parity_upper (a : Fin s) :
    ∃ G, SectionOf (parityMap a) G ∧ Computes G (2*s-2) := by
  obtain ⟨P,p,f,h,hf⟩ := routes_exist (show 1 ≤ s by have := a.isLt; omega)
  let G (y : Word (Target s)) := restore a y (routed f y)
  refine ⟨G,?_,_,p,aff_le ((aff_one _).trans p.le) ?_⟩
  · intro x
    funext i
    rcases i with i|i
    · rfl
    let y := parityMap a x
    change lane (restore a y (routed f y)) false i * lane (restore a y (routed f y)) true i =
      checkBit i y
    rw [restore_lane (routed_parity h y),restore_lane (routed_parity h y)]
    exact routed_product h x i
  let v := coords (id : Word (Target s) → _)
  rintro (i|⟨l,i⟩)
  · exact p.le (aff_mem v (.inl i))
  exact add_mem (p.le (aff_mem v (.inl (l,i.val))))
    (add_mem (p.le (aff_mem v (.inr i.val))) (hf _ _))

def hole (p : Fin s) (c : B) (j : Fin s) := if j = p then c else 1

theorem hole_sum (p q : Fin s) (c : B) :
    ∑ i, hole p c i = ∑ i, hole q c i := by
  have h (p : Fin s) : ∑ i, hole p c i = c + (s-1 : ℕ) • (1 : B) := by
    rw [← add_sum_erase _ _ (mem_univ p)]
    simp only [hole,ite_true]
    rw [sum_congr rfl (g := fun _ => (1 : B)) (fun i hi => ite_eq_right (mem_erase.mp hi).1),
      sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  rw [h,h]

def vertex (a p : Fin s) (l : Bool) (c : B) : Word (Target s) :=
  Sum.elim (fun j => hole a (if j.1 = l then c else 0) j.2) (hole p 0)

theorem vertex_forced (a p : Fin s) (l : Bool) (c : B) :
    let y := vertex a p l c
    (∃ x, parityMap a x = y) ∧ ∀ x, parityMap a x = y →
      ∀ r i, lane x r i = hole p (if r = l then c else 0) i := by
  let y := vertex a p l c
  let v (r : Bool) := hole p (if r = l then c else 0)
  have hh (r) : ∑ i, v r i = ∑ i, y (.inl (r,i)) := hole_sum p a _
  constructor
  · refine ⟨restore a y v,?_⟩
    ext (j|i)
    · rfl
    change lane (restore a y v) false i * lane (restore a y v) true i = hole p 0 i
    rw [restore_lane hh,restore_lane hh]
    cases l <;> by_cases h : i = p <;> simp [v,hole,h]
  intro x hx r
  have he : lane x r = v r := by
    apply agree_sum p
    · rw [lane_sum,hh]
      exact sum_congr rfl fun i _ => congrFun hx (.inl (r,i))
    intro j hj
    have hg : checkBit j (parityMap a x) = 1 := by rw [hx]; simp [vertex,checkBit,hole,hj]
    rw [supplied x j hg r]
    simp [v,hole,hj]
  exact congrFun he

end RhoFloor.Track84
