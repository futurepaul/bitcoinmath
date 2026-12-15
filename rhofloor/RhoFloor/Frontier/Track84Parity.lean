module

public import RhoFloor.Frontier.Track84Batch

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {s : ℕ} {a : Fin s}

abbrev Domain (a : Fin s) := (Bool × Fin s) ⊕ (Bool × Controls a)
abbrev Target (s : ℕ) := (Bool × Fin s) ⊕ Fin s

def lane (x : Word (Domain a)) (l : Bool) (i : Fin s) :=
  x (.inl (l,i)) + if hi : i ≠ a then x (.inr (l,⟨i,hi⟩))
    else ∑ j : Controls a, x (.inr (l,j))

def parityMap (a : Fin s) (x : Word (Domain a)) : Word (Target s) :=
  Sum.elim (fun p => x (.inl p)) (fun i => lane x false i * lane x true i)

def restore (a : Fin s) (y : Word (Target s)) (v : Bool → Cube s) : Word (Domain a) :=
  Sum.elim (fun p => y (.inl p)) (fun p => y (.inl (p.1,p.2.val)) + v p.1 p.2.val)

theorem lane_sum (x : Word (Domain a)) (l : Bool) :
    ∑ i, lane x l i = ∑ i, x (.inl (l,i)) := by
  let f (i : Fin s) := if hi : i ≠ a then x (.inr (l,⟨i,hi⟩))
    else ∑ j : Controls a, x (.inr (l,j))
  change ∑ i, (x (.inl (l,i)) + f i) = _
  rw [sum_add_distrib,← add_sum_erase _ f (mem_univ a),
    sum_subtype (F := inferInstanceAs (Fintype (Controls a))) _ (p := fun i => i ≠ a) (by simp) f]
  have he : ∀ j : Controls a, f j.val = x (.inr (l,j)) := fun j => by simp [f,j.property]
  rw [sum_congr rfl (fun j _ => he j)]
  simp [f]

theorem agree_sum (i : Fin s) {u v : Cube s} (h : ∑ j, u j = ∑ j, v j)
    (he : ∀ j, j ≠ i → u j = v j) : u = v := by
  rw [← add_sum_erase _ u (mem_univ i),← add_sum_erase _ v (mem_univ i),
    sum_congr (s₁ := univ.erase i) (s₂ := univ.erase i) (f := u) (g := v) rfl
      (fun j hj => he j (mem_erase.mp hj).1),add_left_inj] at h
  ext j
  by_cases hj : j = i
  · rwa [hj]
  exact he j hj

theorem restore_lane {y : Word (Target s)} {v : Bool → Cube s}
    (h : ∀ l, ∑ i, v l i = ∑ i, y (.inl (l,i))) (l : Bool) :
    lane (restore a y v) l = v l := by
  apply agree_sum a ((lane_sum _ _).trans (h l).symm)
  intro j hj
  simp [lane,restore,hj,← add_assoc]

theorem lane_input (l : Bool) (i : Fin s) : (fun x : Word (Domain a) => lane x l i) ∈ vars _ := by
  let p := coords (id : Word (Domain a) → _)
  apply add_mem (aff_mem p (.inl (l,i)))
  by_cases h : i ≠ a
  · simp only [dite_eq_left h]; exact aff_mem p _
  simp only [dite_eq_right h]
  convert Submodule.sum_mem (vars (Domain a)) (t := univ)
    (fun j _ => aff_mem p (Sum.inr (l,j))) using 1
  ext; simp [p,coords]

theorem parity_forward (a : Fin s) : Computes (parityMap a) s := by
  obtain ⟨P,hp,hg⟩ := products (lane_input (a := a) false) (lane_input (a := a) true)
  rw [Fintype.card_fin] at hp
  refine ⟨_,hp,aff_le ((aff_one _).trans hp.le) ?_⟩
  rintro (p|i)
  · exact hp.le (aff_mem (coords id) (Sum.inl p))
  exact hg i

def checkBit (i : Fin s) (y : Word (Target s)) := y (.inr i)

def charge (s : ℕ) (l : Bool) : Word (Word (Target s)) :=
  (∑ i, coords id (.inl (l,i))) + ∑ i, checkBit i

theorem charge_mem (l : Bool) : charge s l ∈ vars (Target s) :=
  add_mem (Submodule.sum_mem _ (fun i _ => aff_mem (coords (id : Word (Target s) → _)) (.inl (l,i))))
    (Submodule.sum_mem _ (fun i _ => aff_mem (coords (id : Word (Target s) → _)) (.inr i)))

theorem supplied (x : Word (Domain a)) (i : Fin s) (hi : checkBit i (parityMap a x) = 1)
    (l : Bool) : lane x l i = 1 := by
  change lane x false i * lane x true i = 1 at hi
  rw [show ∀ u v : B, u*v = 1 ↔ u = 1 ∧ v = 1 by decide] at hi
  cases l
  · exact hi.1
  exact hi.2

theorem charge_at (x : Word (Domain a)) (i : Fin s)
    (hi : ∀ j, j ≠ i → checkBit j (parityMap a x) = 1) (l : Bool) :
    charge s l (parityMap a x) = lane x l i + checkBit i (parityMap a x) := by
  let y := parityMap a x
  have h : charge s l y = ∑ j, (lane x l j + checkBit j y) := by
    rw [sum_add_distrib,lane_sum]
    unfold charge Word
    simp only [Pi.add_apply,Finset.sum_apply]
    rfl
  exact h.trans (sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    rw [supplied x j (hi j hj) l,show checkBit j y = 1 from hi j hj,twice]))

def Routes (s : ℕ) (f : Bool → Fin s → Word (Word (Target s))) :=
  (∀ l, ∑ i, f l i = charge s l) ∧
  ∀ l i y, f l i y ≠ 0 → charge s l y ≠ 0 ∧ ∀ j, checkBit j y = 0 →
    checkBit i y = 0 ∧ (if l then j ≤ i else i ≤ j)

theorem routes_exist (hs : 1 ≤ s) :
    ∃ P, Program (vars (Target s)) (2*s-2) P ∧
    ∃ f, Routes s f ∧ ∀ l i, f l i ∈ P := by
  have : NeZero s := ⟨by omega⟩
  have hg (i : Fin s) : checkBit i ∈ vars (Target s) := aff_mem (coords (id : Word (Target s) → _)) (.inr i)
  obtain ⟨P,p,u,hu,eu,ru⟩ := route univ univ_nonempty checkBit hg (charge_mem false)
  obtain ⟨Q,q,v,hv,ev,rv⟩ := route (I := (Fin s)ᵒᵈ) univ univ_nonempty checkBit hg (charge_mem true)
  have r := chain p q p.le
  rw [card_univ,card_univ,Fintype.card_fin,show Fintype.card (Fin s)ᵒᵈ = s from Fintype.card_fin s,
    show s-1+(s-1) = 2*s-2 by omega] at r
  refine ⟨_,r,(fun l => if l then v else u),⟨?_,?_⟩,?_⟩
  · rintro (_|_)
    · exact eu
    exact ev
  · rintro (_|_) i y h
    · obtain ⟨h1,h2⟩ := ru i (mem_univ _) y h
      exact ⟨h1,fun j => h2 j (mem_univ _)⟩
    obtain ⟨h1,h2⟩ := rv i (mem_univ _) y h
    exact ⟨h1,fun j => h2 j (mem_univ _)⟩
  rintro (_|_) i
  · exact mem_sup_left (hu i)
  exact mem_sup_right (hv i)

end RhoFloor.Track84
