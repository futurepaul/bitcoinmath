module

public import RhoFloor.Frontier.Track67

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

variable {I X : Type} [Fintype I] [Fintype X] {S T U V : Space X} {t u : ℕ}
open scoped Classical

def Hop (I : Type) [Fintype I] (S T : Space X) :=
  S = T ∨ ∃ (x : Reg I X) (i : I) (a b : Word X),
    S = aff x ∧ a ∈ Track67.bank x (univ.erase i) ∧ b ∈ Track67.bank x (univ.erase i) ∧
    T = plus (Track67.bank x (univ.erase i)) (x i+a*b)

inductive Walk (I : Type) [Fintype I] (S : Space X) : ℕ → Space X → Prop
  | start : Walk I S 0 S
  | snoc {t : ℕ} {U V : Space X} : Walk I S t U → Hop I U V → Walk I S (t+1) V

omit [Fintype X] in
theorem Walk.join (p : Walk I S t T) (q : Walk I T u U) : Walk I S (t+u) U := by
  induction q with
  | start => exact p
  | snoc _ h ih => exact .snoc ih h

omit [Fintype X] in
theorem Walk.pad (p : Walk I S t T) (h : t ≤ u) : Walk I S u T := by
  induction h with
  | refl => exact p
  | step _ ih => exact .snoc ih (.inl rfl)

theorem to_walk {x y : Reg I X} {W : Space X} (p : Path x y t W) :
    Walk I (aff x) t (aff y) := by
  induction p with
  | skip => exact .start
  | seq _ _ ih jh => exact ih.join jh
  | @step x y i a t g h he =>
    have free (g : Gate x i a 0) : aff x = aff y := (Path.step g h he).reach.aff_eq
    cases g with
    | neg => rw [free .neg]; exact .start
    | cx j hj => rw [free (.cx j hj)]; exact .start
    | ccx j l hj hl hjl =>
      refine .snoc .start (.inr ⟨x,i,x j,x l,rfl,
        bank_mem x (mem_erase.mpr ⟨hj,mem_univ _⟩),bank_mem x (mem_erase.mpr ⟨hl,mem_univ _⟩),?_⟩)
      rw [← bank_univ y,bank_erase y (mem_univ i),he,
        bank_agree (x := y) (y := x) (s := univ.erase i) (fun _ hg => h _ (mem_erase.mp hg).1)]

omit [Fintype X] in
theorem Hop.ends (p : Hop I S T) :
    ∃ a b, a ∈ S ∧ b ∈ S ∧ a ∈ T ∧ b ∈ T ∧
      T ≤ plus S (a*b) ∧ S ≤ plus T (a*b) := by
  rcases p with rfl|⟨x,i,a,b,rfl,ha,hb,rfl⟩
  · exact ⟨0,0,zero_mem _,zero_mem _,zero_mem _,zero_mem _,le_sup_left,le_sup_left⟩
  rw [← bank_univ x,bank_erase x (mem_univ i)]
  refine ⟨a,b,mem_sup_left ha,mem_sup_left hb,mem_sup_left ha,mem_sup_left hb,
    plus_le (le_sup_left.trans le_sup_left) (add_mem (mem_sup_left (new_mem _ _)) (new_mem _ _)),
    plus_le (le_sup_left.trans le_sup_left) ?_⟩
  let R := Track67.bank x (univ.erase i)
  have h : (x i+a*b)+a*b ∈ plus (plus R (x i+a*b)) (a*b) :=
    add_mem (mem_sup_left (new_mem _ _)) (new_mem _ _)
  simpa [add_assoc] using h

omit [Fintype I] [Fintype X] in
theorem affine_quadratic (ho : 1 ≤ S) : S ≤ S^2 := by
  simpa using pow_up ho (show 1 ≤ 2 by decide)

omit [Fintype X] in
theorem Hop.quadratic (p : Hop I S T) (ho : 1 ≤ S) : T ≤ S^2 := by
  obtain ⟨_,_,ha,hb,_,_,h,_⟩ := p.ends
  exact h.trans (plus_le (affine_quadratic ho) (by rw [sq]; exact mul_mem_mul ha hb))

omit [Fintype I] [Fintype X] in
theorem one_extra {c : Word X} (ht : T ≤ plus S c) (ho : 1 ≤ S) (hn : ¬T ≤ S^2) :
    c ∉ S^2 ∧ ∀ a ∈ T, a ∈ S^2 → a ∈ S := by
  have h : c ∉ S^2 := fun hc => hn (ht.trans (plus_le (affine_quadratic ho) hc))
  refine ⟨h,fun a ha hd => ?_⟩
  rcases cases_plus (ht ha) with h'|⟨b,hb,rfl⟩
  · exact h'
  exact (h (by simpa [← add_assoc] using add_mem (affine_quadratic ho hb) hd)).elim

omit [Fintype X] in
theorem last_hop {c : Word X} (ht : T ≤ plus S c) (ho : 1 ≤ S) (hn : ¬T ≤ S^2)
    (p : Hop I V T) : ¬ V ≤ S^2 := by
  intro h
  obtain ⟨_,_,ha,hb,ha',hb',he,_⟩ := p.ends
  apply hn
  apply he.trans
  apply plus_le h
  rw [sq]
  exact mul_mem_mul ((one_extra ht ho hn).2 _ ha' (h ha)) ((one_extra ht ho hn).2 _ hb' (h hb))

omit [Fintype X] in
theorem clean_three {c : Word X} (ht : T ≤ plus S c) (ho : 1 ≤ S) (hn : ¬T ≤ S^2)
    (p : Walk I S t T) : 3 ≤ t := by
  by_contra! h
  cases p.pad (show t ≤ 2 by omega) with
  | snoc q z =>
    cases q with
    | snoc r y => cases r; exact last_hop ht ho hn z (y.quadratic ho)

end RhoFloor.Track82
