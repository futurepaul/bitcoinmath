module

public import RhoFloor.Frontier.Track82Plane

@[expose] public section
noncomputable section
namespace RhoFloor.Track87
open Track67 Track72 Finset Submodule
open scoped Classical
variable {n k : ℕ}

private theorem test_bit (i : Fin n) (a : B) :
    (fun x : Cube n => if x i = a then (1:B) else 0) ∈ inputs n := by
  convert add_mem (constant (aff_one (coords (id : Cube n → Cube n))) (1+a))
    (aff_mem (coords id) i) using 1
  funext x
  exact (show ∀ b c : B, (if b = c then 1 else 0) = 1+c+b by decide) (x i) a

/-- At each step split just the leaf containing the next point. -/
theorem leaf_program (S : Finset (Cube n)) (hs : 2 ≤ S.card) :
    ∃ P, Program (inputs n) (S.card-2) P ∧ ∃ g : Cube n → Cube n,
      (∀ x, g x ∈ S) ∧ (∀ x ∈ S, g x = x) ∧ (∃ i, ∀ x, g x i = x i) ∧
      ∀ f : Word (Cube n), f ∘ g ∈ P := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card = 2
    · obtain ⟨a,b,ne,he⟩ := card_eq_two.mp h
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      let g (x : Cube n) := if x i = a i then a else b
      rw [h]
      refine ⟨_,.start,g,fun x => ?_,fun x hx => ?_,⟨i,fun x => ?_⟩,fun f => ?_⟩
      · unfold g; split <;> simp [he]
      · rw [he,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> simp [g,hi.symm]
      · unfold g
        split
        · exact (by assumption : x i = a i).symm
        next e =>
          exact (show ∀ u v w : B, u ≠ v → w ≠ u → v = w by decide) _ _ _ hi e
      convert add_mem (constant (aff_one (coords (id : Cube n → Cube n))) (f b))
        ((inputs n).smul_mem (f a-f b) (test_bit i (a i))) using 1
      funext x
      simp only [Function.comp_apply,g,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      split <;> simp
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc := card_erase_of_mem ha
    obtain ⟨P,p,g,hg,fix,⟨i,hi⟩,table⟩ := ih _ (erase_ssubset ha) (by omega)
    have ne : a ≠ g a := (mem_erase.mp (hg a)).1.symm
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    let z (x : Cube n) : B := if g x = g a then 1 else 0
    let y (x : Cube n) : B := if x j = a j then 1 else 0
    let G (x : Cube n) := if g x = g a ∧ x j = a j then a else g x
    have hz : z ∈ P := table (fun u => if u = g a then 1 else 0)
    have hy : y ∈ P := p.le (test_bit j _)
    rw [show S.card-2 = (S.erase a).card-2+1 by omega]
    refine ⟨_,.gate p hz hy,G,fun x => ?_,fun x hx => ?_,⟨i,fun x => ?_⟩,fun f => ?_⟩
    · unfold G; split
      · exact ha
      exact (mem_erase.mp (hg x)).2
    · by_cases hx' : x = a
      · subst x; simp [G]
      have hv := fix x (mem_erase.mpr ⟨hx',hx⟩)
      simp only [G,hv]
      split
      · next e => exact (hj (e.2.symm.trans (congrFun e.1 j))).elim
      rfl
    · unfold G; split
      · next e => exact (hi a).symm.trans ((congrFun e.1.symm i).trans (hi x))
      exact hi x
    convert add_mem (mem_sup_left (table f))
      ((plus P (z*y)).smul_mem (f a-f (g a)) (new_mem _ _)) using 1
    · rfl
    funext x
    by_cases h₁ : g x = g a <;> by_cases h₂ : x j = a j <;> simp [G,z,y,h₁,h₂]

theorem product_cost {X I : Type} {S : Space X} (ho : 1 ≤ S) (t : Finset I)
    (a : I → Word X) (ha : ∀ i ∈ t, a i ∈ S) :
    ∃ P, Program S (t.card-1) P ∧ (∏ i ∈ t, a i) ∈ P := by
  induction t using Finset.induction_on with
  | empty => exact ⟨_,.start,by rw [prod_empty]; exact one_le.mp ho⟩
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi]
    have h := ha i (mem_insert_self ..)
    by_cases e : t = ∅
    · subst t; simp only [prod_empty,mul_one,card_empty]; exact ⟨_,.start,h⟩
    obtain ⟨P,p,hp⟩ := ih (fun j hj => ha _ (mem_insert_of_mem hj))
    rw [show t.card+1-1 = t.card-1+1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr e); omega]
    exact ⟨_,.gate p (p.le h) hp,new_mem _ _⟩

theorem indicator (S : Finset (Cube n)) (hn : 2 ≤ n) (hs : 2 ≤ S.card) :
    Cheap (inputs n) (n+S.card-4) (fun x => if x ∈ S then 1 else 0) := by
  obtain ⟨P,p,g,hg,fix,⟨i,hi⟩,table⟩ := leaf_program S hs
  let a (j : Fin n) (x : Cube n) := 1+x j+g x j
  have ho : 1 ≤ P := (aff_one _).trans p.le
  have ha (j) : a j ∈ P := add_mem (add_mem (one_le.mp ho) (p.le (aff_mem _ j)))
    (table (fun x => x j))
  obtain ⟨T,t,ht⟩ := product_cost ho (univ.erase i) a (fun j _ => ha j)
  refine ⟨_,by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega,
    T,seqProg p t,?_⟩
  convert ht using 1
  funext x
  rw [Finset.prod_apply]
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    exact (prod_eq_one fun j _ => by simp [a,fix x hx,add_assoc]).symm
  rw [ite_eq_right hx]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (show x ≠ g x from fun e => hx (e.symm ▸ hg x))
  exact (prod_eq_zero (mem_erase.mpr ⟨by rintro rfl; exact hj (hi x).symm,mem_univ j⟩)
    ((show ∀ b c : B, b ≠ c → 1+b+c = 0 by decide) _ _ hj : a j x = 0)).symm

end RhoFloor.Track87
