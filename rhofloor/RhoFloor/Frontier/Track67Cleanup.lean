module

public import RhoFloor.Frontier.Track67Compression

/-!
# Forward and inverse multiplicative complexity and classical cleanup

Paper proofs from cave-math/geometry/reverse/ (commit 00150da).
-/

@[expose] public section
noncomputable section
namespace RhoFloor.Track67
open Finset Module Submodule

variable {X I : Type} {S T P : Space X} {n j k : ℕ}

def Cost (S T : Space X) (k : ℕ) := ∃ P, Program S k P ∧ T ≤ P

theorem Program.pull (h : Program S k P) (F : X → X) :
    Program (S.map (LinearMap.funLeft B B F)) k (P.map (LinearMap.funLeft B B F)) := by
  induction h with
  | start => exact .start
  | @gate j P a b _ ha hb ih =>
    rw [plus,Submodule.map_sup,map_span,Set.image_singleton]
    exact .gate ih (show a ∘ F ∈ P.map (LinearMap.funLeft B B F) from ⟨_,ha,rfl⟩)
      (show b ∘ F ∈ P.map (LinearMap.funLeft B B F) from ⟨_,hb,rfl⟩)

theorem pull_aff (F G : Cube n → Cube n) :
    (aff (coords G)).map (LinearMap.funLeft B B F) = aff (coords (G ∘ F)) := by
  rw [aff,lin,Submodule.map_sup,one_eq_span,map_span,map_span,Set.image_singleton,← Set.range_comp]
  rw [aff,one_eq_span]
  rfl

theorem Cost.pull {F G : Cube n → Cube n} (h : Cost (aff (coords F)) (aff (coords G)) k)
    (e : Cube n → Cube n) : Cost (aff (coords (F ∘ e))) (aff (coords (G ∘ e))) k := by
  obtain ⟨P,hp,ht⟩ := h
  rw [← pull_aff,← pull_aff]
  exact ⟨_,hp.pull e,Submodule.map_mono ht⟩

theorem Program.enlarge (h : Program S k P) (T : Space X) :
    Program (T ⊔ S) k (T ⊔ P) := by
  induction h with
  | start => exact .start
  | gate _ ha hb ih =>
    rw [plus,← sup_assoc]; exact .gate ih (mem_sup_right ha) (mem_sup_right hb)

section
variable [Fintype X] [Nonempty X] [Fintype I]

theorem Program.grow (h : Program S k P) (ho : 1 ≤ S) (hc : dim P ≤ Fintype.card I+1) :
    Move I S P k := by
  induction h with
  | start => exact Move.same rfl _
  | @gate j P a b hp ha hb ih =>
    have hl : dim P ≤ Fintype.card I+1 :=
      (finrank_mono (show P ≤ plus P (a*b) from le_sup_left)).trans hc
    apply (ih hl).seq _ (ho.trans hp.le) hl
    have he := simulate_product (I := I) (c := 0) (ho.trans hp.le) ha hb
      (by rwa [plus_absorb (zero_mem _)]) (by rwa [zero_add])
    rwa [plus_absorb (zero_mem _),zero_add] at he

/-- Compute to the whole product space, then undo with both registers retained. -/
theorem Cost.copy (h : Cost S T k) (ho : 1 ≤ S) (hc : dim S + k ≤ Fintype.card I+1) :
    Move I S (S ⊔ T) (k+k) := by
  obtain ⟨P,hp,ht⟩ := h
  have hd := hp.cost.trans hc
  have he := hp.enlarge T
  rw [sup_eq_right.mpr ht,sup_comm] at he
  exact (hp.grow ho hd).seq (he.grow (ho.trans le_sup_left) hd).rev (ho.trans hp.le) hd
end

abbrev inputs (n : ℕ) := aff (coords (id : Cube n → Cube n))

theorem cleanup {F : Equiv.Perm (Cube n)}
    (hf : Cost (inputs n) (aff (coords F)) j)
    (hg : Cost (inputs n) (aff (coords F.symm)) k) :
    ∃ C : CleanToffoliCircuit n, C.computes F ∧ C.toffolis ≤ 2*(j+k) := by
  have hb : Cost (aff (coords F)) (inputs n) k := by
    have he := Cost.pull (F := id) hg F
    simp [Function.comp_def] at he; exact he
  let I := Wires n (j+k)
  have h₁ : dim (inputs n) = n+1 := by rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin]
  have h₂ : dim (aff (coords F)) = n+1 := by rw [aff_dim F.surjective,Fintype.card_fin]
  have hcard : Fintype.card I = n+(j+k) := by simp [I,Wires]
  have p := hf.copy (I := I) (aff_one _) (by omega)
  have q := hb.copy (I := I) (aff_one _) (by omega)
  rw [sup_comm] at q
  have hd : dim (inputs n ⊔ aff (coords F)) ≤ Fintype.card I+1 := by
    obtain ⟨P,hp,ht⟩ := hf
    exact (finrank_mono (sup_le hp.le ht)).trans (hp.cost.trans (by omega))
  have he := p.seq q.rev ((aff_one _).trans le_sup_left) hd
  rw [show j+j+(k+k) = 2*(j+k) by omega] at he
  obtain ⟨C,hc,ht,_⟩ := from_clean (he _ _ (clean_span id) (clean_span F))
  exact ⟨C,hc,ht⟩

private theorem close_program (S : Space (Cube n)) :
    ∃ j P, Program S j P ∧ ∀ a ∈ P, ∀ b ∈ P, a*b ∈ P := by
  let D := finrank B (Word (Cube n))
  suffices ∀ l j P, Program S j P → D ≤ dim P + l →
      ∃ i Q, Program S i Q ∧ ∀ a ∈ Q, ∀ b ∈ Q, a*b ∈ Q from
    this D _ _ .start (by omega)
  intro l
  induction l with
  | zero =>
    intro j P hp hd
    refine ⟨_,_,hp,fun a _ b _ => ?_⟩
    have he : P = ⊤ := eq_of_le_of_finrank_le le_top ((finrank_le _).trans hd)
    rw [he]; exact mem_top
  | succ l ih =>
    intro j P hp hd
    by_cases hc : ∀ a ∈ P, ∀ b ∈ P, a*b ∈ P
    · exact ⟨_,_,hp,hc⟩
    push Not at hc
    obtain ⟨a,ha,b,hb,hn⟩ := hc
    exact ih _ _ (.gate hp ha hb) (by rw [dim_new hn]; omega)

theorem cost_exists (F : Cube n → Cube n) :
    ∃ j, Cost (inputs n) (aff (coords F)) j := by
  obtain ⟨j,P,hp,hm⟩ := close_program (inputs n)
  have ho : 1 ≤ P := (aff_one _).trans hp.le
  have prod (s : Finset (Fin n)) (f : Fin n → Word (Cube n)) (hf : ∀ i, f i ∈ P) :
      (∏ i ∈ s, f i) ∈ P := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty]; exact one_le.mp ho
    | insert i s hi ih => rw [prod_insert hi]; exact hm _ (hf i) _ ih
  have delta (x : Cube n) : (Pi.single x 1 : Word (Cube n)) ∈ P := by
    let f (i : Fin n) (y : Cube n) := (1 + x i) + y i
    have hf (i) : f i ∈ P := add_mem (ho (mem_one.mpr ⟨1+x i,rfl⟩)) (hp.le (aff_mem _ i))
    have he : Pi.single x 1 = ∏ i, f i := by
      ext y
      simp only [Finset.prod_apply]
      by_cases h : y = x
      · subst y
        rw [Pi.single_eq_same]
        exact (prod_eq_one fun i _ => (show ∀ a : B, 1+a+a = 1 by decide) (x i)).symm
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [Pi.single_eq_of_ne h]
      exact (prod_eq_zero (mem_univ i) ((show ∀ a b : B, b ≠ a → 1+a+b = 0 by decide) _ _ hi)).symm
    rw [he]; exact prod _ _ hf
  refine ⟨j,P,hp,aff_le ho (fun i => ?_)⟩
  have he : coords F i = ∑ x, coords F i x • (Pi.single x 1 : Word (Cube n)) := by
    ext; simp [Pi.single_apply]
  rw [he]
  exact sum_mem fun x _ => smul_mem _ _ (delta x)

open scoped Classical in
def MC (F : Cube n → Cube n) := Nat.find (cost_exists F)
theorem MC_spec (F : Cube n → Cube n) : Cost (inputs n) (aff (coords F)) (MC F) := by
  classical
  exact Nat.find_spec (cost_exists F)

theorem clean_exists (F : Equiv.Perm (Cube n)) :
    ∃ t, ∃ C : CleanToffoliCircuit n, C.computes F ∧ C.toffolis = t := by
  obtain ⟨C,hc,_⟩ := cleanup (MC_spec F) (MC_spec F.symm)
  exact ⟨_,C,hc,rfl⟩

open scoped Classical in
def Tclean (F : Equiv.Perm (Cube n)) := Nat.find (clean_exists F)

theorem Tclean_spec (F : Equiv.Perm (Cube n)) :
    ∃ C : CleanToffoliCircuit n, C.computes F ∧ C.toffolis = Tclean F := by
  classical
  exact Nat.find_spec (clean_exists F)

theorem bennett (F : Equiv.Perm (Cube n)) :
    max (MC F) (MC F.symm) ≤ Tclean F ∧ Tclean F ≤ 2*(MC F + MC F.symm) := by
  classical
  constructor
  · obtain ⟨C,hc,ht⟩ := Tclean_spec F
    obtain ⟨⟨j,hj,hp⟩,⟨k,hk,hq⟩⟩ := CleanToffoliCircuit.ends hc
    have hf : Cost (inputs n) (aff (coords F)) j := ⟨_,hp,hq.le⟩
    have hg : Cost (aff (coords F)) (inputs n) k := ⟨_,hq,hp.le⟩
    have hi : Cost (inputs n) (aff (coords F.symm)) k := by
      have he := hg.pull F.symm
      simp [Function.comp_def] at he; exact he
    rw [← ht]
    exact max_le ((Nat.find_min' (cost_exists _) hf).trans hj)
      ((Nat.find_min' (cost_exists _) hi).trans hk)
  · obtain ⟨C,hc,ht⟩ := cleanup (MC_spec F) (MC_spec F.symm)
    exact (Nat.find_min' (clean_exists F) ⟨C,hc,rfl⟩).trans ht

theorem cleanup_threshold (F : Equiv.Perm (Cube n)) (h : MC F ≤ 2*n-3)
    (g : MC F.symm ≤ 2*n-3) : Tclean F ≤ 8*n-12 := by
  have := bennett F; omega

end RhoFloor.Track67
