module

public import RhoFloor.Frontier.Track67

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule


variable {X Y I J : Type} {S T P Q : Space X} {k j d : ℕ}

abbrev vars (I : Type) := aff (coords (id : Word I → Word I))

def Computes (F : Word I → Word J) (k : ℕ) := Cost (vars I) (aff (coords F)) k

def Exact (F : Word I → Word J) (k : ℕ) :=
  Computes F k ∧ ∀ j, Computes F j → k ≤ j

def SectionOf (F : X → Y) (G : Y → X) := ∀ x, F (G (F x)) = F x

theorem chain (hp : Program S k P) (hq : Program T j Q) (ht : T ≤ P) :
    Program S (k+j) (P ⊔ Q) := by
  induction hq with
  | start => rwa [sup_eq_left.mpr ht]
  | gate _ ha hb ih =>
    rw [plus,← sup_assoc,← Nat.add_assoc]
    exact .gate ih (mem_sup_right ha) (mem_sup_right hb)

theorem pad (hp : Program S j P) (h : j ≤ k) : Program S k P := by
  induction h with
  | refl => exact hp
  | step _ ih =>
    have hh := ih.gate (zero_mem _) (zero_mem _)
    rwa [zero_mul,plus_absorb (zero_mem _)] at hh

theorem series (h : Cost S P k) (g : Cost P Q j) : Cost S Q (k+j) := by
  obtain ⟨_,hp,ht⟩ := h
  obtain ⟨_,hq,hu⟩ := g
  exact ⟨_,chain hp hq ht,hu.trans le_sup_right⟩

theorem batch (s : Finset I) {a b : I → Word X}
    (ha : ∀ i ∈ s, a i ∈ S) (hb : ∀ i ∈ s, b i ∈ S) :
    ∃ P, Program S s.card P ∧ ∀ i ∈ s, a i * b i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.start,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    obtain ⟨P,hp,h⟩ := ih (fun _ h => ha _ (mem_insert_of_mem h))
      (fun _ h => hb _ (mem_insert_of_mem h))
    refine ⟨_,hp.gate (hp.le (ha _ (mem_insert_self ..))) (hp.le (hb _ (mem_insert_self ..))),?_⟩
    rw [forall_mem_insert]
    exact ⟨new_mem _ _,fun j hj => mem_sup_left (h j hj)⟩

theorem products [Fintype I] {a b : I → Word X}
    (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S) :
    ∃ P, Program S (Fintype.card I) P ∧ ∀ i, a i * b i ∈ P := by
  simpa using batch univ (fun i _ => ha i) (fun i _ => hb i)

theorem precompose (hp : Program S k P) (e : Y → X) :
    Program (S.map (LinearMap.funLeft B B e)) k (P.map (LinearMap.funLeft B B e)) := by
  induction hp with
  | start => exact .start
  | @gate j P a b _ ha hb ih =>
    rw [plus,Submodule.map_sup,map_span,Set.image_singleton]
    exact .gate ih (show a ∘ e ∈ P.map (LinearMap.funLeft B B e) from ⟨_,ha,rfl⟩)
      (show b ∘ e ∈ P.map (LinearMap.funLeft B B e) from ⟨_,hb,rfl⟩)

theorem subst_aff (v : I → Word X) (e : Y → X) :
    (aff v).map (LinearMap.funLeft B B e) = aff (fun i => v i ∘ e) := by
  rw [aff,lin,Submodule.map_sup,one_eq_span,map_span,map_span,Set.image_singleton,← Set.range_comp]
  rw [aff,one_eq_span]
  rfl

theorem restrict_power {v : I → Word X} {f : Word X} {U : Space Y} (e : Y → X)
    (ho : 1 ≤ U) (he : ∀ i, v i ∘ e ∈ U) (h : f ∈ aff v ^ d) : f ∘ e ∈ U ^ d := by
  refine degree_induction (C := fun f => f ∘ e ∈ U ^ d) h (zero_mem _)
    (fun _ _ => add_mem) ?_
  intro s hs
  apply pow_up ho hs
  clear hs
  classical
  induction s using Finset.induction_on with
  | empty => rw [mon,prod_empty,card_empty,pow_zero]; exact one_le.mp (le_refl (1 : Space Y))
  | @insert i s hi ih =>
    rw [mon_insert,card_insert_of_notMem hi,pow_succ']
    exact mul_mem_mul (he i) ih

theorem detector [Fintype X] [Fintype I] [Nonempty I] [DecidableEq I] (ho : 1 ≤ S)
    (p : Program S k P) (D : Word X →ₗ[B] Word I)
    (hl : ∀ f ∈ S^(d+1), D f = 0)
    (hs : ∀ i, ∃ f ∈ P, ∀ j, D f j = if j = i then 1 else 0)
    :
    Fintype.card I + d ≤ k := by
  classical
  let L := D.comp P.subtype
  have sur : Function.Surjective L := by
    choose f hf he using hs
    intro y
    refine ⟨∑ i, y i • (⟨_,hf i⟩ : P),?_⟩
    rw [map_sum]
    ext j
    simp [L,LinearMap.comp_apply,he]
  obtain ⟨Q,hq,l,hl',hp,hd⟩ := p.flag d
  have hk : Q.submoduleOf P ≤ L.ker := fun x hx =>
    hl _ (pow_up ho (Nat.succ_le_succ hl') (hp.degree ho hx))
  have hh := finrank_mono hk
  rw [(Q.submoduleOfEquivInf P).finrank_eq,inf_eq_right.mpr hq] at hh
  have eq := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi] at eq
  have := p.cost
  have := Fintype.card_pos (α := I)
  unfold dim at *
  omega

end RhoFloor.Track84
