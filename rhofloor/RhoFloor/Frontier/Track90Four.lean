module

public import RhoFloor.Frontier.Track90Small

@[expose] public section
noncomputable section
namespace RhoFloor.Track90
open Track67 Finset Module Submodule

variable {X : Type} {n j : ℕ}

theorem inverse_residual (F : Equiv.Perm (Cube n)) :
    ∃ Z : Space (Cube n), Z ≤ inputs n ∧ dim Z ≤ n ∧ dim Z ≤ MC F ∧
      inputs n ≤ outputs F ⊔ Z := by
  obtain ⟨W,hp,hy⟩ := MC_spec F
  obtain ⟨Z,hz,hd⟩ := complement_in (inputs n ⊓ outputs F) (inputs n) inf_le_left
  have he₁ : dim (inputs n) = n+1 := by rw [inputs,aff_dim Function.surjective_id,Fintype.card_fin]
  have he₂ : dim (outputs F) = n+1 := by rw [outputs,aff_dim F.surjective,Fintype.card_fin]
  have hW : inputs n ⊔ outputs F ≤ W := sup_le hp.le hy
  have hlu : dim (inputs n ⊔ outputs F) ≤ dim (inputs n) + MC F := (finrank_mono hW).trans hp.cost
  have h := finrank_sup_add_finrank_inf_eq (inputs n) (outputs F)
  have ho : dim (1 : Space (Cube n)) ≤ dim (inputs n ⊓ outputs F) :=
    finrank_mono (le_inf (aff_one _) (aff_one _))
  rw [dim_one] at ho
  change dim (inputs n ⊔ outputs F) + dim (inputs n ⊓ outputs F) =
    dim (inputs n) + dim (outputs F) at h
  exact ⟨Z,le_trans le_sup_right hz.le,by omega,by omega,hz.ge.trans (sup_le_sup_right inf_le_right _)⟩

private theorem split_four (F : Equiv.Perm (Cube 4)) (Z : Space (Cube 4)) :
    ∃ (p : Cube 4 → Cube 3) (t : Signal 4), Function.Bijective (fun x => (p x,t x)) ∧
      (∀ i, coords p i ∈ outputs F) ∧ t ∈ outputs F ∧
      (dim Z ≤ 3 → ∀ i, moment (basisRows Z i) t = 0) := by
  let Y := lin (coords F)
  have hd : dim Y = 4 := (finrank_span_eq_card (coord_indep F.surjective)).trans (Fintype.card_fin _)
  have pick : ∃ t ∈ Y, t ≠ 0 ∧ (dim Z ≤ 3 → ∀ i, moment (basisRows Z i) t = 0) := by
    by_cases h : dim Z ≤ 3
    · let L : Y →ₗ[B] Cube (dim Z) := LinearMap.pi fun i =>
        (moment (basisRows Z i)).comp Y.subtype
      have hk : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
        change finrank B (Fin (dim Z) → B) < dim Y
        rw [finrank_pi,Fintype.card_fin,hd]; omega)
      obtain ⟨t,ht,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
      exact ⟨t,t.property,fun e => hn (Subtype.ext e),fun _ i => congrFun (show L t = 0 from ht) i⟩
    obtain ⟨t,ht,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show Y ≠ ⊥ by
      intro e; rw [e] at hd; simp [dim] at hd)
    exact ⟨t,ht,hn,fun e => (h e).elim⟩
  obtain ⟨t,ht,hn,hz⟩ := pick
  obtain ⟨V,hv,hv'⟩ := complement_in _ _ ((span_singleton_le_iff_mem _ _).mpr ht)
  have dv : dim V = 3 := by
    rw [show dim (B ∙ t) = 1 from finrank_span_singleton hn] at hv'; omega
  obtain ⟨p,hp,hs⟩ := pad_observations V dv.le
  have hvy : V ≤ Y := le_trans le_sup_right hv.le
  let f := fun x => (p x,t x)
  refine ⟨p,t,(Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩,
    fun i => mem_sup_right (hvy (hp i)),mem_sup_right ht,hz⟩
  · intro x y e
    have he : p x = p y := congrArg Prod.fst e
    have he' : t x = t y := congrArg Prod.snd e
    apply F.injective
    ext i
    have h : coords F i ∈ Y := lin_mem _ _
    rw [← hv] at h
    obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp h
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp ha
    change coords F i x = coords F i y
    rw [← e]
    exact congrArg₂ (·+·) (congrArg (c • ·) he') (hs (observed V hb) he)
  rw [cube_card,Fintype.card_prod,cube_card,ZMod.card]; decide

private theorem shannon (p : Cube 4 → Cube 3) (t : Signal 4) (hb : Function.Bijective (fun x => (p x,t x)))
    (f : Signal 4) (hf : f ∈ inputs 4) :
    ∃ a b : Signal 3, f = a ∘ p + t * (b ∘ p) ∧
      (moment f t = 0 → (∑ x, a x) = 0 ∧ (∑ x, b x) = 0) := by
  let e : Cube 4 ≃ Cube 3 × B := Equiv.ofBijective _ hb
  let g (z : B) (x : Cube 3) := f (e.symm (x,z))
  have ev (x : Cube 4) : g (t x) (p x) = f x := congrArg f (e.symm_apply_apply _)
  refine ⟨g 0,g 0 + g 1,?_,?_⟩
  · ext x
    have he := ev x
    rcases bit (t x) with h|h <;> rw [h] at he <;> simp [h,← he,← add_assoc]
  have hs (u : Signal 4) : ∑ x, u x = ∑ x : Cube 3, (u (e.symm (x,0)) + u (e.symm (x,1))) := by
    rw [← e.symm.sum_comp u,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => Fintype.sum_eq_add 0 1 zero_ne_one ?_
    intro z hz
    exact ((bit z).elim hz.1 hz.2).elim
  have low := low_sum (f := f) (d := 1) (by rwa [pow_one]) (by simp)
  have sumg : (∑ x, (g 0 + g 1) x) = 0 := (hs f).symm.trans low
  intro hm
  have st (x : Cube 3) (z : B) : t (e.symm (x,z)) = z := congrArg Prod.snd (e.apply_symm_apply _)
  have hz : (∑ x, g 1 x) = 0 := by
    change (∑ x, (f*t) x) = 0 at hm
    rw [hs] at hm
    simpa [st,g] using hm
  refine ⟨?_,sumg⟩
  simpa [sum_add_distrib,hz] using sumg

private theorem finish_rows {I : Type} [DecidableEq I] (p : X → Cube 3) (t : Word X)
    (v : I → Word X) {S P : Space X} (hp : Program S j P) (ht : t ∈ P)
    (h : ∀ i, ∃ a b : Signal 3, v i = a ∘ p + t * (b ∘ p) ∧ a ∘ p ∈ P ∧ b ∘ p ∈ P)
    (T : Finset I) : ∃ Q, Program S (j+T.card) Q ∧ P ≤ Q ∧ ∀ i ∈ T, v i ∈ Q := by
  induction T using Finset.induction_on with
  | empty => exact ⟨_,hp,le_rfl,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨Q,hq,hle,hv⟩ := ih
    obtain ⟨a,b,e,ha,hb⟩ := h i
    rw [card_insert_of_notMem hi,← add_assoc]
    refine ⟨_,hq.gate (hle ht) (hle hb),hle.trans le_sup_left,fun k hk => ?_⟩
    rcases mem_insert.mp hk with rfl|hk
    · rw [e]; exact add_mem (mem_sup_left (hle ha)) (new_mem _ _)
    exact mem_sup_left (hv k hk)

theorem four_bit_inverse (F : Equiv.Perm (Cube 4)) : MC F.symm ≤ 2 * MC F := by
  by_cases h : MC F ≤ 2
  · exact two_gate_inverse F h
  obtain ⟨Z,hz,hd,hs,hi⟩ := inverse_residual F
  obtain ⟨p,t,hb,hp,ht,hm⟩ := split_four F Z
  obtain ⟨P,hg,hr⟩ := prepare_three p (outputs F) (aff_one _) hp
  have aux {j : ℕ} {Q : Space (Cube 4)} (hq : Program (outputs F) j Q)
      (hr' : readyThree p Q) (he : dim Z ≤ 3 ∨ triple p ∈ Q) : MC F.symm ≤ j + dim Z := by
    have hh (i) : ∃ a b : Signal 3, basisRows Z i = a ∘ p + t * (b ∘ p) ∧
        a ∘ p ∈ Q ∧ b ∘ p ∈ Q := by
      obtain ⟨a,b,eq,hf⟩ := shannon p t hb _ (hz (show basisRows Z i ∈ Z from (finBasis B Z i).property))
      refine ⟨a,b,eq,interpolate_three p hr' a ?_,interpolate_three p hr' b ?_⟩
      · exact he.imp_left fun h => (hf (hm h i)).1
      exact he.imp_left fun h => (hf (hm h i)).2
    obtain ⟨R,hR,_,hrows⟩ := finish_rows p t _ hq (hq.le ht) hh univ
    rw [card_univ,Fintype.card_fin] at hR
    refine inverse_cost ⟨R,hR,hi.trans (sup_le hR.le ?_)⟩
    rw [← basisRows_lin Z]
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hrows _ (mem_univ _)
  by_cases he : dim Z ≤ 3
  · have := aux hg hr (.inl he)
    omega
  have h' := hg.gate hr.2.2.1 (hr.2.1 2)
  have := aux h' ⟨hr.1.trans le_sup_left,fun i => mem_sup_left (hr.2.1 i),
    mem_sup_left hr.2.2.1,mem_sup_left hr.2.2.2.1,mem_sup_left hr.2.2.2.2⟩ (.inr (new_mem _ _))
  omega

end RhoFloor.Track90
