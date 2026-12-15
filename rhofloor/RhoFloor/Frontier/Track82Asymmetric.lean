module

public import RhoFloor.Frontier.Track82Direct

@[expose] public section
noncomputable section
namespace RhoFloor.Track82
open Track67 Finset Module Submodule

open Track72 Equiv
open scoped Classical
variable {n j : ℕ}

theorem affine_switch {g : Word (Cube n)} (hg : g ∈ inputs n)
    (hn : g ∉ (1 : Space (Cube n))) :
    ∃ v, ∀ x, g (x+v) = g x+1 := by
  have h : ∃ v, g v ≠ g 0 := by
    by_contra! he
    exact hn (mem_one.mpr ⟨g 0,funext fun x => (he x).symm⟩)
  obtain ⟨v,hv⟩ := h
  refine ⟨v,fun x => ?_⟩
  exact (show ∀ a b c d : B, c ≠ a → a+b+c+d = 0 → d = b+1 by decide)
    _ _ _ _ hv (affine_parity hg x v)

theorem orbit (g : Word (Cube n)) (hg : g ∈ inputs n)
    (hn : g ∉ (1 : Space (Cube n))) :
    ∃ (A : Type) (_ : Fintype A), Fintype.card A = 2^(2^n/2) ∧
    ∃ e : A → Perm (Cube n), Function.Injective (fun i => g ∘ e i) := by
  obtain ⟨v,hv⟩ := affine_switch hg hn
  let Z := {x : Cube n // g x = 0}
  let O := {x : Cube n // g x ≠ 0}
  have hz : Fintype.card Z = Fintype.card O := by
    let e : Z ≃ O := {
      toFun := fun x => ⟨x.val+v,by rw [hv,x.property]; decide⟩
      invFun := fun x => ⟨x.val+v,by rw [hv,(bit _).resolve_left x.property,twice]⟩
      left_inv := fun x => Subtype.ext (by simp [add_assoc])
      right_inv := fun x => Subtype.ext (by simp [add_assoc]) }
    exact Fintype.card_congr e
  have hc : Fintype.card Z = 2^n/2 := by
    have h : Fintype.card Z + Fintype.card O = 2^n := by
      rw [← Track67.cube_card n]
      have h : Fintype.card O = Fintype.card (Cube n) - Fintype.card Z :=
        Fintype.card_subtype_compl (fun x => g x = 0)
      rw [h,Nat.add_sub_of_le (Fintype.card_subtype_le (fun x => g x = 0))]
    omega
  let anchor (x : Cube n) : Z := if h : g x = 0 then ⟨x,h⟩ else
    ⟨x+v,by rw [hv,(bit _).resolve_left h,twice]⟩
  have fix (x) : anchor (x+v) = anchor x := by
    apply Subtype.ext
    rcases bit (g x) with h|h <;> simp [anchor,hv,h,add_assoc]
  let sw (a : Z → B) (x : Cube n) := if a (anchor x) = 0 then x else x+v
  have inv (a) : Function.Involutive (sw a) := by
    intro x
    by_cases h : a (anchor x) = 0 <;> simp [sw,h,fix,add_assoc]
  refine ⟨Z → B,inferInstance,?_,fun a => (inv a).toPerm,?_⟩
  · rw [Fintype.card_fun,hc,ZMod.card]
  have read (a : Z → B) (x : Z) : g (sw a x) = a x := by
    have hx : anchor x.val = x := Subtype.ext (by simp [anchor,x.property])
    rcases bit (a x) with h|h <;> simp [sw,hx,h,hv,x.property]
  intro a b h
  exact funext fun z => (read a z).symm.trans ((congrFun h z.val).trans (read b z))

theorem orbit_count (g : Word (Cube n)) (hg : g ∈ inputs n)
    (hn : g ∉ (1 : Space (Cube n))) (j : ℕ) :
    (univ.filter fun F : Perm (Cube n) => Cheap (inputs n) j (g ∘ F)).card * 2^(2^n/2) ≤
      2^bits n 1 j * Fintype.card (Perm (Cube n)) := by
  obtain ⟨A,inst,hc,e,he⟩ := orbit g hg hn
  let Z := univ.filter fun F : Perm (Cube n) => Cheap (inputs n) j (g ∘ F)
  have covered' (F : Z) : scalar (g ∘ F.val) ∈ descriptions n 1 j := by
    obtain ⟨l,hl,P,p,hf⟩ := (mem_filter.mp F.property).2
    exact covered ((mc_le ⟨_,p,aff_le ((aff_one _).trans p.le) (fun _ => hf)⟩).trans hl)
  let code (x : Z × A) : ↥(descriptions n 1 j) × Perm (Cube n) :=
    (⟨_,covered' x.1⟩,(e x.2)⁻¹ * x.1.val)
  have inj : Function.Injective code := by
    rintro ⟨F,a⟩ ⟨G,b⟩ h
    have hp : (e a)⁻¹ * F.val = (e b)⁻¹ * G.val := congrArg Prod.snd h
    have hq (x) : g (F.val x) = g (G.val x) := congrArg (fun q => q.1.val x 0) h
    have eq : a = b := by
      apply he
      funext x
      obtain ⟨x,rfl⟩ := ((e a)⁻¹ * F.val).surjective x
      change g (e a _) = g (e b _)
      conv_rhs => rw [hp]
      simpa using hq x
    subst b
    exact Prod.ext (Subtype.ext (mul_left_cancel hp)) rfl
  have h := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_prod,hc,Fintype.card_coe,Fintype.card_coe] at h
  exact h.trans (Nat.mul_le_mul_right _ (shannon ..))

theorem unbalanced (h : (n+1)+bits n 1 j < 2^n/2) :
    ∃ F : Perm (Cube n), Separated F j 0 := by
  let D := (univ : Finset ↥(inputs n)).filter fun f => f.val ∉ (1 : Space (Cube n))
  let Z (g : ↥(inputs n)) := univ.filter fun F : Perm (Cube n) => Cheap (inputs n) j (g.val ∘ F)
  have hc : D.card ≤ 2^(n+1) := by
    apply (card_le_univ D).trans
    rw [Module.card_eq_pow_finrank (K := B),ZMod.card,show finrank B (inputs n) = n+1 from input_dim n]
  have hh : (D.biUnion Z).card < (univ : Finset (Perm (Cube n))).card := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^(2^n/2)))
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans_lt
    rw [sum_mul,card_univ]
    apply (sum_le_sum fun g hg => orbit_count _ g.property (mem_filter.mp hg).2 j).trans_lt
    rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm (Fintype.card _)]
    apply Nat.mul_lt_mul_of_pos_right _ Fintype.card_pos
    apply (Nat.mul_le_mul_right _ hc).trans_lt
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) h
  obtain ⟨F,hF⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨F,fun f hf hy => ?_⟩
  obtain ⟨k,hk,P,p,hp⟩ := hy
  have hg : f ∈ aff (coords F) := by
    have h0 : k = 0 := by omega
    subst k; cases p; exact hp
  have he : (inputs n).map (LinearMap.funLeft B B F) = aff (coords F) := map_aff _ _
  rw [← he] at hg
  obtain ⟨g,hg,rfl⟩ := hg
  by_contra hn
  have hn' : g ∉ (1 : Space (Cube n)) := by
    intro h
    obtain ⟨c,rfl⟩ := mem_one.mp h
    exact hn (mem_one.mpr ⟨c,rfl⟩)
  exact hF.2 (mem_biUnion.mpr ⟨⟨_,hg⟩,mem_filter.mpr ⟨mem_univ _,hn'⟩,
    mem_filter.mpr ⟨mem_univ _,hf⟩⟩)

theorem ceiling_counterexample :
    ∃ F : Perm (Cube 16), Separated F 27 0 ∧ 3*16-6 < 16+27+0 ∧
      ∀ C : CleanToffoliCircuit 16, C.computes F → 43 ≤ C.toffolis := by
  obtain ⟨F,hF⟩ := unbalanced (n := 16) (j := 27) (by decide)
  exact ⟨F,hF,by decide,fun C hc => (two_end (by decide) hF C hc).2⟩

end RhoFloor.Track82
