module
public import RhoFloor.Frontier.Track102Bank
public import RhoFloor.Frontier.Track102Crypto
public import RhoFloor.Frontier.Track102Extractor

@[expose] public section
noncomputable section
namespace RhoFloor.Track102
open Module Filter Finset
open scoped BigOperators

theorem cubic_star : Star 3 cubic := by
  intro v ne x W dim L c
  have eq : W = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm W.finrank_le (by simpa [Triple,finrank_prod] using dim))
  subst W
  by_contra! h
  have e (z : Triple) : derivBit cubic v z = L (z-x)+c := by
    simpa using h (z-x) Submodule.mem_top
  have cross (u w : Triple) : derivBit cubic v (u+w) - derivBit cubic v u -
      derivBit cubic v w + derivBit cubic v 0 = 0 := by
    simp only [e,map_sub,map_add,map_zero]
    abel
  let a : Triple := (1,0,0)
  let b : Triple := (0,1,0)
  let d : Triple := (0,0,1)
  have test : ∀ z : Triple,
      (derivBit cubic z (a+b)-derivBit cubic z a-derivBit cubic z b+derivBit cubic z 0 = 0) →
      (derivBit cubic z (a+d)-derivBit cubic z a-derivBit cubic z d+derivBit cubic z 0 = 0) →
      (derivBit cubic z (b+d)-derivBit cubic z b-derivBit cubic z d+derivBit cubic z 0 = 0) →
      z = 0 := by unfold a b d; decide
  exact ne (test v (cross _ _) (cross _ _) (cross _ _))

theorem cubic_cost : Costed 2 cubic := by
  let A := fun x : Triple => x.1
  let B := fun x : Triple => x.2.1
  let C := fun x : Triple => x.2.2
  let D := fun x => A x*B x
  let g := fun i : ℕ => if i = 0 then D else cubic
  have forms (x : Triple) (U : Submodule Bit Triple) :
      OnFlat x U A ∧ OnFlat x U B ∧ OnFlat x U C ∧ OnFlat x U 0 := by
    refine ⟨⟨LinearMap.fst ..,A x,?_⟩,⟨(LinearMap.fst ..).comp (LinearMap.snd ..),B x,?_⟩,
      ⟨(LinearMap.snd ..).comp (LinearMap.snd ..),C x,?_⟩,⟨0,0,?_⟩⟩ <;>
      intros <;> simp [A,B,C,add_comm]
  have gates : ∀ i < 2, ∀ x U, (∀ j < i, OnFlat x U (g j)) →
      ∃ P Q, OnFlat x U P ∧ OnFlat x U Q ∧ ∀ z, g i z = P z * Q z := by
    intro i hi x U prev
    obtain ⟨a,b,c,_⟩ := forms x U
    interval_cases i
    · exact ⟨A,B,a,b,fun _ => rfl⟩
    exact ⟨D,C,prev 0 (by decide),c,fun _ => rfl⟩
  intro m hm
  interval_cases m
  · refine ⟨g,fun z => ![A z,B z,C z,0],0,fun y => y 0*y 1*y 2,by simp,?_,fun z => ?_⟩
    · intro x U _
      obtain ⟨a,b,c,t⟩ := forms x U
      refine ⟨t,fun i => ?_⟩
      fin_cases i
      · exact a
      · exact b
      · exact c
      exact t
    rw [Pi.zero_apply,zero_add]; rfl
  · refine ⟨g,fun z => ![D z,C z],0,fun y => y 0*y 1,fun i h => gates i (by omega),
      ?_,fun z => ?_⟩
    · intro x U prev
      obtain ⟨_,_,c,t⟩ := forms x U
      refine ⟨t,fun i => ?_⟩
      fin_cases i
      · exact prev 0 (by decide)
      exact c
    rw [Pi.zero_apply,zero_add]; rfl
  refine ⟨g,0,cubic,0,gates,fun x U prev => ⟨prev 1 (by decide),fun i => Fin.elim0 i⟩,?_⟩
  simp

theorem adaptive_model :
    Star 3 cubic ∧ Costed 2 cubic ∧
      (∀ x : Triple, x.1*x.2.1 = 0 → cubic x = 0) ∧
      (∀ x : Triple, x.1*x.2.1 = 1 → cubic x = x.2.2) ∧
      #{x : Triple | x.1*x.2.1 = 0} = 6 ∧
      (2:ℝ)^3/2^(1+(1+1)*3) ≤ 2^0 + 2^1 :=
  ⟨cubic_star,cubic_cost,by decide,by decide,by decide,by norm_num⟩

theorem nonlinear_extension :
    let P := fun x : Triple × Triple => fun _ : Fin 1 => x.1.1*x.1.2.1
    let v : Triple × Triple := (0,1,0,0)
    ∃ U : Submodule Bit (Triple × Triple), v ∈ U ∧ finrank Bit U = 3 ∧ ∀ u ∈ U, P u = 0 := by
  intro P v
  have q : Quad P := by
    let B : (Triple × Triple) →ₗ[Bit] (Triple × Triple) →ₗ[Bit] Cube 1 :=
      { toFun := fun x =>
          { toFun := fun y _ => x.1.1*y.1.2.1 + x.1.2.1*y.1.1
            map_add' := by intros; ext; simp; ring
            map_smul' := by intros; ext; simp; ring }
        map_add' := by intros; apply LinearMap.ext; intro y; funext i; simp; ring
        map_smul' := by intros; apply LinearMap.ext; intro y; funext i; simp; ring }
    refine ⟨B,fun x y => ?_⟩
    ext
    simp [B,P]
    ring
  obtain ⟨U,_,hv,d,h⟩ := invariant_flat (r := 3) P q 0 v ⊤ Submodule.mem_top
    (by unfold v; decide) (by intro u _; ext; simp [P,v]) (by decide)
    (by simp [Triple,finrank_prod])
  exact ⟨U,hv,d,fun u hu => by rw [← zero_add u,h u hu]; ext; simp [P]⟩

theorem noncoverage_model :
    ∃ᶠ m : ℕ in atTop, Even m ∧ ∀ w : Bit, w = 1 → (1:ℝ)/4 ≤ bitVal w := by
  refine one_sided 2 Even (fun A => ∀ᶠ m : ℕ in atTop, ¬ A m) ?_ (fun _ => Bit)
    (fun _ w => w = 1) (fun m w => if Even m then bitVal w else 1) (fun _ => bitVal) (fun _ => 0) ?_ ?_ ?_ ?_
  · intro h
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    exact hk (2*k) (by omega) (even_two_mul k)
  · intro; simp
  · intro _ h
    filter_upwards [h] with m e
    rw [e]
    norm_num [bitVal]
  · intro m hn w
    norm_num [hn]
  · intro m w hw; subst w; norm_num [bitVal]

theorem balance_model :
    ∑ x : Pair, χ (x.1 + x.2) = 0 := by
  apply fixed_key_balance (LinearMap.fst Bit Bit Bit) (LinearMap.snd Bit Bit Bit) _ id
  rintro ⟨a,h⟩
  have eq := DFunLike.congr_fun h ((0,1):Pair)
  simp at eq

end RhoFloor.Track102
