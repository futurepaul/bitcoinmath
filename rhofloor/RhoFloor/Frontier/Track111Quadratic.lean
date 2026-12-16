module
public import RhoFloor.Frontier.Track111Spectrum

@[expose] public section
noncomputable section
namespace RhoFloor.Track111
open Finset Real Filter

open Module LinearMap

abbrev Half := Fin 11 → Bit
abbrev Space23 := (Half × Half) × Bit
abbrev Block14 := Fin 14 → Bit

def quadratic (x : Space23) : Bit := ∑ i, x.1.1 i * x.1.2 i

def paired : (Half × Half) →ₗ[Bit] Dual Bit Space23 where
  toFun x :=
    { toFun := fun y => ∑ i, (x.1 i * y.1.2 i + x.2 i * y.1.1 i)
      map_add' := by
        intro y z
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
        apply sum_congr rfl
        intros
        ring
      map_smul' := by
        intro c y
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_sum]
        apply sum_congr rfl
        intros
        ring }
  map_add' := by
    intro x z
    apply LinearMap.ext
    intro y
    simp only [LinearMap.add_apply,coe_mk,AddHom.coe_mk,Prod.fst_add,Prod.snd_add,
      Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.smul_apply,coe_mk,AddHom.coe_mk,Prod.smul_fst,Prod.smul_snd,
      Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    apply sum_congr rfl
    intros
    ring

def polar23 := paired.comp (LinearMap.fst Bit (Half × Half) Bit)

theorem polar_identity (a x y : Space23) :
    quadratic (a+x+y) - quadratic (a+x) - quadratic (a+y) + quadratic a = polar23 x y := by
  change _ = ∑ i, (x.1.1 i * y.1.2 i + x.1.2 i * y.1.1 i)
  simp only [quadratic, Prod.fst_add,Prod.snd_add,Pi.add_apply,← sum_sub_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intros
  ring

theorem polar_rank : finrank Bit (range polar23) = 22 := by
  have inj : Function.Injective paired := by
    intro a b eq
    apply Prod.ext
    · funext j
      have t := DFunLike.congr_fun eq ((0,Pi.single j 1),0)
      simpa [paired,Pi.single_apply] using t
    funext j
    have t := DFunLike.congr_fun eq ((Pi.single j 1,0),0)
    simpa [paired,Pi.single_apply] using t
  have onto : Function.Surjective (LinearMap.fst Bit (Half × Half) Bit) :=
    fun p => ⟨(p,0),rfl⟩
  rw [polar23,range_comp_of_range_eq_top _ (range_eq_top.mpr onto),
    finrank_range_of_inj inj,finrank_prod,finrank_fin_fun]

theorem rank_loss_comp {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module Bit U] [Module Bit V] [Module Bit W] [FiniteDimensional Bit V]
    (f : U →ₗ[Bit] V) (g : V →ₗ[Bit] W) :
    finrank Bit (range f) ≤ finrank Bit (range (g.comp f)) + finrank Bit (ker g) := by
  let h := g.comp (range f).subtype
  have a : range h = range (g.comp f) := by
    rw [range_comp,Submodule.range_subtype,range_comp]
  have b : (ker h).map (range f).subtype ≤ ker g := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have c := Submodule.finrank_mono b
  have e : range ((range f).subtype.comp (ker h).subtype) = (ker h).map (range f).subtype := by
    rw [range_comp,Submodule.range_subtype]
  rw [← e,finrank_range_of_inj (f := (range f).subtype.comp (ker h).subtype)
    (fun _ _ e => Subtype.ext (Subtype.ext e))] at c
  rw [← h.finrank_range_add_finrank_ker,a]
  exact Nat.add_le_add_left c _

def restrictPolar (ι : Block14 →ₗ[Bit] Space23) := ι.dualMap.comp (polar23.comp ι)

theorem block_rank (ι : Block14 →ₗ[Bit] Space23) (inject : Function.Injective ι) :
    4 ≤ finrank Bit (range (restrictPolar ι)) := by
  have p := rank_loss_comp ι polar23
  have q := rank_loss_comp (polar23.comp ι) ι.dualMap
  have c := polar23.finrank_range_add_finrank_ker
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (range ι)
  rw [ker_dualMap_eq_dualAnnihilator_range] at q
  rw [polar_rank] at c
  have dim : finrank Bit Space23 = 23 := by
    simp [Space23,Half,finrank_prod]
  rw [dim] at c d
  rw [finrank_range_of_inj inject,finrank_fin_fun] at p d
  unfold restrictPolar
  linarith

/-- Even an arbitrary function of two affine readings cannot suffice.
Their common kernel would force a radical of dimension at least twelve. -/
theorem two_inputs_fail (ι : Block14 →ₗ[Bit] Space23) (inject : Function.Injective ι)
    (a : Space23) (pins : Block14 →ₗ[Bit] Bit × Bit) (gate : Bit × Bit → Bit) :
    ¬ ∀ x, quadratic (a+ι x) = gate (pins x) := by
  intro eq
  have incl : ker pins ≤ ker (restrictPolar ι) := by
    intro x hx
    have z := mem_ker.mp hx
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    change polar23 (ι x) (ι y) = 0
    rw [← polar_identity a,add_assoc,← map_add,eq,eq,eq,map_add,z,zero_add]
    have e := eq 0
    rw [map_zero,map_zero,add_zero] at e
    rw [e]
    ring
  have h := Submodule.finrank_mono incl
  have r := (restrictPolar ι).finrank_range_add_finrank_ker
  have s := pins.finrank_range_add_finrank_ker
  have t := (range pins).finrank_le
  rw [finrank_prod,finrank_self] at t
  have := block_rank ι inject
  omega

/-- If the always-retained output fills every cut, each of its two
other possible parents can be active on at most one block. -/
theorem old_width_one (ι : Fin 512 → Block14 →ₗ[Bit] Space23)
    (inj : ∀ b, Function.Injective (ι b)) (a : Fin 512 → Space23)
    (left right : Finset (Fin 512)) (one : left.card ≤ 1) (two : right.card ≤ 1)
    (localRule : ∀ b ∉ left ∪ right, ∃ (pins : Block14 →ₗ[Bit] Bit × Bit)
      (gate : Bit × Bit → Bit), ∀ x, quadratic (a b + ι b x) = gate (pins x)) : False := by
  have all : univ ⊆ left ∪ right := by
    intro b _
    by_contra h
    obtain ⟨p,g,e⟩ := localRule b h
    exact two_inputs_fail _ (inj b) _ p g e
  have c := (card_le_card all).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at c
  omega

theorem private_select (Z Y : Bit) (b : Fin 512) :
    (∑ i : Fin 512, if i = b then Z+Y else 0) = Z+Y := by simp

theorem finite_separation_cost :
    5*16384 = 81920 ∧ 2^23 = 512*16384 ∧ 16384/(512*17) = 1 ∧
    512*(7+6+8+1)+511 = 11775 ∧ 11775 < 81920 ∧ 2*2 ≤ 2^23/2 := by decide

end RhoFloor.Track111
