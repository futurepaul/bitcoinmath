module
public import RhoFloor.Frontier.Track65Cube

@[expose] public section
namespace RhoFloor.Track65
open Track59 Module
noncomputable section

def fiveProducts (x : Input 4) : Input 4 :=
  let a := x 0
  let b := x 1
  let c := x 2
  let d := x 3
  let p := (a+b)*c
  let q := (b+p)*d
  let r := (a+d)*(a+p)
  let s := a*(c+p+q+r)
  let t := (a+c)*(a+p+q+s)
  ![c+q,a+c+d+r+t,a+q+r+s,b+s]

variable {K : Type} [Field K] [Fintype K] [Algebra Bit K]

omit [Algebra Bit K] in
lemma root16 (hc : Fintype.card K = 16) [CharP K 2] :
    ∃ z : K, z^4 = z + 1 := by
  classical
  obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Kˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,hc] at hg
  let x : K := g
  have hx : x ≠ 0 := g.ne_zero
  have hu (m : ℕ) (e : x^m = 1) : 15 ∣ m := by
    have e' : g^m = 1 := Units.ext (by simpa [x] using e)
    change orderOf g = 15 at hg
    rw [← hg]; exact orderOf_dvd_of_pow_eq_one e'
  have h5 : x^5-1 ≠ 0 := fun e => (by decide : ¬15 ∣ 5) (hu 5 (sub_eq_zero.mp e))
  have h3 : x^2+x+1 ≠ 0 := fun e => (by decide : ¬15 ∣ 3) (hu 3 (by
    linear_combination (x-1)*e))
  have h15 : x^15 = 1 := by
    simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
  have h : (x^4-x-1)*(x^4-x^3-1)*(x^5-1)*(x^2+x+1) = 0 := by
    have he : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
    linear_combination h15 + (-x-x^2-x^3+x^5+2*x^6+2*x^7+x^8-x^10-x^11-x^12)*he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right h3)).resolve_right h5)
    with e|e
  · exact ⟨x,by linear_combination e⟩
  · refine ⟨x⁻¹,?_⟩
    field_simp
    grind

def tower (z : K) : Input 4 →ₗ[Bit] K where
  toFun x := x 0 • z + x 1 • (z^3+z^2) + x 2 • (z+1) + x 3 • (z^3+z)
  map_add' := by intro x y; simp [add_smul]; abel
  map_smul' := by intro c x; simp [smul_add,mul_smul]

omit [Fintype K] in
lemma tower_mul [CharP K 2] (z : K) (hz : z^4 = z+1) (x : Input 4) (hx : x ≠ 0) :
    tower z x * tower z (fiveProducts x) = 1 := by
  have h : x = ![x 0,x 1,x 2,x 3] := by funext i; fin_cases i <;> rfl
  rw [h] at hx ⊢
  generalize x 0 = a, x 1 = b, x 2 = c, x 3 = d at hx ⊢
  clear h x
  rcases bit01 a with rfl|rfl <;> rcases bit01 b with rfl|rfl <;>
    rcases bit01 c with rfl|rfl <;> rcases bit01 d with rfl|rfl
  · exact (hx (by funext i; fin_cases i <;> rfl)).elim
  all_goals
    clear hx
    simp [tower,fiveProducts,CharTwo.add_self_eq_zero]
    grind

theorem tower_basis (hc : Fintype.card K = 16) :
    ∃ b : Basis (Fin 4) Bit K, fieldFunc b Inv.inv = fiveProducts := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  obtain ⟨z,hz⟩ := root16 hc
  have hi : Function.Injective (tower z) := by
    apply (injective_iff_map_eq_zero (tower z)).mpr
    intro x hx
    by_contra hn
    have e := tower_mul z hz x hn
    rw [hx,zero_mul] at e
    exact zero_ne_one e
  let e := LinearEquiv.ofBijective (tower z)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp [hc,Input,Bit,ZMod.card]⟩)
  refine ⟨Basis.ofEquivFun e.symm,?_⟩
  funext x
  rw [fieldFunc,Basis.equivFun_ofEquivFun,LinearEquiv.symm_symm]
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  by_cases hx : x = 0
  · subst x
    rw [show fiveProducts 0 = 0 by funext i; fin_cases i <;> rfl,map_zero,inv_zero]
  · exact inv_eq_of_mul_eq_one_right (tower_mul z hz x hx)

end
end RhoFloor.Track65
