module

public import RhoFloor.Frontier.Track84GoldInverse
public import RhoFloor.Frontier.Track84Ceilings

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {m n d k : ℕ} {K : Type} [Field K] [Fintype K] [Algebra B K]


open RhoFloor.Track58 hiding Cube twice
open RhoFloor.Track61

omit [Fintype K] in
theorem gold_derivative (e : Cube n ≃ₗ[B] K) (a : K) (x y z : Cube n) :
    diff y (diff x (trPower e 3 a)) z =
      Algebra.trace B K (a * (e x * e y ^ 2 + e x ^ 2 * e y)) := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  simp only [diff_apply,trPower,LinearMap.coe_mk,AddHom.coe_mk,map_add,← map_sub]
  congr 1
  simp only [pow_succ _ 2,CharTwo.add_sq]
  ring

omit [Fintype K] in
theorem gold_quadratic (e : Cube n ≃ₗ[B] K) (a : K) :
    trPower e 3 a ∈ RM _ 2 := by
  rw [rm_succ]
  intro x
  rw [rm_succ]
  intro y d z
  simp only [cube,LinearMap.id_apply,gold_derivative]

theorem gold_kernel (e : Cube n ≃ₗ[B] K) {a : K} (ha : a ≠ 0)
    (x : Cube n) (hx : x ≠ 0) :
    x ∈ (polar _ (gold_quadratic e a)).ker ↔ a*(e x)^3 = 1 := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  let t := a*(e x)^3
  let L := polar _ (gold_quadratic e a)
  have hh : e x ≠ 0 := (map_ne_zero_iff e e.injective).mpr hx
  have traceSq (z : K) : Algebra.trace B K (z^2) = Algebra.trace B K z := by
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic,ZMod.card] using
      Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic B K) z
  have eq (z : K) : L x (e.symm (e x*z)) = Algebra.trace B K ((t+t^2)*z^2) := by
    change diff _ (diff x (trPower e 3 a)) 0 = _
    rw [gold_derivative,e.apply_symm_apply,add_mul,map_add,← mul_pow,traceSq,← map_add]
    congr 1; unfold t; ring
  change L x = 0 ↔ t = 1
  constructor
  · intro h
    have ht : t+t^2 = 0 := by
      apply (traceForm_nondegenerate B K).1
      intro y
      obtain ⟨z,rfl⟩ := (FiniteField.frobeniusAlgEquivOfAlgebraic B K).surjective y
      rw [Algebra.traceForm_apply,FiniteField.coe_frobeniusAlgEquivOfAlgebraic,ZMod.card,← eq,h]
      rfl
    apply mul_left_cancel₀ (show t ≠ 0 from mul_ne_zero ha (pow_ne_zero _ hh))
    rw [mul_one,← sq]
    exact add_left_cancel (ht.trans (CharTwo.add_self_eq_zero t).symm)
  intro h
  apply LinearMap.ext
  intro y
  have he := eq (e y/e x)
  rw [mul_div_cancel₀ _ hh,e.symm_apply_apply,h,one_pow,CharTwo.add_self_eq_zero,
    zero_mul,map_zero] at he
  exact he

theorem gold_bias (e : Cube (2*m+1) ≃ₗ[B] K) {a : K} (ha : a ≠ 0) :
    bias 2 (trPower e 3 a) = (1/2 : ℚ)^(2*m) := by
  let L := polar _ (gold_quadratic e a)
  let F := goldPerm e
  let z := F.symm (e.symm a⁻¹)
  have eq : e z ^ 3 = a⁻¹ := by
    have h := congrArg e (F.apply_symm_apply (e.symm a⁻¹))
    change e (e.symm ((e z)^3)) = _ at h
    rwa [e.apply_symm_apply,e.apply_symm_apply] at h
  have hz : z ≠ 0 := by intro h; simp [h] at eq; exact ha eq.symm
  have hk : finrank B L.ker = 1 := by
    apply finrank_eq_one_iff'.mpr
    have h : z ∈ L.ker := (gold_kernel e ha z hz).mpr (by rw [eq,mul_inv_cancel₀ ha])
    refine ⟨⟨z,h⟩,fun he => hz (congrArg Subtype.val he),?_⟩
    intro x
    by_cases hx : x.val = 0
    · exact ⟨0,Subtype.ext (by simp [hx])⟩
    have hv := (gold_kernel e ha _ hx).mp x.property
    have he : (e x.val)^3 = (e z)^3 := mul_left_cancel₀ ha (by rw [hv,eq,mul_inv_cancel₀ ha])
    exact ⟨1,Subtype.ext (by rw [one_smul]; exact F.injective (congrArg e.symm he.symm))⟩
  have hd := L.finrank_range_add_finrank_ker
  rw [hk,finrank_pi,Fintype.card_fin] at hd
  rw [polar_bias _ (gold_quadratic e a),show finrank B L.range = 2*m by omega]

theorem gold_bounds (hm : 1 ≤ m) (e : Cube (2*m+1) ≃ₗ[B] K) :
    (∀ k, Computes (goldPerm e) k → 3*m ≤ k) ∧
    (∀ k, Computes (goldPerm e).symm k → 3*m ≤ k) := by
  refine ⟨?_,fun _ => gold_inverse_lower hm e⟩
  rintro k ⟨P,p,hp⟩
  obtain ⟨C,he,hc⟩ := program_circuit p
  let L := trPower e 3
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro a h
    apply (traceForm_nondegenerate B K).1
    intro y
    obtain ⟨x,hx⟩ := (goldPerm e).surjective (e.symm y)
    have hy : (e x)^3 = y := e.symm.injective hx
    rw [Algebra.traceForm_apply,← hy]
    exact congrFun h x
  have hr : finrank B L.range = 2*m+1 := by
    rw [LinearMap.finrank_range_of_inj hi,← e.finrank_eq,finrank_pi,Fintype.card_fin]
  have hg : RhoFloor.Track58.Gap 2 (2*m) L.range := by
    constructor
    · rintro _ ⟨a,rfl⟩; exact gold_quadratic e a
    rintro _ ⟨a,rfl⟩ hn
    exact (gold_bias e (fun h => hn (by rw [h,map_zero]))).le
  have ht := unrestricted_multiOutput_linear_middle C L.range le_rfl (by omega)
    (by omega) hr ((tr_outputs e 3).trans (hp.trans hc)) hg
  omega

end RhoFloor.Track84
