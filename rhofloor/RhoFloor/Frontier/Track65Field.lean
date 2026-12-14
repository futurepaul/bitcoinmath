module
public import RhoFloor.Frontier.Track65Scratch
public import RhoFloor.Frontier.Track51.CubicPowerAndMoore5
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

@[expose] public section
namespace RhoFloor.Track65
open Track59 Module Equiv Equiv.Perm Frontier.Track38 Frontier.Track51 Finset
noncomputable section
variable {n a : ℕ} {K : Type} [Field K] [Fintype K] [Algebra Bit K]

lemma scalar_degree (R : MCCircuit n 1) :
    (fun x => boolToZ2 (R.eval x 0)) ∈ PolyLe n (R.mcSize+1) := by
  have e : (fun x => boolToZ2 (R.eval x 0)) = (fun _ => boolToZ2 (R.outputs 0).const) +
      ∑ i, boolToZ2 ((R.outputs 0).mask i) • (fun x => boolToZ2 (R.prog.evalWires x i)) := by
    funext x
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact mcAffine_eval_z2 _ _
  rw [e]
  exact Submodule.add_mem _ (const_mem_polyLe _)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mcProgram_wire_mem_polyLe _ _ R.prog i))

/-- The first moment of any nonzero component of inversion is nonzero.
Multiplicative translates of one functional exhaust the dual space. -/
lemma inv_moment (b : Basis (Fin n) Bit K) (L : Dual Bit K) (hl : L ≠ 0) :
    ∑ x : K, L x⁻¹ • x ≠ 0 := by
  classical
  intro hz
  let T := fun a : K => L.comp (LinearMap.mulLeft Bit a)
  have hi : Function.Injective T := by
    intro a c h
    by_contra hh
    apply hl
    ext x
    let y := x/(a-c)
    have hh' : L (a*y) = L (c*y) := DFunLike.congr_fun h y
    have e : (a-c)*y = x := mul_div_cancel₀ _ (sub_ne_zero.mpr hh)
    rw [← e,sub_mul,map_sub,hh',sub_self,LinearMap.zero_apply]
  have hs : Function.Surjective T := by
    let e : Dual Bit K ≃ₗ[Bit] K := LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
    have h := Finite.surjective_of_injective (e.injective.comp hi)
    intro M
    obtain ⟨a,ha⟩ := h (e M)
    exact ⟨a,e.injective ha⟩
  have he (M : Dual Bit K) : ∑ x : K, M x⁻¹ • x = 0 := by
    obtain ⟨a,rfl⟩ := hs M
    by_cases ha : a = 0
    · simp [T,ha]
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha)]
    calc
      _ = a * ∑ x : K, L x⁻¹ • x := by
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro x _
        change L (a*(a*x)⁻¹) • (a*x) = _
        rw [mul_inv,← mul_assoc,mul_inv_cancel₀ ha,one_mul,mul_smul_comm]
      _ = 0 := by rw [hz,mul_zero]
  have hzero : ∑ x : K, x⁻¹*x = 0 := by
    calc
      _ = ∑ x : K, ∑ i, (b.equivFun x⁻¹ i • x) * b i := by
        apply sum_congr rfl
        intro x _
        conv_lhs => lhs; rw [← b.sum_equivFun x⁻¹]
        rw [sum_mul]
        simp [mul_comm]
      _ = 0 := by
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        rw [← sum_mul,show ∑ x : K, b.equivFun x⁻¹ i • x = 0 from
          he ((LinearMap.proj i).comp b.equivFun.toLinearMap),zero_mul]
  have hi' (x : K) : x⁻¹*x = 1 - if x = 0 then 1 else 0 := by
    split_ifs with hx
    · simp [hx]
    · simp [hx]
  simp [hi',sum_sub_distrib] at hzero

def fieldFunc (b : Basis (Fin n) Bit K) (f : K → K) (x : Input n) :=
  b.equivFun (f (b.equivFun.symm x))

def boolEquiv (n : ℕ) : (Fin n → Bool) ≃ Input n := ⟨bits,asBool,asBool_bits,bits_asBool⟩

theorem gf2n_inv_mc (hn : 4 ≤ n) (b : Basis (Fin n) Bit K) :
    ∀ C : MCCircuit n n, C.computes (onBits (fieldFunc b Inv.inv)) → 2*n-3 ≤ C.mcSize := by
  rw [show 2*n-3 = n-3+n by omega]
  refine (prefix_lower_bound (by omega : 1 ≤ n) _ ?_).1
  intro c hc R hr he
  let L := basisFunctional b c
  apply inv_moment b L (basisFunctional_ne b hc)
  let e := (boolEquiv n).trans b.equivFun.symm.toEquiv
  rw [← e.sum_comp]
  have eq (x : Fin n → Bool) : L (e x)⁻¹ = boolToZ2 (R.eval x 0) := by
    rw [congrFun he x]
    simp only [onBits,asBool,fieldFunc,boolToZ2_z2ToBool]
    rfl
  apply b.equivFun.injective
  ext i
  rw [map_sum,map_zero,Finset.sum_apply]
  have hd := faceSum_eq_zero_of_mem_polyLe (⟨fun _ => false, univ⟩ : CoordFace n)
    (polyLe_mul (scalar_degree R) (coord_mem_polyLe (le_refl 1) i))
    (by simp [CoordFace.dim]; omega)
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,eq]
  have ex (x : Fin n → Bool) : b.equivFun (e x) = bits x := b.equivFun.apply_symm_apply _
  simpa [ex,bits,faceSum,facePoints] using hd

lemma jacobi_mersenne_neg_one (hn : 2 ≤ n) : jacobiSym (-1) (2^n-1) = -1 := by
  have h : (2^n-1)%4 = 3 := by
    have : 0 < 2^(n-2) := by positivity
    rw [show n = (n-2)+2 by omega,pow_add]; omega
  rw [jacobiSym.at_neg_one (by rw [Nat.odd_iff]; omega),ZMod.χ₄_nat_three_mod_four h]

def invertPerm (K : Type) [Field K] : Perm K := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩

omit [Algebra Bit K] in
lemma inv_sign [DecidableEq K] [CharP K 2] (hn : 2 ≤ n) (hk : Fintype.card K = 2^n) :
    sign (invertPerm K) = -1 := by
  classical
  have h : invertPerm K ^ 2 = 1 := by rw [sq]; ext; exact inv_inv _
  have he : Function.fixedPoints (invertPerm K) = ({0,1} : Set K) := by
    ext x
    change x⁻¹ = x ↔ x = 0 ∨ x = 1
    by_cases hx : x = 0
    · simp [hx]
    rw [or_iff_right hx, ← mul_right_inj' hx,mul_inv_cancel₀ hx,eq_comm (a := (1:K)), ← sq, sq_eq_one_iff]
    simp [CharTwo.neg_eq]
  rw [sign_of_pow_two_eq_one h,hk]
  have hc : Fintype.card (Function.fixedPoints (invertPerm K)) = 2 := by
    rw [← Nat.card_eq_fintype_card,he,Nat.card_eq_fintype_card]
    simp
  rw [hc]
  apply Odd.neg_one_pow
  rw [Nat.odd_iff,show n = (n-2)+2 by omega,pow_add]
  have : 0 < 2^(n-2) := by positivity
  omega

omit [Algebra Bit K] in
lemma inv_sign_jacobi [DecidableEq K] [CharP K 2] (hn : 2 ≤ n)
    (hk : Fintype.card K = 2^n) :
    (sign (invertPerm K) : ℤ) = jacobiSym (-1) (2^n-1) := by
  rw [inv_sign hn hk,jacobi_mersenne_neg_one hn]
  rfl

lemma field_card (b : Basis (Fin n) Bit K) : Fintype.card K = 2^n := by
  rw [Module.card_eq_pow_finrank (K := Bit),ZMod.card,finrank_eq_card_basis b,Fintype.card_fin]

theorem gf2n_inv_cleanToffoli_ge_2N_sub_2 (hn : 4 ≤ n) (b : Basis (Fin n) Bit K)
    (T : CleanToffoliCircuit n a)
    (ht : T.computesClean (fieldFunc b (fun x => x^(2^n-2)))) : 2*n-2 ≤ T.toffoliCount := by
  classical
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap Bit K).injective 2
  have hk := field_card b
  have e : (fun x : K => x^(2^n-2)) = Inv.inv := by
    funext x
    have ha : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
    by_cases hx : x = 0
    · simp [hx,show 2^n-2 ≠ 0 by omega]
    apply (mul_right_cancel₀ hx)
    rw [← pow_succ,show 2^n-2+1 = Fintype.card K - 1 by omega,FiniteField.pow_card_sub_one_eq_one _ hx,
      inv_mul_cancel₀ hx]
  rw [e] at ht
  have hs := oddPerm_cleanToffoli_ge_mc_succ hn
    (b.equivFun.toEquiv.permCongr (invertPerm K))
    (by
      rw [sign_permCongr]
      apply Units.ext
      rw [inv_sign_jacobi (by omega : 2 ≤ n) hk,jacobi_mersenne_neg_one (by omega)]
      rfl) _ (gf2n_inv_mc hn b) T ht
  omega
end
end RhoFloor.Track65
