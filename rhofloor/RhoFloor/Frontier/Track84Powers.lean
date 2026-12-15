module

public import RhoFloor.Frontier.Track84Slices

public import Mathlib.RingTheory.Trace.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track84
open RhoFloor.Track67 Finset Module Submodule

variable {m n d k : ℕ} {K : Type} [Field K] [Fintype K] [Algebra B K]


def invExp (m : ℕ) := ∑ i ∈ range (m+1), 2^(2*i)

theorem exp_arith (m : ℕ) : 3 * invExp m + 1 = 2^(2*m+2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [invExp,sum_range_succ,show 2*(m+1) = 2*m+2 by omega,← invExp,
      pow_add _ (2*m+2) 2]
    omega

omit [Algebra B K] in
theorem exp_inverse (hc : Fintype.card K = 2^(2*m+1)) (x : K) : (x^3)^invExp m = x := by
  have he := exp_arith m
  rw [pow_succ] at he
  have hp : 1 ≤ 2^(2*m+1) := Nat.one_le_pow _ _ (by decide)
  rw [← pow_mul,show 3*invExp m = Fintype.card K + (Fintype.card K-1) by omega,pow_add,
    FiniteField.pow_card,← pow_succ',Nat.sub_add_cancel (by omega),FiniteField.pow_card]

def goldPerm (e : Cube (2*m+1) ≃ₗ[B] K) : Equiv.Perm (Cube (2*m+1)) :=
  have hc : Fintype.card K = 2^(2*m+1) := by
    rw [← Fintype.card_congr e.toEquiv]; simp [Cube,Word,B,ZMod.card]
  ⟨fun x => e.symm ((e x)^3),fun x => e.symm ((e x)^invExp m),
    fun x => by dsimp; rw [e.apply_symm_apply,exp_inverse hc,e.symm_apply_apply],
    fun x => by dsimp; rw [e.apply_symm_apply,← pow_mul,mul_comm (invExp m),pow_mul,exp_inverse hc,
      e.symm_apply_apply]⟩

def trPower (e : Cube n ≃ₗ[B] K) (d : ℕ) : K →ₗ[B] SignalOn (Fin n) where
  toFun a x := Algebra.trace B K (a * (e x)^d)
  map_add' a b := by ext; simp [add_mul]
  map_smul' c a := by ext; rcases bit c with rfl|rfl <;> simp

omit [Fintype K]

theorem tr_outputs (e : Cube n ≃ₗ[B] K) (d : ℕ) :
    (trPower e d).range ≤ aff (coords (fun x => e.symm ((e x)^d))) := by
  rintro _ ⟨a,rfl⟩
  let g (x : Cube n) := Algebra.trace B K (a*e x)
  have hg : g ∈ vars (Fin n) := affine_criterion (by intros; simp [g,mul_add])
  let F (x) := e.symm ((e x)^d)
  have h := Submodule.mem_map_of_mem (f := LinearMap.funLeft B B F) hg
  rw [vars,subst_aff] at h
  have he : trPower e d a = g ∘ F := by ext; simp [g,F,trPower]
  rw [he]
  exact h

def TrLow (f : Cube n → K) (d : ℕ) :=
  ∀ a : K, (fun x => Algebra.trace B K (a*f x)) ∈ vars (Fin n) ^ d

theorem tr_step {f : Cube n → K} (hf : TrLow f d) (u : Cube n → K)
    (hu : ∀ x y, u (x+y) = u x+u y) : TrLow (fun x => f x * u x) (d+1) := by
  have ho : u 0 = 0 := add_right_cancel
    (show u 0+u 0 = 0+u 0 by rw [← hu,add_zero,zero_add])
  have he (x : Cube n) : u x = ∑ i, (x i) • u (Pi.single i 1) := by
    let L : Cube n →ₗ[B] K := { toFun := u, map_add' := hu, map_smul' := by intro c x; rcases bit c with rfl|rfl <;> simp [ho] }
    have hx : x = ∑ i, x i • (Pi.single i 1 : Cube n) := by ext; simp [Pi.single_apply]
    simpa only [map_sum,map_smul,L,LinearMap.coe_mk,AddHom.coe_mk] using congrArg L hx
  intro a
  let g (i : Fin n) (x : Cube n) := Algebra.trace B K (a*u (Pi.single i 1)*f x)
  have h : (fun x => Algebra.trace B K (a*(f x*u x))) =
      ∑ i, g i*coords (id : Cube n → _) i := by
    ext x
    rw [he x,Finset.mul_sum,Finset.mul_sum,map_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    simp only [g,Pi.mul_apply,coords,id_eq]
    rcases bit (x i) with eq|eq <;> rw [eq] <;> simp [mul_comm,mul_left_comm]
  rw [h,pow_succ]
  exact sum_mem fun i _ => mul_mem_mul (hf _) (aff_mem _ i)

theorem tr_pow_step (e : Cube n ≃ₗ[B] K) {b : ℕ}
    (h : TrLow (fun x => (e x)^b) d) (j : ℕ) :
    TrLow (fun x => (e x)^(b+2^j)) (d+1) := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap B K).injective 2
  simp only [pow_add]
  exact tr_step h _ (by intros; rw [map_add,add_pow_expChar_pow])

theorem tr_inv_degree (e : Cube n ≃ₗ[B] K) (m : ℕ) :
    (trPower e (invExp m)).range ≤ vars (Fin n) ^ (m+1) := by
  have h (k : ℕ) : TrLow (fun x => (e x)^(∑ i ∈ range k, 2^(2*i))) k := by
    induction k with
    | zero =>
      intro a
      simp only [range_zero,sum_empty,pow_zero,mul_one]
      rcases bit (Algebra.trace B K a) with h|h <;> rw [h]
      · exact zero_mem _
      exact one_le.mp le_rfl
    | succ k ih =>
      rw [sum_range_succ]
      exact tr_pow_step e ih _
  rintro _ ⟨a,rfl⟩
  exact h (m+1) a

end RhoFloor.Track84
