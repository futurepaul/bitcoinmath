module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic

@[expose] public section
namespace RhoFloor.Track105
open Finset Module
open scoped Classical
abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit
abbrev Port := Bit × Bit × Bit

def signBit (b : Bit) : ℤ := if b = 0 then 1 else -1

theorem sign_sum : ∀ a b : Bit, signBit (a+b) = signBit a * signBit b := by
  unfold signBit Bit
  decide

variable {X : Type} [AddCommGroup X] [Module Bit X]

theorem orthogonal [Fintype X] (L : Dual Bit X) :
    ∑ x, signBit (L x) = if L = 0 then (Fintype.card X : ℤ) else 0 := by
  split_ifs with h
  · simp [h,signBit]
  obtain ⟨a,ha⟩ : ∃ a, L a ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  have e := Fintype.sum_equiv (Equiv.addRight a)
    (fun x => -signBit (L x)) (fun x => signBit (L x))
    (by intro x; simp [map_add,sign_sum,show signBit (L a) = -1 by simp [signBit,ha]])
  rw [sum_neg_distrib] at e
  omega

def weight (t : Port) : ℤ :=
  if t.1 = 0 then if t.2 = (0,0) then 2 else 0 else 1

def exponentBit (t : Port) (z a b : Bit) : Bit :=
  t.1*z + t.2.1*a + t.2.2*b + t.2.1*t.2.2

theorem local_walsh : ∀ z a b : Bit,
    (∑ t : Port, weight t * signBit (exponentBit t z a b)) =
      if z = a*b then 4 else 0 := by
  unfold weight signBit exponentBit Port Bit
  decide +kernel

theorem phase_product {I : Type} (s : Finset I) (f : I → Bit) :
    signBit (∑ i ∈ s, f i) = ∏ i ∈ s, signBit (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | @insert a s h ih => rw [sum_insert h,prod_insert h,sign_sum,ih]

variable {s : ℕ}

theorem trace_unique (g : Fin s → Cube s → Bit)
    (tri : ∀ i z w, (∀ j < i, z j = w j) → g i z = g i w) :
    ∃! z : Cube s, ∀ i, z i = g i z := by
  have partialTrace (k : ℕ) (bound : k ≤ s) :
      ∃ z : Cube s, ∀ i : Fin s, i.val < k → z i = g i z := by
    induction k with
    | zero => exact ⟨0,by simp⟩
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih (by omega)
      let j : Fin s := ⟨k,by omega⟩
      have jv : j.val = k := rfl
      let w := Function.update z j (g j z)
      refine ⟨w,fun i hi => ?_⟩
      have e (a : Fin s) (ha : a.val < k) : w a = z a :=
        Function.update_of_ne (show a ≠ j by omega) _ _
      rw [tri i w z (fun a ha => e a (by omega))]
      by_cases h : i = j
      · subst i; exact Function.update_self _ _ _
      exact (e i (by omega)).trans (hz i (by omega))
  obtain ⟨z,hz⟩ := partialTrace s le_rfl
  refine ⟨z, fun i => hz i i.isLt, ?_⟩
  intro w hw
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih => exact (hw i).trans ((tri i w z ih).trans (hz i i.isLt).symm)

variable (A B : Fin s → Dual Bit (X × Cube s)) (a b : Cube s)
  (L : Dual Bit (X × Cube s)) (c : Bit)

def rowSum (t : Fin s → Port) : Dual Bit (X × Cube s) :=
  L + ∑ i, ((t i).1 • ((LinearMap.proj i).comp (LinearMap.snd Bit X (Cube s))) +
    (t i).2.1 • A i + (t i).2.2 • B i)

def phaseSum (t : Fin s → Port) : Bit :=
  c + ∑ i, ((t i).2.1 * a i + (t i).2.2 * b i + (t i).2.1 * (t i).2.2)

theorem affine_factor (t : Fin s → Port) (y : X × Cube s) :
    signBit (L y + c) * (∏ i, weight (t i) *
      signBit (exponentBit (t i) (y.2 i) (A i y+a i) (B i y+b i))) =
    (∏ i, weight (t i)) * signBit (phaseSum a b c t) * signBit (rowSum A B L t y) := by
  have e : L y + c + ∑ i, exponentBit (t i) (y.2 i) (A i y+a i) (B i y+b i) =
      phaseSum a b c t + rowSum A B L t y := by
    simp only [phaseSum,rowSum,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply,exponentBit,
      mul_add,sum_add_distrib]
    abel
  rw [prod_mul_distrib, ← phase_product, mul_left_comm, ← sign_sum, e, sign_sum,mul_assoc]

theorem walsh_trace (y : X × Cube s) :
    (∑ t : Fin s → Port, (∏ i, weight (t i)) * signBit (phaseSum a b c t) *
      signBit (rowSum A B L t y)) =
    if ∀ i, y.2 i = (A i y + a i)*(B i y + b i) then
      signBit (L y+c)*4^s else 0 := by
  simp_rw [← affine_factor, ← mul_sum]
  rw [← Fintype.prod_sum (fun i t => weight t * signBit (exponentBit t (y.2 i) (A i y+a i) (B i y+b i)))]
  simp_rw [local_walsh]
  rw [Fintype.prod_ite_zero]
  simp [mul_ite]

/-- Integer normalization. Divide both sides by 2^(n+s) for the mean. -/
theorem exact_count [Fintype X] (run : X → Cube s)
    (graph : ∀ x z, (∀ i, z i = (A i (x,z)+a i)*(B i (x,z)+b i)) ↔ z = run x) :
    (∑ x, signBit (L (x,run x)+c)) * 2^s =
      Fintype.card X * ∑ t : Fin s → Port, if rowSum A B L t = 0 then
        (∏ i, weight (t i)) * signBit (phaseSum a b c t) else 0 := by
  have e := sum_congr (s₁ := univ) rfl (fun y _ => walsh_trace A B a b L c y)
  rw [sum_comm] at e
  simp_rw [← mul_sum,orthogonal] at e
  rw [Fintype.sum_prod_type] at e
  simp only [graph, sum_ite_eq',mem_univ,ite_true, ← sum_mul] at e
  apply mul_right_cancel₀ (show (2:ℤ)^s ≠ 0 by positivity)
  rw [mul_assoc, ← mul_pow, show (2:ℤ)*2 = 4 by norm_num, ← e]
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp [Fintype.card_prod,Cube,Bit,ZMod.card]; ring

/-- Operand coefficients synthesize the raw row after eliminating every trace coordinate. -/
def rawMap (P Q : Fin s → Dual Bit X) : (Cube s × Cube s) →ₗ[Bit] Dual Bit X where
  toFun u := ∑ i, (u.1 i • P i + u.2 i • Q i)
  map_add' := by intros; simp [add_smul,sum_add_distrib]; abel
  map_smul' := by intros; simp [smul_add,smul_sum,mul_smul]

theorem dual_dimension [FiniteDimensional Bit X] (P Q : Fin s → Dual Bit X) :
    finrank Bit (rawMap P Q).ker = 2*s - finrank Bit (rawMap P Q).range := by
  have h := (rawMap P Q).finrank_range_add_finrank_ker
  simp only [finrank_prod,Cube,finrank_pi,Fintype.card_fin] at h
  unfold Cube
  omega

theorem nonempty_fiber {E : Type} [AddCommGroup E] [Module Bit E]
    (R : X →ₗ[Bit] E) (u : X) :
    Nonempty (R.ker ≃ {x // R x = R u}) := by
  exact ⟨⟨fun v => ⟨v.val+u, by rw [map_add,show R v.val = 0 from v.property,zero_add]⟩,
    fun x => ⟨x.val-u, by rw [LinearMap.mem_ker,map_sub,x.property,sub_self]⟩,
    by intro v; ext; simp, by intro x; ext; simp⟩⟩

theorem trace_coordinates (U : Dual Bit (X × Cube s)) :
    (∃! l : Cube s, ∀ x z, U (x,z) + (∑ i, l i * z i) = 0) ↔
    ∀ x, U (x,0) = 0 := by
  constructor
  · rintro ⟨l,h,_⟩ x
    simpa using h x 0
  intro h
  let e : Fin s → Cube s := fun i => Pi.single i 1
  refine ⟨fun i => -U (0,e i), ?_, ?_⟩
  · intro x z
    have decomp : (x,z) = (x,(0 : Cube s)) + ∑ i, z i • ((0 : X),e i) := by
      ext j
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum,e,Finset.sum_apply,Pi.single_apply]
    rw [decomp]
    simp only [map_add,map_sum,map_smul,h,zero_add,smul_eq_mul,mul_neg,sum_neg_distrib,mul_comm,add_neg_cancel]
  intro l hl
  funext i
  have a₁ := hl 0 (e i)
  rw [add_comm] at a₁
  exact eq_neg_of_add_eq_zero_left (by simpa [e,Pi.single_apply] using a₁)

theorem raw_equation (u : Cube s × Cube s) (l : Cube s) (x : X) :
    rowSum A B L (fun i => (l i,u.1 i,u.2 i)) (x,0) =
      L (x,0) + rawMap (fun i => (A i).comp (LinearMap.inl Bit X (Cube s)))
        (fun i => (B i).comp (LinearMap.inl Bit X (Cube s))) u x := by
  simp [rowSum,rawMap,LinearMap.sum_apply]

theorem row_coordinates (u : Cube s × Cube s) (l : Cube s) (y : X × Cube s) :
    rowSum A B L (fun i => (l i,u.1 i,u.2 i)) y =
    rowSum A B L (fun i => (0,u.1 i,u.2 i)) y + ∑ i, l i*y.2 i := by
  simp [rowSum,LinearMap.sum_apply,sum_add_distrib]
  abel

/-- The raw coordinate algorithm enumerates the dual of the operand span.
Restriction to that span is onto by linear extension. -/
theorem primal_coordinates [FiniteDimensional Bit X] (S : Submodule Bit (Dual Bit X)) :
    finrank Bit (Dual Bit S) = finrank Bit S ∧
    ∀ x y : X, (∀ f : S, f.val x = f.val y) → ∀ f ∈ S, f x = f y := by
  exact ⟨Subspace.dual_finrank_eq (K := Bit) (V := ↥S),fun _ _ h f hf => h ⟨f,hf⟩⟩

omit [AddCommGroup X] [Module Bit X] in
theorem ones_recovery [Fintype X] (f : X → Bit) :
    (∑ x, signBit (f x)) + 2 * (#{x | f x ≠ 0} : ℤ) = Fintype.card X := by
  have e : ∀ b : Bit, signBit b + 2 * (if b ≠ 0 then (1:ℤ) else 0) = 1 := by
    unfold signBit Bit
    decide
  simpa only [sum_add_distrib,← mul_sum,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_congr (s₁ := univ) rfl (fun x _ => e (f x))

end RhoFloor.Track105
