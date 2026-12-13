module

public import AlgebraicRigidityIPS.Expansion
public import AlgebraicRigidityIPS.LocalMaps
public import AlgebraicRigidityIPS.BooleanPolynomials

@[expose] public section

namespace AlgebraicRigidityIPS.DualLinear

open AlgebraicRigidityIPS.LocalMaps

open AlgebraicRigidityIPS.Expansion

open AlgebraicRigidityIPS.BooleanPolynomials

open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section Section1SinglePinIdeal

/-- A polynomial `p : BoolPoly m` is supported on variable set `V : Finset (Fin m)`
(`p ∈ BoolPoly(V)`) iff every monomial in its canonical support `p.supp` is a subset of `V`. -/
def _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.SupportedOn {m : ℕ} (V : Finset (Fin m))
    (p : BoolPoly m) : Prop :=
  ∀ S ∈ p.supp, S ⊆ V

theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_mono {m : ℕ}
    {V W : Finset (Fin m)} {p : BoolPoly m}
    (hVW : V ⊆ W) (hp : p.SupportedOn V) : p.SupportedOn W :=
  fun S hS => (hp S hS).trans hVW

@[simp] theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_zero {m : ℕ}
    (V : Finset (Fin m)) :
    (0 : BoolPoly m).SupportedOn V := by
  intro S hS; simp at hS

@[simp] theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_one {m : ℕ}
    (V : Finset (Fin m)) :
    (1 : BoolPoly m).SupportedOn V := by
  intro S hS
  have hEq : S = ∅ := by simpa using hS
  subst hEq; exact Finset.empty_subset V

@[simp] theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_const {m : ℕ}
    (V : Finset (Fin m)) (c : ZMod 2) :
    (BoolPoly.const c).SupportedOn V := by
  unfold BoolPoly.const
  split_ifs
  · exact BoolPoly.supportedOn_zero V
  · exact BoolPoly.supportedOn_one V

@[simp] theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_monomial {m : ℕ}
    (V S : Finset (Fin m)) :
    (BoolPoly.monomial S).SupportedOn V ↔ S ⊆ V := by
  simp [BoolPoly.SupportedOn, BoolPoly.monomial]

@[simp] theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_var {m : ℕ}
    (V : Finset (Fin m)) (a : Fin m) :
    (BoolPoly.var a).SupportedOn V ↔ a ∈ V := by
  simp [BoolPoly.var]

theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_add {m : ℕ}
    {V : Finset (Fin m)} {p q : BoolPoly m}
    (hp : p.SupportedOn V) (hq : q.SupportedOn V) : (p + q).SupportedOn V := by
  intro S hS
  have hmem : S ∈ symmDiff p.supp q.supp := hS
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hp S h1
  · exact hq S h2

theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_mul {m : ℕ}
    {V : Finset (Fin m)} {p q : BoolPoly m}
    (hp : p.SupportedOn V) (hq : q.SupportedOn V) : (p * q).SupportedOn V := by
  intro S hS
  have hmem := (Finset.mem_filter.mp hS).1
  rcases Finset.mem_biUnion.mp hmem with ⟨A, hA, hImg⟩
  rcases Finset.mem_image.mp hImg with ⟨B, hB, rfl⟩
  exact Finset.union_subset (hp A hA) (hq B hB)

theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.supportedOn_sum {m : ℕ} {ι : Type*}
    (V : Finset (Fin m)) (s : Finset ι)
    (f : ι → BoolPoly m) (hf : ∀ i ∈ s, (f i).SupportedOn V) :
    (∑ i ∈ s, f i).SupportedOn V := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact BoolPoly.supportedOn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Evaluation of a polynomial supported on `V` depends only on coordinates in `V`. -/
theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.eval_eq_of_supportedOn {m : ℕ}
    {V : Finset (Fin m)} {p : BoolPoly m}
    (hp : p.SupportedOn V) {x x' : Fin m → ZMod 2} (hEq : ∀ v ∈ V, x v = x' v) :
    p.eval x = p.eval x' := by
  unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun S hS => Finset.prod_congr rfl fun v hv => hEq v (hp S hS hv)

/-- Canonical single-pin `Goldreich4` polynomial `x_{a₁} + x_{a₂} + x_b x_c + c₀ ∈ BoolPoly m`. -/
def goldreich4PinPoly {m : ℕ} (a₁ a₂ b c : Fin m) (c₀ : ZMod 2) : BoolPoly m :=
  BoolPoly.var a₁ + BoolPoly.var a₂ + BoolPoly.var b * BoolPoly.var c + BoolPoly.const c₀

/-- Exact identification of `pinPoly spec.toPrinter y i` with `goldreich4PinPoly`. -/
theorem pinPoly_goldreich4_eq {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    pinPoly spec.toPrinter y i =
      goldreich4PinPoly (spec.a₁ i) (spec.a₂ i) (spec.b i) (spec.c i) (spec.constBit i + y i) := by
  apply BoolPoly.ext_eval
  intro x
  rw [eval_pinPoly, spec.eval_eq]
  simp only [goldreich4PinPoly, BoolPoly.eval_add, BoolPoly.eval_var, BoolPoly.eval_mul,
    BoolPoly.eval_const]
  ring

theorem pinPoly_goldreich4_supportedOn {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q)
    (y : Fin N → ZMod 2) (i : Fin N) :
    (pinPoly spec.toPrinter y i).SupportedOn (spec.vars i) := by
  rw [pinPoly_goldreich4_eq]
  unfold goldreich4PinPoly
  refine BoolPoly.supportedOn_add (BoolPoly.supportedOn_add (BoolPoly.supportedOn_add ?_ ?_) ?_) ?_
  · simp [Goldreich4Spec.vars]
  · simp [Goldreich4Spec.vars]
  · exact BoolPoly.supportedOn_mul (by simp [Goldreich4Spec.vars]) (by simp [Goldreich4Spec.vars])
  · exact BoolPoly.supportedOn_const _ _

end Section1SinglePinIdeal


section Section3ExpanderClosureEngine

/-- Single-variable polynomial substitution `x_a ↦ q` on `BoolPoly m` (underlying function). -/
def _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.substVarFun {m : ℕ} (a : Fin m)
    (q : BoolPoly m) (p : BoolPoly m) : BoolPoly m :=
  ∑ S ∈ p.supp, ∏ v ∈ S, if v = a then q else BoolPoly.var v

theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.eval_prod {m : ℕ} {ι : Type*}
    (x : Fin m → ZMod 2) (s : Finset ι) (f : ι → BoolPoly m) :
    (∏ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, BoolPoly.eval_mul, ih]

/-- Exact evaluation semantics of `BoolPoly.substVarFun`: evaluating `p[x_a := q]` at `x` equals
evaluating `p` at `Function.update x a (q.eval x)`! -/
theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.eval_substVarFun {m : ℕ} (a : Fin m)
    (q p : BoolPoly m) (x : Fin m → ZMod 2) :
    (BoolPoly.substVarFun a q p).eval x = p.eval (Function.update x a (q.eval x)) := by
  unfold BoolPoly.substVarFun
  rw [BoolPoly.eval_sum]
  conv_rhs => unfold BoolPoly.eval
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [BoolPoly.eval_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hva : v = a
  · subst hva; simp [BoolPoly.eval]
  · simp [hva]

/-- **Single-Variable Substitution Ring Homomorphism (`BoolPoly.substVar`):**
The unique `BoolPoly m →+* BoolPoly m` sending `var a ↦ q` and fixing every `var v` (`v ≠ a`). -/
def _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.substVar {m : ℕ} (a : Fin m) (q : BoolPoly m) :
    BoolPoly m →+* BoolPoly m where
  toFun := BoolPoly.substVarFun a q
  map_one' := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_substVarFun, BoolPoly.eval_one, BoolPoly.eval_one]
  map_mul' p₁ p₂ := by
    apply BoolPoly.ext_eval; intro x
    simp [BoolPoly.eval_substVarFun]
  map_zero' := by
    apply BoolPoly.ext_eval; intro x
    rw [BoolPoly.eval_substVarFun, BoolPoly.eval_zero, BoolPoly.eval_zero]
  map_add' p₁ p₂ := by
    apply BoolPoly.ext_eval; intro x
    simp [BoolPoly.eval_substVarFun]

@[simp] theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.eval_substVar {m : ℕ} (a : Fin m)
    (q p : BoolPoly m) (x : Fin m → ZMod 2) :
    (BoolPoly.substVar a q p).eval x = p.eval (Function.update x a (q.eval x)) :=
  BoolPoly.eval_substVarFun a q p x

/-- `BoolPoly.substVar a q` fixes every polynomial supported on a variable set `W` avoiding `a`. -/
theorem _root_.AlgebraicRigidityIPS.BooleanPolynomials.BoolPoly.substVar_eq_self_of_supportedOn {m : ℕ}
    {a : Fin m} {W : Finset (Fin m)}
    (haW : a ∉ W) (q : BoolPoly m) {p : BoolPoly m} (hp : p.SupportedOn W) :
    BoolPoly.substVar a q p = p := by
  apply BoolPoly.ext_eval
  intro x
  rw [BoolPoly.eval_substVar]
  refine BoolPoly.eval_eq_of_supportedOn hp fun v hv => ?_
  have hne : v ≠ a := fun h => haW (h ▸ hv)
  simp [Function.update_of_ne hne]

/-- Variable union `⋃_{i ∈ U} spec.vars i` (definitional alias of `Goldreich4Spec.nbrs`). -/
abbrev varsUnion {m N Δ_Q : ℕ} (spec : Goldreich4Spec m N Δ_Q) (U : Finset (Fin N)) :
    Finset (Fin m) :=
  spec.nbrs U

end Section3ExpanderClosureEngine


end AlgebraicRigidityIPS.DualLinear
