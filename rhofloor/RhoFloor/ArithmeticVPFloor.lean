module

public import RhoFloor.AlgebraicFloor
public import RhoFloor.InnerProdAlgFloor
public import RhoFloor.BitTensorGauge
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Arithmetic circuits and tensor cuts over the secp256k1 base field

Laurent-series specialization preserves degree bounds and cannot increase matrix
rank. The degree argument applies to shared, division-free arithmetic circuits
on affine coordinates. The permanent's exponential lower bound concerns sums
whose factors live on opposite sides of the row cut.

The straight-line and Laurent-series models follow Anthropic's
`vp-vnp/Statement.lean` in the Apache-2.0 licensed formal-math repository.
-/

@[expose] public section

namespace RhoFloor.ArithmeticVPFloor

open MvPolynomial
open Secp256k1 (p n)

abbrev BitcoinField := ZMod p

instance : Fact (Nat.Prime p) := ⟨Secp256k1.p_prime⟩

theorem bitcoin_char : CharP BitcoinField p := inferInstance

theorem bitcoin_prime_ne_two : p ≠ 2 := by decide

theorem bitcoin_two_ne_zero : (2 : BitcoinField) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  change 2 % p = 0 at hval
  exact (by decide : 2 % p ≠ 0) hval

/-- Variables and field constants are available at every gate. Registers refer to
the outputs of earlier gates and can be read more than once. -/
inductive Operand (F V : Type*) (k : ℕ)
  | input (v : V)
  | const (c : F)
  | reg (i : Fin k)

def Operand.read {F V A : Type*} {k : ℕ} (input : V → A) (const : F → A)
    (regs : Fin k → A) : Operand F V k → A
  | .input v => input v
  | .const c => const c
  | .reg i => regs i

inductive GateOp
  | add
  | mul
  deriving DecidableEq

def GateOp.eval {A : Type*} [Add A] [Mul A] : GateOp → A → A → A
  | .add => (· + ·)
  | .mul => (· * ·)

/-- A straight-line program with `i` incoming registers and `j` registers after execution. -/
inductive Program (F V : Type*) : ℕ → ℕ → Type _
  | nil (i : ℕ) : Program F V i i
  | step {i j : ℕ} (pre : Program F V i j) (op : GateOp)
      (lhs rhs : Operand F V j) : Program F V i (j + 1)

namespace Program

variable {F V A : Type*} {i j k : ℕ}

def run (input : V → A) (const : F → A) (gate : GateOp → A → A → A)
    (env : Fin i → A) : {j : ℕ} → Program F V i j → Fin j → A
  | _, .nil _ => env
  | _, .step pre op l r =>
    let regs := pre.run input const gate env
    Fin.snoc regs (gate op (l.read input const regs) (r.read input const regs))

def mulSize : {j : ℕ} → Program F V i j → ℕ
  | _, .nil _ => 0
  | _, .step pre op _ _ => pre.mulSize + if op = .mul then 1 else 0

theorem start_le_end (pre : Program F V i j) : i ≤ j := by
  induction pre with
  | nil => exact le_rfl
  | step _ _ _ _ ih => exact ih.step

theorem mulSize_le (pre : Program F V i j) : pre.mulSize ≤ j - i := by
  induction pre with
  | nil => simp [mulSize]
  | step pre op _ _ ih =>
    have := pre.start_le_end
    cases op <;> simp [mulSize] at * <;> omega

def append (pre : Program F V i j) : {k : ℕ} → Program F V j k → Program F V i k
  | _, .nil _ => pre
  | _, .step post op l r => .step (pre.append post) op l r

theorem run_append (pre : Program F V i j) (post : Program F V j k)
    (input : V → A) (const : F → A) (gate : GateOp → A → A → A) (env : Fin i → A) :
    (pre.append post).run input const gate env =
      post.run input const gate (pre.run input const gate env) := by
  induction post with
  | nil => rfl
  | step post op l r ih => simp only [append, run, ih]

def mapConstants {G : Type*} (f : F → G) : {j : ℕ} → Program F V i j → Program G V i j
  | _, .nil _ => .nil _
  | _, .step pre op l r => .step (pre.mapConstants f) op (mapOperand f l) (mapOperand f r)
where
  mapOperand {j : ℕ} (f : F → G) : Operand F V j → Operand G V j
    | .input v => .input v
    | .const c => .const (f c)
    | .reg t => .reg t

private theorem read_mapOperand {G : Type*} (f : F → G) (v : Operand F V j)
    (input : V → A) (const : G → A) (env : Fin j → A) :
    (mapConstants.mapOperand f v).read input const env = v.read input (const ∘ f) env := by
  cases v <;> rfl

theorem run_mapConstants {G : Type*} (f : F → G) (pre : Program F V i j)
    (input : V → A) (const : G → A) (gate : GateOp → A → A → A) (env : Fin i → A) :
    (pre.mapConstants f).run input const gate env = pre.run input (const ∘ f) gate env := by
  induction pre with
  | nil => rfl
  | step pre op l r ih => simp only [mapConstants, run, ih, read_mapOperand]

theorem mulSize_mapConstants {G : Type*} (f : F → G) (pre : Program F V i j) :
    (pre.mapConstants f).mulSize = pre.mulSize := by
  induction pre with
  | nil => rfl
  | step pre op l r ih => simp only [mapConstants, mulSize, ih]

private theorem run_hom {B : Type*} (pre : Program F V i j)
    (input : V → A) (const : F → A) (gate : GateOp → A → A → A)
    (gate' : GateOp → B → B → B) (env : Fin i → A) (f : A → B)
    (hf : ∀ op x y, f (gate op x y) = gate' op (f x) (f y)) :
    f ∘ pre.run input const gate env =
      pre.run (f ∘ input) (f ∘ const) gate' (f ∘ env) := by
  have read_hom {t : ℕ} (v : Operand F V t) (regs : Fin t → A) :
      f (v.read input const regs) = v.read (f ∘ input) (f ∘ const) (f ∘ regs) := by
    cases v <;> rfl
  induction pre with
  | nil => rfl
  | step pre op l r ih =>
    funext t
    refine Fin.lastCases ?_ (fun u => ?_) t <;> simp only [Function.comp_apply, run, Fin.snoc_last, Fin.snoc_castSucc]
    · rw [hf, read_hom, read_hom, ih]
    · exact congrFun ih u

private theorem operand_degree [CommSemiring F] [Nontrivial F] (v : Operand F V j)
    (regs : Fin j → MvPolynomial V F) {b : ℕ} (hb : 1 ≤ b)
    (h : ∀ t, (regs t).totalDegree ≤ b) :
    (v.read X C regs).totalDegree ≤ b := by
  cases v with
  | input => rw [Operand.read, totalDegree_X]; exact hb
  | const => simp [Operand.read]
  | reg t => exact h t

theorem run_degree_le [CommSemiring F] [Nontrivial F] (pre : Program F V 0 j) (t : Fin j) :
    (pre.run X C GateOp.eval Fin.elim0 t).totalDegree ≤ 2 ^ pre.mulSize := by
  induction pre with
  | nil => exact Fin.elim0 t
  | step pre op l r ih =>
    have hpow : 1 ≤ 2 ^ pre.mulSize := Nat.one_le_two_pow
    have hl := operand_degree l _ hpow ih
    have hr := operand_degree r _ hpow ih
    refine Fin.lastCases ?_ (fun u => ?_) t <;> simp only [run, Fin.snoc_last, Fin.snoc_castSucc]
    · cases op
      · simpa [GateOp.eval, mulSize] using
          (totalDegree_add _ _).trans (max_le hl hr)
      · simpa [GateOp.eval, mulSize, pow_succ, Nat.mul_two] using
          (totalDegree_mul _ _).trans (Nat.add_le_add hl hr)
    · exact (ih u).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

def depthGate (op : GateOp) (l r : ℕ) : ℕ :=
  max l r + if op = .mul then 1 else 0

private theorem operand_degree_depth [CommSemiring F] [Nontrivial F] (v : Operand F V j)
    (regs : Fin j → MvPolynomial V F) (d : Fin j → ℕ)
    (h : ∀ t, (regs t).totalDegree ≤ 2 ^ d t) :
    (v.read X C regs).totalDegree ≤ 2 ^ v.read (fun _ => 0) (fun _ => 0) d := by
  cases v with
  | input => rw [Operand.read, totalDegree_X]; rfl
  | const => simp [Operand.read]
  | reg t => exact h t

theorem run_degree_le_depth [CommSemiring F] [Nontrivial F] (pre : Program F V 0 j) (t : Fin j) :
    (pre.run X C GateOp.eval Fin.elim0 t).totalDegree ≤
      2 ^ pre.run (fun _ => 0) (fun _ => 0) depthGate Fin.elim0 t := by
  induction pre with
  | nil => exact Fin.elim0 t
  | step pre op l r ih =>
    let d := pre.run (fun _ => 0) (fun _ => 0) depthGate Fin.elim0
    let dl := l.read (fun _ => 0) (fun _ => 0) d
    let dr := r.read (fun _ => 0) (fun _ => 0) d
    have hl := (operand_degree_depth l _ d ih).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left dl dr))
    have hr := (operand_degree_depth r _ d ih).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right dl dr))
    refine Fin.lastCases ?_ (fun u => ?_) t <;> simp only [run, Fin.snoc_last, Fin.snoc_castSucc]
    · change _ ≤ 2 ^ depthGate op dl dr
      cases op
      · simpa [GateOp.eval, depthGate] using
          (totalDegree_add _ _).trans (max_le hl hr)
      · simpa [GateOp.eval, depthGate, pow_succ, Nat.mul_two] using
          (totalDegree_mul _ _).trans (Nat.add_le_add hl hr)
    · exact ih u

end Program

/-- A single-output fan-in-two DAG with free sources. Size counts addition and multiplication gates. -/
structure ValiantCircuit (F V : Type*) where
  size : ℕ
  program : Program F V 0 size
  output : Operand F V size

namespace ValiantCircuit

variable {F V : Type*}

noncomputable def toPoly [CommSemiring F] (c : ValiantCircuit F V) : MvPolynomial V F :=
  c.output.read X C (c.program.run X C GateOp.eval Fin.elim0)

def mulSize (c : ValiantCircuit F V) : ℕ := c.program.mulSize

def mulDepth (c : ValiantCircuit F V) : ℕ :=
  c.output.read (fun _ => 0) (fun _ => 0)
    (c.program.run (fun _ => 0) (fun _ => 0) Program.depthGate Fin.elim0)

def mapConstants {G : Type*} (f : F → G) (c : ValiantCircuit F V) : ValiantCircuit G V :=
  ⟨c.size, c.program.mapConstants f, Program.mapConstants.mapOperand f c.output⟩

theorem toPoly_mapConstants {G : Type*} [CommSemiring F] [CommSemiring G]
    (f : F →+* G) (c : ValiantCircuit F V) :
    (c.mapConstants f).toPoly = MvPolynomial.map f c.toPoly := by
  unfold mapConstants toPoly
  simp only [Program.read_mapOperand, Program.run_mapConstants]
  have h := c.program.run_hom X C GateOp.eval GateOp.eval Fin.elim0 (MvPolynomial.map f)
    (fun op x y => by cases op <;> simp [GateOp.eval])
  have hv : MvPolynomial.map f ∘ (X : V → MvPolynomial V F) = X := by
    funext v
    simp
  have hc : MvPolynomial.map f ∘ (C : F → MvPolynomial V F) = C ∘ f := by
    funext a
    simp
  rw [hv, hc] at h
  have henv : MvPolynomial.map f ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → MvPolynomial V G) :=
    funext (fun i => Fin.elim0 i)
  rw [henv] at h
  rw [← h]
  cases c.output <;> simp [Operand.read]

theorem totalDegree_le_two_pow_mulSize [CommSemiring F] [Nontrivial F] (c : ValiantCircuit F V) :
    c.toPoly.totalDegree ≤ 2 ^ c.mulSize :=
  Program.operand_degree c.output _ Nat.one_le_two_pow c.program.run_degree_le

theorem totalDegree_le_two_pow_size [CommSemiring F] [Nontrivial F] (c : ValiantCircuit F V) :
    c.toPoly.totalDegree ≤ 2 ^ c.size :=
  c.totalDegree_le_two_pow_mulSize.trans
    (Nat.pow_le_pow_right (by decide) (by simpa [mulSize] using c.program.mulSize_le))

theorem totalDegree_le_two_pow_mulDepth [CommSemiring F] [Nontrivial F] (c : ValiantCircuit F V) :
    c.toPoly.totalDegree ≤ 2 ^ c.mulDepth :=
  Program.operand_degree_depth c.output _ _ c.program.run_degree_le_depth

end ValiantCircuit

def Computes {F V : Type*} [CommSemiring F] (f : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ c : ValiantCircuit F V, c.toPoly = f ∧ c.size ≤ s

/-- The Laurent-series output has no poles and its constant coefficient is `f`. -/
def BorderOutput {F V : Type*} [CommRing F] (f : MvPolynomial V F)
    (q : MvPolynomial V (LaurentSeries F)) : Prop :=
  ∀ d, (∀ i : ℤ, i < 0 → (q.coeff d).coeff i = 0) ∧ (q.coeff d).coeff 0 = f.coeff d

def Approximates {F V : Type*} [CommRing F] (f : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ c : ValiantCircuit (LaurentSeries F) V, BorderOutput f c.toPoly ∧ c.size ≤ s

def MulComputes {F V : Type*} [CommRing F] (f : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ c : ValiantCircuit F V, c.toPoly = f ∧ c.mulSize ≤ s

def MulApproximates {F V : Type*} [CommRing F] (f : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ c : ValiantCircuit (LaurentSeries F) V, BorderOutput f c.toPoly ∧ c.mulSize ≤ s

private theorem borderOutput_map {F V : Type*} [CommRing F] (f : MvPolynomial V F) :
    BorderOutput f (MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) f) := by
  intro d
  simp only [coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single]
  exact ⟨fun i hi => by simp [hi.ne], by simp⟩

theorem computes_implies_approximates {F V : Type*} [CommRing F]
    {f : MvPolynomial V F} {s : ℕ} (h : Computes f s) : Approximates f s := by
  obtain ⟨c, rfl, hs⟩ := h
  refine ⟨c.mapConstants HahnSeries.C, ?_, hs⟩
  rw [ValiantCircuit.toPoly_mapConstants]
  exact borderOutput_map _

theorem mulComputes_implies_mulApproximates {F V : Type*} [CommRing F]
    {f : MvPolynomial V F} {s : ℕ} (h : MulComputes f s) : MulApproximates f s := by
  obtain ⟨c, rfl, hs⟩ := h
  refine ⟨c.mapConstants HahnSeries.C, ?_, (c.program.mulSize_mapConstants (HahnSeries.C : F →+* LaurentSeries F)).le.trans hs⟩
  rw [ValiantCircuit.toPoly_mapConstants]
  exact borderOutput_map _

theorem BorderOutput.totalDegree_le {F V : Type*} [CommRing F]
    {f : MvPolynomial V F} {q : MvPolynomial V (LaurentSeries F)} (h : BorderOutput f q) :
    f.totalDegree ≤ q.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_mono
  intro d hd
  rw [mem_support_iff] at hd ⊢
  intro hz
  apply hd
  rw [← (h d).2, hz, HahnSeries.coeff_zero]

theorem border_degree_le_pow_size {F V : Type*} [CommRing F] [Nontrivial F]
    {f : MvPolynomial V F} {c : ValiantCircuit (LaurentSeries F) V}
    (h : BorderOutput f c.toPoly) : f.totalDegree ≤ 2 ^ c.size :=
  h.totalDegree_le.trans c.totalDegree_le_two_pow_size

theorem approximates_totalDegree_le_two_pow_size {F V : Type*} [CommRing F] [Nontrivial F]
    {f : MvPolynomial V F} {s : ℕ} (h : Approximates f s) : f.totalDegree ≤ 2 ^ s := by
  obtain ⟨c, hc, hs⟩ := h
  exact (border_degree_le_pow_size hc).trans (Nat.pow_le_pow_right (by decide) hs)

theorem mulApproximates_totalDegree_le_two_pow_size {F V : Type*} [CommRing F] [Nontrivial F]
    {f : MvPolynomial V F} {s : ℕ} (h : MulApproximates f s) : f.totalDegree ≤ 2 ^ s := by
  obtain ⟨c, hc, hs⟩ := h
  exact hc.totalDegree_le.trans (c.totalDegree_le_two_pow_mulSize.trans
    (Nat.pow_le_pow_right (by decide) hs))

theorem border_degree_le_pow_mulDepth {F V : Type*} [CommRing F] [Nontrivial F]
    {f : MvPolynomial V F} {c : ValiantCircuit (LaurentSeries F) V}
    (h : BorderOutput f c.toPoly) : f.totalDegree ≤ 2 ^ c.mulDepth :=
  h.totalDegree_le.trans c.totalDegree_le_two_pow_mulDepth

private theorem degree_floor {d t s : ℕ} (h : 2 ^ t < d) (hd : d ≤ 2 ^ s) : t + 1 ≤ s := by
  by_contra! hs
  exact (not_lt_of_ge (hd.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h

section BitcoinFloors

open AlgebraicFloor InnerProdAlgFloor

variable {f : MvPolynomial (Fin 2) BitcoinField}
variable {c : ValiantCircuit (LaurentSeries BitcoinField) (Fin 2)}

/-- Simultaneous depth and multiplication-count bounds for the Laurent-series circuit.
Exact circuits are included by mapping their constants to constant series. -/
theorem secp256k1_exact_ecdlp_border_floor (h : BorderOutput f c.toPoly)
    (hf : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesAt f k) :
    252 ≤ c.mulSize ∧ 252 ≤ c.mulDepth :=
  let hd := secp256k1_exact_poly_degree_gt_2pow251 f hf
  ⟨degree_floor hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor hd (border_degree_le_pow_mulDepth h)⟩

theorem secp256k1_exact_bit_border_floor (h : BorderOutput f c.toPoly)
    (j : Fin 256) (c₀ c₁ : BitcoinField) (hne : c₀ ≠ c₁)
    (hf : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesPredAt f c₀ c₁ (keyBit j) k) :
    253 ≤ c.mulSize ∧ 253 ≤ c.mulDepth :=
  let hd := secp256k1_all_bits_exact_poly_degree j f c₀ c₁ hne hf
  ⟨degree_floor hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor hd (border_degree_le_pow_mulDepth h)⟩

theorem secp256k1_tiny_adv_bit_border_floor (h : BorderOutput f c.toPoly)
    (j : Fin 256) (c₀ c₁ : BitcoinField) (hne : c₀ ≠ c₁)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1))
    (hmatch : ∀ k ∈ S, PolyMatchesPredAt f c₀ c₁ (keyBit j) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    189 ≤ c.mulSize ∧ 189 ≤ c.mulDepth :=
  let hd := secp256k1_all_bits_tiny_adv_poly_degree j f c₀ c₁ hne S hS hmatch hadv
  ⟨degree_floor hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor hd (border_degree_le_pow_mulDepth h)⟩

theorem secp256k1_exact_gl_border_floor (h : BorderOutput f c.toPoly)
    (r : Fin 256 → Bool) (hr : ∃ i, r i = true) (c₀ c₁ : BitcoinField) (hne : c₀ ≠ c₁)
    (hf : ∀ k : ℕ, 1 ≤ k → k < n → PolyMatchesPredAt f c₀ c₁ (glBit r) k) :
    252 ≤ c.mulSize ∧ 252 ≤ c.mulDepth :=
  let hd := secp256k1_gl_inner_prod_exact_poly_degree r hr f c₀ c₁ hne hf
  ⟨degree_floor hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor hd (border_degree_le_pow_mulDepth h)⟩

theorem secp256k1_tiny_adv_gl_border_floor (h : BorderOutput f c.toPoly)
    (r : Fin 256 → Bool) (hr : ∃ i, r i = true) (c₀ c₁ : BitcoinField) (hne : c₀ ≠ c₁)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (n - 1))
    (hmatch : ∀ k ∈ S, PolyMatchesPredAt f c₀ c₁ (glBit r) k)
    (hadv : (n - 1) / 2 + 2 ^ 191 ≤ S.card) :
    188 ≤ c.mulSize ∧ 188 ≤ c.mulDepth :=
  let hd := secp256k1_gl_inner_prod_tiny_adv_poly_degree r hr f c₀ c₁ hne S hS hmatch hadv
  ⟨degree_floor hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor hd (border_degree_le_pow_mulDepth h)⟩

theorem secp256k1_seven_eighths_ecdlp_border_floor (h : BorderOutput f c.toPoly)
    (hf : 8 * (open Classical in
      ((Finset.Icc 1 (n - 1)).filter fun k => ¬ PolyMatchesAt f k).card) ≤ n - 1) :
    250 ≤ c.mulSize ∧ 250 ≤ c.mulDepth :=
  let hd := secp256k1_partial_poly_degree_gt_2pow249 f hf
  ⟨degree_floor hd (h.totalDegree_le.trans c.totalDegree_le_two_pow_mulSize),
    degree_floor hd (border_degree_le_pow_mulDepth h)⟩

end BitcoinFloors

namespace Program

def Operand.weaken {F V : Type*} {i j : ℕ} (h : i ≤ j) :
    Operand F V i → Operand F V j
  | .const c => .const c
  | .input v => .input v
  | .reg t => .reg (Fin.castLE h t)

private theorem run_prefix {F V A : Type*} {i j : ℕ} (pre : Program F V i j)
    (input : V → A) (const : F → A) (gate : GateOp → A → A → A)
    (env : Fin i → A) (h : i ≤ j) (t : Fin i) :
    pre.run input const gate env (Fin.castLE h t) = env t := by
  induction pre with
  | nil => rfl
  | @step j pre op l r ih =>
    rw [run, show Fin.castLE h t = (Fin.castLE pre.start_le_end t).castSucc from rfl,
      Fin.snoc_castSucc, ih]

private theorem read_weaken {F V A : Type*} {i j : ℕ} (pre : Program F V i j)
    (input : V → A) (const : F → A) (gate : GateOp → A → A → A)
    (env : Fin i → A) (v : Operand F V i) :
    (Operand.weaken pre.start_le_end v).read input const (pre.run input const gate env) =
      v.read input const env := by
  cases v with
  | input => rfl
  | const => rfl
  | reg => exact run_prefix pre input const gate env _ _

end Program

/-- Formulas can be compiled to the same straight-line model used for shared circuits. -/
inductive Formula (F V : Type*)
  | input (v : V)
  | const (c : F)
  | node (op : GateOp) (lhs rhs : Formula F V)

namespace Formula

variable {F V : Type*}

def size : Formula F V → ℕ
  | .input _ | .const _ => 0
  | .node _ l r => l.size + r.size + 1

noncomputable def toPoly [CommSemiring F] : Formula F V → MvPolynomial V F
  | .input v => X v
  | .const c => C c
  | .node op l r => op.eval l.toPoly r.toPoly

structure Fragment (F V : Type*) (i : ℕ) where
  endReg : ℕ
  program : Program F V i endReg
  output : Operand F V endReg

def emit (i : ℕ) : Formula F V → Fragment F V i
  | .input v => ⟨i, .nil _, .input v⟩
  | .const c => ⟨i, .nil _, .const c⟩
  | .node op l r =>
    let L := l.emit i
    let R := r.emit L.endReg
    let pre := L.program.append R.program
    ⟨R.endReg + 1, .step pre op (Program.Operand.weaken R.program.start_le_end L.output) R.output,
      .reg (Fin.last R.endReg)⟩

private theorem emit_size (f : Formula F V) (i : ℕ) : (f.emit i).endReg = i + f.size := by
  induction f generalizing i with
  | input | const => simp [emit, size]
  | node op l r ihl ihr => simp only [emit, size, ihr, ihl, Nat.add_assoc]

private theorem emit_correct [CommSemiring F] (f : Formula F V) {i : ℕ}
    (env : Fin i → MvPolynomial V F) :
    (f.emit i).output.read X C ((f.emit i).program.run X C GateOp.eval env) = f.toPoly := by
  induction f generalizing i with
  | input | const => rfl
  | node op l r ihl ihr =>
    let L := l.emit i
    let R := r.emit L.endReg
    let regs := L.program.run X C GateOp.eval env
    change Operand.read X C
      ((.step (L.program.append R.program) op
        (Program.Operand.weaken R.program.start_le_end L.output) R.output : Program F V i
          (R.endReg + 1)).run X C GateOp.eval env) (.reg (Fin.last R.endReg)) = _
    simp only [Operand.read, Program.run, Fin.snoc_last, Program.run_append, toPoly]
    change op.eval
      ((Program.Operand.weaken R.program.start_le_end L.output).read X C
        (R.program.run X C GateOp.eval regs))
      (R.output.read X C (R.program.run X C GateOp.eval regs)) = _
    rw [Program.read_weaken, ihl, ihr]

def compile (f : Formula F V) : ValiantCircuit F V :=
  ⟨(f.emit 0).endReg, (f.emit 0).program, (f.emit 0).output⟩

theorem compile_size (f : Formula F V) : f.compile.size = f.size := by
  simpa [compile] using f.emit_size 0

theorem compile_correct [CommSemiring F] (f : Formula F V) : f.compile.toPoly = f.toPoly :=
  f.emit_correct Fin.elim0

end Formula

def arithFormula : AlgebraicFloor.ArithCircuit → Formula BitcoinField (Fin 2)
  | .const c => .const c
  | .varX => .input 0
  | .varY => .input 1
  | .add l r => .node .add (arithFormula l) (arithFormula r)
  | .sub l r => .node .add (arithFormula l) (.node .mul (.const (-1)) (arithFormula r))
  | .mul l r => .node .mul (arithFormula l) (arithFormula r)

/-- The gate count of the formula translation. A subtraction costs two gates. -/
def arithGateCount : AlgebraicFloor.ArithCircuit → ℕ
  | .const _ | .varX | .varY => 0
  | .add l r | .mul l r => arithGateCount l + arithGateCount r + 1
  | .sub l r => arithGateCount l + arithGateCount r + 2

def arithCircuit_to_valiantCircuit (c : AlgebraicFloor.ArithCircuit) :
    ValiantCircuit BitcoinField (Fin 2) :=
  (arithFormula c).compile

theorem arithCircuit_to_valiantCircuit_toPoly (c : AlgebraicFloor.ArithCircuit) :
    (arithCircuit_to_valiantCircuit c).toPoly = c.toPoly := by
  rw [arithCircuit_to_valiantCircuit, Formula.compile_correct]
  induction c <;> simp [arithFormula, Formula.toPoly, AlgebraicFloor.ArithCircuit.toPoly,
    GateOp.eval, *, sub_eq_add_neg]

theorem arithCircuit_to_valiantCircuit_size (c : AlgebraicFloor.ArithCircuit) :
    (arithCircuit_to_valiantCircuit c).size = arithGateCount c := by
  rw [arithCircuit_to_valiantCircuit, Formula.compile_size]
  induction c <;> simp [arithFormula, Formula.size, arithGateCount, *, Nat.add_assoc]

theorem arithCircuit_to_valiantCircuit_degree (c : AlgebraicFloor.ArithCircuit) :
    (arithCircuit_to_valiantCircuit c).toPoly.totalDegree ≤ 2 ^ c.mulDepth := by
  rw [arithCircuit_to_valiantCircuit_toPoly]
  exact c.totalDegree_le_two_pow_mulDepth

section Permanent

open Finset

variable (F : Type*) [CommRing F]

/-- The permanent of the generic square matrix, indexed by row then column. -/
noncomputable def perm (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i, X (i, σ i)

/-- The Hamiltonian-cycle polynomial of the complete directed graph. -/
noncomputable def hc (m : ℕ) : MvPolynomial (Fin m × Fin m) F := by
  classical
  exact ∑ σ : Equiv.Perm (Fin m) with σ.IsCycleOn Set.univ, ∏ i, X (i, σ i)

/-- A Boolean characteristic vector specifies the columns kept in a Ryser summand. -/
noncomputable def ryser (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  ∑ e : Fin m → Bool,
    C (∏ j, if e j then (1 : F) else -1) * ∏ i, ∑ j, if e j then X (i, j) else 0

/-- Ryser's inclusion–exclusion formula, valid in every characteristic.
The expansion by column fibers follows Anthropic's `vp-vnp/Paper/Ryser.lean`. -/
theorem perm_eq_ryser (m : ℕ) : perm F m = ryser F m := by
  classical
  let R := MvPolynomial (Fin m × Fin m) F
  let weight := fun (b : Bool) => if b then (1 : R) else -1
  let keep := fun (b : Bool) => if b then (1 : R) else 0
  have hexpand (e : Fin m → Bool) :
      C (∏ j, if e j then (1 : F) else -1) *
          (∏ i, ∑ j, if e j then (X (i, j) : R) else 0) =
        ∑ f : Fin m → Fin m, (∏ i, (X (i, f i) : R)) *
          ∏ j, (weight (e j) * ∏ _i ∈ univ.filter (fun i => f i = j), keep (e j)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, map_prod]
    apply Finset.sum_congr rfl
    intro f _
    have hterms (i : Fin m) :
        (if e (f i) then (X (i, f i) : R) else 0) = X (i, f i) * keep (e (f i)) := by
      cases e (f i) <;> simp [keep]
    simp_rw [hterms, Finset.prod_mul_distrib]
    have hw (j : Fin m) : (C (if e j then (1 : F) else -1) : R) = weight (e j) := by
      cases e j <;> simp [weight]
    simp_rw [hw]
    rw [← Finset.prod_fiberwise univ f (fun i => keep (e (f i)))]
    have hfib (j : Fin m) :
        (∏ i ∈ univ.filter (fun i => f i = j), keep (e (f i))) =
          ∏ _i ∈ univ.filter (fun i => f i = j), keep (e j) :=
      Finset.prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    simp_rw [hfib]
    ring
  have hcancel (f : Fin m → Fin m) :
      (∑ e : Fin m → Bool,
        ∏ j, (weight (e j) * ∏ _i ∈ univ.filter (fun i => f i = j), keep (e j))) =
        if Function.Bijective f then 1 else 0 := by
    rw [← Fintype.prod_sum (fun j b => weight b * ∏ _i ∈ univ.filter (fun i => f i = j), keep b)]
    split_ifs with hf
    · apply Finset.prod_eq_one
      intro j _
      obtain ⟨i, hi⟩ := hf.2 j
      have hz : (∏ _i ∈ univ.filter (fun i => f i = j), keep false) = 0 :=
        Finset.prod_eq_zero (i := i) (by simp [hi]) rfl
      rw [Fintype.sum_bool, hz]
      simp [keep, weight]
    · rw [← Finite.surjective_iff_bijective] at hf
      simp only [Function.Surjective, not_forall, not_exists] at hf
      obtain ⟨j, hj⟩ := hf
      apply Finset.prod_eq_zero (mem_univ j)
      rw [Finset.filter_false_of_mem (fun i _ => hj i), Fintype.sum_bool]
      simp [weight]
  unfold ryser
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hcancel, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  unfold perm
  refine Finset.sum_bij' (fun σ _ => ⇑σ)
    (fun f hf => Equiv.ofBijective f (mem_filter.1 hf).2)
    (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro σ _
    ext i
    rfl
  · intros
    rfl
  · intros
    rfl

end Permanent

namespace Formula

variable {F V : Type*}

/-- A fold with an explicit identity source. -/
def fold (op : GateOp) (unit : F) :
    (m : ℕ) → (Fin m → Formula F V) → Formula F V
  | 0, _ => .const unit
  | m + 1, f => .node op (fold op unit m (f ∘ Fin.castSucc)) (f (Fin.last m))

theorem size_fold_le (op : GateOp) (unit : F) (m b : ℕ) (f : Fin m → Formula F V)
    (hf : ∀ i, (f i).size ≤ b) : (fold op unit m f).size ≤ m * (b + 1) := by
  induction m with
  | zero => simp [fold, size]
  | succ m ih =>
    simp only [fold, size, Nat.succ_mul]
    have h := ih (f ∘ Fin.castSucc) (fun i => hf i.castSucc)
    have ht := hf (Fin.last m)
    omega

theorem toPoly_fold_add [CommSemiring F] (m : ℕ) (f : Fin m → Formula F V) :
    (fold .add 0 m f).toPoly = ∑ i, (f i).toPoly := by
  induction m with
  | zero => simp [fold, toPoly]
  | succ m ih => rw [fold, toPoly, GateOp.eval, ih, Fin.sum_univ_castSucc]; rfl

theorem toPoly_fold_mul [CommSemiring F] (m : ℕ) (f : Fin m → Formula F V) :
    (fold .mul 1 m f).toPoly = ∏ i, (f i).toPoly := by
  induction m with
  | zero => simp [fold, toPoly]
  | succ m ih => rw [fold, toPoly, GateOp.eval, ih, Fin.prod_univ_castSucc]; rfl

end Formula

/-- Size budget with free sources and binary folds for Ryser's expression. -/
def ryserSize (m : ℕ) : ℕ := 2 ^ m * (m * (m + 1) + 2)

/-- An explicit Ryser upper bound over any commutative ring, including `BitcoinField`. -/
theorem computes_perm_ryser (F : Type*) [CommRing F] (m : ℕ) :
    Computes (perm F m) (ryserSize m) := by
  classical
  let e := Fintype.equivFin (Fin m → Bool)
  let row (b : Fin m → Bool) (i : Fin m) : Formula F (Fin m × Fin m) :=
    Formula.fold .add 0 m fun j => if b j then .input (i, j) else .const 0
  let term (b : Fin m → Bool) :=
    Formula.node .mul (.const (∏ j, if b j then (1 : F) else -1))
      (Formula.fold .mul 1 m (row b))
  let formula := Formula.fold .add 0 _ (term ∘ e.symm)
  refine ⟨formula.compile, ?_, ?_⟩
  · rw [Formula.compile_correct, perm_eq_ryser]
    change (Formula.fold .add 0 _ (term ∘ e.symm)).toPoly = _
    rw [Formula.toPoly_fold_add]
    apply Fintype.sum_equiv e.symm
    intro i
    simp only [Function.comp_apply, term, Formula.toPoly, GateOp.eval, Formula.toPoly_fold_mul, row,
      Formula.toPoly_fold_add]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    cases e.symm i l <;> simp [Formula.toPoly]
  · rw [Formula.compile_size]
    refine (Formula.size_fold_le .add 0 _ (m * (m + 1) + 1) _ (fun i => ?_)).trans ?_
    · change 0 + (Formula.fold .mul 1 m (row (e.symm i))).size + 1 ≤ _
      rw [zero_add]
      apply Nat.add_le_add_right
      exact Formula.size_fold_le .mul 1 m m _ fun j => by
        refine (Formula.size_fold_le .add 0 m 0 _ fun l => ?_).trans (by simp)
        cases e.symm i l <;> simp [Formula.size]
    · simp [ryserSize, Nat.add_assoc]

theorem bitcoin_perm_eq_ryser (m : ℕ) : perm BitcoinField m = ryser BitcoinField m :=
  perm_eq_ryser BitcoinField m

theorem bitcoin_computes_perm_ryser (m : ℕ) : Computes (perm BitcoinField m) (ryserSize m) :=
  computes_perm_ryser BitcoinField m

section MatrixRank

open Matrix LinearMap Module
open scoped Kronecker

variable {F I J K L : Type*} [Field F] [Fintype I] [Fintype J] [Fintype K] [Fintype L]

omit [Fintype I] in
theorem matrix_rank_add_le (A B : Matrix I J F) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add, Matrix.rank, Matrix.rank]
  exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype I] in
theorem matrix_rank_sum_le {ι : Type*} (s : Finset ι) (M : ι → Matrix I J F) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

omit [Fintype I] in
theorem matrix_rank_sum_separated_le {ι : Type*} [Fintype ι]
    (u : ι → I → F) (v : ι → J → F) :
    (∑ a, Matrix.vecMulVec (u a) (v a)).rank ≤ Fintype.card ι := by
  refine (matrix_rank_sum_le _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Matrix.rank_vecMulVec_le (u i) (v i))

private theorem rank_factor_with_inverse (A : Matrix I J F) :
    ∃ (B : Matrix I (Fin A.rank) F) (C : Matrix (Fin A.rank) J F)
      (P : Matrix (Fin A.rank) I F) (Q : Matrix J (Fin A.rank) F),
      A = B * C ∧ P * B = 1 ∧ C * Q = 1 := by
  classical
  let f := A.mulVecLin
  let e : f.range ≃ₗ[F] (Fin A.rank → F) := (Module.finBasis F f.range).equivFun
  let b := f.range.subtype.comp e.symm.toLinearMap
  let c := e.toLinearMap.comp f.rangeRestrict
  have hb : Function.Injective b := Subtype.val_injective.comp e.symm.injective
  have hc : Function.Surjective c := e.surjective.comp (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨p, hp⟩ := b.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hb)
  obtain ⟨q, hq⟩ := c.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hc)
  refine ⟨b.toMatrix', c.toMatrix', p.toMatrix', q.toMatrix', ?_, ?_, ?_⟩
  · have hbc : b.comp c = f := by
      apply LinearMap.ext
      intro x
      change (e.symm (e (f.rangeRestrict x))).val = f x
      rw [e.symm_apply_apply]
      rfl
    rw [← LinearMap.toMatrix'_comp, hbc]
    exact (LinearMap.toMatrix'_toLin' A).symm
  · rw [← LinearMap.toMatrix'_comp, hp, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hq, LinearMap.toMatrix'_id]

theorem matrix_rank_kronecker_le (A : Matrix I J F) (B : Matrix K L F) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨Al, Ar, _, _, hA, _, _⟩ := rank_factor_with_inverse A
  obtain ⟨Bl, Br, _, _, hB, _, _⟩ := rank_factor_with_inverse B
  have he : (Al ⊗ₖ Bl) * (Ar ⊗ₖ Br) = A ⊗ₖ B :=
    (Matrix.mul_kronecker_mul Al Ar Bl Br).symm.trans (congrArg₂ (· ⊗ₖ ·) hA.symm hB.symm)
  rw [← he]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa using Matrix.rank_le_card_width (Al ⊗ₖ Bl))

private theorem series_lift {F : Type*} [CommRing F] (x : LaurentSeries F)
    (h : ∀ i : ℤ, i < 0 → x.coeff i = 0) :
    HahnSeries.ofPowerSeries ℤ F (PowerSeries.mk fun i => x.coeff i) = x := by
  ext i
  rw [PowerSeries.coeff_coe]
  split_ifs with hi
  · exact (h i hi).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hi)]

/-- Specializing an entrywise regular Laurent matrix at zero can only lower its rank. -/
theorem matrix_rank_specialization_le (A : Matrix I J F) (B : Matrix I J (LaurentSeries F))
    (h : ∀ i j, (∀ k : ℤ, k < 0 → (B i j).coeff k = 0) ∧ (B i j).coeff 0 = A i j) :
    A.rank ≤ B.rank := by
  classical
  obtain ⟨Al, Ar, P, Q, hA, hP, hQ⟩ := rank_factor_with_inverse A
  have hcomp : P * A * Q = 1 := by
    calc
      P * A * Q = P * (Al * Ar) * Q := congrArg (fun M : Matrix I J F => P * M * Q) hA
      _ = 1 := by rw [← Matrix.mul_assoc P, hP, Matrix.one_mul, hQ]
  let T : Matrix I J (PowerSeries F) := Matrix.of fun i j => PowerSeries.mk fun k => (B i j).coeff k
  let W := P.map PowerSeries.C * T * Q.map PowerSeries.C
  have hB : T.map (HahnSeries.ofPowerSeries ℤ F) = B := by
    apply Matrix.ext
    intro i j
    exact series_lift _ (h i j).1
  have hT : T.map PowerSeries.constantCoeff = A := by
    ext i j
    change PowerSeries.constantCoeff (PowerSeries.mk (fun k => (B i j).coeff k)) = _
    simpa using (h i j).2
  have hW : W.map PowerSeries.constantCoeff = 1 := by
    simp [W, Matrix.map_mul, Matrix.map_map, Function.comp_def, hT, hcomp]
  have hd : W.det ≠ 0 := by
    intro hn
    have hh := congrArg PowerSeries.constantCoeff hn
    rw [RingHom.map_det] at hh
    change (W.map PowerSeries.constantCoeff).det = _ at hh
    rw [hW, Matrix.det_one, map_zero] at hh
    exact one_ne_zero hh
  let D := W.map (HahnSeries.ofPowerSeries ℤ F)
  have hd' : D.det ≠ 0 := by
    change ((HahnSeries.ofPowerSeries ℤ F).mapMatrix W).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 hd
  calc
    A.rank = D.rank := by rw [Matrix.rank_of_det_ne_zero hd', Fintype.card_fin]
    _ ≤ B.rank := by
      have hD : D = (P.map PowerSeries.C).map (HahnSeries.ofPowerSeries ℤ F) * B *
          (Q.map PowerSeries.C).map (HahnSeries.ofPowerSeries ℤ F) := by
        dsimp only [D, W]
        rw [Matrix.map_mul, Matrix.map_mul, hB]
      rw [hD]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end MatrixRank

section PolynomialCuts

open Matrix

variable {F A B I J : Type*}

/-- The coefficient flattening on finite families of row and column monomials.
A window containing every supported row and column gives the full flattening rank. -/
def cutMatrix [CommSemiring F] (a : I → A →₀ ℕ) (b : J → B →₀ ℕ)
    (f : MvPolynomial (A ⊕ B) F) : Matrix I J F :=
  Matrix.of fun i j => f.coeff ((a i).sumElim (b j))

noncomputable def cutRank [Field F] [Fintype J] (a : I → A →₀ ℕ) (b : J → B →₀ ℕ)
    (f : MvPolynomial (A ⊕ B) F) : ℕ :=
  (cutMatrix a b f).rank

theorem cutRank_add_le [Field F] [Fintype J] (a : I → A →₀ ℕ) (b : J → B →₀ ℕ)
    (f g : MvPolynomial (A ⊕ B) F) :
    cutRank a b (f + g) ≤ cutRank a b f + cutRank a b g := by
  have h : cutMatrix a b (f + g) = cutMatrix a b f + cutMatrix a b g := by
    ext i j
    simp [cutMatrix]
  rw [cutRank, h]
  exact matrix_rank_add_le _ _

theorem cutRank_specialization_le [Field F] [Fintype I] [Fintype J] (a : I → A →₀ ℕ) (b : J → B →₀ ℕ)
    {f : MvPolynomial (A ⊕ B) F} {q : MvPolynomial (A ⊕ B) (LaurentSeries F)}
    (h : BorderOutput f q) :
    cutRank a b f ≤ cutRank a b q :=
  matrix_rank_specialization_le _ _ fun i j => h ((a i).sumElim (b j))

private theorem coeff_separated_mul [CommSemiring F] (a : A →₀ ℕ) (b : B →₀ ℕ)
    (f : MvPolynomial A F) (g : MvPolynomial B F) :
    (rename Sum.inl f * rename Sum.inr g).coeff (a.sumElim b) = f.coeff a * g.coeff b := by
  classical
  revert g
  induction f using MvPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    intro g
    simp [add_mul, h₁, h₂]
  | monomial x u =>
    intro g
    induction g using MvPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      simp [mul_add, h₁, h₂]
    | monomial y v =>
      simp only [rename_monomial, monomial_mul_monomial, ← Finsupp.sumElim_eq_add, coeff_monomial]
      have h : x.sumElim y = a.sumElim b ↔ x = a ∧ y = b := by
        constructor
        · intro he
          constructor
          · ext i
            exact DFunLike.congr_fun he (Sum.inl i)
          · ext i
            exact DFunLike.congr_fun he (Sum.inr i)
        · rintro ⟨rfl, rfl⟩
          rfl
      by_cases he : x.sumElim y = a.sumElim b
      · obtain ⟨rfl, rfl⟩ := h.mp he
        simp
      · rw [ite_eq_right he]
        by_cases hx : x = a
        · have hy : y ≠ b := fun hy => he (h.mpr ⟨hx, hy⟩)
          simp [hy]
        · simp [hx]

theorem cutMatrix_separated_mul [CommSemiring F] (a : I → A →₀ ℕ) (b : J → B →₀ ℕ)
    (f : MvPolynomial A F) (g : MvPolynomial B F) :
    cutMatrix a b (rename Sum.inl f * rename Sum.inr g) =
      Matrix.vecMulVec (fun i => f.coeff (a i)) (fun j => g.coeff (b j)) := by
  ext i j
  exact coeff_separated_mul _ _ _ _

/-- The top fan-in bound for a sum of products of polynomials on opposite sides of a cut. -/
theorem cutRank_le_of_separated_sum [Field F] [Fintype I] [Fintype J] {s : ℕ}
    (a : I → A →₀ ℕ) (b : J → B →₀ ℕ)
    (u : Fin s → MvPolynomial A F) (v : Fin s → MvPolynomial B F) :
    cutRank a b (∑ i, rename Sum.inl (u i) * rename Sum.inr (v i)) ≤ s := by
  have he : cutMatrix a b (∑ i, rename Sum.inl (u i) * rename Sum.inr (v i)) =
      ∑ i, Matrix.vecMulVec (fun j => (u i).coeff (a j)) (fun j => (v i).coeff (b j)) := by
    ext i j
    simp [cutMatrix, Matrix.sum_apply, coeff_separated_mul, Matrix.vecMulVec_apply]
  rw [cutRank, he]
  simpa using matrix_rank_sum_separated_le
    (fun i j => (u i).coeff (a j)) (fun i j => (v i).coeff (b j))

theorem cutRank_le_of_border_separated_sum [Field F] [Fintype I] [Fintype J] {s : ℕ}
    (a : I → A →₀ ℕ) (b : J → B →₀ ℕ) {f : MvPolynomial (A ⊕ B) F}
    (u : Fin s → MvPolynomial A (LaurentSeries F)) (v : Fin s → MvPolynomial B (LaurentSeries F))
    (h : BorderOutput f (∑ i, rename Sum.inl (u i) * rename Sum.inr (v i))) :
    cutRank a b f ≤ s :=
  (cutRank_specialization_le a b h).trans (cutRank_le_of_separated_sum a b u v)

end PolynomialCuts

section NetworkCuts

open BitTensorGauge

/-- A vertex bipartition and the classification of exterior and internal wires.
The first component of `internal` consists of the wires conditioned on at the cut. -/
structure BitNetCut {F : Type*} {d : ℕ} (N : TrivalentBitNet F d)
    (a b c l r : ℕ) where
  exterior : Fin d ≃ Fin a ⊕ Fin b
  internal : Fin N.intCount ≃ Fin c ⊕ (Fin l ⊕ Fin r)
  left : List (TrivalentVertex F d N.intCount)
  right : List (TrivalentVertex F d N.intCount)
  partition : N.vertices.Perm (left ++ right)
  left_local : ∀ v ∈ left, ∀ j,
    match v.legs j with
    | .inl e => match exterior e with
      | .inl _ => True
      | .inr _ => False
    | .inr w => match internal w with
      | .inr (.inr _) => False
      | _ => True
  right_local : ∀ v ∈ right, ∀ j,
    match v.legs j with
    | .inl e => match exterior e with
      | .inr _ => True
      | .inl _ => False
    | .inr w => match internal w with
      | .inr (.inl _) => False
      | _ => True

namespace BitNetCut

variable {F : Type*} [CommRing F] {d a b c l r : ℕ} {N : TrivalentBitNet F d}

def table (cut : BitNetCut N a b c l r) (x : Fin a → Bool) (y : Fin b → Bool) : F :=
  N.evalNet (Sum.elim x y ∘ cut.exterior)

def leftVector (cut : BitNetCut N a b c l r) (s : Fin c → Bool) (x : Fin a → Bool) : F :=
  ∑ u : Fin l → Bool, (cut.left.map fun v => v.table
    (fun j => readWire (Sum.elim x (fun _ => false) ∘ cut.exterior)
      (Sum.elim s (Sum.elim u (fun _ => false)) ∘ cut.internal) (v.legs j))).prod

def rightVector (cut : BitNetCut N a b c l r) (s : Fin c → Bool) (y : Fin b → Bool) : F :=
  ∑ v : Fin r → Bool, (cut.right.map fun w => w.table
    (fun j => readWire (Sum.elim (fun _ => false) y ∘ cut.exterior)
      (Sum.elim s (Sum.elim (fun _ => false) v) ∘ cut.internal) (w.legs j))).prod

theorem table_factor (cut : BitNetCut N a b c l r) (x : Fin a → Bool) (y : Fin b → Bool) :
    cut.table x y = ∑ s, cut.leftVector s x * cut.rightVector s y := by
  classical
  let e := (Equiv.arrowCongr cut.internal (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow (Fin c) (Fin l ⊕ Fin r) Bool).trans
      ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow (Fin l) (Fin r) Bool)))
  unfold table TrivalentBitNet.evalNet
  rw [← Fintype.sum_equiv e.symm _ _
    (fun t : (Fin c → Bool) × ((Fin l → Bool) × (Fin r → Bool)) => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type, leftVector, rightVector, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  let full := fun v : TrivalentVertex F d N.intCount =>
    v.table (fun j => readWire (Sum.elim x y ∘ cut.exterior)
      (Sum.elim s (Sum.elim u w) ∘ cut.internal) (v.legs j))
  change (N.vertices.map full).prod = _
  rw [(cut.partition.map full).prod_eq, List.map_append, List.prod_append]
  congr 1
  · apply congrArg List.prod
    apply List.map_congr_left
    intro v hv
    apply congrArg v.table
    funext j
    have h := cut.left_local v hv j
    cases he : v.legs j with
    | inl i =>
      cases hi : cut.exterior i <;> simp_all [readWire]
    | inr i =>
      rcases hi : cut.internal i with t | (t | t) <;>
        simp_all [readWire]
  · apply congrArg List.prod
    apply List.map_congr_left
    intro v hv
    apply congrArg v.table
    funext j
    have h := cut.right_local v hv j
    cases he : v.legs j with
    | inl i =>
      cases hi : cut.exterior i <;> simp_all [readWire]
    | inr i =>
      rcases hi : cut.internal i with t | (t | t) <;>
        simp_all [readWire]

end BitNetCut

theorem trivalentBitNet_cut_rank_le_two_pow {F : Type*} [Field F] {d a b c l r : ℕ}
    {N : TrivalentBitNet F d} (cut : BitNetCut N a b c l r) :
    (Matrix.of cut.table).rank ≤ 2 ^ c := by
  have h : Matrix.of cut.table = ∑ s, Matrix.vecMulVec (cut.leftVector s) (cut.rightVector s) := by
    ext x y
    simpa [Matrix.sum_apply, Matrix.vecMulVec_apply] using cut.table_factor x y
  rw [h]
  simpa using matrix_rank_sum_separated_le cut.leftVector cut.rightVector

theorem trivalentBitNet_cut_logRank_le {F : Type*} [Field F] {d a b c l r : ℕ}
    {N : TrivalentBitNet F d} (cut : BitNetCut N a b c l r) :
    Nat.clog 2 (Matrix.of cut.table).rank ≤ c :=
  (Nat.clog_le_iff_le_pow (by decide)).2 (trivalentBitNet_cut_rank_le_two_pow cut)

/-- All cut sizes realizing a fixed split of the exterior wires. -/
def wireCutCosts {F : Type*} {d a b : ℕ} (N : TrivalentBitNet F d)
    (e : Fin d ≃ Fin a ⊕ Fin b) : Set ℕ :=
  {c | ∃ (l r : ℕ) (cut : BitNetCut N a b c l r), cut.exterior = e}

noncomputable def minWireCut {F : Type*} {d a b : ℕ} (N : TrivalentBitNet F d)
    (e : Fin d ≃ Fin a ⊕ Fin b) : ℕ :=
  sInf (wireCutCosts N e)

theorem trivalentBitNet_logRank_le_minCut {F : Type*} [Field F] {d a b : ℕ}
    (N : TrivalentBitNet F d) (e : Fin d ≃ Fin a ⊕ Fin b) (h : (wireCutCosts N e).Nonempty) :
    Nat.clog 2 (Matrix.of (fun (x : Fin a → Bool) (y : Fin b → Bool) =>
      N.evalNet (Sum.elim x y ∘ e))).rank ≤ minWireCut N e := by
  obtain ⟨l, r, cut, he⟩ := Nat.sInf_mem h
  have ht : cut.table = (fun x y => N.evalNet (Sum.elim x y ∘ e)) := by
    funext x y
    exact congrArg (fun e' : Fin d ≃ Fin a ⊕ Fin b => N.evalNet (Sum.elim x y ∘ e')) he
  rw [← ht]
  exact trivalentBitNet_cut_logRank_le cut

/-- Every admissible cut of the compiled Boolean graph tensor bounds its flattening rank. -/
theorem bitcoin_boolCircuit_cut_floor {a b : ℕ} (C : CircuitDefs.BoolCircuit a b) :
    ∃ N : TrivalentBitNet BitcoinField (a + b),
      (∀ x y, N.evalNet (Fin.append x y) = if y = CircuitDefs.evalBool C x then 1 else 0) ∧
      netVolume N ≤ 9 * (a + b + C.size) ∧
      ∀ {i j c l r : ℕ} (cut : BitNetCut N i j c l r),
        Nat.clog 2 (Matrix.of cut.table).rank ≤ c := by
  obtain ⟨N, h, hvol⟩ := secp256k1_boolCircuit_to_fp_trivalentNet C
  exact ⟨N, h, hvol, fun cut => trivalentBitNet_cut_logRank_le cut⟩

end NetworkCuts

section PermanentCut

open Finset

/-- Variables of either half of the row cut, with both halves seeing all columns. -/
abbrev HalfVariables (k : ℕ) := Fin k × Fin (k + k)

def rowCutEquiv (k : ℕ) :
    (Fin (2 * k) × Fin (2 * k)) ≃ HalfVariables k ⊕ HalfVariables k :=
  ((Equiv.prodCongr (finCongr (two_mul k)) (finCongr (two_mul k))).trans
    (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _))).trans (Equiv.sumProdDistrib _ _ _)

noncomputable def rowMonomial {U W : Type*} [Fintype U] (t : U → W) : (U × W) →₀ ℕ :=
  ∑ i, Finsupp.single (i, t i) 1

theorem rowMonomial_apply {U W : Type*} [Fintype U]
    (t : U → W) (i : U) (j : W) :
    rowMonomial t (i, j) = (open Classical in if t i = j then 1 else 0) := by
  classical
  unfold rowMonomial
  rw [Finset.sum_apply', Fintype.sum_eq_single i]
  · simp [Finsupp.single_apply]
  · intro a ha
    simp [ha]

theorem rowMonomial_injective {U W : Type*} [Fintype U] :
    Function.Injective (rowMonomial : (U → W) → ((U × W) →₀ ℕ)) := by
  classical
  intro t s h
  funext i
  have he := DFunLike.congr_fun h (i, s i)
  simpa [rowMonomial_apply] using he

/-- A squarefree monomial window. Every monomial of the permanent lies in this window. -/
noncomputable def squarefreeMonomial {U : Type*} [Finite U] (x : U → Bool) : U →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if x i then 1 else 0)

private theorem rowMonomial_squarefree {U W : Type*} [Fintype U] [Finite W] (t : U → W) :
    ∃ x : U × W → Bool, squarefreeMonomial x = rowMonomial t := by
  classical
  refine ⟨fun ij => decide (t ij.1 = ij.2), ?_⟩
  ext ⟨i, j⟩
  simp [squarefreeMonomial, rowMonomial_apply]

/-- The permanent after separating the top and bottom rows into a sum of variable types. -/
noncomputable def rowCutPerm (F : Type*) [CommRing F] (k : ℕ) :
    MvPolynomial (HalfVariables k ⊕ HalfVariables k) F :=
  ∑ σ : Equiv.Perm (Fin (k + k)),
    monomial ((rowMonomial (σ ∘ Fin.castAdd k)).sumElim (rowMonomial (σ ∘ Fin.natAdd k))) 1

private theorem rowCutMonomial_eq_rename (F : Type*) [CommRing F] (k : ℕ)
    (σ : Equiv.Perm (Fin (k + k))) :
    monomial ((rowMonomial (σ ∘ Fin.castAdd k)).sumElim (rowMonomial (σ ∘ Fin.natAdd k))) 1 =
      rename (rowCutEquiv k)
        (∏ i, X (i, ((finCongr (two_mul k)).permCongr.symm σ) i) :
          MvPolynomial (Fin (2 * k) × Fin (2 * k)) F) := by
  let e := finCongr (two_mul k)
  rw [map_prod]
  let term (i : Fin (2 * k)) : MvPolynomial (HalfVariables k ⊕ HalfVariables k) F :=
    rename (rowCutEquiv k) (X (i, (e.permCongr.symm σ) i))
  change _ = ∏ i, term i
  rw [← e.symm.prod_comp term]
  have ht (i : Fin (k + k)) :
      term (e.symm i) = X (Equiv.sumProdDistrib _ _ _ (finSumFinEquiv.symm i, σ i)) := by
    simp [term, rowCutEquiv, e, Equiv.permCongr_symm]
  simp only [ht, Fin.prod_univ_add, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]
  have hsplit (a b : (HalfVariables k ⊕ HalfVariables k) →₀ ℕ) :
      monomial (a + b) (1 : F) = monomial a 1 * monomial b 1 := by
    rw [monomial_mul_monomial, mul_one]
  simp only [rowMonomial, Finsupp.sumElim_eq_add, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, hsplit, monomial_sum_one]
  rfl

theorem rowCutPerm_eq_rename (F : Type*) [CommRing F] (k : ℕ) :
    rowCutPerm F k = rename (rowCutEquiv k) (perm F (2 * k)) := by
  unfold rowCutPerm perm
  rw [map_sum]
  exact Fintype.sum_equiv (finCongr (two_mul k)).permCongr.symm _ _
    (rowCutMonomial_eq_rename F k)

/-- Hamiltonian cycles indexed in the row-cut coordinates. -/
def IsRowCutCycle {k : ℕ} (σ : Equiv.Perm (Fin (k + k))) : Prop :=
  ((finCongr (two_mul k)).permCongr.symm σ).IsCycleOn Set.univ

noncomputable def rowCutHc (F : Type*) [CommRing F] (k : ℕ) :
    MvPolynomial (HalfVariables k ⊕ HalfVariables k) F := by
  classical
  exact ∑ σ : Equiv.Perm (Fin (k + k)) with IsRowCutCycle σ,
    monomial ((rowMonomial (σ ∘ Fin.castAdd k)).sumElim (rowMonomial (σ ∘ Fin.natAdd k))) 1

theorem rowCutHc_eq_rename (F : Type*) [CommRing F] (k : ℕ) :
    rowCutHc F k = rename (rowCutEquiv k) (hc F (2 * k)) := by
  classical
  unfold rowCutHc hc
  simp only [map_sum, Finset.sum_filter]
  apply Fintype.sum_equiv (finCongr (two_mul k)).permCongr.symm
  intro σ
  simp only [IsRowCutCycle, apply_ite, map_zero, rowCutMonomial_eq_rename]
  split_ifs <;> rfl

abbrev ColumnSets (k : ℕ) := {S : Finset (Fin (k + k)) // S.card = k}

theorem card_columnSets (k : ℕ) : Fintype.card (ColumnSets k) = Nat.choose (2 * k) k := by
  classical
  rw [Fintype.card_of_subtype (Finset.univ.powersetCard k)]
  · simp [Finset.card_powersetCard, two_mul]
  · intro s
    simp [Finset.mem_powersetCard]

private theorem filtered_row_cut_coeff {F : Type*} [CommRing F] {k : ℕ}
    (P : Equiv.Perm (Fin (k + k)) → Prop) [DecidablePred P] (a b : HalfVariables k →₀ ℕ) :
    (∑ σ : Equiv.Perm (Fin (k + k)) with P σ,
      monomial ((rowMonomial (σ ∘ Fin.castAdd k)).sumElim (rowMonomial (σ ∘ Fin.natAdd k)))
        (1 : F)).coeff (a.sumElim b) =
      (open Classical in if ∃ σ : Equiv.Perm (Fin (k + k)),
        P σ ∧ rowMonomial (σ ∘ Fin.castAdd k) = a ∧ rowMonomial (σ ∘ Fin.natAdd k) = b
      then 1 else 0) := by
  classical
  rw [coeff_sum, Finset.sum_filter]
  have hsum (σ : Equiv.Perm (Fin (k + k))) :
      ((rowMonomial (σ ∘ Fin.castAdd k)).sumElim (rowMonomial (σ ∘ Fin.natAdd k))) =
          a.sumElim b ↔
        rowMonomial (σ ∘ Fin.castAdd k) = a ∧ rowMonomial (σ ∘ Fin.natAdd k) = b := by
    constructor
    · intro h
      exact ⟨DFunLike.ext _ _ fun i => DFunLike.congr_fun h (Sum.inl i),
        DFunLike.ext _ _ fun i => DFunLike.congr_fun h (Sum.inr i)⟩
    · rintro ⟨h₁, h₂⟩
      rw [h₁, h₂]
  simp only [coeff_monomial, hsum, ← ite_and]
  split_ifs with hh
  · obtain ⟨σ, hσ⟩ := hh
    rw [Fintype.sum_eq_single σ]
    · exact ite_eq_left hσ
    · intro τ hτσ
      apply ite_eq_right
      intro hτ
      apply hτσ
      have hl := rowMonomial_injective (hτ.2.1.trans hσ.2.1.symm)
      have hr := rowMonomial_injective (hτ.2.2.trans hσ.2.2.symm)
      apply Equiv.ext
      intro i
      refine Fin.addCases (fun j => congrFun hl j) (fun j => congrFun hr j) i
  · exact Finset.sum_eq_zero fun σ _ => ite_eq_right (fun h => hh ⟨σ, h⟩)

private theorem perm_coeff_indicator {F : Type*} [CommRing F] {k : ℕ}
    (a b : HalfVariables k →₀ ℕ) :
    (rowCutPerm F k).coeff (a.sumElim b) =
      if ∃ σ : Equiv.Perm (Fin (k + k)),
        rowMonomial (σ ∘ Fin.castAdd k) = a ∧ rowMonomial (σ ∘ Fin.natAdd k) = b
      then 1 else 0 := by
  classical
  simpa [rowCutPerm] using filtered_row_cut_coeff (F := F) (fun _ => True) a b

def SideMatches {k : ℕ} (S : Finset (Fin (k + k))) (a : HalfVariables k →₀ ℕ) : Prop :=
  ∃ t : Fin k → Fin (k + k), Function.Injective t ∧ Finset.univ.image t = S ∧ rowMonomial t = a

private theorem SideMatches.unique {k : ℕ} {S T : Finset (Fin (k + k))} {a : HalfVariables k →₀ ℕ}
    (hs : SideMatches S a) (ht : SideMatches T a) : S = T := by
  obtain ⟨x, _, rfl, hx⟩ := hs
  obtain ⟨y, _, rfl, hy⟩ := ht
  rw [rowMonomial_injective (hx.trans hy.symm)]

private theorem lower_image_compl {k : ℕ} (σ : Equiv.Perm (Fin (k + k))) :
    univ.image (σ ∘ Fin.natAdd k) = (univ.image (σ ∘ Fin.castAdd k))ᶜ := by
  classical
  ext j
  simp only [mem_image, mem_univ, true_and, mem_compl]
  obtain ⟨i, rfl⟩ := σ.surjective j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine ⟨fun ⟨t, ht⟩ => ?_, fun h => (h ⟨i, rfl⟩).elim⟩
    have he := congrArg Fin.val (σ.injective ht)
    simp at he
    omega
  · refine ⟨fun _ ⟨t, ht⟩ => ?_, fun _ => ⟨i, rfl⟩⟩
    have he := congrArg Fin.val (σ.injective ht)
    simp at he
    omega

private theorem sideMatches_pair_iff {k : ℕ} (a b : HalfVariables k →₀ ℕ) :
    (∃ σ : Equiv.Perm (Fin (k + k)),
        rowMonomial (σ ∘ Fin.castAdd k) = a ∧ rowMonomial (σ ∘ Fin.natAdd k) = b) ↔
      ∃ S : ColumnSets k, SideMatches S.val a ∧ SideMatches S.valᶜ b := by
  classical
  constructor
  · rintro ⟨σ, h₁, h₂⟩
    let u := σ ∘ Fin.castAdd k
    let v := σ ∘ Fin.natAdd k
    have hu : Function.Injective u := σ.injective.comp (Fin.castAdd_injective k k)
    have hv : Function.Injective v := σ.injective.comp (Fin.natAdd_injective k k)
    exact ⟨⟨univ.image u, by simp [card_image_of_injective _ hu]⟩, ⟨u, hu, rfl, h₁⟩,
      ⟨v, hv, lower_image_compl σ, h₂⟩⟩
  · rintro ⟨S, ⟨u, hu, hSu, hu'⟩, ⟨v, hv, hSv, hv'⟩⟩
    have hdis (i j : Fin k) : u i ≠ v j := by
      intro h
      have hi : u i ∈ S.val := hSu ▸ mem_image_of_mem _ (mem_univ i)
      have hj : v j ∈ S.valᶜ := hSv ▸ mem_image_of_mem _ (mem_univ j)
      exact (mem_compl.mp hj) (h ▸ hi)
    have hinj : Function.Injective (Fin.append u v) := by
      intro i j h
      revert h
      refine Fin.addCases (fun x => ?_) (fun x => ?_) i <;>
        refine Fin.addCases (fun y => ?_) (fun y => ?_) j <;>
        simp only [Fin.append_left, Fin.append_right] <;>
        intro h
      · rw [hu h]
      · exact (hdis _ _ h).elim
      · exact (hdis _ _ h.symm).elim
      · rw [hv h]
    let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, ?_, ?_⟩
    · convert hu' using 2
      funext i
      exact Fin.append_left _ _ _
    · convert hv' using 2
      funext i
      exact Fin.append_right _ _ _

noncomputable def sideIndicator (F : Type*) [CommRing F] {k : ℕ}
    (S : Finset (Fin (k + k))) (a : HalfVariables k →₀ ℕ) : F :=
  open Classical in if SideMatches S a then 1 else 0

private theorem perm_cut_coefficient {F : Type*} [CommRing F] {k : ℕ} (a b : HalfVariables k →₀ ℕ) :
    (rowCutPerm F k).coeff (a.sumElim b) =
      ∑ S : ColumnSets k, sideIndicator F S.val a * sideIndicator F S.valᶜ b := by
  classical
  rw [perm_coeff_indicator]
  simp only [sideMatches_pair_iff]
  split_ifs with h
  · obtain ⟨S, hS, hSc⟩ := h
    rw [Fintype.sum_eq_single S]
    · simp [sideIndicator, hS, hSc]
    · intro T hT
      have hnot : ¬ SideMatches T.val a := fun ht => hT (Subtype.ext (ht.unique hS))
      simp [sideIndicator, hnot]
  · symm
    apply Finset.sum_eq_zero
    intro S _
    by_cases hs : SideMatches S.val a
    · have hc : ¬ SideMatches S.valᶜ b := fun hc => h ⟨S, hs, hc⟩
      simp [sideIndicator, hc]
    · simp [sideIndicator, hs]

theorem perm_row_cut_rank_le {F : Type*} [Field F] {k : ℕ}
    {I J : Type*} [Fintype J] (a : I → HalfVariables k →₀ ℕ) (b : J → HalfVariables k →₀ ℕ) :
    cutRank a b (rowCutPerm F k) ≤ Nat.choose (2 * k) k := by
  have h : cutMatrix a b (rowCutPerm F k) = ∑ S : ColumnSets k,
      Matrix.vecMulVec (fun i => sideIndicator F S.val (a i)) (fun j => sideIndicator F S.valᶜ (b j)) := by
    apply Matrix.ext
    intro i j
    simpa [cutMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply] using perm_cut_coefficient (a i) (b j)
  rw [cutRank, h, ← card_columnSets]
  exact matrix_rank_sum_separated_le _ _

private theorem sideMatches_exists {k : ℕ} (S : Finset (Fin (k + k))) (hS : S.card = k) :
    ∃ x : HalfVariables k → Bool, SideMatches S (squarefreeMonomial x) := by
  let e := (S.equivFinOfCardEq hS).symm
  let t : Fin k → Fin (k + k) := Subtype.val ∘ e
  obtain ⟨x, hx⟩ := rowMonomial_squarefree t
  refine ⟨x, t, Subtype.val_injective.comp e.injective, ?_, hx.symm⟩
  ext j
  constructor
  · intro hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact (e i).property
  · intro hj
    obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩

theorem perm_row_cut_rank {F : Type*} [Field F] (k : ℕ) :
    cutRank squarefreeMonomial squarefreeMonomial (rowCutPerm F k) = Nat.choose (2 * k) k := by
  classical
  refine le_antisymm (perm_row_cut_rank_le _ _) ?_
  choose a ha using fun S : ColumnSets k => sideMatches_exists S.val S.property
  choose b hb using fun S : ColumnSets k =>
    sideMatches_exists S.valᶜ (by simp [Finset.card_compl, S.property])
  let M := cutMatrix squarefreeMonomial squarefreeMonomial (rowCutPerm F k)
  have hM : M.submatrix a b = 1 := by
    apply Matrix.ext
    intro S T
    change (rowCutPerm F k).coeff ((squarefreeMonomial (a S)).sumElim (squarefreeMonomial (b T))) = _
    rw [perm_cut_coefficient, Fintype.sum_eq_single S]
    · have hiff : SideMatches S.valᶜ (squarefreeMonomial (b T)) ↔ S = T := by
        constructor
        · intro h
          have h' := h.unique (hb T)
          exact Subtype.ext (by simpa using congrArg (fun U : Finset (Fin (k + k)) => Uᶜ) h')
        · rintro rfl
          exact hb S
      simp [sideIndicator, ha S, hiff, Matrix.one_apply]
    · intro U hU
      have hnot : ¬ SideMatches U.val (squarefreeMonomial (a S)) :=
        fun h => hU (Subtype.ext (h.unique (ha S)))
      simp [sideIndicator, hnot]
  have hle := Matrix.rank_submatrix_le M a b
  rw [hM, Matrix.rank_one, card_columnSets] at hle
  exact hle

theorem bitcoin_perm_row_cut_rank (k : ℕ) :
    cutRank squarefreeMonomial squarefreeMonomial
      (rename (rowCutEquiv k) (perm BitcoinField (2 * k))) = Nat.choose (2 * k) k := by
  rw [← rowCutPerm_eq_rename, perm_row_cut_rank]

theorem central_choose_exponential (k : ℕ) : 4 ^ k ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
  calc
    4 ^ k = ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j := by
      rw [Nat.sum_range_choose, pow_mul]
      rfl
    _ ≤ ∑ _j ∈ Finset.range (2 * k + 1), (2 * k).choose k :=
      Finset.sum_le_sum fun j _ => by simpa [Nat.centralBinom] using Nat.choose_le_centralBinom j k
    _ = _ := by simp [Nat.mul_comm]

theorem bitcoin_perm_border_separated_sum_floor (k s : ℕ)
    (u v : Fin s → MvPolynomial (HalfVariables k) (LaurentSeries BitcoinField))
    (h : BorderOutput (rename (rowCutEquiv k) (perm BitcoinField (2 * k)))
      (∑ i, rename Sum.inl (u i) * rename Sum.inr (v i))) :
    Nat.choose (2 * k) k ≤ s := by
  rw [← bitcoin_perm_row_cut_rank]
  exact cutRank_le_of_border_separated_sum squarefreeMonomial squarefreeMonomial u v h

theorem bitcoin_perm_exact_separated_sum_floor (k s : ℕ)
    (u v : Fin s → MvPolynomial (HalfVariables k) BitcoinField)
    (h : rename (rowCutEquiv k) (perm BitcoinField (2 * k)) =
      ∑ i, rename Sum.inl (u i) * rename Sum.inr (v i)) :
    Nat.choose (2 * k) k ≤ s := by
  rw [← bitcoin_perm_row_cut_rank, h]
  exact cutRank_le_of_separated_sum squarefreeMonomial squarefreeMonomial u v

/-- Cycles with distinct column images of their top halves give an identity minor
in the squarefree Hamiltonian-cycle flattening. -/
theorem hc_row_cut_rank_of_distinct_images (F : Type*) [Field F] {k : ℕ}
    {ι : Type*} [Fintype ι] (σ : ι → Equiv.Perm (Fin (k + k)))
    (hcycle : ∀ i, IsRowCutCycle (σ i))
    (hinj : Function.Injective (fun i => univ.image (σ i ∘ Fin.castAdd k))) :
    Fintype.card ι ≤ cutRank squarefreeMonomial squarefreeMonomial
      (rename (rowCutEquiv k) (hc F (2 * k))) := by
  classical
  choose a ha using fun i => rowMonomial_squarefree (σ i ∘ Fin.castAdd k)
  choose b hb using fun i => rowMonomial_squarefree (σ i ∘ Fin.natAdd k)
  let M := cutMatrix squarefreeMonomial squarefreeMonomial (rowCutHc F k)
  have hM : M.submatrix a b = 1 := by
    apply Matrix.ext
    intro i j
    change (rowCutHc F k).coeff ((squarefreeMonomial (a i)).sumElim
      (squarefreeMonomial (b j))) = _
    rw [rowCutHc, filtered_row_cut_coeff, ha, hb, Matrix.one_apply]
    have h : (∃ τ : Equiv.Perm (Fin (k + k)), IsRowCutCycle τ ∧
        rowMonomial (τ ∘ Fin.castAdd k) = rowMonomial (σ i ∘ Fin.castAdd k) ∧
        rowMonomial (τ ∘ Fin.natAdd k) = rowMonomial (σ j ∘ Fin.natAdd k)) ↔ i = j := by
      constructor
      · rintro ⟨τ, _, hu, hv⟩
        apply hinj
        have hl := congrArg (fun f => univ.image f) (rowMonomial_injective hu)
        have hr := congrArg (fun f => univ.image f) (rowMonomial_injective hv)
        rw [lower_image_compl τ, lower_image_compl (σ j), hl] at hr
        simpa using congrArg (fun s : Finset (Fin (k + k)) => sᶜ) hr
      · rintro rfl
        exact ⟨σ i, hcycle i, rfl, rfl⟩
    simp [h]
  rw [← rowCutHc_eq_rename]
  have hle := Matrix.rank_submatrix_le M a b
  rwa [hM, Matrix.rank_one] at hle

theorem bitcoin_hc_border_separated_sum_floor {k s : ℕ} {ι : Type*} [Fintype ι]
    (σ : ι → Equiv.Perm (Fin (k + k))) (hcycle : ∀ i, IsRowCutCycle (σ i))
    (hinj : Function.Injective (fun i => univ.image (σ i ∘ Fin.castAdd k)))
    (u v : Fin s → MvPolynomial (HalfVariables k) (LaurentSeries BitcoinField))
    (h : BorderOutput (rename (rowCutEquiv k) (hc BitcoinField (2 * k)))
      (∑ i, rename Sum.inl (u i) * rename Sum.inr (v i))) :
    Fintype.card ι ≤ s :=
  (hc_row_cut_rank_of_distinct_images BitcoinField σ hcycle hinj).trans
    (cutRank_le_of_border_separated_sum squarefreeMonomial squarefreeMonomial u v h)

end PermanentCut

section TensorGauge

open BitTensorGauge Matrix
open scoped Kronecker

/-- Rank classes of bipartite tensors, with Kronecker multiplication and additive covers. -/
def rankCover : Cover ℕ where
  cov t s := t ≤ ∑ i, s i
  refl t := by simp
  bind h hs := by
    exact h.trans (by rw [Fintype.sum_sigma]; exact Finset.sum_le_sum fun i _ => hs i)
  mul s h := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right s h

theorem rank_isPre : IsPre rankCover (fun n : ℕ => (n : ℝ)) where
  nonneg n := by positivity
  one := by simp
  mul_le s t := by simp
  le_sum t b h := by exact_mod_cast h

theorem rank_keeps_iff {x y : ℕ} {c : ℝ} :
    Keeps (fun n : ℕ => (n : ℝ)) x y c ↔ (x : ℝ) ≤ c * y := by
  constructor
  · intro h
    simpa using h 1
  · intro h t
    push_cast
    calc
      (t : ℝ) * x ≤ t * (c * y) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t)
      _ = c * (t * y) := by ring

theorem rank_mem_rad_iff (t : ℕ) (a : ℝ) :
    a ∈ IsPre.rad (fun n : ℕ => (n : ℝ)) t ↔ 0 < a ∧ (t : ℝ) ≤ a := by
  constructor
  · rintro ⟨ha, C, hC⟩
    refine ⟨ha, le_of_not_gt fun hlt => ?_⟩
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C ((one_lt_div ha).2 hlt)
    have hle : ((t : ℝ) / a) ^ m ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos ha _)]
      simpa using hC m
    exact (not_lt_of_ge hle) hm
  · rintro ⟨ha, hta⟩
    refine ⟨ha, 1, fun m => ?_⟩
    simpa using pow_le_pow_left₀ (Nat.cast_nonneg t) hta m

theorem rank_radius (t : ℕ) : sInf (IsPre.rad (fun n : ℕ => (n : ℝ)) t) = (t : ℝ) := by
  have h := rank_isPre
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) ?_
  · exact csInf_le (IsPre.rad_bdd _ _) (h.mem_rad t hε)
  · exact le_csInf ⟨(t : ℝ) + 1, h.mem_rad t zero_lt_one⟩
      (fun a ha => ((rank_mem_rad_iff t a).1 ha).2)

/-- Taking rank sends Kronecker multiplication to multiplication of rank classes. -/
theorem matrix_rank_kronecker {F I J K L : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : Matrix I J F) (B : Matrix K L F) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  refine le_antisymm (matrix_rank_kronecker_le A B) ?_
  obtain ⟨Al, Ar, P, Q, hA, hP, hQ⟩ := rank_factor_with_inverse A
  obtain ⟨Bl, Br, R, S, hB, hR, hS⟩ := rank_factor_with_inverse B
  have hcA : P * A * Q = 1 := by
    calc
      P * A * Q = P * (Al * Ar) * Q := congrArg (fun M : Matrix I J F => P * M * Q) hA
      _ = 1 := by rw [← Matrix.mul_assoc P, hP, Matrix.one_mul, hQ]
  have hcB : R * B * S = 1 := by
    calc
      R * B * S = R * (Bl * Br) * S := congrArg (fun M : Matrix K L F => R * M * S) hB
      _ = 1 := by rw [← Matrix.mul_assoc R, hR, Matrix.one_mul, hS]
  have hc : (P ⊗ₖ R) * (A ⊗ₖ B) * (Q ⊗ₖ S) = 1 := calc
    _ = (P * A * Q) ⊗ₖ (R * B * S) := by rw [mul_kronecker_mul, mul_kronecker_mul]
    _ = _ := (congrArg₂ (· ⊗ₖ ·) hcA hcB).trans Matrix.one_kronecker_one
  have h := (Matrix.rank_mul_le_left ((P ⊗ₖ R) * (A ⊗ₖ B)) (Q ⊗ₖ S)).trans
    (Matrix.rank_mul_le_right (P ⊗ₖ R) (A ⊗ₖ B))
  simpa [hc] using h

theorem matrix_sum_rank_cover {F I J : Type*} [Field F] [Fintype J]
    {ι : Type} [Fintype ι] (M : ι → Matrix I J F) :
    rankCover.cov (∑ i, M i).rank (fun i => (M i).rank) :=
  matrix_rank_sum_le Finset.univ M

end TensorGauge

section DisjointCuts

open scoped Kronecker

/-- Regrouping disjoint alphabets from (left, right) within each factor to
(left, right) for the entire product. -/
noncomputable def disjointCutProduct {F A B C D : Type*} [CommSemiring F]
    (f : MvPolynomial (A ⊕ B) F) (g : MvPolynomial (C ⊕ D) F) :
    MvPolynomial ((A ⊕ C) ⊕ (B ⊕ D)) F :=
  rename (Equiv.sumSumSumComm A B C D) (rename Sum.inl f * rename Sum.inr g)

theorem cutMatrix_disjointCutProduct {F A B C D I J K L : Type*} [CommSemiring F]
    (a : I → A →₀ ℕ) (b : J → B →₀ ℕ) (c : K → C →₀ ℕ) (d : L → D →₀ ℕ)
    (f : MvPolynomial (A ⊕ B) F) (g : MvPolynomial (C ⊕ D) F) :
    cutMatrix (fun i : I × K => (a i.1).sumElim (c i.2))
      (fun j : J × L => (b j.1).sumElim (d j.2)) (disjointCutProduct f g) =
      cutMatrix a b f ⊗ₖ cutMatrix c d g := by
  apply Matrix.ext
  intro i j
  let e := Equiv.sumSumSumComm A B C D
  let x := ((a i.1).sumElim (b j.1)).sumElim ((c i.2).sumElim (d j.2))
  have h : x.mapDomain e = ((a i.1).sumElim (c i.2)).sumElim ((b j.1).sumElim (d j.2)) := by
    ext t
    rw [Finsupp.mapDomain_equiv_apply]
    rcases t with (t | t) | (t | t) <;> rfl
  change (rename e _).coeff _ = _
  rw [← h, coeff_rename_mapDomain _ e.injective, coeff_separated_mul]
  rfl

theorem cutRank_disjointCutProduct {F A B C D I J K L : Type*} [Field F]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (a : I → A →₀ ℕ) (b : J → B →₀ ℕ) (c : K → C →₀ ℕ) (d : L → D →₀ ℕ)
    (f : MvPolynomial (A ⊕ B) F) (g : MvPolynomial (C ⊕ D) F) :
    cutRank (fun i : I × K => (a i.1).sumElim (c i.2))
      (fun j : J × L => (b j.1).sumElim (d j.2)) (disjointCutProduct f g) =
      cutRank a b f * cutRank c d g := by
  simp only [cutRank, cutMatrix_disjointCutProduct, matrix_rank_kronecker]

end DisjointCuts

end RhoFloor.ArithmeticVPFloor
