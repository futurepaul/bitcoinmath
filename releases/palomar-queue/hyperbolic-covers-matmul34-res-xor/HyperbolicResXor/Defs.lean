module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Shared Public Definitions for `hyperbolic-covers-matmul34-res-xor`

Self-contained pure-Mathlib4 definitions matching `Challenge.lean` identically:
- Hyperbolic quadratic form `hyperbolicQ`, affine sheet set `affineSheetSet`, and standard
  totally singular subspace `stdW0`.
- Concrete 4-element field `F4 = 𝔽₂[ω] / (ω² + ω + 1)` with `Algebra (ZMod 2) F4`.
- `K`-sound `Res(⊕)` / `Sem-Lin` linear literals, falsifier sheets, varieties, refutation calculus
  (`GhostRefStep`, `GhostRefutation`), first-capture seam steps (`IsFirstCaptureSeamStep`), and
  homogeneous direction spaces (`clauseDir`).
- Rectangular matrix-pair coordinate equivalence (`vecToMatPairEquiv`) and Boolean-UNSAT
  rectangular matrix-multiplication polynomial (`rectMatmulUnsatPoly`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HyperbolicResXor

open scoped BigOperators Matrix

/-! ### Hyperbolic Quadratic Form & Affine Sheets -/

/-- Affine sheet `z₀ + W = { z | z - z₀ ∈ W }` inside any `K`-vector space `V`. -/
def affineSheetSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (z₀ : V) (W : Submodule K V) : Set V :=
  { z | z - z₀ ∈ W }

/-- Standard hyperbolic quadratic form `Q_b(x, y) = x · y` on `K^b × K^b`. -/
def hyperbolicQ (K : Type*) [Field K] (b : ℕ) (z : (Fin b → K) × (Fin b → K)) : K :=
  dotProduct z.1 z.2

/-- Standard `b`-dimensional totally singular coordinate subspace `W₀ = {(x, 0)} ⊆ K^b × K^b`. -/
def stdW0 (K : Type*) [Field K] (b : ℕ) : Submodule K ((Fin b → K) × (Fin b → K)) where
  carrier := { p | p.2 = 0 }
  zero_mem' := rfl
  add_mem' {p q} hp hq := by change p.2 + q.2 = 0; rw [hp, hq, add_zero]
  smul_mem' c {p} hp := by change c • p.2 = 0; rw [hp, smul_zero]

/-! ### Concrete Four-Element Field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)` -/

/-- Concrete 4-element field `𝔽₄ = 𝔽₂[ω] / (ω² + ω + 1)`. -/
inductive F4 : Type
  | zero
  | one
  | omega
  | omega1
  deriving DecidableEq

namespace F4

def add : F4 → F4 → F4
  | zero, x => x
  | x, zero => x
  | one, one => zero
  | one, omega => omega1
  | one, omega1 => omega
  | omega, one => omega1
  | omega, omega => zero
  | omega, omega1 => one
  | omega1, one => omega
  | omega1, omega => one
  | omega1, omega1 => zero

def mul : F4 → F4 → F4
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | omega, omega => omega1
  | omega, omega1 => one
  | omega1, omega => one
  | omega1, omega1 => omega

def inv : F4 → F4
  | zero => zero
  | one => one
  | omega => omega1
  | omega1 => omega

instance instZero : Zero F4 := ⟨zero⟩
instance instOne : One F4 := ⟨one⟩
instance instAdd : Add F4 := ⟨add⟩
instance instNeg : Neg F4 := ⟨id⟩
instance instSub : Sub F4 := ⟨add⟩
instance instMul : Mul F4 := ⟨mul⟩
instance instInv : Inv F4 := ⟨inv⟩
instance instDiv : Div F4 := ⟨fun a b => mul a (inv b)⟩
instance instNontrivial : Nontrivial F4 := ⟨⟨zero, one, by decide⟩⟩

instance instFintype : Fintype F4 where
  elems := {zero, one, omega, omega1}
  complete x := by cases x <;> simp

instance instField : Field F4 where
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  nsmul := nsmulRec
  add_comm a b := by cases a <;> cases b <;> rfl
  zsmul := zsmulRec
  neg_add_cancel a := by cases a <;> rfl
  sub_eq_add_neg a b := by cases a <;> cases b <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  right_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  exists_pair_ne := ⟨zero, one, by decide⟩
  mul_inv_cancel a ha := by cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  div_eq_mul_inv _ _ := rfl
  nnqsmul := _
  qsmul := _

def ofZMod2 : ZMod 2 →+* F4 where
  toFun c := if c = 0 then 0 else 1
  map_one' := by decide
  map_mul' a b := by fin_cases a <;> fin_cases b <;> decide
  map_zero' := by decide
  map_add' a b := by fin_cases a <;> fin_cases b <;> decide

instance instAlgebraZMod2 : Algebra (ZMod 2) F4 := ofZMod2.toAlgebra

end F4

/-! ### `K`-Sound `Res(⊕)` / `Sem-Lin` Calculus & First-Capture Seam Steps -/

/-- A linear literal `(L, b)` over `𝔽₂` representing the parity equation `⟨L, x⟩ = b`. -/
structure LinLit (n : ℕ) where
  coeff : Fin n → ZMod 2
  rhs : ZMod 2

/-- Evaluate an `𝔽₂`-linear form `a` at a point `z : Fin n → K` over any field extension `K / 𝔽₂`. -/
def evalLin (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (a : Fin n → ZMod 2) (z : Fin n → K) : K :=
  ∑ i : Fin n, algebraMap (ZMod 2) K (a i) * z i

/-- A literal `(L, b)` is falsified at `z ∈ K^n` iff `L(z) = b + 1` in `K`. -/
def isFalsified (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (l : LinLit n) (z : Fin n → K) : Prop :=
  evalLin K l.coeff z = algebraMap (ZMod 2) K (l.rhs + 1)

/-- The `K`-falsifier sheet `S_K(C)` of a linear clause `C : List (LinLit n)`. -/
def sheet (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) : Set (Fin n → K) :=
  { z | ∀ l ∈ C, isFalsified K l z }

/-- Predicate that a field element `v ∈ K` lies on the Boolean floor `{0, 1} ⊆ K`. -/
def isBooleanVal (K : Type*) [Field K] [Algebra (ZMod 2) K] (v : K) : Prop :=
  v = 0 ∨ v = 1

/-- The `K`-variety `V_K(F)` of a polynomial system `F ⊆ 𝔽₂[x₁, …, xₙ]`. -/
def variety (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) : Set (Fin n → K) :=
  { z | ∀ f ∈ F, MvPolynomial.aeval z f = 0 }

/-- A linear-CNF input clause set `Clauses` is a `K`-sound encoding of `F` iff no input sheet
intersects `V_K(F)`. -/
def KSoundEncoding (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n))) : Prop :=
  ∀ C ∈ Clauses, sheet K C ∩ variety K F = ∅

/-- Unified `Res(⊕)` / `Sem-Lin` derivation step covering the 5-rule fragment,
Itsykson–Sokolov semantic weakening, and sound two-premise inference. -/
inductive GhostRefStep (n : ℕ) (Clauses : Set (List (LinLit n)))
    (lines : List (List (LinLit n))) (idx : ℕ) (C : List (LinLit n)) : Prop where
  | inputClause (hC : C ∈ Clauses) : GhostRefStep n Clauses lines idx C
  | em (L : Fin n → ZMod 2) (hC : C = [⟨L, 0⟩, ⟨L, 1⟩]) : GhostRefStep n Clauses lines idx C
  | dropFalse (C₁ : List (LinLit n)) (p : ℕ) (hp : p < idx) (hp_lt : p < lines.length)
      (hp_eq : lines[p] = ⟨0, 1⟩ :: C₁) (hC : C = C₁) : GhostRefStep n Clauses lines idx C
  | semWeak (p : ℕ) (hp : p < idx) (hp_lt : p < lines.length)
      (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) lines[p]) : GhostRefStep n Clauses lines idx C
  | res (L : Fin n → ZMod 2) (C₁ C₂ : List (LinLit n)) (p q : ℕ)
      (hp : p < idx) (hq : q < idx) (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (hp_eq : lines[p] = ⟨L, 0⟩ :: C₁) (hq_eq : lines[q] = ⟨L, 1⟩ :: C₂)
      (hC : C = C₁ ++ C₂) : GhostRefStep n Clauses lines idx C
  | lin (L₁ L₂ : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) (C₁ C₂ : List (LinLit n)) (p q : ℕ)
      (hp : p < idx) (hq : q < idx) (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (hp_eq : lines[p] = ⟨L₁, b₁⟩ :: C₁) (hq_eq : lines[q] = ⟨L₂, b₂⟩ :: C₂)
      (hC : C = ⟨L₁ + L₂, b₁ + b₂⟩ :: (C₁ ++ C₂)) : GhostRefStep n Clauses lines idx C
  | sem2 (p q : ℕ) (hp : p < idx) (hq : q < idx)
      (hp_lt : p < lines.length) (hq_lt : q < lines.length)
      (himp : sheet (ZMod 2) C ⊆ sheet (ZMod 2) lines[p] ∪ sheet (ZMod 2) lines[q]) :
      GhostRefStep n Clauses lines idx C

/-- Predicate identifying a binary inference step (`res`, `lin`, or `sem2`) with parents `(p, q)`
justifying line `idx` of a refutation. -/
def IsBinaryGhostStep {n : ℕ} (lines : List (List (LinLit n))) (idx p q : ℕ) : Prop :=
  p < idx ∧ q < idx ∧ ∃ (hp : p < lines.length) (hq : q < lines.length) (hidx : idx < lines.length),
    sheet (ZMod 2) lines[idx] ⊆ sheet (ZMod 2) lines[p] ∪ sheet (ZMod 2) lines[q]

/-- Predicate identifying a **first-capture variety seam step** for `(K, F)`: line `idx` is a
binary ghost inference step AND is the earliest line in `lines` whose `K`-sheet captures some
variety point `z ∈ variety K F`. Once every point of `variety K F` has been captured by earlier
lines, later derivation lines (including the final empty clause `[]`) are NOT first-capture seam
steps. -/
def IsFirstCaptureSeamStep (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (F : Set (MvPolynomial (Fin n) (ZMod 2)))
    (lines : List (List (LinLit n))) (idx : ℕ) : Prop :=
  (∃ p q : ℕ, IsBinaryGhostStep lines idx p q) ∧
  ∃ (hidx : idx < lines.length) (z : Fin n → K),
    z ∈ variety K F ∧ z ∈ sheet K lines[idx] ∧
    ∀ (j : ℕ) (hj : j < lines.length), j < idx → z ∉ sheet K lines[j]

/-- A DAG refutation of `Clauses` ending in the empty clause `[]`. -/
structure GhostRefutation (n : ℕ) (Clauses : Set (List (LinLit n))) where
  lines : List (List (LinLit n))
  valid : ∀ (idx : ℕ) (hidx : idx < lines.length), GhostRefStep n Clauses lines idx lines[idx]
  refutes : lines.getLast? = some []

/-- Homogeneous direction submodule of a linear clause `C` over any field extension `K / 𝔽₂`. -/
def clauseDir (K : Type*) [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (C : List (LinLit n)) : Submodule K (Fin n → K) where
  carrier := { w | ∀ l ∈ C, evalLin K l.coeff w = 0 }
  zero_mem' l _ := by simp [evalLin]
  add_mem' {u v} hu hv l hl := by
    have hadd : evalLin K l.coeff (u + v) = evalLin K l.coeff u + evalLin K l.coeff v := by
      unfold evalLin
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]
    rw [hadd, hu l hl, hv l hl, add_zero]
  smul_mem' c {v} hv l hl := by
    have hsmul : evalLin K l.coeff (c • v) = c * evalLin K l.coeff v := by
      unfold evalLin
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul, hv l hl, mul_zero]

/-! ### Rectangular Matrix-Pair Coordinates & Boolean-UNSAT Encoding -/

/-- Linear equivalence identifying `Fin (2 * m * b) → K` with
`Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K`. -/
def vecToMatPairEquiv (K : Type*) [Field K] (m b : ℕ) :
    (Fin (2 * m * b) → K) ≃ₗ[K] (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K) where
  toFun z :=
    (Matrix.of fun i j => z ⟨i.1 * b + j.1, by nlinarith [i.isLt, j.isLt]⟩,
     Matrix.of fun i j => z ⟨m * b + (i.1 * b + j.1), by nlinarith [i.isLt, j.isLt]⟩)
  invFun p k :=
    if h : k.1 < m * b then
      p.1 ⟨k.1 / b, Nat.div_lt_of_lt_mul (by nlinarith)⟩
          ⟨k.1 % b, Nat.mod_lt _ (by
            by_contra hb0; push Not at hb0
            have hb : b = 0 := by omega
            subst hb; simp at h)⟩
    else
      p.2 ⟨(k.1 - m * b) / b, Nat.div_lt_of_lt_mul (by
            have hk := k.isLt; have h2 : 2 * m * b = m * b + m * b := by ring
            have : k.1 - m * b < m * b := by omega
            nlinarith)⟩
          ⟨(k.1 - m * b) % b, Nat.mod_lt _ (by
            by_contra hb0; push Not at hb0
            have hb : b = 0 := by omega
            subst hb; have hk := k.isLt; simp at hk)⟩
  left_inv z := by
    funext k
    by_cases h : k.1 < m * b
    · have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by subst hb0; simp at h
      simp only [h, ↓reduceDIte, Matrix.of_apply]
      congr 1; apply Fin.ext; dsimp
      rw [mul_comm (k.1 / b) b, Nat.div_add_mod]
    · have hb : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
        subst hb0; have hk := k.isLt; simp at hk
      simp only [h, ↓reduceDIte, Matrix.of_apply]
      congr 1; apply Fin.ext; dsimp
      rw [mul_comm ((k.1 - m * b) / b) b, Nat.div_add_mod]; omega
  right_inv p := by
    apply Prod.ext <;> ext i j
    · have hlt : i.1 * b + j.1 < m * b := by nlinarith [i.isLt, j.isLt]
      have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
      simp only [hlt, ↓reduceDIte, Matrix.of_apply]
      have hdiv : (i.1 * b + j.1) / b = i.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (i.1 * b + j.1) % b = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      exact congrArg₂ p.1 (Fin.ext hdiv) (Fin.ext hmod)
    · have hge : ¬ (m * b + (i.1 * b + j.1) < m * b) := by omega
      have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le j.1) j.isLt
      simp only [hge, ↓reduceDIte, Matrix.of_apply, Nat.add_sub_cancel_left]
      have hdiv : (i.1 * b + j.1) / b = i.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (i.1 * b + j.1) % b = j.1 := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      exact congrArg₂ p.2 (Fin.ext hdiv) (Fin.ext hmod)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit Boolean-UNSAT polynomial system lifted by rectangular matrix multiplication `X * Yᵀ`:
`F_rect(m, b) = { ((X * Yᵀ)_{0, 0})² + (X * Yᵀ)_{0, 0} + 1 }`.
Over `𝔽₂` it has no roots (`V_{𝔽₂} = ∅`); over `𝔽₄` its variety contains every matrix-product
fiber with `(X * Yᵀ)_{0, 0} = ω`. -/
noncomputable def rectMatmulUnsatPoly {m b : ℕ} (hm : 1 ≤ m) :
    MvPolynomial (Fin (2 * m * b)) (ZMod 2) :=
  let prod00 : MvPolynomial (Fin (2 * m * b)) (ZMod 2) :=
    ∑ j : Fin b,
      MvPolynomial.X ⟨0 * b + j.1, by nlinarith [j.isLt, hm]⟩ *
      MvPolynomial.X ⟨m * b + (0 * b + j.1), by nlinarith [j.isLt, hm]⟩
  prod00 ^ 2 + prod00 + 1

end HyperbolicResXor
