module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Challenge Interface for `exact-rect-avoid-and-q2k1-growth`

Standalone pure-Mathlib4 statement interface exporting all shared definitions and 25 headline
theorems across three fronts:
1. Universal rectangular matrix-product surjectivity up to codimension `b - m + 2` (`3 ≤ m < b`,
   every field `K`), exact avoiding codimension `minAvoidCodim(3, b, K) = b` for all `b ≥ 4`,
   upgraded finite-field avoiding sheet-cover lower bounds `≥ |K|^{b - m + 3}`, exact `(3, 5) = 5`,
   and tightened `(4, 5)` and `(6, 7)` brackets.
2. Odd-`b` hyperbolic zero-fiber and full-cube affine covers over finite fields `𝔽_q` (`Q_5`
   coupled incidence inequalities and `𝔽₄ ≥ 268`, `𝔽₅ ≥ 643`, `𝔽₉ ≥ 6617`, `𝔽₁₃ ≥ 28678`) and
   over `𝔽₂` (affine sheet maximal extension, Corrádi incidence inequalities, super-constant
   growth `2^{2k} < 10 (|I| - 2^{2k})³`, `Q_7 ≥ 68 / 195`, `Q_9 ≥ 261 / 772`, the `Q_5` 19-sheet
   multiplicity window, and a 6-sheet non-linear `Q_3` affine cover with multiplicity `≤ 3`).
3. Non-vacuous `𝔽₄`-sound `Res(⊕)` lower bounds: `t`-block `Q_5` first-capture seam cover
   `≥ 268 · 257^{t - 1}`, general-`(m, b)` (`3 ≤ m < b`) and `m = 3` rectangular width/count/cover
   lower bounds, and concrete `(3, 5)` (`5 / 32 / 1,024`) and `(4, 5)` (`4 / 16 / 256`) bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RectAvoidAndHyperbolicGrowth

open scoped BigOperators Matrix

/-! ### Hyperbolic Quadratic Form & Affine Sheets -/

/-- Affine sheet `z₀ + W = { z | z - z₀ ∈ W }` inside any `K`-vector space `V`. -/
def affineSheetSet {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (z₀ : V) (W : Submodule K V) : Set V :=
  { z | z - z₀ ∈ W }

/-- Standard hyperbolic quadratic form `Q_b(x, y) = x · y` on `K^b × K^b`. -/
def hyperbolicQ (K : Type*) [Field K] (b : ℕ) (z : (Fin b → K) × (Fin b → K)) : K :=
  dotProduct z.1 z.2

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

/-! ## Headline Theorems (25) -/

/-- Universal rectangular codimension-`(b - m + 2)` surjectivity for `(X, Y) ↦ X * Yᵀ` over every field `K` and all `3 ≤ m < b`. -/
theorem matmul_surjective_of_codim_le_b_sub_m_add_2 {K : Type*} [Field K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b)
    (z₀ : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (hW : 2 * m * b - (b - m + 2) ≤ Module.finrank K W)
    (T : Matrix (Fin m) (Fin m) K) :
    ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T := by
  sorry

/-- Exact avoiding codimension `minAvoidCodim(3, b, K) = b` for all `b ≥ 4` and every field `K`. -/
theorem matmul_m3_rect_exact_min_avoid_codim {K : Type*} [Field K] {b : ℕ} (hb : 4 ≤ b) :
    (∀ (z₀ : Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)
       (W : Submodule K (Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)),
       2 * 3 * b - (b - 1) ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K)
       (W : Submodule K (Matrix (Fin 3) (Fin b) K × Matrix (Fin 3) (Fin b) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       Module.finrank K W + b = 2 * 3 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  sorry

/-- Finite-field avoiding affine sheet-cover lower bound `≥ |K|^{b - m + 3}` for all `3 ≤ m < b`. -/
theorem matmul_rect_sheet_cover_lb_m3 {K : Type*} [Field K] [Fintype K] {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b)
    {ι : Type*} (I : Finset ι)
    (z : ι → Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K)
    (W : ι → Submodule K (Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K))
    (havoid : ∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) K, ∀ w ∈ W α, (z α + w).1 * (z α + w).2ᵀ ≠ T)
    (hcover : ∀ p : Matrix (Fin m) (Fin b) K × Matrix (Fin m) (Fin b) K, ∃ α ∈ I, p - z α ∈ W α) :
    Fintype.card K ^ (b - m + 3) ≤ I.card := by
  sorry

/-- Exact avoiding codimension `minAvoidCodim(3, 5, K) = 5` over every field `K`. -/
theorem matmul_35_exact_min_avoid_codim {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)),
       26 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 3) (Fin 3) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 3) (Fin 5) K × Matrix (Fin 3) (Fin 5) K))
       (T : Matrix (Fin 3) (Fin 3) K),
       Module.finrank K W + 5 = 30 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  sorry

/-- Rectangular avoiding codimension bracket `minAvoidCodim(4, 5, K) ∈ [4, 5]` over every field `K`. -/
theorem matmul_45_min_avoid_codim_bracket_4_5 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)),
       37 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 4) (Fin 4) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K)
       (W : Submodule K (Matrix (Fin 4) (Fin 5) K × Matrix (Fin 4) (Fin 5) K))
       (T : Matrix (Fin 4) (Fin 4) K),
       Module.finrank K W + 5 = 40 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  sorry

/-- Rectangular avoiding codimension bracket `minAvoidCodim(6, 7, K) ∈ [4, 6]` over every field `K`. -/
theorem matmul_67_min_avoid_codim_bracket_4_6 {K : Type*} [Field K] :
    (∀ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)),
       81 ≤ Module.finrank K W →
       ∀ T : Matrix (Fin 6) (Fin 6) K, ∃ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ = T) ∧
    (∃ (z₀ : Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K)
       (W : Submodule K (Matrix (Fin 6) (Fin 7) K × Matrix (Fin 6) (Fin 7) K))
       (T : Matrix (Fin 6) (Fin 6) K),
       Module.finrank K W + 6 = 84 ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) := by
  sorry

/-- Universal finite-field `Q_5` coupled numerical incidence inequalities for a deduplicated family of 5-dimensional totally singular subspaces covering `Q_5⁻¹(0)` under the concentration trigger. -/
theorem hyperbolic_b5_fq_wstar_obstruction {K : Type*} [Field K] [Fintype K]
    (S : Finset (Submodule K ((Fin 5 → K) × (Fin 5 → K))))
    (hdim : ∀ U ∈ S, Module.finrank K U = 5)
    (hQ : ∀ U ∈ S, ∀ w ∈ U, hyperbolicQ K 5 w = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K), hyperbolicQ K 5 p = 0 → ∃ U ∈ S, p ∈ U)
    (hc2 : 2 ≤ S.card - Fintype.card K ^ 4)
    (htrig : let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
      2 * ((c - 1) ^ 2 * (q ^ 5 - 1) + (c - 1) * (q ^ 4 - 1)) < M * (M - 2) * (q - 1)) :
    let q := Fintype.card K; let M := S.card; let c := M - q ^ 4
    ∃ g' l' l4 : ℕ, g' + l' = M ∧ l4 ≤ l' ∧
      (q - 1) * l' * (l' - 1) ≤ (c - 1) * (l' * (q ^ 2 - 1) + l4 * (q ^ 4 - q ^ 2)) ∧
      (q - 1) * (g' * (g' - 1) + l' * (l' - 1)) + l4 * (l4 - 1) * (q ^ 3 - q) ≤
        c * (c - 1) * (q ^ 5 - 1) := by
  sorry

/-- All-affine cover lower bound `≥ 268` for `Q_5⁻¹(0)` over `𝔽₄`. -/
theorem hyperbolic_b5_f4_cover_ge_268 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → F4) × (Fin 5 → F4))
    (W : ι → Submodule F4 ((Fin 5 → F4) × (Fin 5 → F4)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ F4 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → F4) × (Fin 5 → F4),
      hyperbolicQ F4 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    268 ≤ I.card := by
  sorry

/-- All-affine cover lower bound `≥ 643` for `Q_5⁻¹(0)` over any field of cardinality `5`. -/
theorem hyperbolic_b5_f5_cover_ge_643 {K : Type*} [Field K] [Fintype K]
    (hK5 : Fintype.card K = 5) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    643 ≤ I.card := by
  sorry

/-- All-affine cover lower bound `≥ 6617` for `Q_5⁻¹(0)` over any field of cardinality `9`. -/
theorem hyperbolic_b5_f9_cover_ge_6617 {K : Type*} [Field K] [Fintype K]
    (hK9 : Fintype.card K = 9) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    6617 ≤ I.card := by
  sorry

/-- All-affine cover lower bound `≥ 28678` for `Q_5⁻¹(0)` over any field of cardinality `13`. -/
theorem hyperbolic_b5_f13_cover_ge_28678 {K : Type*} [Field K] [Fintype K]
    (hK13 : Fintype.card K = 13) {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → K) × (Fin 5 → K))
    (W : ι → Submodule K ((Fin 5 → K) × (Fin 5 → K)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ K 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → K) × (Fin 5 → K),
      hyperbolicQ K 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    28678 ≤ I.card := by
  sorry

/-- Maximal extension of every affine sheet contained in `Q_b⁻¹(0)` over `𝔽₂` to a `b`-dimensional affine sheet contained in `Q_b⁻¹(0)`. -/
theorem hyperbolic_f2_affine_sheet_extends_to_dim_b {b : ℕ}
    (z : (Fin b → ZMod 2) × (Fin b → ZMod 2))
    (W : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)))
    (hQ : ∀ w ∈ W, hyperbolicQ (ZMod 2) b (z + w) = 0) :
    ∃ W' : Submodule (ZMod 2) ((Fin b → ZMod 2) × (Fin b → ZMod 2)),
      Module.finrank (ZMod 2) W' = b ∧ W ≤ W' ∧ ∀ w ∈ W', hyperbolicQ (ZMod 2) b (z + w) = 0 := by
  sorry

/-- Quadratic and linear Corrádi incidence inequalities over `ℤ` for any bounded-codegree incidence relation `R ⊆ H × I`. -/
theorem corradi_subset_bounds {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (I : Finset β) (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (s : ℕ) (hpair : ∀ p ∈ H, ∀ q ∈ H.erase p, (I.filter fun γ => R p γ ∧ R q γ).card ≤ s) :
    let S_H : ℤ := ∑ p ∈ H, ((I.filter fun γ => R p γ).card : ℤ)
    let n : ℤ := I.card; let h : ℤ := H.card
    S_H ^ 2 - n * S_H ≤ (s : ℤ) * n * h * (h - 1) ∧
    2 * (S_H - n) ≤ (s : ℤ) * h * (h - 1) := by
  sorry

/-- Super-constant all-affine odd-`b` cover lower bound `2^{2k} < 10 (|I| - 2^{2k})³` for `Q_{2k+1}⁻¹(0)` over `𝔽₂` (`k ≥ 2`). -/
theorem ip_f2_odd_affine_cover_cube_lb {k : ℕ} (hk : 2 ≤ k)
    {ι : Type*} (I : Finset ι)
    (z : ι → (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) (2 * k + 1) (z α + w) = 0)
    (hcov : ∀ p : (Fin (2 * k + 1) → ZMod 2) × (Fin (2 * k + 1) → ZMod 2),
      hyperbolicQ (ZMod 2) (2 * k + 1) p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    2 ^ (2 * k) < 10 * (I.card - 2 ^ (2 * k)) ^ 3 := by
  sorry

/-- All-affine cover lower bound `≥ 68` for `Q_7⁻¹(0)` over `𝔽₂`. -/
theorem ip_f2_b7_affine_cover_ge_68 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = 0)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2),
      hyperbolicQ (ZMod 2) 7 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    68 ≤ I.card := by
  sorry

/-- Full 14-bit cube monochromatic affine cover lower bound `≥ 195` for `Q_7` over `𝔽₂`. -/
theorem ip_f2_b7_full_cube_cover_ge_195 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 7 → ZMod 2) × (Fin 7 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 7 (z α + w) = val)
    (hcov : ∀ p : (Fin 7 → ZMod 2) × (Fin 7 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    195 ≤ I.card := by
  sorry

/-- All-affine cover lower bound `≥ 261` for `Q_9⁻¹(0)` over `𝔽₂`. -/
theorem ip_f2_b9_affine_cover_ge_261 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = 0)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2),
      hyperbolicQ (ZMod 2) 9 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    261 ≤ I.card := by
  sorry

/-- Full 18-bit cube monochromatic affine cover lower bound `≥ 772` for `Q_9` over `𝔽₂`. -/
theorem ip_f2_b9_full_cube_cover_ge_772 {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 9 → ZMod 2) × (Fin 9 → ZMod 2)))
    (hmono : ∀ α ∈ I, ∃ val : ZMod 2, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 9 (z α + w) = val)
    (hcov : ∀ p : (Fin 9 → ZMod 2) × (Fin 9 → ZMod 2), ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    772 ≤ I.card := by
  sorry

open Classical in
/-- Multiplicity window for any 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂`: pointwise multiplicity is `≤ 18` unconditionally, and at least one point has multiplicity `≥ 6` when every sheet has dimension `5`. -/
theorem ip_f2_b5_affine19_mult_window {ι : Type*} (I : Finset ι)
    (z : ι → (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2))
    (W : ι → Submodule (ZMod 2) ((Fin 5 → ZMod 2) × (Fin 5 → ZMod 2)))
    (hcard : I.card = 19)
    (hin : ∀ α ∈ I, ∀ w ∈ W α, hyperbolicQ (ZMod 2) 5 (z α + w) = 0)
    (hcov : ∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2),
      hyperbolicQ (ZMod 2) 5 p = 0 → ∃ α ∈ I, p ∈ affineSheetSet (z α) (W α)) :
    (∀ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 →
      (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card ≤ 18) ∧
    ((∀ α ∈ I, Module.finrank (ZMod 2) (W α) = 5) →
      ∃ p : (Fin 5 → ZMod 2) × (Fin 5 → ZMod 2), hyperbolicQ (ZMod 2) 5 p = 0 ∧
        6 ≤ (I.filter fun α => p ∈ affineSheetSet (z α) (W α)).card) := by
  sorry

open Classical in
/-- Existence of a 6-sheet genuinely non-linear 3-dimensional affine cover of `Q_3⁻¹(0)` over `𝔽₂` with pointwise multiplicity `≤ 3`. -/
theorem q3_f2_nonlinear_cover_6_wall :
    ∃ (z : Fin 6 → (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))
      (W : Fin 6 → Submodule (ZMod 2) ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2))),
      (∀ i, Module.finrank (ZMod 2) (W i) = 3) ∧
      (∀ i, ∀ w ∈ W i, hyperbolicQ (ZMod 2) 3 (z i + w) = 0) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        ∃ i, p ∈ affineSheetSet (z i) (W i)) ∧
      (∀ p : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), hyperbolicQ (ZMod 2) 3 p = 0 →
        (Finset.univ.filter fun i : Fin 6 => p ∈ affineSheetSet (z i) (W i)).card ≤ 3) := by
  sorry

open Classical in
/-- Non-vacuous `t`-block `Q_5` `𝔽₄`-sound `Res(⊕)` first-capture seam-step lower bound `≥ 268 · 257^{t - 1}`, paired with a simultaneous satisfiability witness at `n = 4(5t) + 1`. -/
theorem res_xor_f4_tblock_q5_seam_cover_ge_268 {t : ℕ} (ht : 1 ≤ t) :
    (∀ {n : ℕ} (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
      (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
      (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
      (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
        (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) →
      (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
        ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0) →
      268 * 257 ^ (t - 1) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
        IsFirstCaptureSeamStep F4 F pf.lines u.1).card) ∧
    (let n := 4 * (t * 5) + 1
     ∃ (F : Set (MvPolynomial (Fin n) (ZMod 2))) (Clauses : Set (List (LinLit n)))
       (_hsound : KSoundEncoding F4 F Clauses) (pf : GhostRefutation n Clauses)
       (π : (Fin n → F4) →ₗ[F4] (Fin t → (Fin 5 → F4) × (Fin 5 → F4))),
       variety (ZMod 2) F = ∅ ∧
       (∀ f : Fin t → (Fin 5 → F4) × (Fin 5 → F4),
         (∀ i : Fin t, hyperbolicQ F4 5 (f i) = 0) → ∃ z ∈ variety F4 F, π z = f) ∧
       (∀ u : Fin pf.lines.length, IsFirstCaptureSeamStep F4 F pf.lines u.1 →
         ∀ z ∈ sheet F4 pf.lines[u.1], ∀ i : Fin t, hyperbolicQ F4 5 (π z i) = 0)) := by
  sorry

open Classical in
/-- General-`(m, b)` (`3 ≤ m < b`) `𝔽₄`-sound `Res(⊕)` rectangular lower bounds: codimension and literal width `≥ b - m + 3` for nonempty-sheet input clauses, `≥ 2^{b - m + 3}` input-clause line indices, and `≥ 4^{b - m + 3}` sheets in any avoiding `𝔽₄`-domain cover. -/
theorem res_xor_f4_rect_matmul_m3_upgraded_width_and_count {m b : ℕ}
    (hm : 3 ≤ m) (hmb : m < b) :
    (∀ (Clauses : Set (List (LinLit (2 * m * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := m) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * m * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b - m + 3 ≤ 2 * m * b - Module.finrank F4 (clauseDir F4 C) ∧ b - m + 3 ≤ C.length) ∧
        2 ^ (b - m + 3) ≤ (Finset.univ.filter fun u : Fin pf.lines.length =>
          pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * m * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin m) (Fin m) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 m b z).1 * (vecToMatPairEquiv F4 m b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * m * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ (b - m + 3) ≤ I.card) := by
  sorry

open Classical in
/-- `m = 3` (`b ≥ 4`) `𝔽₄`-sound `Res(⊕)` lower bounds (`b / 2^b / 4^b`) paired with a codimension-`b` avoiding sheet over `𝔽₄`. -/
theorem res_xor_f4_matmul_m3_exact_threshold {b : ℕ} (hb : 4 ≤ b) :
    (∃ (z₀ : Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4)
       (W : Submodule F4 (Matrix (Fin 3) (Fin b) F4 × Matrix (Fin 3) (Fin b) F4))
       (T : Matrix (Fin 3) (Fin 3) F4),
       Module.finrank F4 W + b = 6 * b ∧ ∀ w ∈ W, (z₀ + w).1 * (z₀ + w).2ᵀ ≠ T) ∧
    (∀ (Clauses : Set (List (LinLit (2 * 3 * b)))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := b) (by omega)} Clauses →
      ∀ (pf : GhostRefutation (2 * 3 * b) Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty →
          b ≤ 2 * 3 * b - Module.finrank F4 (clauseDir F4 C) ∧ b ≤ C.length) ∧
        2 ^ b ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit (2 * 3 * b))),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 b z).1 * (vecToMatPairEquiv F4 3 b z).2ᵀ ≠ T) →
      (∀ z : Fin (2 * 3 * b) → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      4 ^ b ≤ I.card) := by
  sorry

open Classical in
/-- Concrete `(3, 5)` `𝔽₄`-sound `Res(⊕)` lower bounds: nonempty-sheet codimension and width `≥ 5`, Boolean input-clause line indices `≥ 32`, and avoiding `𝔽₄`-domain cover `≥ 1024`. -/
theorem res_xor_f4_matmul_35_exact_lb :
    (∀ (Clauses : Set (List (LinLit 30))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 3) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 30 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 5 ≤ 30 - Module.finrank F4 (clauseDir F4 C) ∧ 5 ≤ C.length) ∧
        32 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 30)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 3) (Fin 3) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 3 5 z).1 * (vecToMatPairEquiv F4 3 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 30 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      1024 ≤ I.card) := by
  sorry

open Classical in
/-- Concrete `(4, 5)` `𝔽₄`-sound `Res(⊕)` lower bounds: nonempty-sheet codimension and width `≥ 4`, Boolean input-clause line indices `≥ 16`, and avoiding `𝔽₄`-domain cover `≥ 256`. -/
theorem res_xor_f4_matmul_45_upgraded_lb :
    (∀ (Clauses : Set (List (LinLit 40))),
      KSoundEncoding F4 {rectMatmulUnsatPoly (m := 4) (b := 5) (by omega)} Clauses →
      ∀ (pf : GhostRefutation 40 Clauses),
        (∀ C ∈ Clauses, (sheet F4 C).Nonempty → 4 ≤ 40 - Module.finrank F4 (clauseDir F4 C) ∧ 4 ≤ C.length) ∧
        16 ≤ (Finset.univ.filter fun u : Fin pf.lines.length => pf.lines[u.1] ∈ Clauses).card) ∧
    (∀ {ι : Type*} (I : Finset ι) (C : ι → List (LinLit 40)),
      (∀ α ∈ I, ∃ T : Matrix (Fin 4) (Fin 4) F4,
        ∀ z ∈ sheet F4 (C α), (vecToMatPairEquiv F4 4 5 z).1 * (vecToMatPairEquiv F4 4 5 z).2ᵀ ≠ T) →
      (∀ z : Fin 40 → F4, ∃ α ∈ I, z ∈ sheet F4 (C α)) →
      256 ≤ I.card) := by
  sorry

end RectAvoidAndHyperbolicGrowth
