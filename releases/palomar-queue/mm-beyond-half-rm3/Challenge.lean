module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondHalfRM3

open scoped BigOperators Matrix

/-! ### Bilinear Matrix-Multiplication Tensor Rank -/

/-- Formal bilinear tensor decomposition of rectangular `MM_{p, k, q}` over any field `K`. -/
structure MMRectBilinearDecomp (K : Type*) [Field K] (p k q R : ℕ) : Type _ where
  U : Fin R → Fin p → Fin k → K
  V : Fin R → Fin k → Fin q → K
  W : Fin R → Fin p → Fin q → K
  spec : ∀ (i : Fin p) (j : Fin q) (a : Fin p) (b : Fin k) (c : Fin k) (d : Fin q),
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Schoolbook rank-`p * k * q` bilinear decomposition of `MM_{p, k, q}` over any field `K`. -/
def mmRectBilinearDecomp_schoolbook (K : Type*) [Field K] (p k q : ℕ) :
    MMRectBilinearDecomp K p k q (p * k * q) :=
  let e : Fin (p * k * q) ≃ (Fin p × Fin k) × Fin q :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin q)))
  { U := fun t a b => if (e t).1.1 = a ∧ (e t).1.2 = b then 1 else 0
    V := fun t c d => if (e t).1.2 = c ∧ (e t).2 = d then 1 else 0
    W := fun t i j => if (e t).1.1 = i ∧ (e t).2 = j then 1 else 0
    spec := fun i j a b c d => by
      rw [← Equiv.sum_comp e.symm]
      by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        rw [Finset.sum_eq_single ((i, b), d)]
        · simp
        · intro x _ hx
          simp only [Equiv.apply_symm_apply]
          by_cases h1 : x.1.1 = i ∧ x.1.2 = b
          · by_cases h2 : x.1.2 = b ∧ x.2 = d
            · exact absurd (Prod.ext (Prod.ext h1.1 h1.2) h2.2) hx
            · simp [h2]
          · simp [h1]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp only [Equiv.apply_symm_apply]
        by_cases h1 : x.1.1 = a ∧ x.1.2 = b
        · by_cases h2 : x.1.2 = c ∧ x.2 = d
          · by_cases h3 : x.1.1 = i ∧ x.2 = j
            · exact absurd ⟨h3.1.symm.trans h1.1, h1.2.symm.trans h2.1, h2.2.symm.trans h3.2⟩ h
            · simp [h3]
          · simp [h2]
        · simp [h1] }

open Classical in
/-- Exact bilinear tensor rank `R_K(MM_{p, k, q})` over any field `K`. -/
noncomputable def mmRectTensorRank (K : Type*) [Field K] (p k q : ℕ) : ℕ :=
  Nat.find (⟨p * k * q, ⟨mmRectBilinearDecomp_schoolbook K p k q⟩⟩ :
    ∃ R, Nonempty (MMRectBilinearDecomp K p k q R))

/-- Exact bilinear tensor rank `R_K(MM_n)` of square `n × n` matrix multiplication over `K`. -/
noncomputable abbrev mmTensorRank (K : Type*) [Field K] (n : ℕ) : ℕ := mmRectTensorRank K n n n

/-- Exact bilinear tensor rank `R_{𝔽₂}(MM_n)` of square `n × n` matrix multiplication over `𝔽₂`. -/
noncomputable abbrev f2MMTensorRank (n : ℕ) : ℕ := mmTensorRank (ZMod 2) n

/-! ### Multiplicative-Complexity Boolean Circuit Model Over `𝔽₂` -/

/-- Map a Boolean bit to the corresponding element of `𝔽₂ = ZMod 2`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map an element of `𝔽₂ = ZMod 2` back to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

/-- Affine Boolean form over `𝔽₂` (free wiring in the multiplicative-complexity model). -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

/-- Single `AND` gate multiplying two affine forms in the available wires. -/
structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

/-- Straight-line multiplicative-complexity program with `n` inputs and `g` `AND` gates. -/
inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

/-- Multiplicative-complexity Boolean circuit with `n` inputs, `m` outputs, and `mcSize` `AND` gates. -/
structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

def MCProgram.wireZ2 {n g : ℕ} (P : MCProgram n g) (i : Fin (n + g))
    (x : Fin n → ZMod 2) : ZMod 2 :=
  boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Rectangular binary matrix multiplication with row-major inputs and outputs. -/
def f2MMRect (p k q : ℕ) (x : Fin (p * k + k * q) → Bool) : Fin (p * q) → Bool := fun idx =>
  if hq : 0 < q then
    let i := idx.1 / q
    let j := idx.1 % q
    have hi : i < p := Nat.div_lt_of_lt_mul (mul_comm p q ▸ idx.isLt)
    have hj : j < q := Nat.mod_lt _ hq
    (List.finRange k).foldl
      (fun acc r =>
        xor acc (x (Fin.castAdd (k * q) ⟨i * k + r.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (i * k))
            (Nat.succ_mul i k ▸ Nat.mul_le_mul_right k (Nat.succ_le_of_lt hi))⟩) &&
        x (Fin.natAdd (p * k) ⟨r.1 * q + j,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (r.1 * q))
            (Nat.succ_mul r.1 q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt r.isLt))⟩)))
      false
  else false

/-- Square `n × n` binary matrix multiplication over `𝔽₂`. -/
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

/-! ### Discrete Boolean Derivatives, Algebraic Degree, Polar Form, & Quotient Dimension -/

/-- Discrete directional derivative `D_a f(x) = f(x + a) + f(x)` over `𝔽₂`. -/
def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

/-- Iterated `k`-th discrete directional derivative over `𝔽₂`. -/
def f2DerivIter {E : Type*} [AddCommGroup E] :
    ∀ {k : ℕ}, (Fin k → E) → (E → ZMod 2) → (E → ZMod 2)
  | 0, _, f => f
  | _ + 1, dirs, f => f2Deriv (dirs 0) (f2DerivIter (fun i => dirs i.succ) f)

/-- Semantic algebraic degree `≤ d` over `𝔽₂`, characterized by vanishing `(d + 1)`-st discrete derivatives. -/
def IsDegLe {E : Type*} [AddCommGroup E] (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ (dirs : Fin (d + 1) → E) (x : E), f2DerivIter dirs f x = 0

/-- Every wire of an `MCProgram` has semantic algebraic degree `≤ d` over `𝔽₂`. -/
def IsDegLeProgram {n g : ℕ} (d : ℕ) (P : MCProgram n g) : Prop :=
  ∀ i : Fin (n + g), IsDegLe d (P.wireZ2 i)

/-- Two-argument polar form `polarForm f x y = f(x + y) + f(x) + f(y) + f(0)` over `𝔽₂`. -/
def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

/-- Submodule of functions `V → 𝔽₂` of semantic algebraic degree `≤ d`. -/
def degLeSubmodule {N : ℕ} (V : Submodule (ZMod 2) (Fin N → ZMod 2)) (d : ℕ) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsDegLe d f }
  zero_mem' := by
    have hzero : ∀ (k : ℕ) (dirs : Fin k → V) (x : V),
        f2DerivIter dirs (0 : V → ZMod 2) x = 0 := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro dirs x
          simp only [f2DerivIter, f2Deriv, ih, add_zero]
    exact fun dirs x => hzero (d + 1) dirs x
  add_mem' := by
    intro f g hf hg
    have hadd : ∀ (k : ℕ) (dirs : Fin k → V) (x : V),
        f2DerivIter dirs (f + g) x = f2DerivIter dirs f x + f2DerivIter dirs g x := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro dirs x
          simp only [f2DerivIter, f2Deriv, ih]
          exact add_add_add_comm _ _ _ _
    intro dirs x
    rw [hadd (d + 1) dirs x, hf dirs x, hg dirs x, add_zero]
  smul_mem' := by
    intro c f hf
    have hsmul : ∀ (k : ℕ) (dirs : Fin k → V) (x : V),
        f2DerivIter dirs (c • f) x = c * f2DerivIter dirs f x := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
          intro dirs x
          simp only [f2DerivIter, f2Deriv, ih, mul_add]
    intro dirs x
    rw [hsmul (d + 1) dirs x, hf dirs x, mul_zero]

/-- Global quotient dimension of the wire span of `P` modulo algebraic degree `≤ d`. -/
noncomputable def degQuotDim {N m : ℕ} (P : MCProgram N m) (d : ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) d)
          (fun x : (⊤ : Submodule (ZMod 2) (Fin N → ZMod 2)) => P.wireZ2 i x.1)))

/-- `cubicSpanDim P := degQuotDim P 2`, the dimension of the wire span modulo degree `≤ 2`. -/
noncomputable abbrev cubicSpanDim {N m : ℕ} (P : MCProgram N m) : ℕ := degQuotDim P 2

/-! ### Explicit 6-Variable Cubic Wall, Block Projection, Hamming Weight, & Higher-Degree Predicates -/

/-- Left quadratic factor `u(y) = y₀ y₁ + y₂` of the 6-variable cubic `deg3WallFn`. -/
def deg3WallLeft (y : Fin 6 → ZMod 2) : ZMod 2 := y 0 * y 1 + y 2

/-- Right quadratic factor `v(y) = y₀ y₃ + y₁ y₅ + y₄` of the 6-variable cubic `deg3WallFn`. -/
def deg3WallRight (y : Fin 6 → ZMod 2) : ZMod 2 := y 0 * y 3 + y 1 * y 5 + y 4

/-- Explicit 6-variable degree-3 product `f₁(y) = (y₀ y₁ + y₂)(y₀ y₃ + y₁ y₅ + y₄)`. -/
def deg3WallFn (y : Fin 6 → ZMod 2) : ZMod 2 := deg3WallLeft y * deg3WallRight y

/-- Block projection of `Fin (6 * t) → ZMod 2` onto the `b`-th 6-coordinate block. -/
def blockProj6 (t : ℕ) (b : Fin t) : (Fin (6 * t) → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun z j := z ⟨6 * b.1 + j.1, by
    have hb : b.1 + 1 ≤ t := b.isLt
    have hj : j.1 < 6 := j.isLt
    have : 6 * (b.1 + 1) ≤ 6 * t := Nat.mul_le_mul_left 6 hb
    omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Hamming weight of a Boolean function `f : E → ZMod 2`. -/
def wtZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : E => f x = 1)).card

/-- Existential affine-stepped property above degree `d`: every gate wire exceeding degree `d`
admits an equivalent factorization `w_g = u * v` as products of affine combinations of earlier wires
`< N + g`, where at least one factor is affine (`IsDegLe 1`). -/
def IsAffineSteppedAbove {N m : ℕ} (d : ℕ) (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe d (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- Quadratic function of symplectic half-rank `≤ r`: `IsDegLe 2 f` and its alternating bilinear
polar form has rank `≤ 2 * r`. -/
def HasSympHalfRankLe {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (r : ℕ) (f : E → ZMod 2) : Prop :=
  IsDegLe 2 f ∧ ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2,
    (∀ x y, B x y = polarForm f x y) ∧ Module.finrank (ZMod 2) (LinearMap.range B) ≤ 2 * r

/-- Existential bounded-rank property above degree `3`: every gate wire exceeding degree `3` admits an
equivalent factorization `w_g = u * v` as products of affine combinations of earlier wires `< N + g`,
where at least one factor is quadratic of symplectic half-rank `≤ r`. -/
def IsRankBoundedAbove3 {N m : ℕ} (r : ℕ) (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (HasSympHalfRankLe r (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       HasSympHalfRankLe r (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-! ### Headline Theorems -/

/-- Arbitrary-field bounded-slice-rank alternating trilinear form kernel bound: over every field `K`,
if every two-form slice `T a` of an alternating trilinear form `T` has rank at most `M`, then
`finrank K E - finrank K (LinearMap.ker T) ≤ (M + 1) * (M + M * (M - 1) / 2)`. -/
theorem alternating_trilinear_bounded_slice_rank_codim_le {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] {M : ℕ}
    (T : E →ₗ[K] E →ₗ[K] E →ₗ[K] K)
    (halt12 : ∀ x y : E, T x x y = 0)
    (halt23 : ∀ x y : E, T x y y = 0)
    (hrk : ∀ a : E, Module.finrank K (LinearMap.range (T a)) ≤ M) :
    Module.finrank K E - Module.finrank K (LinearMap.ker T) ≤ (M + 1) * (M + M * (M - 1) / 2) := by
  sorry

/-- Quarter-weight dichotomy for cubic Boolean functions (`RM(3, N)`): every function
`f : (Fin N → ZMod 2) → ZMod 2` of semantic algebraic degree `≤ 3` and Hamming weight
`4 * wtZ2 f ≤ 2 ^ N` either drops to algebraic degree `≤ 2` on a linear hyperplane `LinearMap.ker L`,
or has two-argument `polarForm f` of separable rank at most `3150`. -/
theorem rm3_quarter_weight_dichotomy {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsDegLe 3 f) (hwt : 4 * wtZ2 f ≤ 2 ^ N) :
    (∃ L : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      IsDegLe 2 (fun x : LinearMap.ker L => f x.1)) ∨
    (∃ (G H : Fin 3150 → (Fin N → ZMod 2) → ZMod 2),
      ∀ x y : Fin N → ZMod 2, polarForm f x y = ∑ k : Fin 3150, G k x * H k y) := by
  sorry

/-- Unconditional tensor-rank extraction bound for arbitrary-depth degree-`3`
multiplicative-complexity circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_deg3_mc_f2mm_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize := by
  sorry

/-- Linear-scale extraction corollary for arbitrary-depth degree-`3` `f2MM n` circuits at any
rational ratio `num / den < 1` with `den * cubicSpanDim C.program ≤ num * n²`. -/
theorem track23_deg3_mc_f2mm_linear_scale {n num den : ℕ}
    (hnum : num < den)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program)
    (hbound : den * cubicSpanDim C.program ≤ num * (n * n)) :
    ((den - num) * n) / (2 * den) ≤ n - Nat.sqrt (cubicSpanDim C.program) ∧
    f2MMTensorRank (n - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize := by
  sorry

/-- Unconditional tensor-rank extraction bound for unbounded-degree `IsAffineSteppedAbove 3`
circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_affine_stepped_above3_beyond_half {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  sorry

/-- Unconditional factor-`2` tensor-rank upper bound for arbitrary-depth `IsAffineSteppedAbove 2`
circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_affine_stepped_above2_sharp {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hstep : IsAffineSteppedAbove 2 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 2 * C.mcSize := by
  sorry

/-- Unconditional tensor-rank extraction bound for unbounded-degree `IsRankBoundedAbove3 r`
circuits computing `f2MM n` over `𝔽₂`. -/
theorem track23_bounded_rank_deg4_beyond_track12 {n r : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + r * degQuotDim C.program 3)) ≤
      3150 * C.mcSize := by
  sorry

/-- Single-gate cubic affine-erasure wall on `𝔽₂^6`: `deg3WallFn` is a product of two quadratic
functions of algebraic degree `≤ 3`, drops to degree `≤ 2` on some subspace of codimension `≤ 2`,
and resists dropping to degree `≤ 2` on every affine subspace of codimension `≤ 1`. -/
theorem deg3_single_gate_resists_one_affine_cut :
    (IsDegLe 2 deg3WallLeft ∧ IsDegLe 2 deg3WallRight ∧ IsDegLe 3 deg3WallFn) ∧
    (∃ V₂ : Submodule (ZMod 2) (Fin 6 → ZMod 2),
      6 - Module.finrank (ZMod 2) V₂ ≤ 2 ∧
      IsDegLe 2 (fun y : V₂ => deg3WallFn y.1)) ∧
    (∀ (V : Submodule (ZMod 2) (Fin 6 → ZMod 2)) (x₀ : Fin 6 → ZMod 2),
      6 - Module.finrank (ZMod 2) V ≤ 1 →
      ¬ IsDegLe 2 (fun y : V => deg3WallFn (y.1 + x₀))) := by
  sorry

/-- Simultaneous cubic affine-erasure lower bound on `𝔽₂^{6t}`: for every `t : ℕ`, the `t` disjoint
copies `z ↦ deg3WallFn (blockProj6 t b z)` cannot all drop to degree `≤ 2` on any affine subspace
of codimension `< 2 * t`. -/
theorem deg3_disjoint_copies_resist_lt_2t_affine_cuts (t : ℕ)
    (V : Submodule (ZMod 2) (Fin (6 * t) → ZMod 2))
    (x₀ : Fin (6 * t) → ZMod 2)
    (hcodim : 6 * t - Module.finrank (ZMod 2) V < 2 * t) :
    ∃ b : Fin t, ¬ IsDegLe 2 (fun y : V => deg3WallFn (blockProj6 t b (y.1 + x₀))) := by
  sorry

/-- General linear output projection on the codimension-`(n - 1)²` block subspace over every field
`K` and every `n ≥ 1`: extracts exact `MM_{⌊√n⌋}` via linear input embeddings and a general linear
output map. -/
theorem general_proj_beats_sandwich_wall_by_sqrt_n (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    let c := Nat.sqrt n
    let V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | ∀ i j : Fin n, i.1 < n - 1 → j.1 < n - 1 → p.1 i j = 0 }
        zero_mem' := fun _ _ _ _ => rfl
        add_mem' := fun hp hq i j hi hj => by
          show (_ : K) + _ = 0; rw [hp i j hi hj, hq i j hi hj, add_zero]
        smul_mem' := fun s _ hp i j hi hj => by
          show s * (_ : K) = 0; rw [hp i j hi hj, mul_zero] }
    (n * n + n * n) - Module.finrank K V = (n - 1) * (n - 1) ∧
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (π : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin c) (Fin c) K),
      (∀ X Y, (ΦA X, ΦB Y) ∈ V) ∧
      (∀ X Y, π (ΦA X * ΦB Y) = X * Y) := by
  sorry

/-- Coupled cross-term `MM_m` extraction on the codimension-`(2 m)²` diagonal graph `{(A, A)}`
over every field `K`. -/
theorem coupled_diagonal_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.1 = p.2 }
        zero_mem' := rfl
        add_mem' := fun h1 h2 => congrArg₂ (· + ·) h1 h2
        smul_mem' := fun s _ h => congrArg (s • ·) h }
    (n * n + n * n) - Module.finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, A₁ X) ∈ W) ∧ (∀ Y, (A₂ Y, A₂ Y) ∈ W) ∧
      (∀ X Y, P * (A₁ X * A₂ Y + A₂ Y * A₁ X) * Q = X * Y) := by
  sorry

/-- Coupled cross-term `MM_m` extraction on the codimension-`(2 m)²` transpose graph `{(A, Aᵀ)}`
over every field `K`. -/
theorem coupled_transpose_extract_half_n (K : Type*) [Field K] (m : ℕ) :
    let n := m + m
    let W : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
      { carrier := { p | p.2 = p.1ᵀ }
        zero_mem' := Matrix.transpose_zero.symm
        add_mem' := fun h1 h2 => by
          change _ + _ = (_ + _)ᵀ; rw [Matrix.transpose_add, ← h1, ← h2]
        smul_mem' := fun s _ h => by
          change s • _ = (s • _)ᵀ; rw [Matrix.transpose_smul, ← h] }
    (n * n + n * n) - Module.finrank K W = n * n ∧
    ∃ (A₁ A₂ : Matrix (Fin m) (Fin m) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K),
      (∀ X, (A₁ X, (A₁ X)ᵀ) ∈ W) ∧ (∀ Y, (A₂ Y, (A₂ Y)ᵀ) ∈ W) ∧
      (∀ X Y, P * (A₁ X * (A₂ Y)ᵀ + A₂ Y * (A₁ X)ᵀ) * Q = X * Y) := by
  sorry

/-- Characterization of coupled cross-term annihilation for linear graphs `{(A, Φ A)}` over every
field `K` for `n ≥ 2`: `A * Φ B + B * Φ A = 0` identically if and only if `Φ = 0`. -/
theorem coupled_graph_annihilation_iff_zero {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) :
    (∀ A B : Matrix (Fin n) (Fin n) K, A * Φ B + B * Φ A = 0) ↔ Φ = 0 := by
  sorry

end MMBeyondHalfRM3
