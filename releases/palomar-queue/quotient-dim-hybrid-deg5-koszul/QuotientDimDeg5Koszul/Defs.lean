module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace QuotientDimDeg5Koszul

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

/-- Binary `n × n` matrix squaring `A ↦ A²` (`f2MM n (A, A)`). -/
def f2MatSq (n : ℕ) (x : Fin (n * n) → Bool) : Fin (n * n) → Bool :=
  f2MM n (fun idx => if h : idx.1 < n * n then x ⟨idx.1, h⟩ else x ⟨idx.1 - n * n, by omega⟩)

/-! ### Row-Major Matrix Flattening & Matrix-Pair Packing -/

/-- Row-major flattening index equivalence `Fin p × Fin q ≃ Fin (p * q)`. -/
def matRectIdxEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv

/-- Row-major flat index `(i, j) ↦ i * q + j`. -/
def matRectIdx {p q : ℕ} (i : Fin p) (j : Fin q) : Fin (p * q) := matRectIdxEquiv p q (i, j)

/-- Row-major flat index for square `n × n` matrices. -/
def matIdx {n : ℕ} (i j : Fin n) : Fin (n * n) := matRectIdx i j

/-- Linear equivalence flattening `Matrix (Fin p) (Fin q) K` to `Fin (p * q) → K` over any field `K`. -/
def matRectFlattenEquivK (K : Type*) [Field K] (p q : ℕ) :
    Matrix (Fin p) (Fin q) K ≃ₗ[K] (Fin (p * q) → K) where
  toFun A idx := let ij := (matRectIdxEquiv p q).symm idx; A ij.1 ij.2
  invFun v i j := v (matRectIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; simp [matRectIdx]
  right_inv v := by funext idx; simp [matRectIdx]

/-- Linear equivalence packing a rectangular matrix pair `(A, B)` over `𝔽₂` into a bit vector. -/
def packMatRectPair (p k q : ℕ) :
    (Matrix (Fin p) (Fin k) (ZMod 2) × Matrix (Fin k) (Fin q) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (p * k + k * q) → ZMod 2) where
  toFun AB idx :=
    if h : idx.1 < p * k then
      matRectFlattenEquivK (ZMod 2) p k AB.1 ⟨idx.1, h⟩
    else
      matRectFlattenEquivK (ZMod 2) k q AB.2 ⟨idx.1 - p * k, by omega⟩
  invFun z :=
    ((matRectFlattenEquivK (ZMod 2) p k).symm (fun i => z (Fin.castAdd (k * q) i)),
     (matRectFlattenEquivK (ZMod 2) k q).symm (fun j => z (Fin.natAdd (p * k) j)))
  map_add' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  map_smul' _ _ := by funext idx; by_cases h : idx.1 < p * k <;> simp [h]
  left_inv AB := by
    apply Prod.ext
    · ext i j
      have hlt : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k := (matRectIdx i j).isLt
      change (if h : (Fin.castAdd (k * q) (matRectIdx i j)).1 < p * k then
        matRectFlattenEquivK (ZMod 2) p k AB.1 ⟨(Fin.castAdd (k * q) (matRectIdx i j)).1, h⟩
        else _) = AB.1 i j
      simp only [hlt, ↓reduceDIte]
      change AB.1 ((matRectIdxEquiv p k).symm (matRectIdxEquiv p k (i, j))).1
          ((matRectIdxEquiv p k).symm (matRectIdxEquiv p k (i, j))).2 = AB.1 i j
      simp
    · ext i j
      have hge : ¬ (p * k + (matRectIdx i j).1 < p * k) := by omega
      change (if h : (Fin.natAdd (p * k) (matRectIdx i j)).1 < p * k then _ else
        matRectFlattenEquivK (ZMod 2) k q AB.2
          ⟨(Fin.natAdd (p * k) (matRectIdx i j)).1 - p * k, by omega⟩) = AB.2 i j
      simp only [Fin.val_natAdd, hge, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
      change AB.2 ((matRectIdxEquiv k q).symm (matRectIdxEquiv k q (i, j))).1
          ((matRectIdxEquiv k q).symm (matRectIdxEquiv k q (i, j))).2 = AB.2 i j
      simp
  right_inv z := by
    funext idx
    by_cases h : idx.1 < p * k
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) p k).apply_symm_apply
        (fun i => z (Fin.castAdd (k * q) i))) ⟨idx.1, h⟩
      rw [h1]; exact congrArg z (Fin.ext rfl)
    · simp only [h, ↓reduceDIte]
      have h1 := congrFun ((matRectFlattenEquivK (ZMod 2) k q).apply_symm_apply
        (fun j => z (Fin.natAdd (p * k) j))) ⟨idx.1 - p * k, by omega⟩
      rw [h1]; exact congrArg z (Fin.ext (by simp; omega))

/-- Linear equivalence packing a square `n × n` matrix pair `(A, B)` over `𝔽₂`. -/
def packMatPair (n : ℕ) :
    (Matrix (Fin n) (Fin n) (ZMod 2) × Matrix (Fin n) (Fin n) (ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (n * n + n * n) → ZMod 2) :=
  packMatRectPair n n n

/-! ### Discrete Boolean Derivatives, Algebraic Degree, Polar Form, Quotient Dimensions, & Weight -/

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

/-- Semantic algebraic degree `≤ d` on every wire of an `MCProgram`. -/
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

/-- Quotient dimension of the wire span of `P` restricted to a subspace `V`, modulo algebraic degree `≤ d`. -/
noncomputable def degQuotDimOn {N m : ℕ} (P : MCProgram N m) (d : ℕ)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (N + m) =>
        Submodule.Quotient.mk (p := degLeSubmodule V d) (fun x : V => P.wireZ2 i x.1)))

/-- Global quotient dimension of the wire span of `P` modulo algebraic degree `≤ d`. -/
noncomputable def degQuotDim {N m : ℕ} (P : MCProgram N m) (d : ℕ) : ℕ :=
  degQuotDimOn P d ⊤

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

/-! ### One-Sided Pure Submodules & Mixed Quotient Dimensions `d_mix` -/

/-- A function `f : V → 𝔽₂` is pure-`B` if it depends only on the second `n × n` matrix `B`. -/
def IsPureB {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (f : V → ZMod 2) : Prop :=
  ∃ h : Matrix (Fin n) (Fin n) (ZMod 2) → ZMod 2,
    ∀ z : V, f z = h ((packMatPair n).symm z.1).2

/-- A function `f : V → 𝔽₂` is pure-`A` if it depends only on the first `n × n` matrix `A`. -/
def IsPureA {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (f : V → ZMod 2) : Prop :=
  ∃ h : Matrix (Fin n) (Fin n) (ZMod 2) → ZMod 2,
    ∀ z : V, f z = h ((packMatPair n).symm z.1).1

/-- Submodule of arbitrary-degree pure-`B` functions on `V`. -/
def pureBSubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsPureB V f }
  zero_mem' := ⟨fun _ => 0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hfeq⟩ ⟨hg, hgeq⟩
    exact ⟨fun B => hf B + hg B, fun z => by simp [Pi.add_apply, hfeq z, hgeq z]⟩
  smul_mem' := by
    rintro c f ⟨hf, hfeq⟩
    exact ⟨fun B => c * hf B, fun z => by simp [Pi.smul_apply, smul_eq_mul, hfeq z]⟩

/-- Submodule of arbitrary-degree pure-`A` functions on `V`. -/
def pureASubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := { f | IsPureA V f }
  zero_mem' := ⟨fun _ => 0, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, hfeq⟩ ⟨hg, hgeq⟩
    exact ⟨fun A => hf A + hg A, fun z => by simp [Pi.add_apply, hfeq z, hgeq z]⟩
  smul_mem' := by
    rintro c f ⟨hf, hfeq⟩
    exact ⟨fun A => c * hf A, fun z => by simp [Pi.smul_apply, smul_eq_mul, hfeq z]⟩

/-- Submodule `Deg_≤2(V) + Pure_B(V)` of functions on `V`. -/
def deg2PureBSubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  degLeSubmodule V 2 ⊔ pureBSubmodule V

/-- Submodule `Deg_≤2(V) + Pure_A(V)` of functions on `V`. -/
def deg2PureASubmodule {n : ℕ} (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) :
    Submodule (ZMod 2) (V → ZMod 2) :=
  degLeSubmodule V 2 ⊔ pureASubmodule V

/-- One-sided mixed cubic span dimension modulo `Deg_≤2(V) + Pure_B(V)`. -/
noncomputable def mixedCubicSpanDimOnB {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (n * n + n * n + m) =>
        Submodule.Quotient.mk (p := deg2PureBSubmodule V) (fun x : V => P.wireZ2 i x.1)))

/-- One-sided mixed cubic span dimension modulo `Deg_≤2(V) + Pure_A(V)`. -/
noncomputable def mixedCubicSpanDimOnA {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (Set.range fun i : Fin (n * n + n * n + m) =>
        Submodule.Quotient.mk (p := deg2PureASubmodule V) (fun x : V => P.wireZ2 i x.1)))

/-- Global one-sided mixed cubic span dimension modulo `Deg_≤2 + Pure_B`. -/
noncomputable def mixedCubicSpanDimB {n m : ℕ} (P : MCProgram (n * n + n * n) m) : ℕ :=
  mixedCubicSpanDimOnB P ⊤

/-- Global one-sided mixed cubic span dimension modulo `Deg_≤2 + Pure_A`. -/
noncomputable def mixedCubicSpanDimA {n m : ℕ} (P : MCProgram (n * n + n * n) m) : ℕ :=
  mixedCubicSpanDimOnA P ⊤

/-- Symmetric one-sided mixed cubic invariant `d_mix P := min(mixedCubicSpanDimB P, mixedCubicSpanDimA P)`. -/
noncomputable def d_mix {n m : ℕ} (P : MCProgram (n * n + n * n) m) : ℕ :=
  min (mixedCubicSpanDimB P) (mixedCubicSpanDimA P)

/-! ### Exterior Alternating 2-Forms, Wedge Products, & Unstructured `(2, 2)` Programs -/

/-- A coordinate-free alternating 2-form on an `𝔽₂`-vector space `E`. -/
structure Alt2FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  bilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt : ∀ x : E, bilin x x = 0

/-- Restriction of a bilinear form `B` to a linear subspace `H ≤ E`. -/
def restrictBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (H : Submodule (ZMod 2) E) :
    H →ₗ[ZMod 2] H →ₗ[ZMod 2] ZMod 2 where
  toFun x := (B x.1).comp H.subtype
  map_add' _ _ := LinearMap.ext fun _ => by change B (_ + _) _ = _; simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ => by change B (_ • _) _ = _; simp [map_smul]

/-- Restriction of an alternating 2-form `ω : Alt2FormOn E` to a linear subspace `H ≤ E`. -/
def Alt2FormOn.restrict {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (H : Submodule (ZMod 2) E) : Alt2FormOn H where
  bilin := restrictBilin ω.bilin H
  alt x := ω.alt x.1

/-- An alternating 2-form on `𝔽₂^N`, represented as a symmetric zero-diagonal `N × N` binary matrix. -/
structure Alt2Form (N : ℕ) : Type where
  mat : Matrix (Fin N) (Fin N) (ZMod 2)
  symm : ∀ i j, mat i j = mat j i
  diag_zero : ∀ i, mat i i = 0

/-- Exterior wedge product `(α ∧ B)(w₁, w₂, w₃)` in `Λ³(E)` over `𝔽₂`. -/
def wedge12Eval {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (α : E →ₗ[ZMod 2] ZMod 2) (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (w₁ w₂ w₃ : E) : ZMod 2 :=
  α w₁ * B w₂ w₃ + α w₂ * B w₁ w₃ + α w₃ * B w₁ w₂

/-- Exterior wedge product `(B₁ ∧ B₂)(v₁, v₂, v₃, v₄)` in `Λ⁴(E)` over `𝔽₂`. -/
def wedge22EvalBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B₁ B₂ : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (v₁ v₂ v₃ v₄ : E) : ZMod 2 :=
  B₁ v₁ v₂ * B₂ v₃ v₄ + B₁ v₁ v₃ * B₂ v₂ v₄ + B₁ v₁ v₄ * B₂ v₂ v₃ +
  B₁ v₃ v₄ * B₂ v₁ v₂ + B₁ v₂ v₄ * B₂ v₁ v₃ + B₁ v₂ v₃ * B₂ v₁ v₄

/-- Coordinate alternating 4-form `(ω₁ ∧ ω₂)_{a, b, c, d}` in `Λ⁴(𝔽₂^N)`. -/
def wedge22Eval {N : ℕ} (ω₁ ω₂ : Alt2Form N) (a b c d : Fin N) : ZMod 2 :=
  ω₁.mat a b * ω₂.mat c d + ω₁.mat a c * ω₂.mat b d + ω₁.mat a d * ω₂.mat b c +
  ω₁.mat c d * ω₂.mat a b + ω₁.mat b d * ω₂.mat a c + ω₁.mat b c * ω₂.mat a d

/-- Exact two-branch semantic circuit class: every gate `g < m` of `P : MCProgram N m` has an
equivalent factorization `u * v` through earlier wires `< N + g` where either (1) wire `g` and
both operands `u, v` have semantic degree `≤ 3`, or (2) both operands `u, v` are quadratic
(`IsDegLe 2`) with unrestricted symplectic rank. -/
def IsDeg3OrUnstructured22Program {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) ∧
        IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))

section
open Classical
/-- Exact number of gate wires of `P : MCProgram N m` exceeding algebraic degree `3`. -/
noncomputable def deg4GateCount {N m : ℕ} (P : MCProgram N m) : ℕ :=
  (Finset.univ.filter fun g : Fin m => ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩)).card
end

/-- Canonical symplectic bent quadratic `∑_{i < r} u_{2i} · u_{2i+1}` on `𝔽₂^{2r}`. -/
def sympQuad (r : ℕ) (u : Fin (2 * r) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin r, u ⟨2 * i.val, by omega⟩ * u ⟨2 * i.val + 1, by omega⟩

/-! ### Front A: Zero-Cut, Quotient-Dimension Degree-4 Predicates, & Rim Wall 36A -/

/-- Every gate `g < m` of `P` whose wire is globally `IsDegLe 3` has an equivalent factorization
`u * v` through earlier wires `< N + g` with both `u, v` globally `IsDegLe 3`. -/
def IsDeg3ClosedOnGoodGates {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
      IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)

/-- Subspace-relativized two-branch circuit predicate `IsDeg3OrUnstructured22ProgramOn P V₀`. -/
def IsDeg3OrUnstructured22ProgramOn {N m : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : V₀,
        P.wireZ2 ⟨N + g, by omega⟩ x.1 =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V₀ => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V₀ => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 2 (fun x : V₀ => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 2 (fun x : V₀ => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)))

/-- Quadratic-shifted quartic quotient predicate on `V₀`: every heavy gate that lies in the span of
strictly earlier heavy gates modulo `RM(3)` differs from that combination by `IsDegLe 2`. -/
def IsQuadShiftedQuarticQuotientOn {N m : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) : Prop :=
  ∀ (g : Fin m) (c : Fin m → ZMod 2),
    ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1) →
    (∀ b : Fin m, c b ≠ 0 → b < g ∧ ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + b.1, by omega⟩ x.1)) →
    IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1 +
      ∑ b : Fin m, c b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1) →
    IsDegLe 2 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1 +
      ∑ b : Fin m, c b * P.wireZ2 ⟨N + b.1, by omega⟩ x.1)

/-- Explicit `t₄ = 1` cubic-difference witness `cubicDiffWall r` on `4r + 2` variables:
`δ_r(u, v, l₁, l₂) = sympQuad r u * l₂ + sympQuad r v * l₁`. -/
def cubicDiffWall (r : ℕ) (x : Fin (4 * r + 2) → ZMod 2) : ZMod 2 :=
  sympQuad r (fun j => x ⟨j.1, by omega⟩) * x ⟨4 * r + 1, by omega⟩ +
  sympQuad r (fun j => x ⟨2 * r + j.1, by omega⟩) * x ⟨4 * r, by omega⟩

/-! ### Front B: Relativized Gate Counts, `Pure_B`/`Pure_A` + `(1, 3)+`, & Hybrid `(2, 2) + (1, 3)+` -/

open Classical in
/-- Number of gates of `P` failing `IsDegLe 3` on a subspace `V₀ ≤ 𝔽₂^N`. -/
noncomputable def deg4GateCountOn {N m : ℕ} (P : MCProgram N m)
    (V₀ : Submodule (ZMod 2) (Fin N → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun g : Fin m => ¬ IsDegLe 3 (fun x : V₀ => P.wireZ2 ⟨N + g.1, by omega⟩ x.1)).card

/-- Unified `B`-side gate class combining arbitrary-degree pure-`B`, `Aff · Pure_B`, deg-3 closed
gates, and unbounded-degree `(1, 3)+` affine-stepped gates on `V`. -/
def IsDeg3OrPureBOrAffineSteppedOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureB V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ u v : V → ZMod 2,
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureB V v) ∨
    (∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 1 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
        IsDegLe 1 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))))

/-- Global `B`-side unified class `IsDeg3OrPureBOrAffineStepped`. -/
def IsDeg3OrPureBOrAffineStepped {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureBOrAffineSteppedOn P ⊤

/-- Symmetric `A`-side unified gate class combining `Pure_A`, `Aff · Pure_A`, deg-3 closed gates,
and unbounded-degree `(1, 3)+` affine-stepped gates on `V`. -/
def IsDeg3OrPureAOrAffineSteppedOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureA V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ u v : V → ZMod 2,
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureA V v) ∨
    (∃ L₁ L₂ : MCAffine (n * n + n * n + g.1),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      ((IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
        IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∨
       (IsDegLe 1 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∨
        IsDegLe 1 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))))

/-- Global `A`-side unified class `IsDeg3OrPureAOrAffineStepped`. -/
def IsDeg3OrPureAOrAffineStepped {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureAOrAffineSteppedOn P ⊤

/-- Hybrid gate class permitting arbitrary interleaving of (1) deg-3 closed gates, (2) arbitrary-rank
`(2, 2)` deg-4 gates, and (3) `(1, 3)+` affine-stepped gates (subject to per-gate semantic restrictions). -/
def IsHybrid22AndAffineSteppedProgram {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ∃ L₁ L₂ : MCAffine (N + g),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) ∧
        IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
        IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))

open Classical in
/-- Count of genuine unstructured `(2, 2)` degree-4 gates in a hybrid program: gates that exceed
degree 3 and do not possess an affine-stepped factorization. -/
noncomputable def deg22GateCount {N m : ℕ} (P : MCProgram N m) : ℕ :=
  (Finset.univ.filter fun g : Fin m =>
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) ∧
    ¬ ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (IsDegLe 1 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       IsDegLe 1 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))).card

/-! ### Front C: Alternating 3-Forms, `Λ² ∧ Λ³ → Λ⁵` Wedge Operator, & 5-Form Syzygies -/

/-- Alternating trilinear 3-form on an `𝔽₂`-vector space `E`. -/
structure Alt3FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  trilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt12 : ∀ x z, trilin x x z = 0
  alt23 : ∀ x y, trilin x y y = 0

/-- Exterior wedge product `α ∧ ω ∈ Λ³(E)` of a 1-form `α : E →ₗ ZMod 2` and a 2-form `ω : Alt2FormOn E`. -/
def wedge12ToAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (α : E →ₗ[ZMod 2] ZMod 2) (ω : Alt2FormOn E) : Alt3FormOn E where
  trilin :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z => wedge12Eval α ω.bilin x y z
              map_add' := fun _ _ => by unfold wedge12Eval; simp only [map_add]; ring
              map_smul' := fun _ _ => by unfold wedge12Eval; simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun y₁ y₂ => LinearMap.ext fun z => by
            change wedge12Eval α ω.bilin x (y₁ + y₂) z = wedge12Eval α ω.bilin x y₁ z + wedge12Eval α ω.bilin x y₂ z
            unfold wedge12Eval; simp only [map_add, LinearMap.add_apply]; ring
          map_smul' := fun c y => LinearMap.ext fun z => by
            change wedge12Eval α ω.bilin x (c • y) z = c * wedge12Eval α ω.bilin x y z
            unfold wedge12Eval; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => LinearMap.ext fun z => by
        change wedge12Eval α ω.bilin (x₁ + x₂) y z = wedge12Eval α ω.bilin x₁ y z + wedge12Eval α ω.bilin x₂ y z
        unfold wedge12Eval; simp only [map_add, LinearMap.add_apply]; ring
      map_smul' := fun c x => LinearMap.ext fun y => LinearMap.ext fun z => by
        change wedge12Eval α ω.bilin (c • x) y z = c * wedge12Eval α ω.bilin x y z
        unfold wedge12Eval; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring }
  alt12 := fun x z => by
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide
    change α x * ω.bilin x z + α x * ω.bilin x z + α z * ω.bilin x x = 0
    rw [ω.alt x, mul_zero, add_zero, hz]
  alt23 := fun x y => by
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide
    change α x * ω.bilin y y + α y * ω.bilin x y + α y * ω.bilin x y = 0
    rw [ω.alt y, mul_zero, zero_add, hz]

/-- Coordinate-free `Λ² ∧ Λ³ → Λ⁵` wedge evaluation (the 10-term `C(5, 2)` alternating sum over `𝔽₂`). -/
def wedge23EvalBilin {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (T : E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (v₁ v₂ v₃ v₄ v₅ : E) : ZMod 2 :=
  B v₁ v₂ * T v₃ v₄ v₅ + B v₁ v₃ * T v₂ v₄ v₅ + B v₁ v₄ * T v₂ v₃ v₅ + B v₁ v₅ * T v₂ v₃ v₄ +
  B v₂ v₃ * T v₁ v₄ v₅ + B v₂ v₄ * T v₁ v₃ v₅ + B v₂ v₅ * T v₁ v₃ v₄ +
  B v₃ v₄ * T v₁ v₂ v₅ + B v₃ v₅ * T v₁ v₂ v₄ + B v₄ v₅ * T v₁ v₂ v₃

/-- Coordinate-free 5-form syzygy `∑_i ω_i ∧ τ_i = 0` in `Λ⁵(E)`. -/
def IsFiveFormSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) (τ : Fin s → Alt3FormOn E) : Prop :=
  ∀ v₁ v₂ v₃ v₄ v₅ : E, ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (τ i).trilin v₁ v₂ v₃ v₄ v₅ = 0

/-- Coordinate-free degree-5 Koszul-trivial syzygy `τ_i = ∑_j α_{ij} ∧ ω_j` with `α_{ij} = α_{ji} ∈ E*`. -/
def IsFiveFormKoszulOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) (τ : Fin s → Alt3FormOn E) : Prop :=
  ∃ A : Fin s → Fin s → (E →ₗ[ZMod 2] ZMod 2),
    (∀ i j, A i j = A j i) ∧
    ∀ i, (τ i).trilin = ∑ j : Fin s, (wedge12ToAlt3 (A i j) (ω j)).trilin

/-- The `𝔽₂`-submodule of all alternating 3-form 5-form syzygies `(τ₁, …, τ_s)` for `ω : Fin s → Alt2FormOn E`. -/
def fiveFormSyzygySubmodule {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) :
    Submodule (ZMod 2) (Fin s → E →ₗ[ZMod 2] E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) where
  carrier := { T | (∀ i x z, T i x x z = 0) ∧ (∀ i x y, T i x y y = 0) ∧
    ∀ v₁ v₂ v₃ v₄ v₅ : E, ∑ i : Fin s, wedge23EvalBilin (ω i).bilin (T i) v₁ v₂ v₃ v₄ v₅ = 0 }
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by simp [wedge23EvalBilin]⟩
  add_mem' := fun {a b} ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ =>
    ⟨fun i x z => by simp [ha1 i x z, hb1 i x z],
     fun i x y => by simp [ha2 i x y, hb2 i x y],
     fun v₁ v₂ v₃ v₄ v₅ => by
      have h1 : ∀ i, wedge23EvalBilin (ω i).bilin ((a + b) i) v₁ v₂ v₃ v₄ v₅ =
          wedge23EvalBilin (ω i).bilin (a i) v₁ v₂ v₃ v₄ v₅ + wedge23EvalBilin (ω i).bilin (b i) v₁ v₂ v₃ v₄ v₅ := fun i => by
        unfold wedge23EvalBilin; simp only [Pi.add_apply, LinearMap.add_apply]; ring
      simp_rw [h1]; rw [Finset.sum_add_distrib, ha3, hb3, add_zero]⟩
  smul_mem' := fun c {a} ⟨ha1, ha2, ha3⟩ =>
    ⟨fun i x z => by simp [ha1 i x z],
     fun i x y => by simp [ha2 i x y],
     fun v₁ v₂ v₃ v₄ v₅ => by
      have h1 : ∀ i, wedge23EvalBilin (ω i).bilin ((c • a) i) v₁ v₂ v₃ v₄ v₅ =
          c * wedge23EvalBilin (ω i).bilin (a i) v₁ v₂ v₃ v₄ v₅ := fun i => by
        unfold wedge23EvalBilin; simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul]; ring
      simp_rw [h1]; rw [← Finset.mul_sum, ha3, mul_zero]⟩

end QuotientDimDeg5Koszul
