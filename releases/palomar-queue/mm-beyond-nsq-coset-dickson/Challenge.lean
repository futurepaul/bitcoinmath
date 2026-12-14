module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MMBeyondNSq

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

/-- Sign character `(-1)^x ∈ {+1, -1} ⊂ ℤ` on `𝔽₂ = ZMod 2`. -/
def z2Sign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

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

/-! ### Discrete Boolean Derivatives, Algebraic Degree, Polar Form, & Quotient Dimensions -/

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

/-- Global cubic-or-higher wire span dimension modulo degree `≤ 2`. -/
noncomputable abbrev cubicSpanDim {N m : ℕ} (P : MCProgram N m) : ℕ := degQuotDim P 2

/-- Hamming weight of a Boolean function `f : E → ZMod 2`. -/
def wtZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun x : E => f x = 1)).card

/-- Integer Walsh sum `∑ x, (-1)^{f x}` of a Boolean function `f : E → ZMod 2`. -/
def walshZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℤ :=
  ∑ x : E, z2Sign (f x)

/-! ### Front A: One-Sided Pure Submodules, Mixed Quotient Dimensions `d_mix`, & One-Sided Preprocessing -/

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

/-- One-sided arbitrary-degree `Pure_B` preprocessing + `Aff · Pure_B` + deg-`≤ 3` circuit class on `V`. -/
def IsDeg3OrPureBPrepOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureB V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ (u v : V → ZMod 2),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureB V v) ∨
    (∃ (L₁ L₂ : MCAffine (n * n + n * n + g.1)),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))

/-- Symmetric one-sided arbitrary-degree `Pure_A` preprocessing + `Aff · Pure_A` + deg-`≤ 3` class on `V`. -/
def IsDeg3OrPureAPrepOn {n m : ℕ} (P : MCProgram (n * n + n * n) m)
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) : Prop :=
  ∀ g : Fin m,
    IsPureA V (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∨
    (∃ (u v : V → ZMod 2),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 = u x * v x) ∧
      IsDegLe 1 u ∧ IsPureA V v) ∨
    (∃ (L₁ L₂ : MCAffine (n * n + n * n + g.1)),
      (∀ x : V, P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1 =
        (boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) *
        (boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
          boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1)) ∧
      IsDegLe 3 (fun x : V => P.wireZ2 ⟨n * n + n * n + g.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₁.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1) ∧
      IsDegLe 3 (fun x : V => boolToZ2 L₂.const + ∑ j : Fin (n * n + n * n + g.1),
        boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x.1))

/-- Global one-sided arbitrary-degree `Pure_B` preprocessing + deg-`≤ 3` circuit class. -/
abbrev IsDeg3OrPureBPrep {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureBPrepOn P ⊤

/-- Global one-sided arbitrary-degree `Pure_A` preprocessing + deg-`≤ 3` circuit class. -/
abbrev IsDeg3OrPureAPrep {n m : ℕ} (P : MCProgram (n * n + n * n) m) : Prop :=
  IsDeg3OrPureAPrepOn P ⊤

/-! ### Front B2: Radical-Free Symplectic Half-Rank, Tight Degree-4 Circuits, & Wall 30E Function -/

/-- Quadratic function of symplectic half-rank `≤ r`: `IsDegLe 2 f` and its alternating bilinear
polar form has rank `≤ 2 * r`. -/
def HasSympHalfRankLe {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (r : ℕ) (f : E → ZMod 2) : Prop :=
  IsDegLe 2 f ∧ ∃ B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2,
    (∀ x y, B x y = polarForm f x y) ∧ Module.finrank (ZMod 2) (LinearMap.range B) ≤ 2 * r

/-- Radical-free quadratic predicate: the linear part vanishes on the symplectic radical `ker B_f`
(so `f(x) = f(0)` whenever `polarForm f x y = 0` for all `y`). -/
def IsRadicalFree {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (f : E → ZMod 2) : Prop :=
  ∀ x : E, (∀ y : E, polarForm f x y = 0) → f x = f 0

/-- Tight symplectic half-rank `≤ r` (`r ≥ 1`): either symplectic half-rank `≤ r - 1` (any linear
part allowed), OR symplectic half-rank `≤ r` and radical-free (covering both Arf-0 and Arf-1
radical-free quadratics). -/
def HasTightSympHalfRankLe {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (r : ℕ) (f : E → ZMod 2) : Prop :=
  (1 ≤ r ∧ HasSympHalfRankLe (r - 1) f) ∨ (HasSympHalfRankLe r f ∧ IsRadicalFree f)

/-- Tight rank-bounded above degree `3`: every gate wire exceeding degree `3` has an equivalent
factorization through earlier wires `< N + g` where at least one factor satisfies
`HasTightSympHalfRankLe r`. -/
def IsTightRankBoundedAbove3 {N m : ℕ} (r : ℕ) (P : MCProgram N m) : Prop :=
  ∀ (g : ℕ) (hg : g < m),
    ¬ IsDegLe 3 (P.wireZ2 ⟨N + g, by omega⟩) →
    ∃ (L₁ L₂ : MCAffine (N + g)),
      (∀ x : Fin N → ZMod 2,
        P.wireZ2 ⟨N + g, by omega⟩ x =
          (boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
          (boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      (HasTightSympHalfRankLe r
          (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∨
       HasTightSympHalfRankLe r
          (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x))

/-- Canonical degree-4 quarter-weight wall function `f_k((a, b), (c, d)) = (a · b)(c · d)` on `𝔽₂^{4k}`. -/
def deg4WallFn (k : ℕ) :
    ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2)) → ZMod 2 :=
  fun p => dotProduct p.1.1 p.1.2 * dotProduct p.2.1 p.2.2

/-! ### Headline Challenge Theorems (31 Theorems) -/

/-! #### Section 1 — Coset Dickson Cross-Polar Rank Theorem & Coupled Splits -/

/-- Coset Dickson cross-polar rank theorem: on any product `E₁ × E₂` of finite-dimensional
`𝔽₂`-spaces, every quarter-weight function `F(x, y) = G(x, y) + H(y)` with `IsDegLe 2 G` and
arbitrary-degree `H : E₂ → 𝔽₂` has cross-polar `𝔽₂` bilinear rank `≤ 2` with zero cuts. -/
theorem coset_dickson_cross_polar_rank_le_two
    {E₁ E₂ : Type*} [AddCommGroup E₁] [Module (ZMod 2) E₁] [FiniteDimensional (ZMod 2) E₁] [Fintype E₁]
    [AddCommGroup E₂] [Module (ZMod 2) E₂] [FiniteDimensional (ZMod 2) E₂] [Fintype E₂]
    {F G : E₁ × E₂ → ZMod 2} {H : E₂ → ZMod 2}
    (hG : IsDegLe 2 G)
    (hF : ∀ x y, F (x, y) = G (x, y) + H y)
    (hwt : 4 * wtZ2 F ≤ Fintype.card (E₁ × E₂)) :
    ∃ (u : Fin 2 → E₁ → ZMod 2) (v : Fin 2 → E₂ → ZMod 2),
      ∀ x y, polarForm F (x, 0) (0, y) = ∑ r : Fin 2, u r x * v r y := by
  sorry

/-- Coupled `B`-anchored Coset Dickson theorem: on any subspace `V ≤ 𝔽₂^{2n²}` with any
`B`-anchored coupled split `p₁(A) = (A, 0)`, `p₂(B) = (Λ B, B)`, every quarter-weight function in
`Deg_≤2(V) + Pure_B(V)` has cross-polar separable rank `≤ 2` on `V_A × V_B` with zero cuts. -/
theorem coset_dickson_coupled_B {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : Module.finrank (ZMod 2) V_A + Module.finrank (ZMod 2) V_B = Module.finrank (ZMod 2) V)
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureBSubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A → ZMod 2) (v : Fin 2 → V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm f ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B := by
  sorry

/-- Coupled `A`-anchored Coset Dickson theorem: symmetric counterpart for `Deg_≤2(V) + Pure_A(V)`
under any `A`-anchored coupled split `p₁(A) = (A, Λ' A)`, `p₂(B) = (0, B)`. -/
theorem coset_dickson_coupled_A {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)) [Fintype V]
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hsum : Module.finrank (ZMod 2) V_A' + Module.finrank (ZMod 2) V_B' = Module.finrank (ZMod 2) V)
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {f : V → ZMod 2}
    (hf_mem : f ∈ degLeSubmodule V 2 ⊔ pureASubmodule V)
    (hwt : 4 * wtZ2 f ≤ Fintype.card V) :
    ∃ (u : Fin 2 → V_A' → ZMod 2) (v : Fin 2 → V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm f ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ =
        ∑ r : Fin 2, u r A * v r B := by
  sorry

/-- Any arbitrary-degree pure-`B` function on `V` has identically zero `B`-anchored coupled
cross-polar form for every coupling map `Λ`. -/
theorem pureB_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureB V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, 0) ∈ V) (hB : packMatPair n (Λ B₂, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, 0), hA⟩ ⟨packMatPair n (Λ B₂, B₂), hB⟩ = 0 := by
  sorry

/-- Any arbitrary-degree pure-`A` function on `V` has identically zero `A`-anchored coupled
cross-polar form for every coupling map `Λ'`. -/
theorem pureA_cross_polar_zero {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    {f : V → ZMod 2} (hf : IsPureA V f)
    {A₁ B₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hA : packMatPair n (A₁, Λ' A₁) ∈ V) (hB : packMatPair n (0, B₂) ∈ V) :
    polarForm f ⟨packMatPair n (A₁, Λ' A₁), hA⟩ ⟨packMatPair n (0, B₂), hB⟩ = 0 := by
  sorry

/-- Any single `Aff(A, B) · Pure_B(B)` gate (arbitrary-degree `Pure_B`) has `B`-anchored coupled
cross-polar separable rank `≤ 1` with zero cuts for every coupling map `Λ`. -/
theorem aff_mul_pureB_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A V_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA : ∀ A ∈ V_A, packMatPair n (A, 0) ∈ V)
    (hVB : ∀ B ∈ V_B, packMatPair n (Λ B, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureB V v) :
    ∃ (G : V_A → ZMod 2) (H : V_B → ZMod 2),
      ∀ (A : V_A) (B : V_B),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, 0), hVA A.1 A.2⟩
          ⟨packMatPair n (Λ B.1, B.1), hVB B.1 B.2⟩ = G A * H B := by
  sorry

/-- Symmetric `A`-anchored single `Aff(A, B) · Pure_A(A)` gate cross-polar rank `≤ 1` bound. -/
theorem aff_mul_pureA_cross_polar_rank_le_one {n : ℕ}
    (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2))
    (V_A' V_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
    (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2))
    (hVA' : ∀ A ∈ V_A', packMatPair n (A, Λ' A) ∈ V)
    (hVB' : ∀ B ∈ V_B', packMatPair n (0, B) ∈ V)
    {u v : V → ZMod 2} (hu : IsDegLe 1 u) (hv : IsPureA V v) :
    ∃ (G : V_A' → ZMod 2) (H : V_B' → ZMod 2),
      ∀ (A : V_A') (B : V_B'),
        polarForm (fun z => u z * v z)
          ⟨packMatPair n (A.1, Λ' A.1), hVA' A.1 A.2⟩
          ⟨packMatPair n (0, B.1), hVB' B.1 B.2⟩ = G A * H B := by
  sorry

/-! #### Section 2 — Front A: One-Sided Arbitrary-Degree Preprocessing, `d_mix`, & `≥ n²` Separation -/

/-- `B`-anchored Coset Dickson peeling for `IsDeg3OrPureBPrepOn`: cuts at most
`mixedCubicSpanDimOnB P V` dimensions so every wire's `B`-anchored coupled cross-polar form lies
in a single `3150 * m`-dimensional separable span. -/
theorem deg3_pureB_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnB P V = k →
      IsDeg3OrPureBPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A W_B : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          Module.finrank (ZMod 2) W_A + Module.finrank (ZMod 2) W_B = Module.finrank (ZMod 2) W →
          (hWA : ∀ A ∈ W_A, packMatPair n (A, 0) ∈ W) →
          (hWB : ∀ B ∈ W_B, packMatPair n (Λ B, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A → ZMod 2) (H : Fin (3150 * m) → W_B → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A) (B : W_B),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, 0), hWA A.1 A.2⟩
                  ⟨packMatPair n (Λ B.1, B.1), hWB B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  sorry

/-- Symmetric `A`-anchored Coset Dickson peeling for `IsDeg3OrPureAPrepOn`. -/
theorem deg3_pureA_coset_dickson_peeling {n m : ℕ} (P : MCProgram (n * n + n * n) m) :
    ∀ (k : ℕ) (V : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)),
      mixedCubicSpanDimOnA P V = k →
      IsDeg3OrPureAPrepOn P V →
      ∃ (W : Submodule (ZMod 2) (Fin (n * n + n * n) → ZMod 2)), W ≤ V ∧
        Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) W ≤ k ∧
        ∀ (W_A' W_B' : Submodule (ZMod 2) (Matrix (Fin n) (Fin n) (ZMod 2)))
          (Λ' : Matrix (Fin n) (Fin n) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin n) (Fin n) (ZMod 2)),
          Module.finrank (ZMod 2) W_A' + Module.finrank (ZMod 2) W_B' = Module.finrank (ZMod 2) W →
          (hWA' : ∀ A ∈ W_A', packMatPair n (A, Λ' A) ∈ W) →
          (hWB' : ∀ B ∈ W_B', packMatPair n (0, B) ∈ W) →
          ∃ (G : Fin (3150 * m) → W_A' → ZMod 2) (H : Fin (3150 * m) → W_B' → ZMod 2),
            ∀ w : Fin (n * n + n * n + m), ∃ coeff : Fin (3150 * m) → ZMod 2,
              ∀ (A : W_A') (B : W_B'),
                polarForm (fun z : W => P.wireZ2 w z.1)
                  ⟨packMatPair n (A.1, Λ' A.1), hWA' A.1 A.2⟩
                  ⟨packMatPair n (0, B.1), hWB' B.1 B.2⟩ =
                ∑ r : Fin (3150 * m), coeff r * (G r A * H r B) := by
  sorry

/-- One-sided arbitrary-degree `Pure_B` preprocessing + `Aff · Pure_B` + deg-`≤ 3` `MM_n` bound. -/
theorem track30_pureB_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureBPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimB C.program)) ≤ 3150 * C.mcSize := by
  sorry

/-- Symmetric one-sided arbitrary-degree `Pure_A` preprocessing + `Aff · Pure_A` + deg-`≤ 3` `MM_n` bound. -/
theorem track30_pureA_prep_mc_f2mm {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hprep : IsDeg3OrPureAPrep C.program) :
    f2MMTensorRank (n - Nat.sqrt (mixedCubicSpanDimA C.program)) ≤ 3150 * C.mcSize := by
  sorry

/-- Sharpened arbitrary-depth degree-`≤ 3` `MM_n` bound via `d_mix ≤ cubicSpanDim`. -/
theorem track30_deg3_mc_f2mm_d_mix {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n - Nat.sqrt (d_mix C.program)) ≤ 3150 * C.mcSize := by
  sorry

/-- Explicit `≥ n²` separation between `cubicSpanDim` and `d_mix`: for every `n ≥ 2`, there exists
a degree-`≤ 3` `MCCircuit` computing `f2MM n` with `n² ≤ cubicSpanDim` (collapsing
`n - Nat.sqrt cubicSpanDim` to `0`) while `d_mix = 0` and `f2MMTensorRank n ≤ 3150 * C.mcSize`. -/
theorem track30_pureB_separation_exceeds_nsq {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : MCCircuit (n * n + n * n) (n * n),
      C.computes (f2MM n) ∧
      IsDegLeProgram 3 C.program ∧
      n * n ≤ cubicSpanDim C.program ∧
      n - Nat.sqrt (cubicSpanDim C.program) = 0 ∧
      d_mix C.program = 0 ∧
      f2MMTensorRank n ≤ 3150 * C.mcSize := by
  sorry

/-! #### Section 3 — Front A Exact Rim Walls (`30A`, `30B`, `30C`) -/

/-- Wall 30A (Part 1): coupling asymmetry on pure-`A` cubic `a₀(a₁ a₂ + a₂ a₃)` at `Λ = I` on
`𝔽₂^4 × 𝔽₂^4`: satisfies quarter-weight yet has coupled cross-polar separable rank `≥ 6`. -/
theorem wall30A_coupling_asymmetry_pureA :
    let fA : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => p.1 0 * (p.1 1 * p.1 2 + p.1 2 * p.1 3)
    4 * wtZ2 fA ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fA (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 6 ≤ R := by
  sorry

/-- Wall 30A (Part 2): coupling asymmetry on mixed `(2, 1)` cubic `(a₀ a₁ + a₂ a₃) b₀` at `Λ = I`
on `𝔽₂^4 × 𝔽₂^4`: satisfies quarter-weight yet has coupled cross-polar separable rank `≥ 4`. -/
theorem wall30A_coupling_asymmetry_quadA_linB :
    let fql : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 * p.1 1 + p.1 2 * p.1 3) * p.2 0
    4 * wtZ2 fql ≤ Fintype.card ((Fin 4 → ZMod 2) × (Fin 4 → ZMod 2)) ∧
    ∀ {R : ℕ} (G H : Fin R → (Fin 4 → ZMod 2) → ZMod 2),
      (∀ a b, polarForm fql (a, 0) (b, b) = ∑ r : Fin R, G r a * H r b) → 4 ≤ R := by
  sorry

/-- Wall 30B: quarter-weight `(a₀ + b₀) ∑_{i=1}^k a_i b_i` vanishes on 1 coupled hyperplane
`a₀ + b₀ = 0`, yet every single uncoupled `A`- or `B`-hyperplane leaves cross-polar rank `≥ k - 1`. -/
theorem wall30B_product_subspace_uncoupled_cut (k : ℕ) :
    let g_k : (Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => (p.1 0 + p.2 0) * dotProduct (fun i : Fin k => p.1 i.succ) (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 g_k ≤ Fintype.card ((Fin (k + 1) → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∀ a b, a 0 + b 0 = 0 → g_k (a, b) = 0) ∧
    (∀ (L_A : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → LinearMap.ker L_A → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ (a : LinearMap.ker L_A) (b : Fin (k + 1) → ZMod 2),
        polarForm g_k (a.1, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) ∧
    (∀ (L_B : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2) {R : ℕ}
      (G : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2) (H : Fin R → LinearMap.ker L_B → ZMod 2),
      (∀ (a : Fin (k + 1) → ZMod 2) (b : LinearMap.ker L_B),
        polarForm g_k (a, 0) (0, b.1) = ∑ r : Fin R, G r a * H r b) → k - 1 ≤ R) := by
  sorry

/-- Wall 30C: quarter-weight `b₀ ∑_{i=1}^k a_i b_i ∈ Span(Aff_A · Quad_B)` has exact cross-polar
separable rank `k` (`≤ k` and `≥ k`). -/
theorem wall30C_linear_span_trap_affA_quadB (k : ℕ) :
    let h_k : (Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2) → ZMod 2 :=
      fun p => p.2 0 * dotProduct p.1 (fun i : Fin k => p.2 i.succ)
    (4 * wtZ2 h_k ≤ Fintype.card ((Fin k → ZMod 2) × (Fin (k + 1) → ZMod 2))) ∧
    (∃ (G : Fin k → (Fin k → ZMod 2) → ZMod 2) (H : Fin k → (Fin (k + 1) → ZMod 2) → ZMod 2),
      ∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin k, G r a * H r b) ∧
    (∀ {R : ℕ} (G : Fin R → (Fin k → ZMod 2) → ZMod 2) (H : Fin R → (Fin (k + 1) → ZMod 2) → ZMod 2),
      (∀ a b, polarForm h_k (a, 0) (0, b) = ∑ r : Fin R, G r a * H r b) → k ≤ R) := by
  sorry

/-! #### Section 4 — Front B1: Asymmetric `(h_A, h_B)`, Wall `30D`, Diagonal Compression (`5/4 n²` & `7/6 n²`), & `f2MatSq` -/

/-- Sharp asymmetric rectangular matrix-multiplication extraction over every field `K`. -/
theorem asymmetric_rect_extraction_sharp {K : Type*} [Field K] {n p k q w : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hk_pos : 1 ≤ k) (hk_le_w : k ≤ w) (hw_le_n : w ≤ n) (hp_le_n : p ≤ n) (hq_le_n : q ≤ n)
    (hA_codim : n * n - Module.finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - p + 1) * (n - w + 1))
    (hB_codim : n * n - Module.finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) <
      (n - q + 1) * (w - k + 1)) :
    ∃ (ΦA : Matrix (Fin p) (Fin k) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin k) (Fin q) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin p) (Fin n) K)
      (Q : Matrix (Fin n) (Fin q) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  sorry

/-- Sharp asymmetric square extraction over every field `K`: extracts `MM_c` whenever
`⌊h_A / D⌋ + ⌊h_B / D⌋ < D` (`D = n - c + 1`). -/
theorem asymmetric_square_extraction_sharp {K : Type*} [Field K] {n c : ℕ}
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hc_le : c ≤ n)
    (hfloor :
      (n * n - Module.finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) +
      (n * n - Module.finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)))) /
        (n - c + 1) < n - c + 1) :
    ∃ (ΦA : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  sorry

/-- Asymmetric `c = 1` extraction up to total codimension `h_A + h_B = n² + n - 2 > n²` (`n ≥ 3`). -/
theorem asymmetric_square_exceeds_nsq_at_c1 {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (V : Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K))
    (hA_lt : n * n - Module.finrank K (V.comap (LinearMap.inl K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n)
    (hB_lt : n * n - Module.finrank K (V.map (LinearMap.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K))) < n * n) :
    ∃ (ΦA : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (ΦB : Matrix (Fin 1) (Fin 1) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (Λ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin 1) (Fin n) K)
      (Q : Matrix (Fin n) (Fin 1) K),
      (∀ X Y, (ΦA X + Λ (ΦB Y), ΦB Y) ∈ V) ∧
      (∀ X Y, P * (ΦA X * ΦB Y) * Q = X * Y) := by
  sorry

/-- Wall 30D (Part 1 — balanced product annihilation): over every field `K` and every `r ≤ n`,
there exist `V_A, V_B ≤ Mat_n(K)` of exact codimensions `(n - r) n` and `r n` (total `n²`,
100% balanced at `n = 2 m, r = m`) satisfying `A * B = 0` identically. -/
theorem wall30D_balanced_product_annihilation (K : Type*) [Field K] {n r : ℕ} (hr : r ≤ n) :
    ∃ (V_A V_B : Submodule K (Matrix (Fin n) (Fin n) K)),
      n * n - Module.finrank K V_A = (n - r) * n ∧
      n * n - Module.finrank K V_B = r * n ∧
      (n * n + n * n) - Module.finrank K (V_A.prod V_B) = n * n ∧
      ∀ A ∈ V_A, ∀ B ∈ V_B, A * B = 0 := by
  sorry

/-- Direct block-orthogonal diagonal compression (`7/6 n²`, all fields `K`): extracts exact
`MM_{n / 2 - Nat.sqrt (3 * h₀ / 2)}` from the anticommutator on any `U ≤ Mat_n(K)` of codim `≤ h₀`
(strictly positive iff `3 * h₀ < 2 * (n / 2)^2`). -/
theorem coupled_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - Module.finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt (3 * h₀ / 2)
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) := by
  sorry

/-- Sharp off-diagonal diagonal compression (`5/4 n²`, all fields `K`): extracts exact
`MM_{n / 2 - Nat.sqrt h₀}` from the anticommutator on any `U ≤ Mat_n(K)` of codim `≤ h₀`
(strictly positive iff `h₀ < (n / 2)^2`). -/
theorem offdiag_diagonal_extraction_beyond_nsq {K : Type*} [Field K] {n h₀ : ℕ}
    (U : Submodule K (Matrix (Fin n) (Fin n) K))
    (hcodim : n * n - Module.finrank K U ≤ h₀) :
    let c := n / 2 - Nat.sqrt h₀
    ∃ (Φ₁ Φ₂ : Matrix (Fin c) (Fin c) K →ₗ[K] Matrix (Fin n) (Fin n) K)
      (P : Matrix (Fin c) (Fin n) K)
      (Q : Matrix (Fin n) (Fin c) K),
      (∀ X, Φ₁ X ∈ U) ∧
      (∀ Y, Φ₂ Y ∈ U) ∧
      (∀ X Y, P * (Φ₁ X * Φ₂ Y + Φ₂ Y * Φ₁ X) * Q = X * Y) := by
  sorry

/-- Wall 30D (Part 2 — diagonal nilpotent annihilation): over every field `K` and every `n : ℕ`,
there exists `U_nil ≤ Mat_n(K)` of exact codimension `n² - (n / 2) * (n - n / 2)` satisfying
`A₁ * A₂ = 0` and `A₁ * A₂ + A₂ * A₁ = 0` identically. -/
theorem wall30D_diagonal_nilpotent_annihilation (K : Type*) [Field K] (n : ℕ) :
    ∃ U_nil : Submodule K (Matrix (Fin n) (Fin n) K),
      n * n - Module.finrank K U_nil = n * n - (n / 2) * (n - n / 2) ∧
      ∀ A₁ ∈ U_nil, ∀ A₂ ∈ U_nil, A₁ * A₂ = 0 ∧ A₁ * A₂ + A₂ * A₁ = 0 := by
  sorry

/-- Arbitrary-depth degree-`≤ 3` binary matrix squaring (`f2MatSq n`) tensor-rank extraction
(`5/4 n²` threshold: strictly positive iff `cubicSpanDim < (n / 2)^2`). -/
theorem track30_deg3_matsq_sharp_quarter_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (cubicSpanDim C.program)) ≤ 3150 * C.mcSize := by
  sorry

/-- Companion arbitrary-depth degree-`≤ 3` `f2MatSq n` bound via direct block-orthogonal compression
(`7/6 n²` threshold: strictly positive iff `3 * cubicSpanDim < 2 * (n / 2)^2`). -/
theorem track30_deg3_matsq_beyond_nsq {n : ℕ}
    (C : MCCircuit (n * n) (n * n))
    (hcomp : C.computes (f2MatSq n))
    (hdeg3 : IsDegLeProgram 3 C.program) :
    f2MMTensorRank (n / 2 - Nat.sqrt (3 * cubicSpanDim C.program / 2)) ≤ 3150 * C.mcSize := by
  sorry

/-! #### Section 5 — Front B2: Tight Radical-Free Degree-4 Peeling (`d₂ + (r - 1) d₃`) & Wall `30E` -/

/-- Radical-free affine quadratic collapse (both Arf-0 and Arf-1): every radical-free quadratic of
symplectic half-rank `≤ r` becomes constant on an affine subspace `I + s` of codimension `≤ r`. -/
theorem radical_free_quad_affine_const_codim_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} {f : E → ZMod 2}
    (hf : HasSympHalfRankLe r f) (hrf : IsRadicalFree f) :
    ∃ (I : Submodule (ZMod 2) E) (s : E) (c : ZMod 2),
      Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) I ≤ r ∧ ∀ x ∈ I, f (x + s) = c := by
  sorry

/-- Affine restriction invariance of `HasTightSympHalfRankLe r` (`r ≥ 1`): on every affine subspace
`V + s₀`, `f` becomes constant on a sub-coset of relative codimension `≤ r`. -/
theorem tight_symp_half_rank_affine_collapse {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {r : ℕ} (hr : 1 ≤ r) {f : E → ZMod 2}
    (hf : HasTightSympHalfRankLe r f) (V : Submodule (ZMod 2) E) (s₀ : E) :
    ∃ (K_V : Submodule (ZMod 2) V) (s_V : V) (c : ZMod 2),
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) K_V ≤ r ∧
      ∀ x ∈ K_V, f (x.1 + (s_V.1 + s₀)) = c := by
  sorry

/-- Tight radical-free rank-`r` degree-4 / higher-degree peeling (`r ≥ 1`): unconditional
`MM_{n - Nat.sqrt (d₂ + (r - 1) * d₃)}` tensor-rank extraction bound. -/
theorem track30_tight_rank_bounded_deg4_beyond_track23 {n r : ℕ} (hr_pos : 1 ≤ r)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr : IsTightRankBoundedAbove3 r C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + (r - 1) * degQuotDim C.program 3)) ≤
      3150 * C.mcSize := by
  sorry

/-- Zero-`d₃`-penalty specialization (`r = 1`) for radical-free rank-2 quadratic factors above
degree `3`. -/
theorem track30_rank2_quad_factor_deg4_zero_d3_penalty {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hcomp : C.computes (f2MM n))
    (hr1 : IsTightRankBoundedAbove3 1 C.program) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize := by
  sorry

/-- Wall 30E (degree-4 quarter-weight dichotomy wall): for every `k : ℕ`, `deg4WallFn k` has
degree `≤ 4`, strictly sub-quarter weight, resists dropping to degree `≤ 3` on every affine
subspace of codimension `< k`, and has two-argument `polarForm` separable rank `≥ k²`. -/
theorem wall30E_deg4_quarter_weight_dichotomy (k : ℕ) :
    let E := ((Fin k → ZMod 2) × (Fin k → ZMod 2)) × ((Fin k → ZMod 2) × (Fin k → ZMod 2))
    IsDegLe 4 (deg4WallFn k) ∧
    4 * wtZ2 (deg4WallFn k) < Fintype.card E ∧
    (∀ (W : Submodule (ZMod 2) E) (s : E),
      4 * k - Module.finrank (ZMod 2) W < k →
      ¬ IsDegLe 3 (fun z : W => deg4WallFn k (z.1 + s))) ∧
    (∀ {R : ℕ} (G H : Fin R → E → ZMod 2),
      (∀ x y : E, polarForm (deg4WallFn k) x y = ∑ r : Fin R, G r x * H r y) →
      k * k ≤ R) := by
  sorry

end MMBeyondNSq
