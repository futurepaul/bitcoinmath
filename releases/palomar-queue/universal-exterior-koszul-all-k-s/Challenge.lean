module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UniversalKoszul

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

/-! ### Alternating Forms, Coordinate Exterior Algebra `ExtAlg N`, & All-Degree Wedge Product -/

/-- A coordinate-free alternating 2-form on an `𝔽₂`-vector space `E`. -/
structure Alt2FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  bilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt : ∀ x : E, bilin x x = 0

/-- Coordinate exterior algebra `Λ^*(𝔽₂^N)` over `𝔽₂` with basis indexed by subsets `S : Finset (Fin N)`,
equipped with `CommRing (ExtAlg N)` and `Module (ZMod 2) (ExtAlg N)`. -/
@[ext]
structure ExtAlg (N : ℕ) : Type where
  coeff : Finset (Fin N) → ZMod 2

namespace ExtAlg

variable {N : ℕ}

instance instZero : Zero (ExtAlg N) := ⟨⟨fun _ => 0⟩⟩
instance instOne : One (ExtAlg N) := ⟨⟨fun U => if U = ∅ then 1 else 0⟩⟩
instance instAdd : Add (ExtAlg N) := ⟨fun f g => ⟨fun U => f.coeff U + g.coeff U⟩⟩
instance instNeg : Neg (ExtAlg N) := ⟨fun f => f⟩
instance instSub : Sub (ExtAlg N) := ⟨fun f g => ⟨fun U => f.coeff U + g.coeff U⟩⟩
instance instSMul : SMul (ZMod 2) (ExtAlg N) := ⟨fun c f => ⟨fun U => c * f.coeff U⟩⟩

/-- Exterior wedge product over `𝔽₂`: `(f * g)_U = ∑_{S ⊆ U} f_S · g_{U \ S}` (sign-free in char 2). -/
instance instMul : Mul (ExtAlg N) :=
  ⟨fun f g => ⟨fun U => ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S)⟩⟩

instance instCommRing : CommRing (ExtAlg N) := by
  have hz2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have hcomm : ∀ f g : ExtAlg N, f * g = g * f := fun f g => by
    ext U; change ∑ S ∈ U.powerset, f.coeff S * g.coeff (U \ S) = ∑ S ∈ U.powerset, g.coeff S * f.coeff (U \ S)
    refine Finset.sum_bij (fun S _ => U \ S) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powerset] at hS ⊢; exact Finset.sdiff_subset
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_powerset] at hS₁ hS₂
      rw [← Finset.sdiff_sdiff_eq_self hS₁, ← Finset.sdiff_sdiff_eq_self hS₂, hEq]
    · intro T hT
      rw [Finset.mem_powerset] at hT
      exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hT⟩
    · intro S hS
      rw [Finset.mem_powerset] at hS; rw [Finset.sdiff_sdiff_eq_self hS, mul_comm]
  have hassoc : ∀ f g h : ExtAlg N, (f * g) * h = f * (g * h) := fun f g h => by
    ext U
    change (∑ T ∈ U.powerset, (∑ S ∈ T.powerset, f.coeff S * g.coeff (T \ S)) * h.coeff (U \ T)) =
      ∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)
    have hL : (∑ T ∈ U.powerset, (∑ S ∈ T.powerset, f.coeff S * g.coeff (T \ S)) * h.coeff (U \ T)) =
        ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ⊆ p.2),
          f.coeff p.1 * g.coeff (p.2 \ p.1) * h.coeff (U \ p.2) := by
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.sum_mul]; rw [Finset.mem_powerset] at hT
      have hsub : T.powerset = U.powerset.filter (fun S => S ⊆ T) := by
        ext S; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hST => ⟨hST.trans hT, hST⟩, fun h => h.2⟩
      rw [hsub, Finset.sum_filter]
    have hR : (∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)) =
        ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.1 ⊆ p.2),
          f.coeff p.1 * g.coeff (p.2 \ p.1) * h.coeff (U \ p.2) := by
      have hR1 : (∑ S ∈ U.powerset, f.coeff S * ∑ R ∈ (U \ S).powerset, g.coeff R * h.coeff ((U \ S) \ R)) =
          ∑ p ∈ (U.powerset ×ˢ U.powerset).filter (fun p => p.2 ⊆ U \ p.1),
            f.coeff p.1 * g.coeff p.2 * h.coeff ((U \ p.1) \ p.2) := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
        have hsub : (U \ S).powerset = U.powerset.filter (fun R => R ⊆ U \ S) := by
          ext R; simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hR => ⟨hR.trans Finset.sdiff_subset, hR⟩, fun h => h.2⟩
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun R _ => by split_ifs <;> ring
      rw [hR1]
      refine Finset.sum_bij (fun p _ => (p.1, p.1 ∪ p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp ⊢
        exact ⟨⟨hp.1.1, Finset.union_subset hp.1.1 (hp.2.trans Finset.sdiff_subset)⟩, Finset.subset_union_left⟩
      · intro p₁ hp₁ p₂ hp₂ hEq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
        have h2 : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := (Prod.mk.inj hEq).2
        have hd1 : Disjoint p₁.1 p₁.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp₁.2 hx2)).2 hx1
        have hd2 : Disjoint p₂.1 p₂.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp₂.2 hx2)).2 hx1
        exact Prod.ext h1 (by rw [← Finset.union_sdiff_cancel_left hd1, h2, h1, Finset.union_sdiff_cancel_left hd2])
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hq
        refine ⟨(q.1, q.2 \ q.1), ?_, Prod.ext rfl (Finset.union_sdiff_of_subset hq.2)⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        exact ⟨⟨hq.1.1, Finset.sdiff_subset.trans hq.1.2⟩, Finset.sdiff_subset_sdiff hq.1.2 (le_refl _)⟩
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
        have hd : Disjoint p.1 p.2 := Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (hp.2 hx2)).2 hx1
        have hsdiff : U \ (p.1 ∪ p.2) = (U \ p.1) \ p.2 := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, not_or, and_assoc]
        dsimp only; rw [Finset.union_sdiff_cancel_left hd, hsdiff]
    rw [hL, hR]
  have hone : ∀ f : ExtAlg N, (1 : ExtAlg N) * f = f := fun f => by
    ext U
    change ∑ S ∈ U.powerset, (if S = ∅ then (1 : ZMod 2) else 0) * f.coeff (U \ S) = f.coeff U
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.empty_mem_powerset U) h
  have haddmul : ∀ f g h : ExtAlg N, (f + g) * h = f * h + g * h := fun f g h => by
    ext U
    change (∑ S ∈ U.powerset, (f.coeff S + g.coeff S) * h.coeff (U \ S)) =
      (∑ S ∈ U.powerset, f.coeff S * h.coeff (U \ S)) + ∑ S ∈ U.powerset, g.coeff S * h.coeff (U \ S)
    simp only [add_mul, Finset.sum_add_distrib]
  exact
    { add_assoc := fun a b c => by ext U; exact add_assoc (a.coeff U) (b.coeff U) (c.coeff U)
      zero_add := fun a => by ext U; exact zero_add (a.coeff U)
      add_zero := fun a => by ext U; exact add_zero (a.coeff U)
      add_comm := fun a b => by ext U; exact add_comm (a.coeff U) (b.coeff U)
      neg_add_cancel := fun a => by ext U; exact hz2 (a.coeff U)
      sub_eq_add_neg := fun _ _ => rfl
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul_assoc := hassoc
      one_mul := hone
      mul_one := fun a => by rw [hcomm, hone]
      left_distrib := fun a b c => by rw [hcomm, haddmul, hcomm b, hcomm c]
      right_distrib := haddmul
      zero_mul := fun a => by
        ext U; change ∑ S ∈ U.powerset, (0 : ZMod 2) * a.coeff (U \ S) = 0; simp
      mul_zero := fun a => by
        ext U; change ∑ S ∈ U.powerset, a.coeff S * (0 : ZMod 2) = 0; simp
      mul_comm := hcomm }

instance instModule : Module (ZMod 2) (ExtAlg N) where
  one_smul a := by ext U; exact one_mul (a.coeff U)
  mul_smul c d a := by ext U; exact mul_assoc c d (a.coeff U)
  smul_zero c := by ext U; exact mul_zero c
  smul_add c a b := by ext U; exact mul_add c (a.coeff U) (b.coeff U)
  add_smul c d a := by ext U; exact add_mul c d (a.coeff U)
  zero_smul a := by ext U; exact zero_mul (a.coeff U)

/-- Degree-`m` homogeneity predicate on `ExtAlg N`. -/
def IsHomog (m : ℕ) (f : ExtAlg N) : Prop := ∀ S : Finset (Fin N), f.coeff S ≠ 0 → S.card = m

end ExtAlg

/-- Coordinate-free alternating `m`-form on an `𝔽₂`-vector space `E`. -/
abbrev AltFormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (m : ℕ) : Type _ :=
  AlternatingMap (ZMod 2) E (ZMod 2) (Fin m)

/-- Convert an `Alt2FormOn E` to a coordinate-free `AltFormOn E 2`. -/
def alt2ToAltForm {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) : AltFormOn E 2 where
  toFun v := ω.bilin (v 0) (v 1)
  map_update_add' := fun v i x y => by
    fin_cases i
    · simp [map_add]
    · simp [map_add]
  map_update_smul' := fun v i c x => by
    fin_cases i
    · simp [map_smul]
    · simp [map_smul]
  map_eq_zero_of_eq' := fun v i j hv hij => by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ω.bilin (v 0) (v 1) = 0
      have hv' : v 0 = v 1 := hv; rw [hv']; exact ω.alt _
    · change ω.bilin (v 0) (v 1) = 0
      have hv' : v 1 = v 0 := hv; rw [hv']; exact ω.alt _
    · exact absurd rfl hij

/-- Coordinate-free exterior wedge product `Λ^p(E) × Λ^q(E) → Λ^{p + q}(E)` over `𝔽₂`. -/
def wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {p q : ℕ}
    (α : AltFormOn E p) (β : AltFormOn E q) : AltFormOn E (p + q) where
  toFun v :=
    ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
      if h : S.card = p then
        α (fun a => v (S.orderEmbOfFin h a)) *
        β (fun b => v (Sᶜ.orderEmbOfFin (by have hc := Finset.card_compl S; rw [Fintype.card_fin, h] at hc; omega) b))
      else 0
  map_update_add' := @fun inst v k x y => by
    cases Subsingleton.elim inst (instDecidableEqFin (p + q))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2
    have hcardC : Sᶜ.card = q := by have hc := Finset.card_compl S; rw [Fintype.card_fin, hcard] at hc; omega
    simp only [hcard, ↓reduceDIte]
    by_cases hk : k ∈ S
    · have hkC : k ∉ Sᶜ := Finset.notMem_compl.mpr hk
      have hβ : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          fun b => v (Sᶜ.orderEmbOfFin hcardC b) := fun z => funext fun b =>
        Function.update_of_ne (by intro h; exact hkC (h ▸ Sᶜ.orderEmbOfFin_mem hcardC b)) z v
      let a₀ : Fin p := (S.orderIsoOfFin hcard).symm ⟨k, hk⟩
      have ha₀ : S.orderEmbOfFin hcard a₀ = k := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨k, hk⟩)
      have hupd : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          Function.update (fun a => v (S.orderEmbOfFin hcard a)) a₀ z := fun z => funext fun a => by
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · have hne : S.orderEmbOfFin hcard a ≠ k := fun h => ha ((S.orderEmbOfFin hcard).injective (h.trans ha₀.symm))
          simp [ha, hne]
      rw [hβ (x + y), hβ x, hβ y, hupd (x + y), hupd x, hupd y, α.map_update_add, add_mul]
    · have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      have hα : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          fun a => v (S.orderEmbOfFin hcard a) := fun z => funext fun a =>
        Function.update_of_ne (by intro h; exact hk (h ▸ S.orderEmbOfFin_mem hcard a)) z v
      let b₀ : Fin q := (Sᶜ.orderIsoOfFin hcardC).symm ⟨k, hkC⟩
      have hb₀ : Sᶜ.orderEmbOfFin hcardC b₀ = k := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcardC).apply_symm_apply ⟨k, hkC⟩)
      have hupd : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          Function.update (fun b => v (Sᶜ.orderEmbOfFin hcardC b)) b₀ z := fun z => funext fun b => by
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · have hne : Sᶜ.orderEmbOfFin hcardC b ≠ k := fun h => hb ((Sᶜ.orderEmbOfFin hcardC).injective (h.trans hb₀.symm))
          simp [hb, hne]
      rw [hα (x + y), hα x, hα y, hupd (x + y), hupd x, hupd y, β.map_update_add, mul_add]
  map_update_smul' := @fun inst v k c x => by
    cases Subsingleton.elim inst (instDecidableEqFin (p + q))
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : S.card = p := (Finset.mem_powersetCard.mp hS).2
    have hcardC : Sᶜ.card = q := by have hc := Finset.card_compl S; rw [Fintype.card_fin, hcard] at hc; omega
    simp only [hcard, ↓reduceDIte]
    by_cases hk : k ∈ S
    · have hkC : k ∉ Sᶜ := Finset.notMem_compl.mpr hk
      have hβ : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          fun b => v (Sᶜ.orderEmbOfFin hcardC b) := fun z => funext fun b =>
        Function.update_of_ne (by intro h; exact hkC (h ▸ Sᶜ.orderEmbOfFin_mem hcardC b)) z v
      let a₀ : Fin p := (S.orderIsoOfFin hcard).symm ⟨k, hk⟩
      have ha₀ : S.orderEmbOfFin hcard a₀ = k := congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨k, hk⟩)
      have hupd : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          Function.update (fun a => v (S.orderEmbOfFin hcard a)) a₀ z := fun z => funext fun a => by
        by_cases ha : a = a₀
        · subst ha; simp [ha₀]
        · have hne : S.orderEmbOfFin hcard a ≠ k := fun h => ha ((S.orderEmbOfFin hcard).injective (h.trans ha₀.symm))
          simp [ha, hne]
      rw [hβ (c • x), hβ x, hupd (c • x), hupd x, α.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
    · have hkC : k ∈ Sᶜ := Finset.mem_compl.mpr hk
      have hα : ∀ z : E, (fun a => Function.update v k z (S.orderEmbOfFin hcard a)) =
          fun a => v (S.orderEmbOfFin hcard a) := fun z => funext fun a =>
        Function.update_of_ne (by intro h; exact hk (h ▸ S.orderEmbOfFin_mem hcard a)) z v
      let b₀ : Fin q := (Sᶜ.orderIsoOfFin hcardC).symm ⟨k, hkC⟩
      have hb₀ : Sᶜ.orderEmbOfFin hcardC b₀ = k := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcardC).apply_symm_apply ⟨k, hkC⟩)
      have hupd : ∀ z : E, (fun b => Function.update v k z (Sᶜ.orderEmbOfFin hcardC b)) =
          Function.update (fun b => v (Sᶜ.orderEmbOfFin hcardC b)) b₀ z := fun z => funext fun b => by
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · have hne : Sᶜ.orderEmbOfFin hcardC b ≠ k := fun h => hb ((Sᶜ.orderEmbOfFin hcardC).injective (h.trans hb₀.symm))
          simp [hb, hne]
      rw [hα (c • x), hα x, hupd (c • x), hupd x, β.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
  map_eq_zero_of_eq' := fun v i j hv hij => by
    have hz2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have hperm : ∀ {m : ℕ} (τ : AltFormOn E m) (w : Fin m → E) (σ : Equiv.Perm (Fin m)),
        τ (w ∘ σ) = τ w := fun τ w σ => by
      rw [τ.map_perm w σ, Units.smul_def]
      have h1 : ∀ z : ℤ, z • τ w = (z : ZMod 2) • τ w := fun z => by rw [Int.cast_smul_eq_zsmul]
      rw [h1]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp [h]
      · have hm1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
        simp [h, hm1]
    have hswap : ∀ {m : ℕ} (τ : AltFormOn E m) (S : Finset (Fin (p + q))) (hS : S.card = m),
        let sw := Equiv.swap i j
        let S' := S.map sw.toEmbedding
        τ (fun a => v (S'.orderEmbOfFin (by simp [S', hS]) a)) =
          τ (fun a => v (S.orderEmbOfFin hS a)) := @fun m τ S hS => by
      intro sw S'
      have hv_sw : ∀ x : Fin (p + q), v (sw x) = v x := fun x => by
        by_cases hxi : x = i
        · subst hxi; simp [sw, hv]
        · by_cases hxj : x = j
          · subst hxj; simp [sw, hv]
          · simp [sw, Equiv.swap_apply_of_ne_of_ne hxi hxj]
      have hS' : S'.card = m := by simp [S', hS]
      let e1 : Fin m ≃ S := S.orderIsoOfFin hS
      let e2 : Fin m ≃ S' := S'.orderIsoOfFin hS'
      let eSw : S ≃ S' :=
        { toFun := fun x => ⟨sw x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨sw y.1, by
            rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
            have : sw y.1 = x := by rw [← hxy]; exact Equiv.swap_apply_self i j x
            rwa [this]⟩
          left_inv := fun x => Subtype.ext (Equiv.swap_apply_self i j x.1)
          right_inv := fun y => Subtype.ext (Equiv.swap_apply_self i j y.1) }
      let σ := (e2.trans eSw.symm).trans e1.symm
      have hfun : (fun a => v (S'.orderEmbOfFin hS' a)) =
          (fun a => v (S.orderEmbOfFin hS a)) ∘ σ := by
        funext a
        dsimp only [Function.comp_apply, σ, Equiv.trans_apply]
        have hval : (S.orderEmbOfFin hS) (e1.symm (eSw.symm (e2 a))) = sw (S'.orderEmbOfFin hS' a) :=
          congrArg Subtype.val (e1.apply_symm_apply _)
        rw [hval, hv_sw]
      rw [hfun, hperm]
    let U := Finset.powersetCard p (Finset.univ : Finset (Fin (p + q)))
    let P_both := U.filter (fun S => (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S))
    let P_ij := U.filter (fun S => i ∈ S ∧ j ∉ S)
    let P_ji := U.filter (fun S => i ∉ S ∧ j ∈ S)
    have hU : U = P_both ∪ (P_ij ∪ P_ji) := by
      ext S; simp only [P_both, P_ij, P_ji, Finset.mem_union, Finset.mem_filter]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
    have hd1 : Disjoint P_both (P_ij ∪ P_ji) := Finset.disjoint_left.mpr fun S h1 h2 => by
      simp only [P_both, P_ij, P_ji, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1.2 with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rcases h2 with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩
      · exact hB hj
      · exact hA hi
      · exact hi hA
      · exact hj hB
    have hd2 : Disjoint P_ij P_ji := Finset.disjoint_left.mpr fun S h1 h2 => by
      simp only [P_ij, P_ji, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    let term : Finset (Fin (p + q)) → ZMod 2 := fun S =>
      if h : S.card = p then
        α (fun a => v (S.orderEmbOfFin h a)) *
        β (fun b => v (Sᶜ.orderEmbOfFin (by have hc := Finset.card_compl S; rw [Fintype.card_fin, h] at hc; omega) b))
      else 0
    change ∑ S ∈ U, term S = 0; rw [hU, Finset.sum_union hd1, Finset.sum_union hd2]
    have hboth : ∑ S ∈ P_both, term S = 0 := Finset.sum_eq_zero fun S hS => by
      have hSU : S ∈ U := (Finset.mem_filter.mp hS).1
      have hc : S.card = p := (Finset.mem_powersetCard.mp hSU).2
      have hcC : Sᶜ.card = q := by have hcc := Finset.card_compl S; rw [Fintype.card_fin, hc] at hcc; omega
      simp only [term, hc, ↓reduceDIte]
      rcases (Finset.mem_filter.mp hS).2 with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · let a₁ := (S.orderIsoOfFin hc).symm ⟨i, hi⟩
        let a₂ := (S.orderIsoOfFin hc).symm ⟨j, hj⟩
        have h1 : S.orderEmbOfFin hc a₁ = i := congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨i, hi⟩)
        have h2 : S.orderEmbOfFin hc a₂ = j := congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨j, hj⟩)
        have hne : a₁ ≠ a₂ := fun heq => hij (by rw [← h1, ← h2, heq])
        rw [α.map_eq_zero_of_eq _ (i := a₁) (j := a₂) (by simp [h1, h2, hv]) hne, zero_mul]
      · have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have hjC : j ∈ Sᶜ := Finset.mem_compl.mpr hj
        let b₁ := (Sᶜ.orderIsoOfFin hcC).symm ⟨i, hiC⟩
        let b₂ := (Sᶜ.orderIsoOfFin hcC).symm ⟨j, hjC⟩
        have h1 : Sᶜ.orderEmbOfFin hcC b₁ = i := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcC).apply_symm_apply ⟨i, hiC⟩)
        have h2 : Sᶜ.orderEmbOfFin hcC b₂ = j := congrArg Subtype.val ((Sᶜ.orderIsoOfFin hcC).apply_symm_apply ⟨j, hjC⟩)
        have hne : b₁ ≠ b₂ := fun heq => hij (by rw [← h1, ← h2, heq])
        rw [β.map_eq_zero_of_eq _ (i := b₁) (j := b₂) (by simp [h1, h2, hv]) hne, mul_zero]
    let sw := Equiv.swap i j
    have hpair : ∑ S ∈ P_ij, term S = ∑ S ∈ P_ji, term S := by
      refine Finset.sum_bij (fun S _ => S.map sw.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [P_ij, P_ji, U, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
        refine ⟨⟨Finset.subset_univ _, by simp [hS.1.2]⟩, ?_, ?_⟩
        · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxi⟩
          have : x = j := sw.injective (hxi.trans (Equiv.swap_apply_right i j).symm)
          exact hS.2.2 (this ▸ hx)
        · exact Finset.mem_map.mpr ⟨i, hS.2.1, Equiv.swap_apply_left i j⟩
      · intro S₁ _ S₂ _ hEq
        ext x; constructor <;> intro hx
        · have hmem : sw x ∈ S₂.map sw.toEmbedding := hEq ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩; exact (sw.injective hyx) ▸ hy
        · have hmem : sw x ∈ S₁.map sw.toEmbedding := hEq.symm ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
          rcases Finset.mem_map.mp hmem with ⟨y, hy, hyx⟩; exact (sw.injective hyx) ▸ hy
      · intro T hT
        simp only [P_ij, P_ji, U, Finset.mem_filter, Finset.mem_powersetCard] at hT ⊢
        refine ⟨T.map sw.toEmbedding, ⟨⟨Finset.subset_univ _, by simp [hT.1.2]⟩, ?_, ?_⟩, ?_⟩
        · exact Finset.mem_map.mpr ⟨j, hT.2.2, Equiv.swap_apply_right i j⟩
        · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxj⟩
          have : x = i := sw.injective (hxj.trans (Equiv.swap_apply_left i j).symm)
          exact hT.2.1 (this ▸ hx)
        · ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hyx⟩ => by subst hzy; rw [← hyx, Equiv.swap_apply_self]; exact hz,
            fun hx => ⟨sw x, ⟨x, hx, rfl⟩, Equiv.swap_apply_self i j x⟩⟩
      · intro S hS
        have hc : S.card = p := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hc' : (S.map sw.toEmbedding).card = p := by simp [hc]
        have hcC : Sᶜ.card = q := by have hcc := Finset.card_compl S; rw [Fintype.card_fin, hc] at hcc; omega
        have hcompl_eq : (S.map sw.toEmbedding)ᶜ = Sᶜ.map sw.toEmbedding := by
          ext x; simp only [Finset.mem_compl, Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · intro h; refine ⟨sw x, ?_, Equiv.swap_apply_self i j x⟩
            intro hmem; exact h ⟨sw x, hmem, Equiv.swap_apply_self i j x⟩
          · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
            exact hy ((sw.injective hzy) ▸ hz)
        simp only [term, hc, hc', ↓reduceDIte]
        have h1 := hswap α S hc
        have h2 := hswap β Sᶜ hcC
        dsimp only at h1 h2; rw [← h1, ← h2]; congr 1
        refine congrArg β (funext fun b => ?_)
        congr 1
        have hord : ∀ (A B : Finset (Fin (p + q))) (hAB : A = B) (hA : A.card = q) (hB : B.card = q),
            A.orderEmbOfFin hA b = B.orderEmbOfFin hB b := by
          rintro A _ rfl _ _; rfl
        exact hord _ _ hcompl_eq.symm _ _
    rw [hboth, zero_add, hpair, hz2]

/-- Extract the coordinate exterior element `toExtAlg τ : ExtAlg N` from `τ : AltFormOn (Fin N → ZMod 2) m`. -/
def toExtAlg {N m : ℕ} (τ : AltFormOn (Fin N → ZMod 2) m) : ExtAlg N :=
  ⟨fun S => if h : S.card = m then τ (fun a => Pi.single (S.orderEmbOfFin h a) 1) else 0⟩

/-! ### `q`-Fold Exterior Wedge Operator & Koszul-Trivial Submodule -/

/-- `q`-element subsets of `Fin s`. -/
abbrev QSet (s q : ℕ) : Type := { I : Finset (Fin s) // I.card = q }

/-- The `q`-fold wedge operator `Ψ_{q}(C) = ∑_{|I| = q} C_I * ∏_{i ∈ I} ω_i` in `ExtAlg N`. -/
def qfoldWedge {N s q : ℕ} (ω : Fin s → ExtAlg N) (C : QSet s q → ExtAlg N) : ExtAlg N :=
  ∑ I : QSet s q, C I * (∏ i ∈ I.1, ω i)

/-- Koszul-trivial `q`-fold syzygy submodule `trivQFoldSubmodule q m ω` inside `QSet s q → ExtAlg N`:
- For `m < 2`: `{0}` (`⊥`).
- For `m ≥ 2`: `𝔽₂`-span of Type-1 (`|I| = q, a ∈ I, α ∈ Λ^{m-2}`) and
  Type-2 (`|J| = q + 1, u, v ∈ J, α ∈ Λ^{m-2}`) generators. -/
def trivQFoldSubmodule {N s : ℕ} (q m : ℕ) (ω : Fin s → ExtAlg N) :
    Submodule (ZMod 2) (QSet s q → ExtAlg N) :=
  if m < 2 then ⊥
  else
    Submodule.span (ZMod 2)
      ({ g : QSet s q → ExtAlg N |
          ∃ (I : QSet s q) (a : Fin s) (_ : a ∈ I.1) (α : ExtAlg N),
            ExtAlg.IsHomog (m - 2) α ∧ g = Pi.single I (α * ω a) } ∪
       { g : QSet s q → ExtAlg N |
          ∃ (J : Finset (Fin s)) (hJ : J.card = q + 1) (u v : Fin s) (hu : u ∈ J) (hv : v ∈ J) (α : ExtAlg N),
            ExtAlg.IsHomog (m - 2) α ∧
            g = Pi.single (⟨J.erase u, by rw [Finset.card_erase_of_mem hu, hJ]; omega⟩ : QSet s q) (α * ω u) +
                Pi.single (⟨J.erase v, by rw [Finset.card_erase_of_mem hv, hJ]; omega⟩ : QSet s q) (α * ω v) })

/-- Left exterior multiplication by a 2-form `ω`: `τ ↦ ω ∧ τ : AltFormOn E k →ₗ AltFormOn E (2 + k)`. -/
def wedgeLeftAlt2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ) : AltFormOn E k →ₗ[ZMod 2] AltFormOn E (2 + k) where
  toFun τ := wedgeAlt (alt2ToAltForm ω) τ
  map_add' τ₁ τ₂ := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c τ := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · ring
    · simp

/-! ### Top-Degree Alternating `k`-Form & Constant-Degree-`D` Unstructured `(2, d - 2)` Predicates -/

/-- Top-degree alternating `k`-form `dirs ↦ (Δ_dirs f)(0)` attached to any `f ∈ IsDegLe k`. -/
def topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (k : ℕ) (f : E → ZMod 2) (hf : IsDegLe k f) : AltFormOn E k := by
  have hz2_add : ∀ a : ZMod 2, a + a = 0 := by decide
  have hz2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hcomm : ∀ (a b : E) (g : E → ZMod 2), f2Deriv a (f2Deriv b g) = f2Deriv b (f2Deriv a g) :=
    fun a b g => funext fun x => by
      simp only [f2Deriv]
      have hxy : x + a + b = x + b + a := by rw [add_assoc, add_comm a b, ← add_assoc]
      rw [hxy]; ring
  have hself : ∀ (a : E) (g : E → ZMod 2), f2Deriv a (f2Deriv a g) = 0 := fun a g => funext fun x => by
    simp only [f2Deriv, Pi.zero_apply]
    have haa : a + a = 0 := by
      have := add_smul (1 : ZMod 2) (1 : ZMod 2) a
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h11, zero_smul, one_smul] at this; exact this.symm
    have hxa : x + a + a = x := by rw [add_assoc, haa, add_zero]
    rw [hxa]
    calc g x + g (x + a) + (g (x + a) + g x)
        = (g x + g x) + (g (x + a) + g (x + a)) := by ring
      _ = 0 := by rw [hz2_add, hz2_add, add_zero]
  have hpull : ∀ {n : ℕ} (i : Fin (n + 1)) (dirs : Fin (n + 1) → E) (g : E → ZMod 2),
      f2DerivIter dirs g = f2Deriv (dirs i) (f2DerivIter (dirs ∘ i.succAbove) g) := by
    intro n
    induction n with
    | zero =>
        intro i dirs g
        have hi : i = 0 := Fin.eq_zero i; subst hi; rfl
    | succ n ih =>
        intro i dirs g
        refine Fin.cases rfl (fun j => ?_) i
        change f2Deriv (dirs 0) (f2DerivIter (fun r => dirs r.succ) g) =
          f2Deriv (dirs j.succ) (f2Deriv (dirs (j.succ.succAbove 0))
            (f2DerivIter (fun r => dirs (j.succ.succAbove r.succ)) g))
        have h0 : j.succ.succAbove 0 = 0 := by
          unfold Fin.succAbove; split_ifs with h
          · rfl
          · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_succ] at h; omega
        have hs : ∀ r : Fin n, j.succ.succAbove r.succ = (j.succAbove r).succ := fun r => by
          unfold Fin.succAbove; split_ifs with h1 h2 h2
          · exact Fin.ext rfl
          · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
          · exact Fin.ext rfl
        have hfun : (fun r : Fin n => dirs (j.succ.succAbove r.succ)) =
            (fun r : Fin (n + 1) => dirs r.succ) ∘ j.succAbove := funext fun r => congrArg dirs (hs r)
        rw [h0, hfun, hcomm, ← ih j (fun r => dirs r.succ) g]
  have hadd_dir : ∀ (u v : E) (g : E → ZMod 2) (x : E),
      f2Deriv (u + v) g x = f2Deriv u g x + f2Deriv v g x + f2Deriv u (f2Deriv v g) x := fun u v g x => by
    simp only [f2Deriv]
    have h1 : x + (u + v) = x + u + v := (add_assoc x u v).symm; rw [h1]
    calc g (x + u + v) + g x
        = g (x + u + v) + g x + (g (x + u) + g (x + u)) + (g (x + v) + g (x + v)) + (g x + g x) := by
          simp [hz2_add]
      _ = g (x + u) + g x + (g (x + v) + g x) + (g (x + u + v) + g (x + u) + (g (x + v) + g x)) := by ring
  exact
    { toFun := fun dirs => f2DerivIter dirs f 0
      map_update_add' := fun dirs i u v => by
        cases k with
        | zero => exact Fin.elim0 i
        | succ k' =>
            have hsucc : ∀ w : E, Function.update dirs i w ∘ i.succAbove = dirs ∘ i.succAbove :=
              fun w => funext fun r => by simp
            rw [hpull i (Function.update dirs i (u + v)) f,
                hpull i (Function.update dirs i u) f,
                hpull i (Function.update dirs i v) f]
            simp only [Function.update_self, hsucc, hadd_dir]
            have h0 : f2Deriv u (f2Deriv v (f2DerivIter (dirs ∘ i.succAbove) f)) 0 = 0 :=
              hf (Fin.cons u (Fin.cons v (dirs ∘ i.succAbove))) 0
            rw [h0, add_zero]
      map_update_smul' := fun dirs i c u => by
        cases k with
        | zero => exact Fin.elim0 i
        | succ k' =>
            rcases hz2_cases c with rfl | rfl
            · simp only [zero_smul, map_zero]
              rw [hpull i (Function.update dirs i 0) f]
              simp only [Function.update_self, f2Deriv, add_zero, hz2_add]
            · simp only [one_smul, map_one]
      map_eq_zero_of_eq' := fun dirs {i j} heq hne => by
        cases k with
        | zero => exact Fin.elim0 i
        | succ k' =>
            cases k' with
            | zero => exact absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hne
            | succ k'' =>
                obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne.symm
                rw [hpull i dirs f, hpull j' (dirs ∘ i.succAbove) f]
                change f2Deriv (dirs i) (f2Deriv (dirs (i.succAbove j')) _) 0 = 0
                rw [hj', ← heq, hself]; rfl }

/-- A gate `g` is a *good degree-`≤ 3` gate* if there exist earlier-wire affine combinations
`L₁, L₂` multiplying to wire `N + g` such that the gate output, `L₁`, and `L₂` all satisfy `IsDegLe 3`. -/
def IsGoodDeg3Gate {N m : ℕ} (P : MCProgram N m) (g : Fin m) : Prop :=
  ∃ L₁ L₂ : MCAffine (N + g.1),
    (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
      (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
      (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
    IsDegLe 3 (P.wireZ2 ⟨N + g.1, by omega⟩) ∧
    IsDegLe 3 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
    IsDegLe 3 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)

open Classical in
/-- Count of gates `g` in `P` with `¬ IsGoodDeg3Gate P g` (i.e., having no earlier-wire degree-`≤ 3`
factorization). -/
noncomputable def nonDeg3GateCount {N m : ℕ} (P : MCProgram N m) : ℕ :=
  (Finset.univ.filter fun g : Fin m => ¬ IsGoodDeg3Gate P g).card

/-- Constant-degree-`D` unstructured `(2, d - 2)` program: every gate `g` satisfies either
`IsGoodDeg3Gate P g` or an earlier-wire product `L₁ * L₂` with one factor in `IsDegLe 2` and the
other in `IsDegLe (D - 2)` (no rank cap on either operand; either branch is allowed regardless of
output degree). -/
def IsDeg3OrUnstructured2DProgram (D : ℕ) {N m : ℕ} (P : MCProgram N m) : Prop :=
  ∀ g : Fin m, IsGoodDeg3Gate P g ∨
    ∃ L₁ L₂ : MCAffine (N + g.1),
      (∀ x : Fin N → ZMod 2, P.wireZ2 ⟨N + g.1, by omega⟩ x =
        (boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) *
        (boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∧
      ((IsDegLe 2 (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe (D - 2) (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)) ∨
       (IsDegLe (D - 2) (fun x => boolToZ2 L₁.const + ∑ j : Fin (N + g.1), boolToZ2 (L₁.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x) ∧
        IsDegLe 2 (fun x => boolToZ2 L₂.const + ∑ j : Fin (N + g.1), boolToZ2 (L₂.mask j) * P.wireZ2 ⟨j.1, by omega⟩ x)))

/-! ### Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Left Multiplication & Interior Contraction -/

/-- Left exterior multiplication `u ↦ τ ∧ u` from `Λ³(E)` to `Λ⁶(E)`. -/
def wedgeLeftAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (τ : AltFormOn E 3) : AltFormOn E 3 →ₗ[ZMod 2] AltFormOn E 6 where
  toFun u := wedgeAlt τ u
  map_add' u₁ u₂ := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp [mul_add]
  map_smul' c u := by
    ext v
    simp only [wedgeAlt, AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs
    · ring
    · simp

/-- Interior contraction `ι_v τ : Alt2FormOn E` (`(x, y) ↦ τ(v, x, y)`) of an alternating 3-form `τ`. -/
def contractAlt3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (τ : AltFormOn E 3) (v : E) :
    Alt2FormOn E where
  bilin :=
    { toFun := fun x =>
        { toFun := fun y => τ ![v, x, y]
          map_add' := fun y₁ y₂ => by
            have h := τ.map_update_add ![v, x, y₁] 2 y₁ y₂
            have h1 : Function.update ![v, x, y₁] 2 (y₁ + y₂) = ![v, x, y₁ + y₂] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![v, x, y₁] 2 y₁ = ![v, x, y₁] := by ext i; fin_cases i <;> rfl
            have h3 : Function.update ![v, x, y₁] 2 y₂ = ![v, x, y₂] := by ext i; fin_cases i <;> rfl
            rw [h1, h2, h3] at h; exact h
          map_smul' := fun c y => by
            have h := τ.map_update_smul ![v, x, y] 2 c y
            have h1 : Function.update ![v, x, y] 2 (c • y) = ![v, x, c • y] := by ext i; fin_cases i <;> rfl
            have h2 : Function.update ![v, x, y] 2 y = ![v, x, y] := by ext i; fin_cases i <;> rfl
            rw [h1, h2] at h; exact h }
      map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
        have h := τ.map_update_add ![v, x₁, y] 1 x₁ x₂
        have h1 : Function.update ![v, x₁, y] 1 (x₁ + x₂) = ![v, x₁ + x₂, y] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![v, x₁, y] 1 x₁ = ![v, x₁, y] := by ext i; fin_cases i <;> rfl
        have h3 : Function.update ![v, x₁, y] 1 x₂ = ![v, x₂, y] := by ext i; fin_cases i <;> rfl
        rw [h1, h2, h3] at h; exact h
      map_smul' := fun c x => LinearMap.ext fun y => by
        have h := τ.map_update_smul ![v, x, y] 1 c x
        have h1 : Function.update ![v, x, y] 1 (c • x) = ![v, c • x, y] := by ext i; fin_cases i <;> rfl
        have h2 : Function.update ![v, x, y] 1 x = ![v, x, y] := by ext i; fin_cases i <;> rfl
        rw [h1, h2] at h; exact h }
  alt := fun x => τ.map_eq_zero_of_eq ![v, x, x] (i := (1 : Fin 3)) (j := (2 : Fin 3)) rfl (by decide)

open Module Submodule

/-! ## Headline Theorems (21 Standalone Statements) -/

/-! ### Section 1 — Coordinate Exterior Algebra Bridge -/

/-- Graded algebra morphism between coordinate-free `wedgeAlt` on `𝔽₂^N` and multiplication in `ExtAlg N`. -/
theorem toExtAlg_wedgeAlt {N p q : ℕ}
    (α : AltFormOn (Fin N → ZMod 2) p) (β : AltFormOn (Fin N → ZMod 2) q) :
    toExtAlg (wedgeAlt α β) = toExtAlg α * toExtAlg β := by
  sorry

/-! ### Section 2 — Front A: Universal All-(s, k) Exterior Symplectic Koszul Rigidity Dichotomy (2ks + 2 vs 2ks) -/

/-- Universal `q`-fold exterior symplectic Koszul rigidity in `ExtAlg N`:
for every `s, q, m` with `1 ≤ q` and minimum nonzero symplectic rank `≥ 2(q + m - 1)s + 2`,
every homogeneous degree-`m` `q`-fold syzygy lies in `trivQFoldSubmodule q m`. -/
theorem exterior_qfold_koszul_rigidity_ext_fin :
    ∀ (D : ℕ) {N s q m : ℕ}, 1 ≤ q → q + m ≤ D →
      ∀ (ω : Fin s → Alt2FormOn (Fin N → ZMod 2)),
        (∀ c : Fin s → ZMod 2, c ≠ 0 →
          2 * (q + m - 1) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) →
        ∀ (C : QSet s q → ExtAlg N),
          (∀ I, ExtAlg.IsHomog m (C I)) →
          qfoldWedge (fun i => toExtAlg (alt2ToAltForm (ω i))) C = 0 →
          C ∈ trivQFoldSubmodule q m (fun i => toExtAlg (alt2ToAltForm (ω i))) := by
  sorry

/-- Universal all-`(s, k)` exterior symplectic Koszul rigidity over `𝔽₂`:
for every finite-dimensional `𝔽₂`-vector space `E`, every `s ≥ 1`, and every `k ≥ 1`,
if every nonzero `𝔽₂`-linear combination of `ω_0, …, ω_{s-1}` has rank `≥ 2ks + 2` and
`∑ i, ω_i ∧ τ_i = 0` in `Λ^{k+2}(E)`, then `k = 1 → ∀ i, τ_i = 0` and for `k ≥ 2` there exist
symmetric `(k - 2)`-forms `A i j = A j i` with `τ_i = ∑ j, A i j ∧ ω_j`. -/
theorem exterior_kform_koszul_rigidity_all_s_k
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (ω : Fin s → Alt2FormOn E)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (τ : Fin s → AltFormOn E k)
    (hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) :
    (k = 1 → ∀ i, τ i = 0) ∧
    (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2),
      (∀ i j, A i j = A j i) ∧
      ∀ i : Fin s, τ i =
        (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2))) := by
  sorry

/-- Exact `s = 1` symplectic Koszul kernel recurrence: whenever `rank(ω) ≥ 2(k + 2) + 2`,
`dim ker(ω ∧ · on Λ^{k+2}) + dim ker(ω ∧ · on Λ^k) = C(dim E, k)`. -/
theorem finrank_ker_wedgeLeftAlt2_add_two
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) (k : ℕ)
    (hrk : 2 * (k + 2) + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin)) :
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω (k + 2))) +
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) =
      Nat.choose (finrank (ZMod 2) E) k := by
  sorry

/-- Exact all-`k` alternating kernel dimension formula at `s = 1`:
whenever `rank(ω) ≥ 2k + 2`, `dim ker(ω ∧ · on Λ^k) = ∑_{j=1}^{⌊k/2⌋} (-1)^{j-1} C(dim E, k - 2j)`. -/
theorem finrank_ker_wedgeLeftAlt2_eq_alt_sum
    {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (ω : Alt2FormOn E) :
    ∀ k : ℕ, 2 * k + 2 ≤ finrank (ZMod 2) (LinearMap.range ω.bilin) →
      (finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt2 ω k)) : ℤ) =
        ∑ j ∈ Finset.Icc 1 (k / 2), (-1 : ℤ) ^ (j - 1) * (Nat.choose (finrank (ZMod 2) E) (k - 2 * j) : ℤ) := by
  sorry

/-- Pointwise sharpness for all `s ≥ 1` and `k ≥ 1`: on `𝔽₂^{2ks}` there exist `ω_0, …, ω_{s-1}`
whose every nonzero `𝔽₂`-linear combination has exact rank `2ks` and `k`-forms `τ_0, …, τ_{s-1}`
satisfying `∑ i, ω_i ∧ τ_i = 0` that are not Koszul-trivial. -/
theorem galois_kform_obstruction_family_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    ∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2))) := by
  sorry

/-- Exact all-`(s, k)` exterior symplectic Koszul threshold dichotomy (`2ks + 2` vs `2ks`):
positive Koszul rigidity for all `min_rank ≥ 2ks + 2` paired with a non-Koszul syzygy at exact
`min_rank = 2ks` for every `s ≥ 1` and `k ≥ 1`. -/
theorem exterior_kform_koszul_exact_dichotomy_all_s_k (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (∀ {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
      (ω : Fin s → Alt2FormOn E)
      (_hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
        2 * k * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
      (τ : Fin s → AltFormOn E k)
      (_hsyz : ∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0),
      (k = 1 → ∀ i, τ i = 0) ∧
      (∀ (hk2 : 2 ≤ k), ∃ A : Fin s → Fin s → AltFormOn E (k - 2),
        (∀ i j, A i j = A j i) ∧
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2)))) ∧
    (∃ (ω : Fin s → Alt2FormOn (Fin (2 * k * s) → ZMod 2))
      (τ : Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) k),
      (∀ c : Fin s → ZMod 2, c ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)) = 2 * k * s) ∧
      (∑ i : Fin s, wedgeAlt (alt2ToAltForm (ω i)) (τ i) = 0) ∧
      (k = 1 → ∃ i, τ i ≠ 0) ∧
      (∀ (hk2 : 2 ≤ k), ¬ ∃ A : Fin s → Fin s → AltFormOn (Fin (2 * k * s) → ZMod 2) (k - 2),
        ∀ i : Fin s, τ i =
          (∑ j : Fin s, wedgeAlt (A i j) (alt2ToAltForm (ω j))).domDomCongr (finCongr (Nat.sub_add_cancel hk2)))) := by
  sorry

/-! ### Section 3 — Front B: All-Degree Boolean Bridge & Constant-Degree-D Unstructured (2, d - 2) Collapse -/

/-- Exact all-degree `(p, q)` Boolean derivative product law:
for every `p, q : ℕ`, `f ∈ IsDegLe p`, `g ∈ IsDegLe q`,
`f2DerivIter dirs (f * g) x = wedgeAlt (topFormOn p f hf) (topFormOn q g hg) dirs`. -/
theorem f2DerivIter_mul_eq_wedgeAlt {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {p q : ℕ} {f g : E → ZMod 2} (hf : IsDegLe p f) (hg : IsDegLe q g)
    (dirs : Fin (p + q) → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x =
      wedgeAlt (topFormOn p f hf) (topFormOn q g hg) dirs := by
  sorry

/-- Surjective realization of alternating `m`-forms: every `A : AltFormOn E m` on a
finite-dimensional `𝔽₂`-vector space `E` arises as `topFormOn m f hf = A` for some `f ∈ IsDegLe m`. -/
theorem exists_isDegLe_with_topFormOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (m : ℕ) (A : AltFormOn E m) :
    ∃ (f : E → ZMod 2) (hf : IsDegLe m f), topFormOn m f hf = A := by
  sorry

/-- Uniqueness of affine-times-quadratic representations under `min_rank ≥ 2s + 2`:
if `∑ i, (L_i x + d_i) * q_i x = 0` identically, then every `L_i = 0` and every `d_i = 0`. -/
theorem linear_quad_sum_unique {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin)))
    (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2)
    (h0 : ∀ x : E, ∑ i : Fin s, (L i x + d i) * q i x = 0) :
    (∀ i, L i = 0) ∧ (∀ i, d i = 0) := by
  sorry

/-- Zero-cut downward all-degree Koszul collapse:
under `min_rank(ω) ≥ 2(D - 2)s + 2`, any `IsDegLe 3` sum `∑ i, q_i * P_i` with `q_i ∈ IsDegLe 2`
and `P_i ∈ IsDegLe k` (`k ≤ D - 2`) equals `∑ i, (L_i + d_i) * q_i` for linear `L_i` and scalar `d_i`. -/
theorem downward_koszul_collapse_to_deg3 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {s D : ℕ}
    (q : Fin s → E → ZMod 2) (hq : ∀ i, IsDegLe 2 (q i))
    (ω : Fin s → Alt2FormOn E) (hω : ∀ i x y, (ω i).bilin x y = polarForm (q i) x y)
    (hrk : ∀ c : Fin s → ZMod 2, c ≠ 0 →
      2 * (D - 2) * s + 2 ≤ finrank (ZMod 2) (LinearMap.range (∑ i : Fin s, c i • (ω i).bilin))) :
    ∀ (k : ℕ), k ≤ D - 2 →
      ∀ (P : Fin s → E → ZMod 2), (∀ i, IsDegLe k (P i)) →
        IsDegLe 3 (fun x => ∑ i : Fin s, q i x * P i x) →
        ∃ (L : Fin s → E →ₗ[ZMod 2] ZMod 2) (d : Fin s → ZMod 2),
          ∀ x : E, ∑ i : Fin s, q i x * P i x = ∑ i : Fin s, (L i x + d i) * q i x := by
  sorry

/-- Constant-degree-`D` unstructured `(2, d - 2)` circuit collapse to degree `≤ 3`:
for any `D ≥ 4`, `IsDeg3OrUnstructured2DProgram D P`, and `nonDeg3GateCount P ≤ t`, there exist a
subspace `W₂ ≤ 𝔽₂^N` of codimension `≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t` and a program
`P'` of equal gate count whose wires all have degree `≤ 3` on `W₂`, with `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`,
reproducing every globally `IsDegLe 3` affine wire combination of `P` on `W₂`. -/
theorem unstructured_const_deg_D_collapse_to_deg3 {N m D t : ℕ} (hD : 4 ≤ D)
    (P : MCProgram N m) (h2D : IsDeg3OrUnstructured2DProgram D P) (hcnt : nonDeg3GateCount P ≤ t) :
    ∃ (W₂ : Submodule (ZMod 2) (Fin N → ZMod 2)) (P' : MCProgram N m),
      N - finrank (ZMod 2) W₂ ≤ (D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t ∧
      (∀ i : Fin (N + m), IsDegLe 3 (fun x : W₂ => P'.wireZ2 i x.1)) ∧
      (∀ i : Fin (N + m), (∀ x : W₂, P'.wireZ2 i x.1 = P.wireZ2 i x.1) ∨ (∀ x : W₂, P'.wireZ2 i x.1 = 0)) ∧
      degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2 ∧
      (∀ (c₀ : ZMod 2) (α : Fin (N + m) → ZMod 2),
        IsDegLe 3 (fun x : Fin N → ZMod 2 => c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x) →
        ∃ (c' : ZMod 2) (β : Fin (N + m) → ZMod 2),
          ∀ x : W₂, c₀ + ∑ j : Fin (N + m), α j * P.wireZ2 j x.1 = c' + ∑ j : Fin (N + m), β j * P'.wireZ2 j x.1) := by
  sorry

/-- Constant-degree-`D` unstructured `(2, d - 2)` `MM_n` tensor-rank extraction bound. -/
theorem track39_const_deg_D_unstructured_mm {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n + n * n) (n * n)) (hcomp : C.computes (f2MM n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize := by
  sorry

/-- Constant-degree-`D` unstructured `(2, d - 2)` binary matrix squaring `f2MatSq n`
tensor-rank extraction bound. -/
theorem track39_const_deg_D_unstructured_matsq_quarter_nsq {n D t : ℕ} (hD : 4 ≤ D)
    (C : MCCircuit (n * n) (n * n)) (hcomp : C.computes (f2MatSq n))
    (h2D : IsDeg3OrUnstructured2DProgram D C.program) (hcnt : nonDeg3GateCount C.program ≤ t) :
    f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2 + ((D - 2) * (t * (t + 1) / 2) + 2 * t ^ 2 + t))) ≤
      3150 * C.mcSize := by
  sorry

/-! ### Section 4 — Front C: Cubic × Cubic Degree-6 Rigidity (Λ³ ∧ Λ³ → Λ⁶) -/

/-- Exact `(3, 3)` degree-6 Boolean derivative bridge for products of degree-`≤ 3` functions. -/
theorem f2DerivIter_six_cubic_mul_cubic {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {f g : E → ZMod 2} (hf : IsDegLe 3 f) (hg : IsDegLe 3 g) (dirs : Fin 6 → E) (x : E) :
    f2DerivIter dirs (fun z => f z * g z) x = wedgeAlt (topFormOn 3 f hf) (topFormOn 3 g hg) dirs := by
  sorry

/-- Universal `4 ≤ N ≤ 9` cubic × cubic impossibility wall: for every `4 ≤ N ≤ 9` and every
nonzero `τ ∈ Λ³(𝔽₂^N)`, `2 ≤ finrank (ker (τ ∧ ·))`. -/
theorem cubic_wedge_cubic_wall_4_to_9 {N : ℕ} (hN4 : 4 ≤ N) (hN9 : N ≤ 9)
    (τ : AltFormOn (Fin N → ZMod 2) 3) (hτ : τ ≠ 0) :
    2 ≤ finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) := by
  sorry

/-- Existence of a 4-dimensional pairwise wedge-isotropic subspace of alternating 3-forms
in `Λ³(𝔽₂^9)`. -/
theorem ag23_cartan_isotropic_4dim_f2_9 :
    ∃ τ : Fin 4 → AltFormOn (Fin 9 → ZMod 2) 3,
      LinearIndependent (ZMod 2) τ ∧ ∀ a b : Fin 4, wedgeAlt (τ a) (τ b) = 0 := by
  sorry

/-- Universal cubic × cubic contraction-rank Koszul rigidity (`Λ³ ∧ Λ³ → Λ⁶`):
if `τ ∈ Λ³(E)` is nonzero and `22 ≤ rank(ι_v τ)` for every nonzero `v ∈ E`, then every `u ∈ Λ³(E)`
with `τ ∧ u = 0` satisfies `u = 0 ∨ u = τ`, and `finrank (ker (τ ∧ ·)) = 1`. -/
theorem cubic_wedge_cubic_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (τ : AltFormOn E 3) (hτ : τ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin)) :
    (∀ u : AltFormOn E 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
    finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  sorry

/-- Boolean degree-6 cubic × cubic rigidity corollary: if `c₁, c₂ ∈ IsDegLe 3` and every nonzero
contraction of `topFormOn 3 c₁` has rank `≥ 22`, then `IsDegLe 5 (c₁ * c₂)` implies
`IsDegLe 2 c₂ ∨ IsDegLe 2 (c₁ + c₂)`. -/
theorem cubic_mul_cubic_deg5_koszul_rigidity {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {c₁ c₂ : E → ZMod 2} (hc₁ : IsDegLe 3 c₁) (hc₂ : IsDegLe 3 c₂)
    (hτne : topFormOn 3 c₁ hc₁ ≠ 0)
    (hrk : ∀ v : E, v ≠ 0 → 22 ≤ finrank (ZMod 2) (LinearMap.range (contractAlt3 (topFormOn 3 c₁ hc₁) v).bilin))
    (h5 : IsDegLe 5 (fun x => c₁ x * c₂ x)) :
    IsDegLe 2 c₂ ∨ IsDegLe 2 (fun x => c₁ x + c₂ x) := by
  sorry

/-- Existence of an alternating 3-form on `𝔽₂^{3m}` (`m ≥ 1`) whose interior contraction
along every nonzero vector has exact symplectic rank `2m`. -/
theorem galois_det3_contraction_rank_exact (m : ℕ) (hm : 1 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      ∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m := by
  sorry

/-- Infinite non-vacuous rigidity family (`m ≥ 11`, `N = 3m ≥ 33`):
for every `m ≥ 11`, there exists `τ ∈ Λ³(𝔽₂^{3m})` with uniform nonzero contraction rank `2m`
satisfying `τ ∧ u = 0 → u = 0 ∨ u = τ` and `finrank (ker (τ ∧ ·)) = 1`. -/
theorem galois_det3_koszul_rigidity_all_m_ge_11 (m : ℕ) (hm : 11 ≤ m) :
    ∃ τ : AltFormOn (Fin (3 * m) → ZMod 2) 3,
      (∀ v : Fin (3 * m) → ZMod 2, v ≠ 0 →
        finrank (ZMod 2) (LinearMap.range (contractAlt3 τ v).bilin) = 2 * m) ∧
      (∀ u : AltFormOn (Fin (3 * m) → ZMod 2) 3, wedgeAlt τ u = 0 → u = 0 ∨ u = τ) ∧
      finrank (ZMod 2) (LinearMap.ker (wedgeLeftAlt3 τ)) = 1 := by
  sorry

end UniversalKoszul
