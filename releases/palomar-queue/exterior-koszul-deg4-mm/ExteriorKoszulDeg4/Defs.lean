module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExteriorKoszulDeg4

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

/-- Integer Walsh sum `∑ x, (-1)^{f x}` of a Boolean function `f : E → ZMod 2`. -/
def walshZ2 {E : Type*} [Fintype E] (f : E → ZMod 2) : ℤ :=
  ∑ x : E, z2Sign (f x)

/-! ### Exterior Alternating 2-Forms, Wedge Products, & 4-Form Syzygies Over `𝔽₂` -/

/-- A coordinate-free alternating 2-form on an `𝔽₂`-vector space `E`. -/
structure Alt2FormOn (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] : Type _ where
  bilin : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2
  alt : ∀ x : E, bilin x x = 0

/-- An alternating 2-form on `𝔽₂^N`, represented as a symmetric zero-diagonal `N × N` binary matrix. -/
structure Alt2Form (N : ℕ) : Type where
  mat : Matrix (Fin N) (Fin N) (ZMod 2)
  symm : ∀ i j, mat i j = mat j i
  diag_zero : ∀ i, mat i i = 0

/-- Symplectic rank of `ω : Alt2Form N` (always even). -/
noncomputable def Alt2Form.sympRank {N : ℕ} (ω : Alt2Form N) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' ω.mat))

/-- Zero alternating 2-form on `𝔽₂^N`. -/
def Alt2Form.zero (N : ℕ) : Alt2Form N where
  mat := 0
  symm _ _ := rfl
  diag_zero _ := rfl

/-- Sum of two alternating 2-forms on `𝔽₂^N`. -/
def Alt2Form.add {N : ℕ} (ω₁ ω₂ : Alt2Form N) : Alt2Form N where
  mat := ω₁.mat + ω₂.mat
  symm i j := by simp [ω₁.symm, ω₂.symm]
  diag_zero i := by simp [ω₁.diag_zero, ω₂.diag_zero]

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

/-- Pointwise vanishing in `Λ⁴(𝔽₂^N)` for a sum of `s` wedge pairs `∑_i ω_i ∧ u_i = 0`. -/
def IsFourFormSyzygy {N s : ℕ} (ω u : Fin s → Alt2Form N) : Prop :=
  ∀ a b c d : Fin N, a < b → b < c → c < d →
    ∑ i : Fin s, wedge22Eval (ω i) (u i) a b c d = 0

/-- Koszul-trivial syzygy `u_i = ∑_j α_{ij} ω_j` with symmetric `α : Matrix (Fin s) (Fin s) (ZMod 2)`. -/
def IsKoszulSyzygy {N s : ℕ} (ω u : Fin s → Alt2Form N) : Prop :=
  ∃ α : Matrix (Fin s) (Fin s) (ZMod 2),
    (∀ i j, α i j = α j i) ∧
    (∀ i x y, (u i).mat x y = ∑ j : Fin s, α i j * (ω j).mat x y)

/-- Coordinate-free 4-form syzygy `∑_i ω_i ∧ u_i = 0` in `Λ⁴(E)`. -/
def IsFourFormSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω u : Fin s → Alt2FormOn E) : Prop :=
  ∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i).bilin v₁ v₂ v₃ v₄ = 0

/-- Coordinate-free Koszul-trivial syzygy `u_i = ∑_j α_{ij} ω_j` with symmetric `α`. -/
def IsKoszulSyzygyOn {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω u : Fin s → Alt2FormOn E) : Prop :=
  ∃ α : Matrix (Fin s) (Fin s) (ZMod 2),
    (∀ i j, α i j = α j i) ∧
    (∀ i, (u i).bilin = ∑ j : Fin s, α i j • (ω j).bilin)

/-- The `𝔽₂`-vector space of alternating 4-form syzygies `(u_1, …, u_s)` of `ω : Fin s → Alt2FormOn E`. -/
def syzygySubmodule {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {s : ℕ}
    (ω : Fin s → Alt2FormOn E) :
    Submodule (ZMod 2) (Fin s → (E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)) where
  carrier := { u | (∀ i x, u i x x = 0) ∧
    (∀ v₁ v₂ v₃ v₄ : E, ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i) v₁ v₂ v₃ v₄ = 0) }
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ => Finset.sum_eq_zero fun _ _ => by simp [wedge22EvalBilin]⟩
  add_mem' {u₁ u₂} h1 h2 :=
    ⟨fun i x => by simp [h1.1 i x, h2.1 i x],
     fun v₁ v₂ v₃ v₄ => by
      have ha := h1.2 v₁ v₂ v₃ v₄
      have hb := h2.2 v₁ v₂ v₃ v₄
      have hterm : ∀ i : Fin s,
          wedge22EvalBilin (ω i).bilin ((u₁ + u₂) i) v₁ v₂ v₃ v₄ =
          wedge22EvalBilin (ω i).bilin (u₁ i) v₁ v₂ v₃ v₄ +
          wedge22EvalBilin (ω i).bilin (u₂ i) v₁ v₂ v₃ v₄ := fun i => by
        simp only [wedge22EvalBilin, Pi.add_apply, LinearMap.add_apply, mul_add]
        have h6 : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂ : ZMod 2,
            (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) + (d₁ + d₂) + (e₁ + e₂) + (f₁ + f₂) =
            (a₁ + b₁ + c₁ + d₁ + e₁ + f₁) + (a₂ + b₂ + c₂ + d₂ + e₂ + f₂) := by
          intro a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂
          rw [add_add_add_comm a₁ a₂ b₁ b₂, add_add_add_comm (a₁ + b₁) (a₂ + b₂) c₁ c₂,
            add_add_add_comm (a₁ + b₁ + c₁) (a₂ + b₂ + c₂) d₁ d₂,
            add_add_add_comm (a₁ + b₁ + c₁ + d₁) (a₂ + b₂ + c₂ + d₂) e₁ e₂,
            add_add_add_comm (a₁ + b₁ + c₁ + d₁ + e₁) (a₂ + b₂ + c₂ + d₂ + e₂) f₁ f₂]
        exact h6 _ _ _ _ _ _ _ _ _ _ _ _
      calc ∑ i : Fin s, wedge22EvalBilin (ω i).bilin ((u₁ + u₂) i) v₁ v₂ v₃ v₄
          = (∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u₁ i) v₁ v₂ v₃ v₄) +
            (∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u₂ i) v₁ v₂ v₃ v₄) := by
            simp_rw [hterm, Finset.sum_add_distrib]
        _ = 0 := by rw [ha, hb, add_zero]⟩
  smul_mem' c {u} h :=
    ⟨fun i x => by simp [h.1 i x],
     fun v₁ v₂ v₃ v₄ => by
      have ha := h.2 v₁ v₂ v₃ v₄
      have hterm : ∀ i : Fin s,
          wedge22EvalBilin (ω i).bilin ((c • u) i) v₁ v₂ v₃ v₄ =
          c * wedge22EvalBilin (ω i).bilin (u i) v₁ v₂ v₃ v₄ := fun i => by
        have hm : ∀ a b : ZMod 2, a * (c * b) = c * (a * b) := fun a b => by
          rw [← mul_assoc, mul_comm a c, mul_assoc]
        simp only [wedge22EvalBilin, Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_add, hm]
      calc ∑ i : Fin s, wedge22EvalBilin (ω i).bilin ((c • u) i) v₁ v₂ v₃ v₄
          = c * ∑ i : Fin s, wedge22EvalBilin (ω i).bilin (u i) v₁ v₂ v₃ v₄ := by
            simp_rw [hterm, ← Finset.mul_sum]
        _ = 0 := by rw [ha, mul_zero]⟩

/-! ### Unstructured `(2, 2)` Degree-4 Programs & Degree-4 Gate Anatomy -/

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

/-- Product of two disjoint canonical symplectic bent quadratics on `𝔽₂^{4r}`. -/
def disjointBentQuartic (r : ℕ) (x : Fin (4 * r) → ZMod 2) : ZMod 2 :=
  (∑ i : Fin r, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩) *
  (∑ i : Fin r, x ⟨2 * r + 2 * i.val, by omega⟩ * x ⟨2 * r + 2 * i.val + 1, by omega⟩)

/-- Separable `𝔽₂`-rank `≤ R` for a two-argument binary function `P : E → E → 𝔽₂`. -/
def HasSeparableF2RankLe {E : Type*} (P : E → E → ZMod 2) (R : ℕ) : Prop :=
  ∃ (G H : Fin R → E → ZMod 2), ∀ x y, P x y = ∑ t : Fin R, G t x * H t y

end ExteriorKoszulDeg4
