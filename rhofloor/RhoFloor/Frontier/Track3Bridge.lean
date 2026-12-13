module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic

/-!
# Track 3 Bridge & Rim Formalization: Dickson Annihilator Reduction (`MC_{deg ≤ 2}(F2MM_n) ≥ R_{𝔽₂}(⟨n,n,n⟩)/2`),
  Four-Gate Sum-Free Label Lemma, Affine-Square Radical Collapse, & Rim Walls

Self-contained Lean 4 formalization (zero `sorry`, zero custom `axiom`, zero `native_decide`;
axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`).

## Contents
1. **Section 1 — Core Circuit Model, Quadratic Boolean Functions (`IsQuad`), Polarization, & Dickson Normal Form**
2. **Section 2 — [ADVANCE 1] The Dickson Annihilator Reduction: `MC_{deg ≤ 2}(F2MM_n) ≥ (1/2) R_{𝔽₂}(⟨n,n,n⟩)`**
3. **Section 3 — [ADVANCE 2] Track 3 Four-Gate Sum-Free Label Lemma & 9-Gate Post-Prefix Consequence**
4. **Section 4 — [ADVANCE 3] Track 3 Affine-Square Four-Product Identity & Radical Collapse**
5. **Section 5 — [WALL 1] Single-Output Degree-2 Wall: Dickson's Theorem `MC(f) ≤ n / 2` (Depth 1)**
6. **Section 6 — [WALL 2] Idempotence, Degree-3 Breakdown, Cross-Rank-2 Sharpness, & Nonlinear Reuse Walls**
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track3Bridge

open scoped BigOperators Matrix

/-! ## Section 1: Core Definitions, `IsQuad`, Polarization, & Dickson Normal Form -/

/-! ### 1.1 Basic `ZMod 2` and `Bool` Bridges -/

/-- Map a Boolean bit to `𝔽₂`. -/
def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Map an element of `𝔽₂` to `Bool`. -/
def z2ToBool (z : ZMod 2) : Bool := decide (z = 1)

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact absurd rfl hx
  · rfl

lemma boolToZ2_z2ToBool (z : ZMod 2) : boolToZ2 (z2ToBool z) = z := by
  fin_cases z <;> rfl

lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> rfl

lemma boolToZ2_and (a b : Bool) : boolToZ2 (a && b) = boolToZ2 a * boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma boolToZ2_xor (a b : Bool) : boolToZ2 (xor a b) = boolToZ2 a + boolToZ2 b := by
  cases a <;> cases b <;> rfl

lemma z2ToBool_eq_iff (a b : ZMod 2) : z2ToBool a = z2ToBool b ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

/-! ### 1.2 Multiplicative Complexity Circuit Model (aligned with `MulMCAllN.CircuitModel`) -/

/-- Affine Boolean forms have free wiring in the multiplicative complexity model. -/
structure MCAffine (k : ℕ) : Type where
  const : Bool
  mask : Fin k → Bool

def MCAffine.evalZ2 {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : ZMod 2 :=
  boolToZ2 a.const + ∑ i : Fin k, boolToZ2 (a.mask i) * boolToZ2 (v i)

def MCAffine.eval {k : ℕ} (a : MCAffine k) (v : Fin k → Bool) : Bool :=
  z2ToBool (a.evalZ2 v)

structure MCGate (n g : ℕ) : Type where
  lhs : MCAffine (n + g)
  rhs : MCAffine (n + g)

inductive MCProgram (n : ℕ) : ℕ → Type where
  | empty : MCProgram n 0
  | gate {g : ℕ} (prev : MCProgram n g) (line : MCGate n g) : MCProgram n (g + 1)

structure MCCircuit (n m : ℕ) : Type where
  mcSize : ℕ
  program : MCProgram n mcSize
  outputs : Fin m → MCAffine (n + mcSize)

def MCProgram.allWires {n : ℕ} : ∀ {g : ℕ}, MCProgram n g → (Fin n → Bool) → Fin (n + g) → Bool
  | 0, .empty, x => x
  | _ + 1, .gate prev line, x =>
      let w := prev.allWires x
      Fin.snoc w (line.lhs.eval w && line.rhs.eval w)

def MCCircuit.eval {n m : ℕ} (C : MCCircuit n m) (x : Fin n → Bool) : Fin m → Bool :=
  fun j => (C.outputs j).eval (C.program.allWires x)

def MCCircuit.computes {n m : ℕ} (C : MCCircuit n m) (F : (Fin n → Bool) → Fin m → Bool) : Prop :=
  ∀ x, C.eval x = F x

/-- Multiplicative depth of an affine form given wire depths. -/
def affDepth {k : ℕ} (dep : Fin k → ℕ) (L : MCAffine k) : ℕ :=
  (Finset.univ.filter fun i : Fin k => L.mask i = true).sup dep

def progWireDepth {n : ℕ} : {k : ℕ} → MCProgram n k → Fin (n + k) → ℕ
  | 0, .empty => fun _ => 0
  | _ + 1, .gate prev gate =>
      let dep := progWireDepth prev
      let gdep := 1 + max (affDepth dep gate.lhs) (affDepth dep gate.rhs)
      Fin.snoc (α := fun _ => ℕ) dep gdep

def progMultDepth {n k : ℕ} (P : MCProgram n k) : ℕ :=
  Finset.univ.sup (progWireDepth P)

def mcCircuit_multDepth {n m : ℕ} (C : MCCircuit n m) : ℕ :=
  progMultDepth C.program

/-- Binary matrix multiplication `F2MM_{p,k,q}` (row-major inputs and outputs). -/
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

/-- Square `n × n` binary matrix multiplication `F2MM_n`. -/
abbrev f2MM (n : ℕ) : (Fin (n * n + n * n) → Bool) → Fin (n * n) → Bool := f2MMRect n n n

lemma foldl_xor_eq_sum {k : ℕ} (g : Fin k → Bool) :
    ∀ (l : List (Fin k)) (init : Bool),
      boolToZ2 (l.foldl (fun acc r => xor acc (g r)) init) =
        boolToZ2 init + (l.map fun r => boolToZ2 (g r)).sum := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZ2_xor, add_assoc]

lemma list_finRange_map_sum {k : ℕ} (h : Fin k → ZMod 2) :
    ((List.finRange k).map h).sum = ∑ r : Fin k, h r := by
  rw [← Fin.sum_univ_def]

lemma boolToZ2_f2MM_eq_sum (n : ℕ) (x : Fin (n * n + n * n) → ZMod 2) (i j : Fin n) :
    boolToZ2 (f2MM n (fun k => z2ToBool (x k)) ⟨i.1 * n + j.1, by
      have hi := i.isLt; have hj := j.isLt
      calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left hj _
        _ = (i.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hi⟩) =
      ∑ r : Fin n,
        x (Fin.castAdd (n * n) ⟨i.1 * n + r.1, by
          have hi := i.isLt; have hr := r.isLt
          calc i.1 * n + r.1 < i.1 * n + n := Nat.add_lt_add_left hr _
            _ = (i.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hi⟩) *
        x (Fin.natAdd (n * n) ⟨r.1 * n + j.1, by
          have hr := r.isLt; have hj := j.isLt
          calc r.1 * n + j.1 < r.1 * n + n := Nat.add_lt_add_left hj _
            _ = (r.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hr⟩) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  unfold f2MM f2MMRect
  simp only [hn, ↓reduceDIte]
  have hdiv : (i.1 * n + j.1) / n = i.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.1 * n + j.1) % n = j.1 := by
    rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [foldl_xor_eq_sum]
  have hf0 : boolToZ2 false = 0 := rfl
  rw [hf0, zero_add, list_finRange_map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [boolToZ2_and, boolToZ2_z2ToBool, boolToZ2_z2ToBool]
  congr 2 <;> exact Fin.ext (by simp [hdiv, hmod])

/-! ### 1.3 Discrete Derivatives, `IsQuad`, `IsDeg2Program`, and Polarization -/

/-- Discrete directional derivative over `𝔽₂`. -/
def f2Deriv {E : Type*} [AddCommGroup E] (a : E) (f : E → ZMod 2) : E → ZMod 2 :=
  fun x => f (x + a) + f x

/-- Semantic Boolean degree `≤ 2`: all third discrete derivatives vanish. -/
def IsQuad {E : Type*} [AddCommGroup E] (f : E → ZMod 2) : Prop :=
  ∀ a b c : E, f2Deriv a (f2Deriv b (f2Deriv c f)) = 0

/-- Every wire of an `MCProgram` has semantic Boolean degree `≤ 2`. -/
def IsDeg2Program {d m : ℕ} (P : MCProgram d m) : Prop :=
  ∀ i : Fin (d + m),
    IsQuad (fun x : Fin d → ZMod 2 => boolToZ2 (P.allWires (fun j => z2ToBool (x j)) i))

/-- Alternating bilinear polar form of a Boolean function `f : E → 𝔽₂`. -/
def polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) : ZMod 2 :=
  f (x + y) + f x + f y + f 0

/-- Symplectic polar matrix of `f : (Fin N → 𝔽₂) → 𝔽₂`. -/
def polarMatrix {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) : Matrix (Fin N) (Fin N) (ZMod 2) :=
  fun i j => polarForm f (Pi.single i 1) (Pi.single j 1)

lemma f2Deriv_zero {E : Type*} [AddCommGroup E] (a : E) :
    f2Deriv a (0 : E → ZMod 2) = 0 := by
  funext x; simp [f2Deriv]

lemma f2Deriv_const {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) :
    f2Deriv a (fun _ : E => c) = 0 := by
  funext x; exact zmod2_add_self c

lemma f2Deriv_add {E : Type*} [AddCommGroup E] (a : E) (f g : E → ZMod 2) :
    f2Deriv a (f + g) = f2Deriv a f + f2Deriv a g := by
  funext x
  simp only [f2Deriv, Pi.add_apply]
  ring

lemma f2Deriv_smul {E : Type*} [AddCommGroup E] (a : E) (c : ZMod 2) (f : E → ZMod 2) :
    f2Deriv a (fun x => c * f x) = fun x => c * f2Deriv a f x := by
  funext x
  simp only [f2Deriv]
  ring

lemma f2Deriv_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (a : E) (L : E →ₗ[ZMod 2] ZMod 2) :
    f2Deriv a L = fun _ => L a := by
  funext x
  simp only [f2Deriv, map_add]
  have := zmod2_add_self (L x)
  calc L x + L a + L x = (L x + L x) + L a := by ring
    _ = L a := by rw [this, zero_add]

lemma isQuad_const {E : Type*} [AddCommGroup E] (c : ZMod 2) :
    IsQuad (fun _ : E => c) := by
  intro a b c'
  rw [f2Deriv_const, f2Deriv_zero, f2Deriv_zero]

lemma isQuad_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (L : E →ₗ[ZMod 2] ZMod 2) :
    IsQuad L := by
  intro a b c
  rw [f2Deriv_linear, f2Deriv_const, f2Deriv_zero]

lemma isQuad_add {E : Type*} [AddCommGroup E] {f g : E → ZMod 2}
    (hf : IsQuad f) (hg : IsQuad g) : IsQuad (f + g) := by
  intro a b c
  rw [f2Deriv_add, f2Deriv_add, f2Deriv_add, hf a b c, hg a b c, add_zero]

lemma isQuad_smul {E : Type*} [AddCommGroup E] (c : ZMod 2) {f : E → ZMod 2}
    (hf : IsQuad f) : IsQuad (fun x => c * f x) := by
  intro a b d
  rw [f2Deriv_smul, f2Deriv_smul, f2Deriv_smul, hf a b d]
  funext x; simp

lemma isQuad_sum {E ι : Type*} [AddCommGroup E] (s : Finset ι) (f : ι → E → ZMod 2)
    (hf : ∀ i ∈ s, IsQuad (f i)) :
    IsQuad (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuad_const (E := E) 0
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = f a + (fun x => ∑ i ∈ s, f i x) := by
        funext x; simp [Finset.sum_insert ha]
      rw [h1]
      exact isQuad_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isQuad_mul_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L₁ L₂ : E →ₗ[ZMod 2] ZMod 2) :
    IsQuad (fun x => L₁ x * L₂ x) := by
  intro a b c
  funext x
  simp only [f2Deriv, Pi.zero_apply, map_add]
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  have h8 : (8 : ZMod 2) = 0 := rfl
  simp [h2, h4, h8]

lemma isQuad_mul_affine {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (c₁ c₂ : ZMod 2) (L₁ L₂ : E →ₗ[ZMod 2] ZMod 2) :
    IsQuad (fun x => (c₁ + L₁ x) * (c₂ + L₂ x)) := by
  have h : (fun x => (c₁ + L₁ x) * (c₂ + L₂ x)) =
      (fun _ => c₁ * c₂) + (fun x => c₁ * L₂ x) + (fun x => c₂ * L₁ x) + (fun x => L₁ x * L₂ x) := by
    funext x; simp only [Pi.add_apply]; ring
  rw [h]
  exact isQuad_add (isQuad_add (isQuad_add (isQuad_const _) (isQuad_smul _ (isQuad_linear L₂)))
    (isQuad_smul _ (isQuad_linear L₁))) (isQuad_mul_linear L₁ L₂)

lemma f2Deriv_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) (a : E') (f : E → ZMod 2) :
    f2Deriv a (fun x => f (Φ x + s)) = fun x => f2Deriv (Φ a) f (Φ x + s) := by
  funext x
  simp only [f2Deriv, map_add]
  congr 2; abel

lemma isQuad_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) {f : E → ZMod 2} (hf : IsQuad f) :
    IsQuad (fun x => f (Φ x + s)) := by
  intro a b c
  rw [f2Deriv_comp_affine, f2Deriv_comp_affine, f2Deriv_comp_affine]
  funext x
  have h := congrFun (hf (Φ a) (Φ b) (Φ c)) (Φ x + s)
  exact h

lemma f2Deriv_two_eq {E : Type*} [AddCommGroup E] (a b : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b f) x = f (x + a + b) + f (x + a) + f (x + b) + f x := by
  simp only [f2Deriv]
  have h : x + a + b = x + b + a := by abel
  rw [h]
  ring

lemma f2Deriv_three_eq {E : Type*} [AddCommGroup E] (a b c : E) (f : E → ZMod 2) (x : E) :
    f2Deriv a (f2Deriv b (f2Deriv c f)) x =
      f (x + a + b + c) + f (x + a + b) + f (x + a + c) + f (x + b + c) +
      f (x + a) + f (x + b) + f (x + c) + f x := by
  simp only [f2Deriv]
  have h1 : x + a + b + c = x + c + b + a := by abel
  have h2 : x + a + b = x + b + a := by abel
  have h3 : x + a + c = x + c + a := by abel
  have h4 : x + b + c = x + c + b := by abel
  rw [h1, h2, h3, h4]
  ring

lemma polarForm_self {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (x : E) : polarForm f x x = 0 := by
  unfold polarForm
  have hx : x + x = 0 := by
    calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
      _ = ((1 : ZMod 2) + 1) • x := by rw [← add_smul]
      _ = 0 := by rw [zmod2_one_add_one, zero_smul]
  rw [hx]
  calc f 0 + f x + f x + f 0 = (f 0 + f 0) + (f x + f x) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_symm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    polarForm f x y = polarForm f y x := by
  unfold polarForm
  rw [add_comm x y]
  ring

lemma polarForm_zero_left {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (y : E) :
    polarForm f 0 y = 0 := by
  unfold polarForm
  rw [zero_add]
  calc f y + f 0 + f y + f 0 = (f y + f y) + (f 0 + f 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_zero_right {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x : E) :
    polarForm f x 0 = 0 := by
  rw [polarForm_symm, polarForm_zero_left]

lemma polarForm_add_left {E : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsQuad f)
    (x₁ x₂ y : E) :
    polarForm f (x₁ + x₂) y = polarForm f x₁ y + polarForm f x₂ y := by
  have h := congrFun (hf x₁ x₂ y) 0
  rw [f2Deriv_three_eq] at h
  simp only [Pi.zero_apply, zero_add] at h
  unfold polarForm
  have hsum :
      (f (x₁ + x₂ + y) + f (x₁ + x₂) + f y + f 0) +
      (f (x₁ + y) + f x₁ + f y + f 0) +
      (f (x₂ + y) + f x₂ + f y + f 0) =
      f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
      f x₁ + f x₂ + f y + f 0 := by
    have hy : f y + f y = 0 := zmod2_add_self (f y)
    have h0 : f 0 + f 0 = 0 := zmod2_add_self (f 0)
    calc (f (x₁ + x₂ + y) + f (x₁ + x₂) + f y + f 0) +
          (f (x₁ + y) + f x₁ + f y + f 0) +
          (f (x₂ + y) + f x₂ + f y + f 0)
        = f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
          f x₁ + f x₂ + f y + f 0 + (f y + f y) + (f 0 + f 0) := by ring
      _ = f (x₁ + x₂ + y) + f (x₁ + x₂) + f (x₁ + y) + f (x₂ + y) +
          f x₁ + f x₂ + f y + f 0 := by rw [hy, h0, add_zero, add_zero]
  have hz : polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₂ y) = 0 := by
    unfold polarForm
    rw [← add_assoc, hsum, h]
  calc polarForm f (x₁ + x₂) y
      = polarForm f (x₁ + x₂) y + (polarForm f x₁ y + polarForm f x₂ y) +
        (polarForm f x₁ y + polarForm f x₂ y) := by
          rw [add_assoc, zmod2_add_self, add_zero]
    _ = polarForm f x₁ y + polarForm f x₂ y := by rw [hz, zero_add]

lemma polarForm_add_right {E : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsQuad f)
    (x y₁ y₂ : E) :
    polarForm f x (y₁ + y₂) = polarForm f x y₁ + polarForm f x y₂ := by
  rw [polarForm_symm, polarForm_add_left hf, polarForm_symm f y₁ x, polarForm_symm f y₂ x]

lemma polarForm_smul_left {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (c : ZMod 2) (x y : E) :
    polarForm f (c • x) y = c * polarForm f x y := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [polarForm_zero_left]
  · simp

lemma polarForm_smul_right {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (c : ZMod 2) (x y : E) :
    polarForm f x (c • y) = c * polarForm f x y := by
  rw [polarForm_symm, polarForm_smul_left, polarForm_symm]

lemma polarForm_sum_left {E ι : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsQuad f)
    (s : Finset ι) (v : ι → E) (y : E) :
    polarForm f (∑ i ∈ s, v i) y = ∑ i ∈ s, polarForm f (v i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polarForm_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, polarForm_add_left hf, ih]

lemma polarForm_sum_right {E ι : Type*} [AddCommGroup E] {f : E → ZMod 2} (hf : IsQuad f)
    (x : E) (s : Finset ι) (v : ι → E) :
    polarForm f x (∑ i ∈ s, v i) = ∑ i ∈ s, polarForm f x (v i) := by
  rw [polarForm_symm, polarForm_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => polarForm_symm _ _ _

lemma polarForm_add_fn {E : Type*} [AddCommGroup E] (f g : E → ZMod 2) (x y : E) :
    polarForm (f + g) x y = polarForm f x y + polarForm g x y := by
  unfold polarForm
  simp only [Pi.add_apply]
  ring

lemma polarForm_const {E : Type*} [AddCommGroup E] (c : ZMod 2) (x y : E) :
    polarForm (fun _ => c) x y = 0 := by
  unfold polarForm
  have hc := zmod2_add_self c
  calc c + c + c + c = (c + c) + (c + c) := by ring
    _ = 0 := by rw [hc, add_zero]

lemma polarForm_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (x y : E) :
    polarForm L x y = 0 := by
  unfold polarForm
  simp only [map_add, map_zero, add_zero]
  calc L x + L y + L x + L y = (L x + L x) + (L y + L y) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polarForm_smul_fn {E : Type*} [AddCommGroup E] (c : ZMod 2) (f : E → ZMod 2) (x y : E) :
    polarForm (fun z => c * f z) x y = c * polarForm f x y := by
  unfold polarForm; ring

lemma polarForm_sum_fn {E ι : Type*} [AddCommGroup E] (s : Finset ι)
    (f : ι → E → ZMod 2) (x y : E) :
    polarForm (fun z => ∑ i ∈ s, f i z) x y = ∑ i ∈ s, polarForm (f i) x y := by
  unfold polarForm
  simp only [← Finset.sum_add_distrib]

lemma polarForm_mul_linear {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (L₁ L₂ : E →ₗ[ZMod 2] ZMod 2) (x y : E) :
    polarForm (fun z => L₁ z * L₂ z) x y = L₁ x * L₂ y + L₂ x * L₁ y := by
  unfold polarForm
  simp only [map_add, map_zero, mul_zero, add_zero]
  have h1 : L₁ x * L₂ x + L₁ x * L₂ x = 0 := zmod2_add_self _
  have h2 : L₁ y * L₂ y + L₁ y * L₂ y = 0 := zmod2_add_self _
  calc (L₁ x + L₁ y) * (L₂ x + L₂ y) + L₁ x * L₂ x + L₁ y * L₂ y
      = L₁ x * L₂ y + L₂ x * L₁ y + (L₁ x * L₂ x + L₁ x * L₂ x) + (L₁ y * L₂ y + L₁ y * L₂ y) := by ring
    _ = L₁ x * L₂ y + L₂ x * L₁ y := by rw [h1, h2, add_zero, add_zero]

lemma polarForm_comp_affine {E E' : Type*} [AddCommGroup E] [AddCommGroup E']
    [Module (ZMod 2) E] [Module (ZMod 2) E']
    (Φ : E' →ₗ[ZMod 2] E) (s : E) {f : E → ZMod 2} (hf : IsQuad f) (x y : E') :
    polarForm (fun z => f (Φ z + s)) x y = polarForm f (Φ x) (Φ y) := by
  have h := congrFun (hf s (Φ x) (Φ y)) 0
  rw [f2Deriv_three_eq] at h
  simp only [Pi.zero_apply, zero_add] at h
  have h1 : f (s + Φ x + Φ y) = f (Φ (x + y) + s) := by
    congr 1; rw [map_add]; abel
  have h2 : f (s + Φ x) = f (Φ x + s) := by congr 1; abel
  have h3 : f (s + Φ y) = f (Φ y + s) := by congr 1; abel
  have h4 : f (Φ x + Φ y) = f (Φ x + Φ y) := rfl
  rw [h1, h2, h3] at h
  unfold polarForm
  simp only [map_zero, zero_add]
  have hsum :
      (f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s) +
      (f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0) = 0 := by
    calc (f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s) +
          (f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0)
        = f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f (Φ x + Φ y) +
          f s + f (Φ x) + f (Φ y) + f 0 := by ring
      _ = 0 := h
  set A := f (Φ (x + y) + s) + f (Φ x + s) + f (Φ y + s) + f s
  set B := f (Φ x + Φ y) + f (Φ x) + f (Φ y) + f 0
  calc A = A + (B + B) := by rw [zmod2_add_self, add_zero]
    _ = (A + B) + B := by ring
    _ = B := by rw [hsum, zero_add]

lemma eval_add_polarForm {E : Type*} [AddCommGroup E] (f : E → ZMod 2) (x y : E) :
    f (x + y) = f x + f y + f 0 + polarForm f x y := by
  unfold polarForm
  have hx := zmod2_add_self (f x)
  have hy := zmod2_add_self (f y)
  have h0 := zmod2_add_self (f 0)
  calc f (x + y) = f (x + y) + (f x + f x) + (f y + f y) + (f 0 + f 0) := by
        rw [hx, hy, h0, add_zero, add_zero, add_zero]
    _ = f x + f y + f 0 + (f (x + y) + f x + f y + f 0) := by ring

lemma eval_smul_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : E → ZMod 2) (a : ZMod 2) (x : E) :
    f (a • x) = f 0 + a * (f x + f 0) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp
  · simp only [one_smul, one_mul]
    calc f x = (f 0 + f 0) + f x := by rw [zmod2_add_self, zero_add]
      _ = f 0 + (f x + f 0) := by ring

lemma pi_eq_sum_single {N : ℕ} (x : Fin N → ZMod 2) :
    x = ∑ i : Fin N, x i • Pi.single i (1 : ZMod 2) := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma polarForm_eq_sum_polarMatrix {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2} (hf : IsQuad f)
    (x y : Fin N → ZMod 2) :
    polarForm f x y = ∑ i : Fin N, ∑ j : Fin N, x i * y j * polarMatrix f i j := by
  conv_lhs => rw [pi_eq_sum_single x, pi_eq_sum_single y]
  rw [polarForm_sum_left hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarForm_sum_right hf]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarForm_smul_left, polarForm_smul_right]
  unfold polarMatrix
  ring

/-- A function `f : (Fin N → 𝔽₂) → 𝔽₂` is affine if it is constant plus a linear combination. -/
def IsAffine {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (l : Fin N → ZMod 2), ∀ x, f x = c + ∑ i : Fin N, l i * x i

lemma isAffine_iff_polarForm_eq_zero {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2} :
    IsAffine f ↔ polarForm f = 0 := by
  constructor
  · rintro ⟨c, l, hf⟩
    funext x y
    simp only [Pi.zero_apply]
    unfold polarForm
    simp only [hf, Pi.add_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hl : (∑ i : Fin N, l i * (x i + y i)) =
        (∑ i : Fin N, l i * x i) + (∑ i : Fin N, l i * y i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hl]
    set sx := ∑ i : Fin N, l i * x i
    set sy := ∑ i : Fin N, l i * y i
    calc c + (sx + sy) + (c + sx) + (c + sy) + c
        = (c + c) + (c + c) + (sx + sx) + (sy + sy) := by ring
      _ = 0 := by simp [zmod2_add_self]
  · intro hpf
    refine ⟨f 0, fun i => f (Pi.single i 1) + f 0, fun x => ?_⟩
    have hadd : ∀ u v : Fin N → ZMod 2, f (u + v) + f 0 = (f u + f 0) + (f v + f 0) := by
      intro u v
      have h0 := congrFun (congrFun hpf u) v
      simp only [Pi.zero_apply] at h0
      have := eval_add_polarForm f u v
      rw [h0, add_zero] at this
      rw [this]
      have hf0 := zmod2_add_self (f 0)
      calc f u + f v + f 0 + f 0 = f u + f v + (f 0 + f 0) := by ring
        _ = f u + f v := by rw [hf0, add_zero]
        _ = (f u + f 0) + (f v + f 0) := by
            calc f u + f v = f u + f v + (f 0 + f 0) := by rw [hf0, add_zero]
              _ = (f u + f 0) + (f v + f 0) := by ring
    have hsum : ∀ (s : Finset (Fin N)) (v : Fin N → Fin N → ZMod 2),
        f (∑ i ∈ s, v i) + f 0 = ∑ i ∈ s, (f (v i) + f 0) := by
      intro s v
      classical
      induction s using Finset.induction_on with
      | empty => simp [zmod2_add_self]
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
    have hx := hsum Finset.univ (fun i => x i • Pi.single i (1 : ZMod 2))
    rw [← pi_eq_sum_single x] at hx
    have hterm : ∀ i : Fin N, f (x i • Pi.single i (1 : ZMod 2)) + f 0 =
        (f (Pi.single i 1) + f 0) * x i := by
      intro i
      rw [eval_smul_zmod2 f]
      calc f 0 + x i * (f (Pi.single i 1) + f 0) + f 0
          = (f 0 + f 0) + (f (Pi.single i 1) + f 0) * x i := by ring
        _ = (f (Pi.single i 1) + f 0) * x i := by rw [zmod2_add_self, zero_add]
    simp_rw [hterm] at hx
    calc f x = f 0 + (f x + f 0) := by
          calc f x = (f 0 + f 0) + f x := by rw [zmod2_add_self, zero_add]
            _ = f 0 + (f x + f 0) := by ring
      _ = f 0 + ∑ i : Fin N, (f (Pi.single i 1) + f 0) * x i := by rw [hx]

/-- Coordinate linear functional on `Fin N → 𝔽₂`. -/
def coordLin {N : ℕ} (i : Fin N) : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact equivalence between semantic `IsQuad` (3rd derivative = 0) and explicit degree-`≤ 2` ANF. -/
theorem isQuad_iff_poly {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) :
    IsQuad f ↔
      ∃ (c : ZMod 2) (l : Fin N → ZMod 2) (q : Fin N → Fin N → ZMod 2),
        ∀ x, f x = c + ∑ i : Fin N, l i * x i +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            q i j * x i * x j := by
  constructor
  · intro hf
    let q : Fin N → Fin N → ZMod 2 := polarMatrix f
    let Q : (Fin N → ZMod 2) → ZMod 2 := fun x =>
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        q i j * x i * x j
    have hQ_quad : IsQuad Q := by
      refine isQuad_sum Finset.univ _ fun i _ => ?_
      refine isQuad_sum _ _ fun j _ => ?_
      have h : (fun x : Fin N → ZMod 2 => q i j * x i * x j) =
          fun x => q i j * (coordLin i x * coordLin j x) := by
        funext x; simp [coordLin, mul_assoc]
      rw [h]
      exact isQuad_smul _ (isQuad_mul_linear _ _)
    have hQ_polar : ∀ a b : Fin N, polarMatrix Q a b = polarMatrix f a b := by
      intro a b
      unfold polarMatrix
      change polarForm (fun x => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        q i j * x i * x j) (Pi.single a 1) (Pi.single b 1) = polarForm f (Pi.single a 1) (Pi.single b 1)
      rw [polarForm_sum_fn]
      have hinner : ∀ i : Fin N,
          polarForm (fun x => ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), q i j * x i * x j)
            (Pi.single a 1) (Pi.single b 1) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
            q i j * ((Pi.single (M := fun _ => ZMod 2) a (1 : ZMod 2) i) *
                     (Pi.single (M := fun _ => ZMod 2) b (1 : ZMod 2) j) +
                     (Pi.single (M := fun _ => ZMod 2) a (1 : ZMod 2) j) *
                     (Pi.single (M := fun _ => ZMod 2) b (1 : ZMod 2) i)) := by
        intro i
        rw [polarForm_sum_fn]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hterm : (fun x : Fin N → ZMod 2 => q i j * x i * x j) =
            fun x => q i j * (coordLin i x * coordLin j x) := by
          funext x; simp [coordLin, mul_assoc]
        rw [hterm, polarForm_smul_fn, polarForm_mul_linear]
        rfl
      simp_rw [hinner]
      rcases lt_trichotomy a b with hab | rfl | hba
      · rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [ne_of_lt hab, q, polarMatrix]
          · intro j hj hjb
            have hja : j ≠ a := ne_of_gt (Finset.mem_filter.mp hj).2
            simp [Pi.single_apply, hjb, hja]
          · intro hb
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j hj => ?_
          by_cases hib : i = b
          · have hjgt : b < j := hib ▸ (Finset.mem_filter.mp hj).2
            have hja : j ≠ a := ne_of_gt (lt_trans hab hjgt)
            simp [Pi.single_apply, hia, hja]
          · simp [Pi.single_apply, hia, hib]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · rw [polarForm_self]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
        have hij : i < j := (Finset.mem_filter.mp hj).2
        by_cases hia : i = a
        · subst hia
          have hja : j ≠ i := ne_of_gt hij
          simp [hja]
        · simp [Pi.single_apply, hia]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [ne_of_gt hba, q, polarMatrix, polarForm_symm]
          · intro j hj hja
            have hjb : j ≠ b := ne_of_gt (Finset.mem_filter.mp hj).2
            simp [Pi.single_apply, hja, hjb]
          · intro ha
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hba⟩) ha
        · intro i _ hib
          refine Finset.sum_eq_zero fun j hj => ?_
          by_cases hia : i = a
          · have hjgt : a < j := hia ▸ (Finset.mem_filter.mp hj).2
            have hjb : j ≠ b := ne_of_gt (lt_trans hba hjgt)
            simp [Pi.single_apply, hib, hjb]
          · simp [Pi.single_apply, hia, hib]
        · intro hb; exact absurd (Finset.mem_univ b) hb
    have hdiff_pf : polarForm (f + Q) = 0 := by
      funext x y
      simp only [Pi.zero_apply]
      rw [polarForm_eq_sum_polarMatrix (isQuad_add hf hQ_quad)]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hij : polarMatrix (f + Q) i j = 0 := by
        unfold polarMatrix
        rw [polarForm_add_fn]
        change polarMatrix f i j + polarMatrix Q i j = 0
        rw [hQ_polar i j, zmod2_add_self]
      rw [hij, mul_zero]
    rcases isAffine_iff_polarForm_eq_zero.mpr hdiff_pf with ⟨c, l, hcl⟩
    refine ⟨c, l, q, fun x => ?_⟩
    have hx := hcl x
    simp only [Pi.add_apply] at hx
    calc f x = (f x + Q x) + Q x := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (c + ∑ i : Fin N, l i * x i) + Q x := by rw [hx]
  · rintro ⟨c, l, q, hf⟩
    have hfn : f = (fun _ => c) + (fun x => ∑ i : Fin N, l i * x i) +
        (fun x => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), q i j * x i * x j) := by
      funext x; exact hf x
    rw [hfn]
    refine isQuad_add (isQuad_add (isQuad_const c) ?_) ?_
    · refine isQuad_sum Finset.univ _ fun i _ => ?_
      exact isQuad_smul (l i) (isQuad_linear (coordLin i))
    · refine isQuad_sum Finset.univ _ fun i _ => isQuad_sum _ _ fun j _ => ?_
      have h : (fun x : Fin N → ZMod 2 => q i j * x i * x j) =
          fun x => q i j * (coordLin i x * coordLin j x) := by
        funext x; simp [coordLin, mul_assoc]
      rw [h]
      exact isQuad_smul _ (isQuad_mul_linear _ _)

/-! ### 1.4 Dickson Normal Form Theorem over `𝔽₂` -/

/-- The three canonical linear/constant tails in Dickson's normal form over `𝔽₂`. -/
inductive DicksonTail (N r : ℕ) : Type
  | zero : DicksonTail N r
  | one : DicksonTail N r
  | var (h : 2 * r < N) : DicksonTail N r

/-- Canonical Dickson normal form `∑_{k < r} y_{2k} y_{2k+1} + tail(y)`. -/
def dicksonCanonical (N r : ℕ) (hr : 2 * r ≤ N) (t : DicksonTail N r)
    (y : Fin N → ZMod 2) : ZMod 2 :=
  (∑ k : Fin r, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩) +
    match t with
    | .zero => 0
    | .one => 1
    | .var h => y ⟨2 * r, h⟩

/-- Linear equivalence on `Fin N → 𝔽₂` induced by a coordinate permutation `σ`. -/
def permLinearEquiv {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun y k := y (σ.symm k)
  invFun y k := y (σ k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := by funext k; simp
  right_inv y := by funext k; simp

lemma permLinearEquiv_single {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    permLinearEquiv σ (Pi.single i (1 : ZMod 2)) = Pi.single (σ i) (1 : ZMod 2) := by
  funext k
  simp only [permLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  by_cases h : k = σ i
  · subst h; simp
  · have h' : σ.symm k ≠ i := fun hh => h (by rw [← hh, Equiv.apply_symm_apply])
    simp [h, h']

/-- Elementary involution shearing coordinate `0` by a linear form on coordinates `≠ 0`. -/
def affineUnitShear {N : ℕ} (hN : 0 < N) (l : Fin N → ZMod 2) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun y i :=
    if i.1 = 0 then
      y ⟨0, hN⟩ + ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * y k
    else y i
  invFun y i :=
    if i.1 = 0 then
      y ⟨0, hN⟩ + ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * y k
    else y i
  map_add' x y := by
    funext i
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte, Pi.add_apply]
      have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * (x k + y k)) =
          (∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * x k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * y k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]; ring
    · simp [hi]
  map_smul' c x := by
    funext i
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    · simp [hi]
  left_inv y := by
    funext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
      subst hi0
      simp only [↓reduceIte]
      have hcongr : (∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0),
          l k * (if k.1 = 0 then y ⟨0, hN⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 ≠ 0), l j * y j else y k)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * y k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k.1 ≠ 0 := (Finset.mem_filter.mp hk).2
        simp [hk0]
      rw [hcongr, add_assoc, zmod2_add_self, add_zero]
    · simp [hi]
  right_inv y := by
    funext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hN⟩ := Fin.ext hi
      subst hi0
      simp only [↓reduceIte]
      have hcongr : (∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0),
          l k * (if k.1 = 0 then y ⟨0, hN⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 ≠ 0), l j * y j else y k)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l k * y k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k.1 ≠ 0 := (Finset.mem_filter.mp hk).2
        simp [hk0]
      rw [hcongr, add_assoc, zmod2_add_self, add_zero]
    · simp [hi]

/-- Explicit symplectic decoupling involution on `Fin (m + 2) → 𝔽₂`. -/
def sympShearFun {m : ℕ} (a b : Fin m → ZMod 2) (y : Fin (m + 2) → ZMod 2) (i : Fin (m + 2)) : ZMod 2 :=
  if i = 0 then y 0 + ∑ k : Fin m, a k * y ⟨k.1 + 2, by omega⟩
  else if i = 1 then y 1 + ∑ k : Fin m, b k * y ⟨k.1 + 2, by omega⟩
  else y i

lemma fin_m2_add2_ne_zero {m : ℕ} (k : Fin m) : (⟨k.1 + 2, by omega⟩ : Fin (m + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; change k.1 + 2 = 0 at this; omega

lemma fin_m2_add2_ne_one {m : ℕ} (k : Fin m) : (⟨k.1 + 2, by omega⟩ : Fin (m + 2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; change k.1 + 2 = 1 at this; omega

lemma fin_m2_zero_ne_one {m : ℕ} : (0 : Fin (m + 2)) ≠ 1 := by
  intro h; have := congrArg Fin.val h; change 0 = 1 at this; omega

lemma sympShearFun_apply_zero {m : ℕ} (a b : Fin m → ZMod 2) (y : Fin (m + 2) → ZMod 2) :
    sympShearFun a b y 0 = y 0 + ∑ k : Fin m, a k * y ⟨k.1 + 2, by omega⟩ := by
  simp [sympShearFun]

lemma sympShearFun_apply_one {m : ℕ} (a b : Fin m → ZMod 2) (y : Fin (m + 2) → ZMod 2) :
    sympShearFun a b y 1 = y 1 + ∑ k : Fin m, b k * y ⟨k.1 + 2, by omega⟩ := by
  simp [sympShearFun, fin_m2_zero_ne_one.symm]

lemma sympShearFun_apply_tail {m : ℕ} (a b : Fin m → ZMod 2) (y : Fin (m + 2) → ZMod 2) (k : Fin m) :
    sympShearFun a b y ⟨k.1 + 2, by omega⟩ = y ⟨k.1 + 2, by omega⟩ := by
  simp [sympShearFun, fin_m2_add2_ne_zero k, fin_m2_add2_ne_one k]

lemma sympShearFun_inv {m : ℕ} (a b : Fin m → ZMod 2) (y : Fin (m + 2) → ZMod 2) :
    sympShearFun a b (sympShearFun a b y) = y := by
  funext i
  by_cases h0 : i = 0
  · subst h0
    rw [sympShearFun_apply_zero, sympShearFun_apply_zero]
    simp_rw [sympShearFun_apply_tail]
    rw [add_assoc, zmod2_add_self, add_zero]
  · by_cases h1 : i = 1
    · subst h1
      rw [sympShearFun_apply_one, sympShearFun_apply_one]
      simp_rw [sympShearFun_apply_tail]
      rw [add_assoc, zmod2_add_self, add_zero]
    · simp only [sympShearFun, h0, h1, ↓reduceIte]

def sympShear {m : ℕ} (a b : Fin m → ZMod 2) :
    (Fin (m + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 2) → ZMod 2) where
  toFun := sympShearFun a b
  invFun := sympShearFun a b
  map_add' x y := by
    funext i
    by_cases h0 : i = 0
    · subst h0
      simp only [Pi.add_apply, sympShearFun_apply_zero]
      have hs : (∑ k : Fin m, a k * (x ⟨k.1 + 2, by omega⟩ + y ⟨k.1 + 2, by omega⟩)) =
          (∑ k : Fin m, a k * x ⟨k.1 + 2, by omega⟩) + (∑ k : Fin m, a k * y ⟨k.1 + 2, by omega⟩) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hs]; ring
    · by_cases h1 : i = 1
      · subst h1
        simp only [Pi.add_apply, sympShearFun_apply_one]
        have hs : (∑ k : Fin m, b k * (x ⟨k.1 + 2, by omega⟩ + y ⟨k.1 + 2, by omega⟩)) =
            (∑ k : Fin m, b k * x ⟨k.1 + 2, by omega⟩) + (∑ k : Fin m, b k * y ⟨k.1 + 2, by omega⟩) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [hs]; ring
      · simp only [sympShearFun, Pi.add_apply, h0, h1, ↓reduceIte]
  map_smul' c x := by
    funext i
    by_cases h0 : i = 0
    · subst h0
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, sympShearFun_apply_zero]
      rw [mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    · by_cases h1 : i = 1
      · subst h1
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, sympShearFun_apply_one]
        rw [mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      · simp only [sympShearFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h0, h1, ↓reduceIte]
  left_inv := sympShearFun_inv a b
  right_inv := sympShearFun_inv a b

/-- Lift a linear equivalence on `Fin m → 𝔽₂` to act on coordinates `2 .. m + 1` of `Fin (m + 2) → 𝔽₂`. -/
def liftTailFun {m : ℕ} (Φ' : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (y : Fin (m + 2) → ZMod 2) (i : Fin (m + 2)) : ZMod 2 :=
  if h : i.1 < 2 then y i
  else Φ' (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) ⟨i.1 - 2, by omega⟩

def liftTailLinearEquiv {m : ℕ} (Φ' : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin (m + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 2) → ZMod 2) where
  toFun := liftTailFun Φ'
  invFun := liftTailFun Φ'.symm
  map_add' x y := by
    funext i
    simp only [liftTailFun, Pi.add_apply]
    by_cases h : i.1 < 2
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have harg : (fun k : Fin m => x ⟨k.1 + 2, by omega⟩ + y ⟨k.1 + 2, by omega⟩) =
          (fun k : Fin m => x ⟨k.1 + 2, by omega⟩) + (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) := rfl
      rw [harg, map_add, Pi.add_apply]
  map_smul' c x := by
    funext i
    simp only [liftTailFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases h : i.1 < 2
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have harg : (fun k : Fin m => c * x ⟨k.1 + 2, by omega⟩) =
          c • (fun k : Fin m => x ⟨k.1 + 2, by omega⟩) := rfl
      rw [harg, map_smul, Pi.smul_apply, smul_eq_mul]
  left_inv y := by
    funext i
    simp only [liftTailFun]
    by_cases h : i.1 < 2
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hfun : (fun k : Fin m =>
          if hk : (k.1 + 2 : ℕ) < 2 then y ⟨k.1 + 2, by omega⟩
          else Φ' (fun j : Fin m => y ⟨j.1 + 2, by omega⟩) ⟨(k.1 + 2) - 2, by omega⟩) =
          Φ' (fun j : Fin m => y ⟨j.1 + 2, by omega⟩) := by
        funext k
        have hnot : ¬ (k.1 + 2 < 2) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg (Φ' (fun j : Fin m => y ⟨j.1 + 2, by omega⟩)) (Fin.ext (by simp))
      rw [hfun, LinearEquiv.symm_apply_apply]
      exact congrArg y (Fin.ext (by dsimp; omega))
  right_inv y := by
    funext i
    simp only [liftTailFun]
    by_cases h : i.1 < 2
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hfun : (fun k : Fin m =>
          if hk : (k.1 + 2 : ℕ) < 2 then y ⟨k.1 + 2, by omega⟩
          else Φ'.symm (fun j : Fin m => y ⟨j.1 + 2, by omega⟩) ⟨(k.1 + 2) - 2, by omega⟩) =
          Φ'.symm (fun j : Fin m => y ⟨j.1 + 2, by omega⟩) := by
        funext k
        have hnot : ¬ (k.1 + 2 < 2) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg (Φ'.symm (fun j : Fin m => y ⟨j.1 + 2, by omega⟩)) (Fin.ext (by simp))
      rw [hfun, LinearEquiv.apply_symm_apply]
      exact congrArg y (Fin.ext (by dsimp; omega))

/-- **Dickson Normal Form Theorem over `𝔽₂`:**
Every quadratic Boolean function `f : (Fin N → 𝔽₂) → 𝔽₂` is affine-equivalent to
`∑_{k < r} y_{2k} y_{2k+1} + tail(y)` with `2 * r ≤ N` and `tail ∈ {0, 1, y_{2r}}`. -/
theorem dickson_normal_form :
    ∀ (N : ℕ) (f : (Fin N → ZMod 2) → ZMod 2), IsQuad f →
      ∃ (r : ℕ) (hr : 2 * r ≤ N) (t : DicksonTail N r)
        (Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) (s : Fin N → ZMod 2),
        ∀ y, f (Φ y + s) = dicksonCanonical N r hr t y := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro f hf
      by_cases hpm : polarMatrix f = 0
      · -- Affine case (`r = 0`)
        have hpf : polarForm f = 0 := by
          funext x y
          rw [polarForm_eq_sum_polarMatrix hf, hpm]
          simp
        rcases isAffine_iff_polarForm_eq_zero.mpr hpf with ⟨c, l, hcl⟩
        by_cases hl : ∀ i : Fin N, l i = 0
        · refine ⟨0, by omega, (if c = 0 then .zero else .one), LinearEquiv.refl _ _, 0, fun y => ?_⟩
          simp only [LinearEquiv.refl_apply, add_zero, hcl, hl, zero_mul, Finset.sum_const_zero,
            add_zero, dicksonCanonical, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
          rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
        · push Not at hl
          rcases hl with ⟨i₀, hi₀⟩
          have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
          have hli₀ : l i₀ = 1 := zmod2_eq_one_of_ne_zero hi₀
          let σ : Equiv.Perm (Fin N) := Equiv.swap ⟨0, hN⟩ i₀
          let l' : Fin N → ZMod 2 := fun k => l (σ k)
          have hl'0 : l' ⟨0, hN⟩ = 1 := by simp [l', σ, hli₀]
          let Ψ := affineUnitShear hN l'
          let Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) := Ψ.trans (permLinearEquiv σ)
          let s : Fin N → ZMod 2 := Pi.single i₀ c
          refine ⟨0, by omega, .var hN, Φ, s, fun y => ?_⟩
          rw [hcl]
          simp only [dicksonCanonical, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
          have hsum1 : ∑ i : Fin N, l i * (Φ y + s) i =
              (∑ i : Fin N, l i * (Φ y) i) + ∑ i : Fin N, l i * s i := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, mul_add]
          rw [hsum1]
          have hs_val : ∑ i : Fin N, l i * s i = c := by
            rw [Finset.sum_eq_single i₀]
            · simp [s, hli₀]
            · intro i _ hi; simp [s, hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have hΦ_val : ∑ i : Fin N, l i * (Φ y) i = y ⟨0, hN⟩ := by
            rw [← Equiv.sum_comp σ]
            have hterm : ∀ k : Fin N, l (σ k) * (Φ y) (σ k) = l' k * Ψ y k := by
              intro k
              simp only [Φ, LinearEquiv.trans_apply, permLinearEquiv, LinearEquiv.coe_mk,
                LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, l']
            simp_rw [hterm]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin N => k.1 = 0)]
            have h0set : Finset.univ.filter (fun k : Fin N => k.1 = 0) = {⟨0, hN⟩} := by
              ext k; simp [Fin.ext_iff]
            rw [h0set, Finset.sum_singleton]
            simp only [hl'0, one_mul, Ψ, affineUnitShear, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, ↓reduceIte]
            have hrest : (∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.1 = 0),
                l' k * (if k.1 = 0 then y ⟨0, hN⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 ≠ 0), l' j * y j else y k)) =
                ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.1 ≠ 0), l' k * y k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk0 : k.1 ≠ 0 := (Finset.mem_filter.mp hk).2
              simp [hk0]
            rw [hrest, add_assoc, zmod2_add_self, add_zero]
          rw [hΦ_val, hs_val]
          calc c + (y ⟨0, hN⟩ + c) = (c + c) + y ⟨0, hN⟩ := by ring
            _ = y ⟨0, hN⟩ := by rw [zmod2_add_self, zero_add]
      · -- Nonzero polar matrix case: peel a hyperbolic pair (requires N ≥ 2)
        have hex : ∃ i j : Fin N, polarMatrix f i j = 1 := by
          by_contra h
          push Not at h
          apply hpm
          ext i j
          rcases zmod2_eq_zero_or_one (polarMatrix f i j) with h0 | h1
          · exact h0
          · exact absurd h1 (h i j)
        rcases hex with ⟨i, j, hij⟩
        have hine : i ≠ j := by
          intro heq; subst heq
          have h0 : polarMatrix f i i = 0 := polarForm_self f _
          rw [h0] at hij; exact absurd hij (by decide)
        match N with
        | 0 => exact Fin.elim0 i
        | 1 => exact absurd (Subsingleton.elim i j) hine
        | m + 2 =>
          -- Permute i -> 0 and j -> 1
          let σ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (0 : Fin (m + 2)) i
          let j' : Fin (m + 2) := σ₁.symm j
          have hj'0 : j' ≠ 0 := by
            intro h
            have : j = σ₁ 0 := by rw [← h, Equiv.apply_symm_apply]
            have h0i : σ₁ 0 = i := Equiv.swap_apply_left _ _
            rw [h0i] at this
            exact hine this.symm
          let σ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (1 : Fin (m + 2)) j'
          let σ : Equiv.Perm (Fin (m + 2)) := σ₁ * σ₂
          have hσ0 : σ 0 = i := by
            have h2 : σ₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne fin_m2_zero_ne_one hj'0.symm
            change σ₁ (σ₂ 0) = i
            rw [h2]; exact Equiv.swap_apply_left _ _
          have hσ1 : σ 1 = j := by
            change σ₁ (σ₂ 1) = j
            rw [Equiv.swap_apply_left]; exact Equiv.apply_symm_apply σ₁ j
          let Pσ := permLinearEquiv σ
          let f₁ : (Fin (m + 2) → ZMod 2) → ZMod 2 := fun y => f (Pσ y)
          have hf₁ : IsQuad f₁ := by
            have h : f₁ = fun y => f (Pσ.toLinearMap y + 0) := by funext y; simp [f₁]
            rw [h]; exact isQuad_comp_affine Pσ.toLinearMap 0 hf
          have hpm₁01 : polarMatrix f₁ 0 1 = 1 := by
            unfold polarMatrix
            have h1 : polarForm f₁ (Pi.single 0 1) (Pi.single 1 1) =
                polarForm f (Pσ (Pi.single 0 1)) (Pσ (Pi.single 1 1)) := by
              have hc := polarForm_comp_affine Pσ.toLinearMap 0 hf (Pi.single 0 1) (Pi.single 1 1)
              simpa [f₁] using hc
            rw [h1, permLinearEquiv_single, permLinearEquiv_single, hσ0, hσ1]
            exact hij
          -- Symplectic shear decoupling {0, 1} from {2, ..., m+1}
          let a : Fin m → ZMod 2 := fun k => polarMatrix f₁ 1 ⟨k.1 + 2, by omega⟩
          let b : Fin m → ZMod 2 := fun k => polarMatrix f₁ 0 ⟨k.1 + 2, by omega⟩
          let Ψ := sympShear a b
          let f₂ : (Fin (m + 2) → ZMod 2) → ZMod 2 := fun y => f₁ (Ψ y)
          have hf₂ : IsQuad f₂ := by
            have h : f₂ = fun y => f₁ (Ψ.toLinearMap y + 0) := by funext y; simp [f₂]
            rw [h]; exact isQuad_comp_affine Ψ.toLinearMap 0 hf₁
          have hΨ_e0 : Ψ (Pi.single (0 : Fin (m + 2)) (1 : ZMod 2)) = Pi.single 0 1 := by
            funext k
            change sympShearFun a b (Pi.single (M := fun _ => ZMod 2) (0 : Fin (m + 2)) 1) k =
              Pi.single (M := fun _ => ZMod 2) (0 : Fin (m + 2)) 1 k
            by_cases h0 : k = 0
            · subst h0
              rw [sympShearFun_apply_zero]
              simp
            · by_cases h1 : k = 1
              · subst h1
                rw [sympShearFun_apply_one]
                simp [fin_m2_zero_ne_one.symm]
              · simp only [sympShearFun, h0, h1, ↓reduceIte]
          have hΨ_e1 : Ψ (Pi.single (1 : Fin (m + 2)) (1 : ZMod 2)) = Pi.single 1 1 := by
            funext k
            change sympShearFun a b (Pi.single (M := fun _ => ZMod 2) (1 : Fin (m + 2)) 1) k =
              Pi.single (M := fun _ => ZMod 2) (1 : Fin (m + 2)) 1 k
            by_cases h0 : k = 0
            · subst h0
              rw [sympShearFun_apply_zero]
              simp
            · by_cases h1 : k = 1
              · subst h1
                rw [sympShearFun_apply_one]
                simp
              · simp only [sympShearFun, h0, h1, ↓reduceIte]
          have hΨ_ek : ∀ k : Fin m, Ψ (Pi.single ⟨k.1 + 2, by omega⟩ (1 : ZMod 2)) =
              a k • Pi.single 0 1 + b k • Pi.single 1 1 + Pi.single ⟨k.1 + 2, by omega⟩ 1 := by
            intro k
            funext idx
            change sympShearFun a b (Pi.single ⟨k.1 + 2, by omega⟩ 1) idx = _
            by_cases h0 : idx = 0
            · subst h0
              rw [sympShearFun_apply_zero]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
                mul_one, fin_m2_zero_ne_one, mul_zero, add_zero, (fin_m2_add2_ne_zero k).symm,
                zero_add]
              rw [Finset.sum_eq_single k]
              · simp
              · intro j _ hjk
                have hne : (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) ≠ ⟨k.1 + 2, by omega⟩ := fun h => by
                  apply hjk; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
                simp [hne]
              · intro hk'; exact absurd (Finset.mem_univ k) hk'
            · by_cases h1 : idx = 1
              · subst h1
                rw [sympShearFun_apply_one]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
                  mul_one, fin_m2_zero_ne_one.symm, mul_zero, zero_add, add_zero,
                  (fin_m2_add2_ne_one k).symm]
                rw [Finset.sum_eq_single k]
                · simp
                · intro j _ hjk
                  have hne : (⟨j.1 + 2, by omega⟩ : Fin (m + 2)) ≠ ⟨k.1 + 2, by omega⟩ := fun h => by
                    apply hjk; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
                  simp [hne]
                · intro hk'; exact absurd (Finset.mem_univ k) hk'
              · simp only [sympShearFun, h0, h1, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
                  smul_eq_mul, Pi.single_apply, mul_zero, zero_add]
          have hpm₂_01 : polarMatrix f₂ 0 1 = 1 := by
            unfold polarMatrix
            have hc := polarForm_comp_affine Ψ.toLinearMap 0 hf₁ (Pi.single 0 1) (Pi.single 1 1)
            simp only [add_zero, LinearEquiv.coe_coe] at hc
            change polarForm f₂ (Pi.single 0 1) (Pi.single 1 1) = 1
            rw [hc, hΨ_e0, hΨ_e1]
            exact hpm₁01
          have hpm₂_0k : ∀ k : Fin m, polarMatrix f₂ 0 ⟨k.1 + 2, by omega⟩ = 0 := by
            intro k
            unfold polarMatrix
            have hc := polarForm_comp_affine Ψ.toLinearMap 0 hf₁
              (Pi.single 0 1) (Pi.single ⟨k.1 + 2, by omega⟩ 1)
            simp only [add_zero, LinearEquiv.coe_coe] at hc
            change polarForm f₂ _ _ = 0
            rw [hc, hΨ_e0, hΨ_ek k, polarForm_add_right hf₁, polarForm_add_right hf₁,
              polarForm_smul_right, polarForm_smul_right, polarForm_self, mul_zero, zero_add]
            change b k * polarMatrix f₁ 0 1 + b k = 0
            rw [hpm₁01, mul_one, zmod2_add_self]
          have hpm₂_1k : ∀ k : Fin m, polarMatrix f₂ 1 ⟨k.1 + 2, by omega⟩ = 0 := by
            intro k
            unfold polarMatrix
            have hc := polarForm_comp_affine Ψ.toLinearMap 0 hf₁
              (Pi.single 1 1) (Pi.single ⟨k.1 + 2, by omega⟩ 1)
            simp only [add_zero, LinearEquiv.coe_coe] at hc
            change polarForm f₂ _ _ = 0
            rw [hc, hΨ_e1, hΨ_ek k, polarForm_add_right hf₁, polarForm_add_right hf₁,
              polarForm_smul_right, polarForm_smul_right, polarForm_self, mul_zero, add_zero]
            change a k * polarForm f₁ (Pi.single 1 1) (Pi.single 0 1) + a k = 0
            rw [polarForm_symm]
            change a k * polarMatrix f₁ 0 1 + a k = 0
            rw [hpm₁01, mul_one, zmod2_add_self]
          -- Decompose f₂(y) into y_0 * y_1 + β y_0 + α y_1 + g(tail y)
          let embTail : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin (m + 2) → ZMod 2) :=
            { toFun := fun z idx => if h : idx.1 < 2 then 0 else z ⟨idx.1 - 2, by omega⟩
              map_add' := fun u v => by funext idx; by_cases h : idx.1 < 2 <;> simp only [h, ↓reduceDIte, Pi.add_apply, add_zero]
              map_smul' := fun c u => by funext idx; by_cases h : idx.1 < 2 <;> simp only [h, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero] }
          let g : (Fin m → ZMod 2) → ZMod 2 := fun z => f₂ (embTail z)
          let β : ZMod 2 := f₂ (Pi.single 0 1) + f₂ 0
          let α : ZMod 2 := f₂ (Pi.single 1 1) + f₂ 0
          have hg_quad : IsQuad (fun z => g z + α * β) := by
            have h1 : IsQuad g := by
              have h : g = fun z => f₂ (embTail z + 0) := by funext z; simp [g]
              rw [h]; exact isQuad_comp_affine embTail 0 hf₂
            exact isQuad_add h1 (isQuad_const (α * β))
          have hf₂_decomp : ∀ y : Fin (m + 2) → ZMod 2,
              f₂ y = y 0 * y 1 + β * y 0 + α * y 1 +
                g (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) := by
            intro y
            let head : Fin (m + 2) → ZMod 2 :=
              y 0 • Pi.single (0 : Fin (m + 2)) 1 + y 1 • Pi.single (1 : Fin (m + 2)) 1
            let tail : Fin (m + 2) → ZMod 2 := embTail (fun k : Fin m => y ⟨k.1 + 2, by omega⟩)
            have hy_eq : y = head + tail := by
              funext idx
              by_cases h0 : idx = 0
              · subst h0
                simp [head, tail, embTail]
              · by_cases h1 : idx = 1
                · subst h1
                  simp [head, tail, embTail, fin_m2_zero_ne_one.symm]
                · have hge : ¬ idx.1 < 2 := by
                    intro hlt
                    have hval : idx.1 = 0 ∨ idx.1 = 1 := by omega
                    rcases hval with hv | hv
                    · exact h0 (Fin.ext hv)
                    · exact h1 (Fin.ext hv)
                  simp only [head, tail, embTail, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
                    Pi.smul_apply, smul_eq_mul, Pi.single_apply, h0, h1, ↓reduceIte, mul_zero,
                    add_zero, hge, ↓reduceDIte, zero_add]
                  exact congrArg y (Fin.ext (by dsimp; omega))
            have hpf_ht : polarForm f₂ head tail = 0 := by
              rw [polarForm_eq_sum_polarMatrix hf₂]
              refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
              by_cases hp0 : p = 0
              · subst hp0
                by_cases hq : q.1 < 2
                · simp only [tail, embTail, LinearMap.coe_mk, AddHom.coe_mk, hq, ↓reduceDIte,
                    mul_zero, zero_mul]
                · have hqeq : q = ⟨(q.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  have hz := hpm₂_0k ⟨q.1 - 2, by omega⟩
                  rw [← hqeq] at hz
                  rw [hz, mul_zero]
              · by_cases hp1 : p = 1
                · subst hp1
                  by_cases hq : q.1 < 2
                  · simp only [tail, embTail, LinearMap.coe_mk, AddHom.coe_mk, hq, ↓reduceDIte,
                      mul_zero, zero_mul]
                  · have hqeq : q = ⟨(q.1 - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
                    have hz := hpm₂_1k ⟨q.1 - 2, by omega⟩
                    rw [← hqeq] at hz
                    rw [hz, mul_zero]
                · simp only [head, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                    hp0, hp1, ↓reduceIte, mul_zero, add_zero, zero_mul]
            conv_lhs => rw [hy_eq]
            rw [eval_add_polarForm f₂ head tail, hpf_ht, add_zero]
            dsimp only [head]
            rw [eval_add_polarForm f₂, eval_smul_zmod2 f₂, eval_smul_zmod2 f₂,
              polarForm_smul_left, polarForm_smul_right]
            change (f₂ 0 + y 0 * β) + (f₂ 0 + y 1 * α) + f₂ 0 +
                y 0 * (y 1 * polarMatrix f₂ 0 1) +
                g (fun k => y ⟨k.1 + 2, by omega⟩) + f₂ 0 = _
            rw [hpm₂_01, mul_one]
            have hf20 : f₂ 0 + f₂ 0 = 0 := zmod2_add_self (f₂ 0)
            calc (f₂ 0 + y 0 * β) + (f₂ 0 + y 1 * α) + f₂ 0 +
                  y 0 * y 1 + g (fun k => y ⟨k.1 + 2, by omega⟩) + f₂ 0
                = y 0 * y 1 + β * y 0 + α * y 1 +
                  g (fun k => y ⟨k.1 + 2, by omega⟩) + (f₂ 0 + f₂ 0) + (f₂ 0 + f₂ 0) := by ring
              _ = y 0 * y 1 + β * y 0 + α * y 1 +
                  g (fun k => y ⟨k.1 + 2, by omega⟩) := by rw [hf20, add_zero, add_zero]
          -- Apply IH on Fin m -> ZMod 2
          rcases ih m (by omega) (fun z => g z + α * β) hg_quad with ⟨r', hr', t', Φ', s', hIH⟩
          let t : DicksonTail (m + 2) (r' + 1) :=
            match t' with
            | .zero => .zero
            | .one => .one
            | .var h => .var (by omega)
          let s₀ : Fin (m + 2) → ZMod 2 :=
            α • Pi.single (0 : Fin (m + 2)) 1 + β • Pi.single (1 : Fin (m + 2)) 1 + embTail s'
          let Φlift := liftTailLinearEquiv Φ'
          let Φ : (Fin (m + 2) → ZMod 2) ≃ₗ[ZMod 2] (Fin (m + 2) → ZMod 2) :=
            (Φlift.trans Ψ).trans Pσ
          let s : Fin (m + 2) → ZMod 2 := Pσ (Ψ s₀)
          refine ⟨r' + 1, by omega, t, Φ, s, fun y => ?_⟩
          have harg : Φ y + s = Pσ (Ψ (Φlift y + s₀)) := by
            simp only [Φ, s, LinearEquiv.trans_apply, map_add]
          rw [harg]
          change f₂ (Φlift y + s₀) = dicksonCanonical (m + 2) (r' + 1) (by omega) t y
          rw [hf₂_decomp]
          have h0 : (Φlift y + s₀) 0 = y 0 + α := by
            simp [Φlift, liftTailLinearEquiv, liftTailFun, s₀, embTail]
          have h1 : (Φlift y + s₀) 1 = y 1 + β := by
            simp [Φlift, liftTailLinearEquiv, liftTailFun, s₀, embTail,
              fin_m2_zero_ne_one.symm]
          have htail : (fun k : Fin m => (Φlift y + s₀) ⟨k.1 + 2, by omega⟩) =
              Φ' (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) + s' := by
            funext k
            have hnot : ¬ (k.1 + 2 < 2) := by omega
            simp only [Φlift, liftTailLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
              AddHom.coe_mk, liftTailFun, s₀, embTail, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply, hnot, ↓reduceDIte, fin_m2_add2_ne_zero k, fin_m2_add2_ne_one k,
              ↓reduceIte, mul_zero, add_zero, zero_add]
            congr 1
          rw [h0, h1, htail]
          have hIH_y := hIH (fun k : Fin m => y ⟨k.1 + 2, by omega⟩)
          have hhead : (y 0 + α) * (y 1 + β) + β * (y 0 + α) + α * (y 1 + β) =
              y 0 * y 1 + α * β := by
            have hα : α * y 1 + α * y 1 = 0 := zmod2_add_self _
            have hβ : β * y 0 + β * y 0 = 0 := zmod2_add_self _
            have hαβ : α * β + α * β = 0 := zmod2_add_self _
            calc (y 0 + α) * (y 1 + β) + β * (y 0 + α) + α * (y 1 + β)
                = y 0 * y 1 + α * β + (α * y 1 + α * y 1) + (β * y 0 + β * y 0) +
                  (α * β + α * β) := by ring
              _ = y 0 * y 1 + α * β := by rw [hα, hβ, hαβ, add_zero, add_zero, add_zero]
          rw [hhead]
          calc y 0 * y 1 + α * β +
                g (Φ' (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) + s')
              = y 0 * y 1 +
                (g (Φ' (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) + s') + α * β) := by ring
            _ = y 0 * y 1 +
                dicksonCanonical m r' hr' t' (fun k : Fin m => y ⟨k.1 + 2, by omega⟩) := by rw [hIH_y]
            _ = dicksonCanonical (m + 2) (r' + 1) (by omega) t y := by
                unfold dicksonCanonical
                rw [Fin.sum_univ_succ]
                have hsum_eq : (∑ k : Fin r', y ⟨2 * k.succ.1, by omega⟩ * y ⟨2 * k.succ.1 + 1, by omega⟩) =
                    ∑ k : Fin r', y ⟨2 * k.1 + 2, by omega⟩ * y ⟨(2 * k.1 + 1) + 2, by omega⟩ := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  congr 1
                rw [hsum_eq]
                have h00 : y ⟨2 * (0 : Fin (r' + 1)).1, by omega⟩ = y 0 :=
                  congrArg y (Fin.ext rfl)
                have h01 : y ⟨2 * (0 : Fin (r' + 1)).1 + 1, by omega⟩ = y 1 :=
                  congrArg y (Fin.ext rfl)
                rw [h00, h01]
                cases t' with
                | zero =>
                    simp only [t, add_zero]
                | one =>
                    simp only [t]
                    ring
                | var h =>
                    simp only [t]
                    have hidx : (⟨(2 * r') + 2, by omega⟩ : Fin (m + 2)) = ⟨2 * (r' + 1), by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [hidx]
                    ring

/-! ## Section 2: [ADVANCE 1] Dickson Annihilator Reduction `MC_{deg ≤ 2}(F2MM_n) ≥ (1/2) R_{𝔽₂}(⟨n,n,n⟩)` -/

/-! ### 2.1 Exact Symplectic Polar Rank & Affine Invariance -/

lemma polarForm_dicksonCanonical {N r : ℕ} (hr : 2 * r ≤ N) (t : DicksonTail N r)
    (x y : Fin N → ZMod 2) :
    polarForm (dicksonCanonical N r hr t) x y =
      ∑ k : Fin r,
        (x ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ +
         x ⟨2 * k.1 + 1, by omega⟩ * y ⟨2 * k.1, by omega⟩) := by
  let Q : (Fin N → ZMod 2) → ZMod 2 := fun z =>
    ∑ k : Fin r, z ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩
  have hsum : polarForm Q x y =
      ∑ k : Fin r,
        (x ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ +
         x ⟨2 * k.1 + 1, by omega⟩ * y ⟨2 * k.1, by omega⟩) := by
    rw [polarForm_sum_fn]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact polarForm_mul_linear (coordLin ⟨2 * k.1, by omega⟩) (coordLin ⟨2 * k.1 + 1, by omega⟩) x y
  cases t with
  | zero =>
      have hfn : dicksonCanonical N r hr .zero = Q + fun _ => 0 := rfl
      rw [hfn, polarForm_add_fn, polarForm_const, add_zero, hsum]
  | one =>
      have hfn : dicksonCanonical N r hr .one = Q + fun _ => 1 := rfl
      rw [hfn, polarForm_add_fn, polarForm_const, add_zero, hsum]
  | var h =>
      have htail : polarForm (fun z : Fin N → ZMod 2 => z ⟨2 * r, h⟩) x y = 0 :=
        polarForm_linear (coordLin ⟨2 * r, h⟩) x y
      have hfn : dicksonCanonical N r hr (.var h) = Q + fun z => z ⟨2 * r, h⟩ := rfl
      rw [hfn, polarForm_add_fn, htail, add_zero, hsum]

lemma dicksonCanonical_isQuad {N r : ℕ} (hr : 2 * r ≤ N) (t : DicksonTail N r) :
    IsQuad (dicksonCanonical N r hr t) := by
  have hfn : dicksonCanonical N r hr t =
      (fun z => ∑ k : Fin r, z ⟨2 * k.1, by omega⟩ * z ⟨2 * k.1 + 1, by omega⟩) +
      (fun z => match t with | .zero => 0 | .one => 1 | .var h => z ⟨2 * r, h⟩) := rfl
  rw [hfn]
  refine isQuad_add ?_ ?_
  · refine isQuad_sum Finset.univ _ fun k _ => ?_
    exact isQuad_mul_linear (coordLin ⟨2 * k.1, by omega⟩) (coordLin ⟨2 * k.1 + 1, by omega⟩)
  · cases t with
    | zero => exact isQuad_const 0
    | one => exact isQuad_const 1
    | var h => exact isQuad_linear (coordLin ⟨2 * r, h⟩)

lemma polarMatrix_dicksonCanonical_mulVec {N r : ℕ} (hr : 2 * r ≤ N) (t : DicksonTail N r)
    (v : Fin N → ZMod 2) (i : Fin N) :
    (polarMatrix (dicksonCanonical N r hr t)).mulVecLin v i =
      if h : i.1 < 2 * r then
        if h2 : i.1 % 2 = 0 then v ⟨i.1 + 1, by omega⟩
        else v ⟨i.1 - 1, by omega⟩
      else 0 := by
  have hmv : (polarMatrix (dicksonCanonical N r hr t)).mulVecLin v i =
      polarForm (dicksonCanonical N r hr t) (Pi.single i 1) v := by
    rw [polarForm_eq_sum_polarMatrix (dicksonCanonical_isQuad hr t)]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    symm
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Pi.single_eq_of_ne hai, zero_mul, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hmv, polarForm_dicksonCanonical]
  by_cases hlt : i.1 < 2 * r
  · simp only [hlt, ↓reduceDIte]
    let k₀ : Fin r := ⟨i.1 / 2, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · by_cases h2 : i.1 % 2 = 0
      · simp only [h2, ↓reduceDIte]
        have hL : (⟨2 * k₀.1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [k₀]; omega)
        have hR : (⟨2 * k₀.1 + 1, by omega⟩ : Fin N) = ⟨i.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [k₀]; omega)
        have hne : (⟨2 * k₀.1 + 1, by omega⟩ : Fin N) ≠ i := by
          intro hh; have := congrArg Fin.val hh; dsimp [k₀] at this; omega
        rw [hL, hR]
        simp only [Pi.single_eq_same, one_mul]
        have hne' : (⟨i.1 + 1, by omega⟩ : Fin N) ≠ i := fun hh => by
          have := congrArg Fin.val hh; dsimp at this; omega
        rw [Pi.single_eq_of_ne hne', zero_mul, add_zero]
      · simp only [h2, ↓reduceDIte]
        have hL : (⟨2 * k₀.1, by omega⟩ : Fin N) = ⟨i.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp [k₀]; omega)
        have hR : (⟨2 * k₀.1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp [k₀]; omega)
        have hne : (⟨i.1 - 1, by omega⟩ : Fin N) ≠ i := fun hh => by
          have := congrArg Fin.val hh; dsimp at this; omega
        rw [hL, hR, Pi.single_eq_of_ne hne, Pi.single_eq_same, zero_mul, one_mul, zero_add]
    · intro k _ hk
      have hne1 : (⟨2 * k.1, by omega⟩ : Fin N) ≠ i := fun hh => by
        apply hk; exact Fin.ext (by have := congrArg Fin.val hh; dsimp [k₀] at *; omega)
      have hne2 : (⟨2 * k.1 + 1, by omega⟩ : Fin N) ≠ i := fun hh => by
        apply hk; exact Fin.ext (by have := congrArg Fin.val hh; dsimp [k₀] at *; omega)
      rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, zero_mul, zero_mul, add_zero]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  · simp only [hlt, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne1 : (⟨2 * k.1, by omega⟩ : Fin N) ≠ i := fun hh => by
      have := congrArg Fin.val hh; dsimp at this; omega
    have hne2 : (⟨2 * k.1 + 1, by omega⟩ : Fin N) ≠ i := fun hh => by
      have := congrArg Fin.val hh; dsimp at this; omega
    rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, zero_mul, zero_mul, add_zero]

/-- Exact rank of the polar matrix of a canonical Dickson normal form is `2 * r`. -/
theorem polarMatrix_dicksonCanonical_rank {N r : ℕ} (hr : 2 * r ≤ N) (t : DicksonTail N r) :
    Matrix.rank (polarMatrix (dicksonCanonical N r hr t)) = 2 * r := by
  let M := polarMatrix (dicksonCanonical N r hr t)
  let e : LinearMap.range M.mulVecLin ≃ₗ[ZMod 2] (Fin (2 * r) → ZMod 2) :=
    { toFun := fun w j => w.1 ⟨j.1, by omega⟩
      invFun := fun u =>
        ⟨fun i => if h : i.1 < 2 * r then u ⟨i.1, h⟩ else 0, by
          refine ⟨fun i => if h : i.1 < 2 * r then
              if h2 : i.1 % 2 = 0 then u ⟨i.1 + 1, by omega⟩ else u ⟨i.1 - 1, by omega⟩ else 0, ?_⟩
          funext i
          rw [polarMatrix_dicksonCanonical_mulVec]
          by_cases h : i.1 < 2 * r
          · simp only [h, ↓reduceDIte]
            by_cases h2 : i.1 % 2 = 0
            · have hlt1 : i.1 + 1 < 2 * r := by omega
              have hne : ¬ (i.1 + 1) % 2 = 0 := by omega
              simp only [h2, ↓reduceDIte, hlt1, hne]
              exact congrArg u (Fin.ext (by simp))
            · have hlt1 : i.1 - 1 < 2 * r := by omega
              have hev : (i.1 - 1) % 2 = 0 := by omega
              simp only [h2, ↓reduceDIte, hlt1, hev]
              exact congrArg u (Fin.ext (by change i.1 - 1 + 1 = i.1; omega))
          · simp only [h, ↓reduceDIte]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨w, v, hv⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i.1 < 2 * r
        · simp only [h, ↓reduceDIte]
        · simp only [h, ↓reduceDIte]
          have hwi : w i = M.mulVecLin v i := congrFun hv.symm i
          rw [hwi, polarMatrix_dicksonCanonical_mulVec]
          simp only [h, ↓reduceDIte]
      right_inv := fun u => by
        funext j
        simp only [j.isLt, ↓reduceDIte] }
  rw [Matrix.rank, LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

/-- Linear invariance of `polarMatrix` rank under affine equivalence. -/
theorem polarMatrix_rank_comp_affine {N : ℕ} {f g : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsQuad f) (Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) (s : Fin N → ZMod 2)
    (hfg : ∀ y, g y = f (Φ y + s)) :
    Matrix.rank (polarMatrix g) = Matrix.rank (polarMatrix f) := by
  have hg : IsQuad g := by
    have h : g = fun y => f (Φ.toLinearMap y + s) := funext hfg
    rw [h]; exact isQuad_comp_affine Φ.toLinearMap s hf
  let P : Matrix (Fin N) (Fin N) (ZMod 2) := LinearMap.toMatrix' Φ.toLinearMap
  let Q : Matrix (Fin N) (Fin N) (ZMod 2) := LinearMap.toMatrix' Φ.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Φ.toLinearMap.comp Φ.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hQP : Q * P = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hPTQT : Qᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hmat : polarMatrix g = Pᵀ * polarMatrix f * P := by
    ext i j
    have hpf : polarMatrix g i j = polarForm f (Φ (Pi.single i 1)) (Φ (Pi.single j 1)) := by
      unfold polarMatrix
      have heq : g = fun z => f (Φ.toLinearMap z + s) := funext hfg
      rw [heq, polarForm_comp_affine Φ.toLinearMap s hf]
      rfl
    rw [hpf, polarForm_eq_sum_polarMatrix hf]
    have hΦ_col : ∀ (a k : Fin N), Φ (Pi.single a (1 : ZMod 2)) k = P k a := by
      intro a k
      have h1 : Matrix.toLin' P (Pi.single a (1 : ZMod 2)) = Φ (Pi.single a (1 : ZMod 2)) := by
        rw [Matrix.toLin'_toMatrix']; rfl
      have h2 := congrFun h1 k
      rw [← h2, Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
      rfl
    simp_rw [hΦ_col]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hmat, Matrix.rank, Matrix.rank]
  have hlin : (Pᵀ * polarMatrix f * P).mulVecLin =
      (Pᵀ.mulVecLin.comp (polarMatrix f).mulVecLin).comp P.mulVecLin := by
    ext v i; simp
  rw [hlin]
  have hPsurj : Function.Surjective P.mulVecLin := by
    intro y
    refine ⟨Q.mulVecLin y, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
  have hPTinj : Function.Injective Pᵀ.mulVecLin := by
    intro x y hxy
    have h1 := congrArg Qᵀ.mulVecLin hxy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hPTQT, Matrix.one_mulVec] at h1
    exact h1
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hPsurj)]
  rw [LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective Pᵀ.mulVecLin hPTinj _).symm.finrank_eq

lemma matrix_rank_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) (ZMod 2)) :
    Matrix.rank (A + B) ≤ Matrix.rank A + Matrix.rank B := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank]
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have h : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
      simp
    rw [h]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

lemma polarMatrix_add_fn {N : ℕ} (f g : (Fin N → ZMod 2) → ZMod 2) :
    polarMatrix (f + g) = polarMatrix f + polarMatrix g := by
  ext i j
  exact polarForm_add_fn f g _ _

lemma polarMatrix_one_add {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) :
    polarMatrix (fun x => 1 + f x) = polarMatrix f := by
  ext i j
  have h : (fun x => 1 + f x) = (fun _ => (1 : ZMod 2)) + f := rfl
  rw [h, polarMatrix_add_fn]
  simp only [Matrix.add_apply]
  change polarForm (fun _ => 1) _ _ + polarMatrix f i j = polarMatrix f i j
  rw [polarForm_const, zero_add]

/-! ### 2.2 Exact Hamming Weight Spectrum of Quadratic Boolean Functions over `𝔽₂` -/

/-- Hamming weight `|{x | f x = 1}|` of a Boolean function `f : (Fin N → 𝔽₂) → 𝔽₂`. -/
def f2Weight {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : Fin N → ZMod 2 => f x = 1).card

lemma f2Weight_comp_affine {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2)
    (Φ : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2)) (s : Fin N → ZMod 2) :
    f2Weight (fun y => f (Φ y + s)) = f2Weight f := by
  unfold f2Weight
  let e : (Fin N → ZMod 2) ≃ (Fin N → ZMod 2) :=
    { toFun := fun y => Φ y + s
      invFun := fun x => Φ.symm (x + s)
      left_inv := fun y => by
        dsimp only
        have h : Φ y + s + s = Φ y := by
          funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
        rw [h, LinearEquiv.symm_apply_apply]
      right_inv := fun x => by
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero] }
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ h; exact e.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change f (e (e.symm x)) = 1
    rw [e.apply_symm_apply]; exact hx

lemma card_fin_fun_zmod2 (N : ℕ) : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by
  simp [ZMod.card]

lemma f2Weight_add_one {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) :
    f2Weight (fun x => 1 + f x) + f2Weight f = 2 ^ N := by
  unfold f2Weight
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin N → ZMod 2 => 1 + f x = 1)
      (Finset.univ.filter fun x : Fin N → ZMod 2 => f x = 1) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h2, zmod2_one_add_one] at h1
    exact absurd h1 (by decide)
  have hunion :
      (Finset.univ.filter fun x : Fin N → ZMod 2 => 1 + f x = 1) ∪
      (Finset.univ.filter fun x : Fin N → ZMod 2 => f x = 1) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_eq_zero_or_one (f x) with h0 | h1
    · left; rw [h0, add_zero]
    · right; exact h1
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, card_fin_fun_zmod2]

lemma f2Weight_disjoint_add {N : ℕ} {g h : (Fin N → ZMod 2) → ZMod 2}
    (hgh : ∀ x, g x * h x = 0) :
    f2Weight (g + h) = f2Weight g + f2Weight h := by
  unfold f2Weight
  have hdisj : Disjoint
      (Finset.univ.filter fun x : Fin N → ZMod 2 => g x = 1)
      (Finset.univ.filter fun x : Fin N → ZMod 2 => h x = 1) := by
    rw [Finset.disjoint_left]
    intro x hg hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg hh
    have h0 := hgh x
    rw [hg, hh, mul_one] at h0
    exact absurd h0 (by decide)
  have heq : (Finset.univ.filter fun x : Fin N → ZMod 2 => (g + h) x = 1) =
      (Finset.univ.filter fun x : Fin N → ZMod 2 => g x = 1) ∪
      (Finset.univ.filter fun x : Fin N → ZMod 2 => h x = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
    rcases zmod2_eq_zero_or_one (g x) with hg | hg <;>
    rcases zmod2_eq_zero_or_one (h x) with hh | hh
    · simp [hg, hh]
    · simp [hg, hh]
    · simp [hg, hh]
    · exfalso
      have h0 := hgh x
      rw [hg, hh, mul_one] at h0
      exact absurd h0 (by decide)
  rw [heq, Finset.card_union_of_disjoint hdisj]

lemma f2Weight_dicksonCanonical_var {N r : ℕ} (hr : 2 * r ≤ N) (h : 2 * r < N) :
    2 * f2Weight (dicksonCanonical N r hr (.var h)) = 2 ^ N := by
  let f := dicksonCanonical N r hr (.var h)
  let s : Fin N → ZMod 2 := Pi.single ⟨2 * r, h⟩ 1
  have hflip : ∀ y : Fin N → ZMod 2, f (y + s) = 1 + f y := by
    intro y
    unfold f dicksonCanonical
    have hsum : (∑ k : Fin r, (y + s) ⟨2 * k.1, by omega⟩ * (y + s) ⟨2 * k.1 + 1, by omega⟩) =
        ∑ k : Fin r, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : (⟨2 * k.1, by omega⟩ : Fin N) ≠ ⟨2 * r, h⟩ := fun hh => by
        have := congrArg Fin.val hh; dsimp at this; omega
      have h2 : (⟨2 * k.1 + 1, by omega⟩ : Fin N) ≠ ⟨2 * r, h⟩ := fun hh => by
        have := congrArg Fin.val hh; dsimp at this; omega
      simp [s, h1, h2]
    have htail : (y + s) ⟨2 * r, h⟩ = y ⟨2 * r, h⟩ + 1 := by
      simp [s]
    dsimp only
    rw [hsum, htail]; ring
  have hcomp : f2Weight (fun y => 1 + f y) = f2Weight f := by
    have h1 : (fun y => 1 + f y) = fun y => f (LinearEquiv.refl (ZMod 2) (Fin N → ZMod 2) y + s) := by
      funext y; simp [hflip]
    rw [h1]
    exact f2Weight_comp_affine f (LinearEquiv.refl _ _) s
  have htot := f2Weight_add_one f
  rw [hcomp] at htot
  change 2 * f2Weight f = 2 ^ N
  omega

lemma f2Weight_dicksonCanonical_zero (N : ℕ) :
    ∀ (r : ℕ) (hr : 2 * r ≤ N),
      2 * f2Weight (dicksonCanonical N r hr .zero) + 2 ^ (N - r) = 2 ^ N := by
  intro r
  induction r with
  | zero =>
      intro hr
      have h0 : f2Weight (dicksonCanonical N 0 hr .zero) = 0 := by
        unfold f2Weight dicksonCanonical
        simp
      rw [h0]; simp
  | succ r ih =>
      intro hr
      have hr' : 2 * r ≤ N := by omega
      let f_old := dicksonCanonical N r hr' .zero
      let f_new := dicksonCanonical N (r + 1) hr .zero
      let idx0 : Fin N := ⟨2 * r, by omega⟩
      let idx1 : Fin N := ⟨2 * r + 1, by omega⟩
      have hne01 : idx0 ≠ idx1 := fun h => by
        have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
      have hnew_eq : ∀ y : Fin N → ZMod 2, f_new y = f_old y + y idx0 * y idx1 := by
        intro y
        unfold f_new f_old dicksonCanonical
        rw [add_zero, add_zero, Fin.sum_univ_castSucc]
        rfl
      have hindep : ∀ (y : Fin N → ZMod 2) (a b : ZMod 2),
          f_old (y + a • Pi.single idx0 1 + b • Pi.single idx1 1) = f_old y := by
        intro y a b
        unfold f_old dicksonCanonical
        rw [add_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (⟨2 * k.1, by omega⟩ : Fin N) ≠ idx0 := fun h => by
          have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have h2 : (⟨2 * k.1, by omega⟩ : Fin N) ≠ idx1 := fun h => by
          have := congrArg Fin.val h; dsimp [idx1] at this; omega
        have h3 : (⟨2 * k.1 + 1, by omega⟩ : Fin N) ≠ idx0 := fun h => by
          have := congrArg Fin.val h; dsimp [idx0] at this; omega
        have h4 : (⟨2 * k.1 + 1, by omega⟩ : Fin N) ≠ idx1 := fun h => by
          have := congrArg Fin.val h; dsimp [idx1] at this; omega
        simp [h1, h2, h3, h4]
      -- Partition Fin N → ZMod 2 into 4 fibers by (y idx0, y idx1)
      let fiber (a b : ZMod 2) : Finset (Fin N → ZMod 2) :=
        Finset.univ.filter fun y => y idx0 = a ∧ y idx1 = b
      let fibOne (a b : ZMod 2) : Finset (Fin N → ZMod 2) :=
        (fiber a b).filter fun y => f_old y = 1
      have hfib_card : ∀ a b : ZMod 2, (fiber a b).card = (fiber 0 0).card := by
        intro a b
        refine Finset.card_bij (fun y _ => y + a • Pi.single idx0 1 + b • Pi.single idx1 1) ?_ ?_ ?_
        · intro y hy
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          constructor
          · simp [hne01, hy.1, zmod2_add_self]
          · simp [hne01.symm, hy.2, zmod2_add_self]
        · intro y₁ _ y₂ _ h
          funext i
          have hi := congrFun h i
          simp only [Pi.add_apply] at hi
          have hcancel : ∀ u v w : ZMod 2, u + w = v + w → u = v := fun u v w huv => by
            calc u = u + w + w := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = v + w + w := by rw [huv]
              _ = v := by rw [add_assoc, zmod2_add_self, add_zero]
          exact hcancel _ _ _ (hcancel _ _ _ hi)
        · intro y hy
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y + a • Pi.single idx0 1 + b • Pi.single idx1 1, ?_, ?_⟩
          · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · simp [hne01, hy.1]
            · simp [hne01.symm, hy.2]
          · funext i
            simp only [Pi.add_apply]
            set c0 := (a • Pi.single (M := fun _ => ZMod 2) idx0 (1 : ZMod 2)) i
            set c1 := (b • Pi.single (M := fun _ => ZMod 2) idx1 (1 : ZMod 2)) i
            calc y i + c0 + c1 + c0 + c1 = y i + (c0 + c0) + (c1 + c1) := by ring
              _ = y i := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      have hfibOne_card : ∀ a b : ZMod 2, (fibOne a b).card = (fibOne 0 0).card := by
        intro a b
        refine Finset.card_bij (fun y _ => y + a • Pi.single idx0 1 + b • Pi.single idx1 1) ?_ ?_ ?_
        · intro y hy
          simp only [fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp [hne01, hy.1.1, zmod2_add_self]
          · simp [hne01.symm, hy.1.2, zmod2_add_self]
          · rw [hindep]; exact hy.2
        · intro y₁ _ y₂ _ h
          funext i
          have hi := congrFun h i
          simp only [Pi.add_apply] at hi
          have hcancel : ∀ u v w : ZMod 2, u + w = v + w → u = v := fun u v w huv => by
            calc u = u + w + w := by rw [add_assoc, zmod2_add_self, add_zero]
              _ = v + w + w := by rw [huv]
              _ = v := by rw [add_assoc, zmod2_add_self, add_zero]
          exact hcancel _ _ _ (hcancel _ _ _ hi)
        · intro y hy
          simp only [fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨y + a • Pi.single idx0 1 + b • Pi.single idx1 1, ?_, ?_⟩
          · simp only [fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · simp [hne01, hy.1.1]
            · simp [hne01.symm, hy.1.2]
            · rw [hindep]; exact hy.2
          · funext i
            simp only [Pi.add_apply]
            set c0 := (a • Pi.single (M := fun _ => ZMod 2) idx0 (1 : ZMod 2)) i
            set c1 := (b • Pi.single (M := fun _ => ZMod 2) idx1 (1 : ZMod 2)) i
            calc y i + c0 + c1 + c0 + c1 = y i + (c0 + c0) + (c1 + c1) := by ring
              _ = y i := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      -- Total cards across the 4 disjoint fibers
      have htot_fib : 4 * (fiber 0 0).card = 2 ^ N := by
        have hpart : Finset.univ = (Finset.univ : Finset (ZMod 2 × ZMod 2)).biUnion (fun p => fiber p.1 p.2) := by
          ext y; simp [fiber]
        have hdisj : ((Finset.univ : Finset (ZMod 2 × ZMod 2)) : Set (ZMod 2 × ZMod 2)).PairwiseDisjoint
            (fun p => fiber p.1 p.2) := by
          intro p _ q _ hpq
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hyp hyq
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hyp hyq
          exact hpq (Prod.ext (hyp.1.symm.trans hyq.1) (hyp.2.symm.trans hyq.2))
        have hc : (Finset.univ : Finset (Fin N → ZMod 2)).card =
            ∑ p : ZMod 2 × ZMod 2, (fiber p.1 p.2).card := by
          conv_lhs => rw [hpart]
          exact Finset.card_biUnion hdisj
        rw [Finset.card_univ, card_fin_fun_zmod2] at hc
        simp_rw [hfib_card] at hc
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul] at hc
        omega
      have htot_old : 4 * (fibOne 0 0).card = f2Weight f_old := by
        have hpart : (Finset.univ.filter fun y => f_old y = 1) =
            (Finset.univ : Finset (ZMod 2 × ZMod 2)).biUnion (fun p => fibOne p.1 p.2) := by
          ext y; simp [fibOne, fiber]
        have hdisj : ((Finset.univ : Finset (ZMod 2 × ZMod 2)) : Set (ZMod 2 × ZMod 2)).PairwiseDisjoint
            (fun p => fibOne p.1 p.2) := by
          intro p _ q _ hpq
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hyp hyq
          simp only [fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hyp hyq
          exact hpq (Prod.ext (hyp.1.1.symm.trans hyq.1.1) (hyp.1.2.symm.trans hyq.1.2))
        have hc : f2Weight f_old = ∑ p : ZMod 2 × ZMod 2, (fibOne p.1 p.2).card := by
          unfold f2Weight
          rw [hpart]
          exact Finset.card_biUnion hdisj
        simp_rw [hfibOne_card] at hc
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul] at hc
        omega
      -- Count f_new = 1 across the 4 fibers
      let fibNew (a b : ZMod 2) : Finset (Fin N → ZMod 2) :=
        (fiber a b).filter fun y => f_new y = 1
      have htot_new : f2Weight f_new =
          (fibNew 0 0).card + (fibNew 0 1).card + (fibNew 1 0).card + (fibNew 1 1).card := by
        have hpart : (Finset.univ.filter fun y => f_new y = 1) =
            (Finset.univ : Finset (ZMod 2 × ZMod 2)).biUnion (fun p => fibNew p.1 p.2) := by
          ext y; simp [fibNew, fiber]
        have hdisj : ((Finset.univ : Finset (ZMod 2 × ZMod 2)) : Set (ZMod 2 × ZMod 2)).PairwiseDisjoint
            (fun p => fibNew p.1 p.2) := by
          intro p _ q _ hpq
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hyp hyq
          simp only [fibNew, fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hyp hyq
          exact hpq (Prod.ext (hyp.1.1.symm.trans hyq.1.1) (hyp.1.2.symm.trans hyq.1.2))
        have hc : f2Weight f_new = ∑ p : ZMod 2 × ZMod 2, (fibNew p.1 p.2).card := by
          unfold f2Weight
          rw [hpart]
          exact Finset.card_biUnion hdisj
        rw [hc, Fintype.sum_prod_type]
        have hsum2 : ∀ g : ZMod 2 → ℕ, (∑ x : ZMod 2, g x) = g 0 + g 1 := fun g => by
          rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
        simp_rw [hsum2]; ring
      have hfn00 : fibNew 0 0 = fibOne 0 0 := by
        ext y; simp only [fibNew, fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and, hnew_eq]
        constructor <;> rintro ⟨⟨h0, h1⟩, hf⟩ <;> exact ⟨⟨h0, h1⟩, by simpa [h0, h1] using hf⟩
      have hfn01 : fibNew 0 1 = fibOne 0 1 := by
        ext y; simp only [fibNew, fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and, hnew_eq]
        constructor <;> rintro ⟨⟨h0, h1⟩, hf⟩ <;> exact ⟨⟨h0, h1⟩, by simpa [h0, h1] using hf⟩
      have hfn10 : fibNew 1 0 = fibOne 1 0 := by
        ext y; simp only [fibNew, fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and, hnew_eq]
        constructor <;> rintro ⟨⟨h0, h1⟩, hf⟩ <;> exact ⟨⟨h0, h1⟩, by simpa [h0, h1] using hf⟩
      have hfn11 : (fibNew 1 1).card + (fibOne 1 1).card = (fiber 1 1).card := by
        have hdisj : Disjoint (fibNew 1 1) (fibOne 1 1) := by
          rw [Finset.disjoint_left]
          intro y h1 h2
          simp only [fibNew, fibOne, fiber, Finset.mem_filter, Finset.mem_univ, true_and, hnew_eq] at h1 h2
          rw [h1.1.1, h1.1.2, h2.2, mul_one, zmod2_one_add_one] at h1
          exact absurd h1.2 (by decide)
        have hunion : fibNew 1 1 ∪ fibOne 1 1 = fiber 1 1 := by
          ext y
          simp only [Finset.mem_union, fibNew, fibOne, fiber, Finset.mem_filter, Finset.mem_univ,
            true_and, hnew_eq]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            rcases zmod2_eq_zero_or_one (f_old y) with hf | hf
            · left; exact ⟨h, by simp [hf, h.1, h.2]⟩
            · right; exact ⟨h, hf⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hfn00, hfn01, hfn10, hfibOne_card 0 1, hfibOne_card 1 0] at htot_new
      rw [hfibOne_card 1 1, hfib_card 1 1] at hfn11
      have hIH : 2 * f2Weight f_old + 2 ^ (N - r) = 2 ^ N := ih hr'
      have hpow : 2 ^ (N - r) = 2 * 2 ^ (N - (r + 1)) := by
        have hsub : N - r = (N - (r + 1)) + 1 := by omega
        rw [hsub, pow_succ]; ring
      change 2 * f2Weight f_new + 2 ^ (N - (r + 1)) = 2 ^ N
      omega

lemma f2Weight_dicksonCanonical_one {N r : ℕ} (hr : 2 * r ≤ N) :
    2 * f2Weight (dicksonCanonical N r hr .one) = 2 ^ N + 2 ^ (N - r) := by
  have h1 : dicksonCanonical N r hr .one = fun y => 1 + dicksonCanonical N r hr .zero y := by
    funext y; unfold dicksonCanonical; ring
  rw [h1]
  have ha := f2Weight_add_one (dicksonCanonical N r hr .zero)
  have hb := f2Weight_dicksonCanonical_zero N r hr
  omega

/-- **Dickson Weight Spectrum:** Every quadratic Boolean function on `Fin N → 𝔽₂` of polar rank `2r`
has `2 * wt(f) ∈ {2^N, 2^N - 2^(N - r), 2^N + 2^(N - r)}`. -/
theorem isQuad_weight_spectrum {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2} (hf : IsQuad f) :
    ∃ r : ℕ, 2 * r ≤ N ∧ Matrix.rank (polarMatrix f) = 2 * r ∧
      (2 * f2Weight f = 2 ^ N ∨
       2 * f2Weight f + 2 ^ (N - r) = 2 ^ N ∨
       2 * f2Weight f = 2 ^ N + 2 ^ (N - r)) := by
  rcases dickson_normal_form N f hf with ⟨r, hr, t, Φ, s, hΦ⟩
  have hrank : Matrix.rank (polarMatrix f) = 2 * r := by
    have h1 := polarMatrix_rank_comp_affine hf Φ s (fun y => (hΦ y).symm)
    rw [polarMatrix_dicksonCanonical_rank hr t] at h1
    exact h1.symm
  have hwt : f2Weight f = f2Weight (dicksonCanonical N r hr t) := by
    have h1 := f2Weight_comp_affine f Φ s
    have h2 : (fun y => f (Φ y + s)) = dicksonCanonical N r hr t := funext hΦ
    rw [h2] at h1
    exact h1.symm
  refine ⟨r, hr, hrank, ?_⟩
  rw [hwt]
  cases t with
  | zero => right; left; exact f2Weight_dicksonCanonical_zero N r hr
  | one => right; right; exact f2Weight_dicksonCanonical_one hr
  | var h => left; exact f2Weight_dicksonCanonical_var hr h

/-- Reed–Muller `RM(2, N)` minimum distance: every nonzero quadratic Boolean function has
weight `≥ 2^N / 4`. -/
theorem f2Weight_nonzero_quad_ge {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsQuad f) (hne : f ≠ 0) : 2 ^ N ≤ 4 * f2Weight f := by
  rcases isQuad_weight_spectrum hf with ⟨r, hr, _, hsp⟩
  have hpos : 0 < f2Weight f := by
    have hex : ∃ x, f x ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    rcases hex with ⟨x, hx⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, zmod2_eq_one_of_ne_zero hx⟩⟩
  rcases hsp with h1 | h2 | h3
  · linarith [Nat.zero_le (2 ^ (N - r))]
  · by_cases hr0 : r = 0
    · subst hr0; simp only [Nat.sub_zero] at h2; omega
    · have hpow : 2 * 2 ^ (N - r) ≤ 2 ^ N := by
        have h1 : N - r + 1 ≤ N := by omega
        calc 2 * 2 ^ (N - r) = 2 ^ (N - r + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) h1
      omega
  · linarith [Nat.zero_le (2 ^ (N - r))]

/-- Every quadratic Boolean function of symplectic rank `≥ 4` (`r ≥ 2`) has weight `≥ (3/8) * 2^N`. -/
theorem f2Weight_rank_ge_four {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsQuad f) (hr4 : 4 ≤ Matrix.rank (polarMatrix f)) :
    3 * 2 ^ N ≤ 8 * f2Weight f := by
  rcases isQuad_weight_spectrum hf with ⟨r, hr, hrank, hsp⟩
  have hr2 : 2 ≤ r := by omega
  have hpow : 4 * 2 ^ (N - r) ≤ 2 ^ N := by
    have h1 : N - r + 2 ≤ N := by omega
    calc 4 * 2 ^ (N - r) = 2 ^ (N - r + 2) := by rw [pow_add]; ring
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) h1
  rcases hsp with h1 | h2 | h3 <;> omega

/-- Every quadratic Boolean function of symplectic rank `≥ 6` (`r ≥ 3`) has weight `≤ (9/16) * 2^N`. -/
theorem f2Weight_rank_ge_six_le {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsQuad f) (hr6 : 6 ≤ Matrix.rank (polarMatrix f)) :
    16 * f2Weight f ≤ 9 * 2 ^ N := by
  rcases isQuad_weight_spectrum hf with ⟨r, hr, hrank, hsp⟩
  have hr3 : 3 ≤ r := by omega
  have hpow : 8 * 2 ^ (N - r) ≤ 2 ^ N := by
    have h1 : N - r + 3 ≤ N := by omega
    calc 8 * 2 ^ (N - r) = 2 ^ (N - r + 3) := by rw [pow_add]; ring
      _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) h1
  rcases hsp with h1 | h2 | h3 <;> omega

/-- Minimum-weight codewords of `RM(2, N)` (weight `2^N / 4`) are products of two affine forms. -/
theorem isQuad_weight_quarter_eq_prod_affine {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (hf : IsQuad f) (hwt : 4 * f2Weight f = 2 ^ N) :
    ∃ (c₁ c₂ : ZMod 2) (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x, f x = (c₁ + L₁ x) * (c₂ + L₂ x) := by
  rcases dickson_normal_form N f hf with ⟨r, hr, t, Φ, s, hΦ⟩
  have hwt' : f2Weight f = f2Weight (dicksonCanonical N r hr t) := by
    have h1 := f2Weight_comp_affine f Φ s
    have h2 : (fun y => f (Φ y + s)) = dicksonCanonical N r hr t := funext hΦ
    rw [h2] at h1
    exact h1.symm
  rw [hwt'] at hwt
  have hpow_pos : 0 < 2 ^ N := Nat.two_pow_pos N
  cases t with
  | var h =>
      have hv := f2Weight_dicksonCanonical_var hr h
      omega
  | one =>
      have ho := f2Weight_dicksonCanonical_one hr
      linarith [Nat.two_pow_pos (N - r)]
  | zero =>
      have hz := f2Weight_dicksonCanonical_zero N r hr
      have hr1 : r = 1 := by
        by_contra hne
        by_cases hr0 : r = 0
        · subst hr0; simp only [Nat.sub_zero] at hz; omega
        · have hr2 : 2 ≤ r := by omega
          have hpow : 4 * 2 ^ (N - r) ≤ 2 ^ N := by
            have h1 : N - r + 2 ≤ N := by omega
            calc 4 * 2 ^ (N - r) = 2 ^ (N - r + 2) := by rw [pow_add]; ring
              _ ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) h1
          omega
      subst hr1
      let L₁ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨0, by omega⟩).comp Φ.symm.toLinearMap
      let L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨1, by omega⟩).comp Φ.symm.toLinearMap
      refine ⟨L₁ s, L₂ s, L₁, L₂, fun x => ?_⟩
      have harg : Φ (Φ.symm (x + s)) + s = x := by
        rw [LinearEquiv.apply_symm_apply]
        funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
      have hx := hΦ (Φ.symm (x + s))
      rw [harg] at hx
      rw [hx]
      unfold dicksonCanonical
      simp only [Fin.sum_univ_one, add_zero, Fin.val_zero, mul_zero, zero_add]
      have hL1 : L₁ s + L₁ x = Φ.symm (x + s) ⟨0, by omega⟩ := by
        simp only [L₁, LinearMap.comp_apply, LinearEquiv.coe_coe, coordLin, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, Pi.add_apply]; ring
      have hL2 : L₂ s + L₂ x = Φ.symm (x + s) ⟨1, by omega⟩ := by
        simp only [L₂, LinearMap.comp_apply, LinearEquiv.coe_coe, coordLin, LinearMap.coe_mk,
          AddHom.coe_mk, map_add, Pi.add_apply]; ring
      rw [hL1, hL2]

/-! ### 2.3 Key Algebraic Lemma: Dickson Annihilator Dichotomy (`deg2_product_dichotomy`) -/

/-- Pure 8-line algebraic lemma classifying zero-pairs in `Ann_2(y_0 y_1 + y_2 y_3)`. -/
lemma ann4_zero_pair_lemma (a00 a01 a10 a11 d00 d01 d10 d11 : ZMod 2)
    (h00 : a00 * d00 = 0) (h01 : a01 * d01 = 0) (h10 : a10 * d10 = 0) (h11 : a11 * d11 = 0)
    (hr0 : (a00 + a01) * (d00 + d01) = 0) (hr1 : (a10 + a11) * (d10 + d11) = 0)
    (hc0 : (a00 + a10) * (d00 + d10) = 0) (hc1 : (a01 + a11) * (d01 + d11) = 0)
    (hall : (a00 + a01 + a10 + a11) * (d00 + d01 + d10 + d11) = 0) :
    (a00 = 0 ∧ a01 = 0 ∧ a10 = 0 ∧ a11 = 0) ∨
    (d00 = 0 ∧ d01 = 0 ∧ d10 = 0 ∧ d11 = 0) := by
  have cross : ∀ (x y u v : ZMod 2), x * u = 0 → y * v = 0 → (x + y) * (u + v) = 0 →
      x * v = 0 ∧ y * u = 0 := by
    intro x y u v hxu hyv hxy
    constructor
    · calc x * v = x * x * v + x * x * u + y * (x * u) + x * (y * v) := by
              rw [zmod2_mul_self, hxu, hyv]; ring
        _ = x * ((x + y) * (u + v)) := by ring
        _ = 0 := by rw [hxy, mul_zero]
    · calc y * u = y * y * u + y * y * v + x * (y * v) + y * (x * u) := by
              rw [zmod2_mul_self, hxu, hyv]; ring
        _ = y * ((x + y) * (u + v)) := by ring
        _ = 0 := by rw [hxy, mul_zero]
  have ⟨h00_01, h01_00⟩ := cross a00 a01 d00 d01 h00 h01 hr0
  have ⟨h10_11, h11_10⟩ := cross a10 a11 d10 d11 h10 h11 hr1
  have ⟨h00_10, h10_00⟩ := cross a00 a10 d00 d10 h00 h10 hc0
  have ⟨h01_11, h11_01⟩ := cross a01 a11 d01 d11 h01 h11 hc1
  have h00_11 : a00 * d11 = 0 := by
    calc a00 * d11 = a00 * a00 * d11 +
            a00 * (a00 * d00) + a00 * (a00 * d01) + a00 * (a00 * d10) +
            a01 * (a00 * d00) + a01 * (a00 * d01) + a01 * (a00 * d10) + a00 * (a01 * d11) +
            a10 * (a00 * d00) + a10 * (a00 * d01) + a10 * (a00 * d10) + a00 * (a10 * d11) +
            a11 * (a00 * d00) + a11 * (a00 * d01) + a11 * (a00 * d10) + a00 * (a11 * d11) := by
              rw [zmod2_mul_self, h00, h00_01, h00_10, h01_11, h10_11, h11]; ring
      _ = a00 * ((a00 + a01 + a10 + a11) * (d00 + d01 + d10 + d11)) := by ring
      _ = 0 := by rw [hall, mul_zero]
  have h01_10 : a01 * d10 = 0 := by
    calc a01 * d10 = a01 * a01 * d10 +
            a00 * (a01 * d00) + a00 * (a01 * d01) + a01 * (a00 * d10) + a00 * (a01 * d11) +
            a01 * (a01 * d00) + a01 * (a01 * d01) + a01 * (a01 * d11) +
            a10 * (a01 * d00) + a10 * (a01 * d01) + a01 * (a10 * d10) + a10 * (a01 * d11) +
            a11 * (a01 * d00) + a11 * (a01 * d01) + a01 * (a11 * d10) + a11 * (a01 * d11) := by
              rw [zmod2_mul_self, h01_00, h01, h00_10, h01_11, h10, h11_10]; ring
      _ = a01 * ((a00 + a01 + a10 + a11) * (d00 + d01 + d10 + d11)) := by ring
      _ = 0 := by rw [hall, mul_zero]
  have h10_01 : a10 * d01 = 0 := by
    calc a10 * d01 = a10 * a10 * d01 +
            a00 * (a10 * d00) + a10 * (a00 * d01) + a00 * (a10 * d10) + a00 * (a10 * d11) +
            a01 * (a10 * d00) + a10 * (a01 * d01) + a01 * (a10 * d10) + a01 * (a10 * d11) +
            a10 * (a10 * d00) + a10 * (a10 * d10) + a10 * (a10 * d11) +
            a11 * (a10 * d00) + a10 * (a11 * d01) + a11 * (a10 * d10) + a11 * (a10 * d11) := by
              rw [zmod2_mul_self, h10_00, h00_01, h10, h10_11, h01, h11_01]; ring
      _ = a10 * ((a00 + a01 + a10 + a11) * (d00 + d01 + d10 + d11)) := by ring
      _ = 0 := by rw [hall, mul_zero]
  have h11_00 : a11 * d00 = 0 := by
    calc a11 * d00 = a11 * a11 * d00 +
            a11 * (a00 * d00) + a00 * (a11 * d01) + a00 * (a11 * d10) + a00 * (a11 * d11) +
            a11 * (a01 * d00) + a01 * (a11 * d01) + a01 * (a11 * d10) + a01 * (a11 * d11) +
            a11 * (a10 * d00) + a10 * (a11 * d01) + a10 * (a11 * d10) + a10 * (a11 * d11) +
            a11 * (a11 * d01) + a11 * (a11 * d10) + a11 * (a11 * d11) := by
              rw [zmod2_mul_self, h00, h11_01, h11_10, h11, h01_00, h10_00]; ring
      _ = a11 * ((a00 + a01 + a10 + a11) * (d00 + d01 + d10 + d11)) := by ring
      _ = 0 := by rw [hall, mul_zero]
  by_cases ha00 : a00 = 0
  · by_cases ha01 : a01 = 0
    · by_cases ha10 : a10 = 0
      · by_cases ha11 : a11 = 0
        · left; exact ⟨ha00, ha01, ha10, ha11⟩
        · right
          have h1 := zmod2_eq_one_of_ne_zero ha11
          rw [h1, one_mul] at h11_00 h11_01 h11_10 h11
          exact ⟨h11_00, h11_01, h11_10, h11⟩
      · right
        have h1 := zmod2_eq_one_of_ne_zero ha10
        rw [h1, one_mul] at h10_00 h10_01 h10 h10_11
        exact ⟨h10_00, h10_01, h10, h10_11⟩
    · right
      have h1 := zmod2_eq_one_of_ne_zero ha01
      rw [h1, one_mul] at h01_00 h01 h01_10 h01_11
      exact ⟨h01_00, h01, h01_10, h01_11⟩
  · right
    have h1 := zmod2_eq_one_of_ne_zero ha00
    rw [h1, one_mul] at h00 h00_01 h00_10 h00_11
    exact ⟨h00, h00_01, h00_10, h00_11⟩

/-- Every degree-`≤ 2` annihilator of `y_0 y_1 + y_2 y_3` on `Fin N → 𝔽₂` (`N ≥ 4`) depends
only on the first 4 coordinates `y_0, y_1, y_2, y_3`. -/
lemma ann2_dickson2_zero_depends_on_first4 {N : ℕ} (hN : 4 ≤ N)
    {g : (Fin N → ZMod 2) → ZMod 2} (hg : IsQuad g)
    (hann : ∀ y, g y * dicksonCanonical N 2 (by omega) .zero y = 0) :
    ∀ y z : Fin N → ZMod 2,
      z ⟨0, by omega⟩ = 0 → z ⟨1, by omega⟩ = 0 → z ⟨2, by omega⟩ = 0 → z ⟨3, by omega⟩ = 0 →
      g (y + z) = g y := by
  intro y z hz0 hz1 hz2 hz3
  let w := dicksonCanonical N 2 (by omega) .zero
  have hw_eval : ∀ x : Fin N → ZMod 2,
      w x = x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨2, by omega⟩ * x ⟨3, by omega⟩ := by
    intro x; unfold w dicksonCanonical; rw [Fin.sum_univ_two]; simp
  have hw_shift : ∀ x : Fin N → ZMod 2, w (x + z) = w x := by
    intro x; simp [hw_eval, hz0, hz1, hz2, hz3]
  -- d := f2Deriv z g is affine and vanishes on {w = 1}
  let d : (Fin N → ZMod 2) → ZMod 2 := f2Deriv z g
  have hd_aff : IsAffine d := by
    rw [isAffine_iff_polarForm_eq_zero]
    funext a b
    simp only [Pi.zero_apply]
    have h := congrFun (hg a b z) 0
    rw [f2Deriv_three_eq] at h
    simp only [Pi.zero_apply, zero_add] at h
    unfold polarForm d f2Deriv
    have ha : a + z = z + a := by abel
    have hb : b + z = z + b := by abel
    have hab : a + b + z = z + a + b := by abel
    calc (g (a + b + z) + g (a + b)) + (g (a + z) + g a) + (g (b + z) + g b) + (g (0 + z) + g 0)
        = g (a + b + z) + g (a + b) + g (a + z) + g (b + z) + g a + g b + g z + g 0 := by
            rw [zero_add]; ring
      _ = 0 := h
  have hd_ann : ∀ x : Fin N → ZMod 2, w x = 1 → d x = 0 := by
    intro x hwx
    have h1 : g x * w x = 0 := hann x
    have h2 : g (x + z) * w (x + z) = 0 := hann (x + z)
    rw [hwx, mul_one] at h1
    rw [hw_shift, hwx, mul_one] at h2
    simp [d, f2Deriv, h1, h2]
  rcases hd_aff with ⟨c, l, hcl⟩
  -- Build standard support points of w = 1
  let e : Fin N → (Fin N → ZMod 2) := fun i => Pi.single i 1
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  let i2 : Fin N := ⟨2, by omega⟩
  let i3 : Fin N := ⟨3, by omega⟩
  let p1 : Fin N → ZMod 2 := e i0 + e i1
  let p4 : Fin N → ZMod 2 := e i2 + e i3
  have hw_p1 : w p1 = 1 := by
    rw [hw_eval]; simp [p1, e, i0, i1, Fin.ext_iff]
  have hw_p4 : w p4 = 1 := by
    rw [hw_eval]; simp [p4, e, i2, i3, Fin.ext_iff]
  have hdiff : ∀ (u : Fin N → ZMod 2) (k : Fin N), d (u + e k) + d u = l k := by
    intro u k
    rw [hcl, hcl]
    have hsum : (∑ i : Fin N, l i * (u + e k) i) = (∑ i : Fin N, l i * u i) + l k := by
      have ht : ∀ i : Fin N, l i * (u + e k) i = l i * u i + l i * e k i := fun i => by
        simp [Pi.add_apply, mul_add]
      simp_rw [ht, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single k]
      · simp [e]
      · intro i _ hik; simp [e, hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsum]
    set S := ∑ i : Fin N, l i * u i
    calc c + (S + l k) + (c + S) = (c + c) + (S + S) + l k := by ring
      _ = l k := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
  have hl_zero : ∀ k : Fin N, l k = 0 := by
    intro k
    by_cases hk0 : k = i0
    · subst hk0
      have hw' : w (p4 + e i0) = 1 := by
        rw [hw_eval]; simp [p4, e, i0, i2, i3, Fin.ext_iff]
      rw [← hdiff p4 i0, hd_ann _ hw', hd_ann _ hw_p4, add_zero]
    · by_cases hk1 : k = i1
      · subst hk1
        have hw' : w (p4 + e i1) = 1 := by
          rw [hw_eval]; simp [p4, e, i1, i2, i3, Fin.ext_iff]
        rw [← hdiff p4 i1, hd_ann _ hw', hd_ann _ hw_p4, add_zero]
      · have hw' : w (p1 + e k) = 1 := by
          rw [hw_eval]
          have h0 : k ≠ i0 := hk0
          have h1 : k ≠ i1 := hk1
          by_cases hk2 : k = i2
          · subst hk2; simp [p1, e, i0, i1, i2, Fin.ext_iff]
          · by_cases hk3 : k = i3
            · subst hk3; simp [p1, e, i0, i1, i3, Fin.ext_iff]
            · simp [p1, e, i0, i1, i2, i3, Fin.ext_iff,
                Ne.symm h0, Ne.symm h1, Ne.symm hk2, Ne.symm hk3]
        rw [← hdiff p1 k, hd_ann _ hw', hd_ann _ hw_p1, add_zero]
  have hc0 : c = 0 := by
    have hp := hd_ann p1 hw_p1
    rw [hcl] at hp
    simp only [hl_zero, zero_mul, Finset.sum_const_zero, add_zero] at hp
    exact hp
  have hdy : d y = 0 := by
    rw [hcl, hc0]; simp [hl_zero]
  change g (y + z) + g y = 0 at hdy
  calc g (y + z) = (g (y + z) + g y) + g y := by rw [add_assoc, zmod2_add_self, add_zero]
    _ = g y := by rw [hdy, zero_add]

/-- Exact 5-dimensional basis representation of `Ann_2(y_0 y_1 + y_2 y_3)` on `Fin 4 → 𝔽₂`. -/
lemma ann2_4var_basis {g : (Fin 4 → ZMod 2) → ZMod 2} (hg : IsQuad g)
    (hann : ∀ y : Fin 4 → ZMod 2, g y * (y 0 * y 1 + y 2 * y 3) = 0) :
    ∃ t a02 a03 a12 a13 : ZMod 2,
      ∀ y : Fin 4 → ZMod 2,
        g y = t * (1 + y 0 * y 1 + y 2 * y 3) +
              a02 * (1 + y 0) * (1 + y 2) +
              a03 * (1 + y 0) * (1 + y 3) +
              a12 * (1 + y 1) * (1 + y 2) +
              a13 * (1 + y 1) * (1 + y 3) := by
  rcases (isQuad_iff_poly g).mp hg with ⟨c, l, q, hpoly⟩
  -- Unfold polynomial expansion on Fin 4 explicitly
  have hexp : ∀ y : Fin 4 → ZMod 2,
      g y = c + l 0 * y 0 + l 1 * y 1 + l 2 * y 2 + l 3 * y 3 +
            q 0 1 * y 0 * y 1 + q 0 2 * y 0 * y 2 + q 0 3 * y 0 * y 3 +
            q 1 2 * y 1 * y 2 + q 1 3 * y 1 * y 3 + q 2 3 * y 2 * y 3 := by
    intro y
    rw [hpoly y]
    have hs1 : (∑ i : Fin 4, l i * y i) =
        l 0 * y 0 + l 1 * y 1 + l 2 * y 2 + l 3 * y 3 := by
      rw [Fin.sum_univ_four]
    have hs2 : (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), q i j * y i * y j) =
        q 0 1 * y 0 * y 1 + q 0 2 * y 0 * y 2 + q 0 3 * y 0 * y 3 +
        q 1 2 * y 1 * y 2 + q 1 3 * y 1 * y 3 + q 2 3 * y 2 * y 3 := by
      rw [Fin.sum_univ_four]
      have hf0 : Finset.univ.filter (fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
      have hf1 : Finset.univ.filter (fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
      have hf2 : Finset.univ.filter (fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
      have hf3 : Finset.univ.filter (fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
      rw [hf0, hf1, hf2, hf3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Finset.sum_empty, add_zero, Fin.reduceEq, or_self, not_false_eq_true]
      ring
    rw [hs1, hs2]; ring
  -- Evaluate g = 0 at the 6 points where y_0 y_1 + y_2 y_3 = 1
  have hv : ∀ a b c' d : ZMod 2, a * b + c' * d = 1 → g ![a, b, c', d] = 0 := by
    intro a b c' d h1
    have h0 := hann ![a, b, c', d]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    rw [h1, mul_one] at h0; exact h0
  have hp1 : c + l 0 + l 1 + q 0 1 = 0 := by
    have h := hv 1 1 0 0 (by decide); rw [hexp] at h; simpa using h
  have hp2 : c + l 0 + l 1 + l 2 + q 0 1 + q 0 2 + q 1 2 = 0 := by
    have h := hv 1 1 1 0 (by decide); rw [hexp] at h; simpa using h
  have hp3 : c + l 0 + l 1 + l 3 + q 0 1 + q 0 3 + q 1 3 = 0 := by
    have h := hv 1 1 0 1 (by decide); rw [hexp] at h; simpa using h
  have hp4 : c + l 2 + l 3 + q 2 3 = 0 := by
    have h := hv 0 0 1 1 (by decide); rw [hexp] at h; simpa using h
  have hp5 : c + l 0 + l 2 + l 3 + q 0 2 + q 0 3 + q 2 3 = 0 := by
    have h := hv 1 0 1 1 (by decide); rw [hexp] at h; simpa using h
  have hp6 : c + l 1 + l 2 + l 3 + q 1 2 + q 1 3 + q 2 3 = 0 := by
    have h := hv 0 1 1 1 (by decide); rw [hexp] at h; simpa using h
  have solve_eq : ∀ u v : ZMod 2, u + v = 0 → u = v := fun u v huv => by
    calc u = u + v + v := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = v := by rw [huv, zero_add]
  have hl2 : l 2 = q 0 2 + q 1 2 := solve_eq _ _ (by
    calc l 2 + (q 0 2 + q 1 2) = (c + l 0 + l 1 + q 0 1) + (c + l 0 + l 1 + l 2 + q 0 1 + q 0 2 + q 1 2) := by
          ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
      _ = 0 := by rw [hp1, hp2, add_zero])
  have hl3 : l 3 = q 0 3 + q 1 3 := solve_eq _ _ (by
    calc l 3 + (q 0 3 + q 1 3) = (c + l 0 + l 1 + q 0 1) + (c + l 0 + l 1 + l 3 + q 0 1 + q 0 3 + q 1 3) := by
          ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
      _ = 0 := by rw [hp1, hp3, add_zero])
  have hl0 : l 0 = q 0 2 + q 0 3 := solve_eq _ _ (by
    calc l 0 + (q 0 2 + q 0 3) = (c + l 2 + l 3 + q 2 3) + (c + l 0 + l 2 + l 3 + q 0 2 + q 0 3 + q 2 3) := by
          ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
      _ = 0 := by rw [hp4, hp5, add_zero])
  have hl1 : l 1 = q 1 2 + q 1 3 := solve_eq _ _ (by
    calc l 1 + (q 1 2 + q 1 3) = (c + l 2 + l 3 + q 2 3) + (c + l 1 + l 2 + l 3 + q 1 2 + q 1 3 + q 2 3) := by
          ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]
      _ = 0 := by rw [hp4, hp6, add_zero])
  have hq01 : q 0 1 = c + q 0 2 + q 0 3 + q 1 2 + q 1 3 := solve_eq _ _ (by
    rw [hl0, hl1] at hp1
    calc q 0 1 + (c + q 0 2 + q 0 3 + q 1 2 + q 1 3) = c + (q 0 2 + q 0 3) + (q 1 2 + q 1 3) + q 0 1 := by ring
      _ = 0 := hp1)
  have hq23 : q 2 3 = c + q 0 2 + q 0 3 + q 1 2 + q 1 3 := solve_eq _ _ (by
    rw [hl2, hl3] at hp4
    calc q 2 3 + (c + q 0 2 + q 0 3 + q 1 2 + q 1 3) = c + (q 0 2 + q 1 2) + (q 0 3 + q 1 3) + q 2 3 := by ring
      _ = 0 := hp4)
  refine ⟨c + q 0 2 + q 0 3 + q 1 2 + q 1 3, q 0 2, q 0 3, q 1 2, q 1 3, fun y => ?_⟩
  rw [hexp, hl0, hl1, hl2, hl3, hq01, hq23]
  ring_nf
  simp [show (2 : ZMod 2) = 0 from rfl]

/-- For `r ≥ 3`, every degree-`≤ 2` annihilator of a Dickson canonical form is trivial (`0` or `1 + w`). -/
lemma ann2_dickson_ge3_trivial {N r' : ℕ} (hr : 2 * (r' + 3) ≤ N) (t : DicksonTail N (r' + 3))
    {q : (Fin N → ZMod 2) → ZMod 2} (hq : IsQuad q)
    (hqann : ∀ y, q y * dicksonCanonical N (r' + 3) hr t y = 0) :
    q = 0 ∨ q = fun y => 1 + dicksonCanonical N (r' + 3) hr t y := by
  let w' := dicksonCanonical N (r' + 3) hr t
  have hw' : IsQuad w' := dicksonCanonical_isQuad hr t
  by_contra hnt
  push Not at hnt
  rcases hnt with ⟨hq0, hqne⟩
  let q' : (Fin N → ZMod 2) → ZMod 2 := fun y => (1 + w' y) + q y
  have hq'quad : IsQuad q' := isQuad_add (isQuad_add (isQuad_const 1) hw') hq
  have hq'0 : q' ≠ 0 := by
    intro h0; apply hqne; funext y
    have hy := congrFun h0 y
    change (1 + w' y) + q y = 0 at hy
    calc q y = (1 + w' y) + ((1 + w' y) + q y) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = 1 + w' y := by rw [hy, add_zero]
  have hdisj : ∀ y, q y * q' y = 0 := fun y => by
    dsimp [q']
    have h1 : q y * w' y = 0 := hqann y
    have h2 := zmod2_mul_self (q y)
    calc q y * (1 + w' y + q y) = (q y + q y * q y) + q y * w' y := by ring
      _ = (q y + q y) + 0 := by rw [h2, h1]
      _ = 0 := by rw [zmod2_add_self, add_zero]
  have hsum_fn : q + q' = fun y => 1 + w' y := by
    funext y; simp only [Pi.add_apply, q']
    calc q y + (1 + w' y + q y) = (q y + q y) + (1 + w' y) := by ring
      _ = 1 + w' y := by rw [zmod2_add_self, zero_add]
  have hwt_add : f2Weight q + f2Weight q' = f2Weight (fun y => 1 + w' y) := by
    rw [← f2Weight_disjoint_add hdisj, hsum_fn]
  have hrank_w' : Matrix.rank (polarMatrix w') = 2 * (r' + 3) :=
    polarMatrix_dicksonCanonical_rank hr t
  have hrank_add : 2 * (r' + 3) ≤ Matrix.rank (polarMatrix q) + Matrix.rank (polarMatrix q') := by
    rw [← hrank_w', ← polarMatrix_one_add w', ← hsum_fn, polarMatrix_add_fn]
    exact matrix_rank_add_le _ _
  rcases isQuad_weight_spectrum hq with ⟨rq, _, hrq, _⟩
  rcases isQuad_weight_spectrum hq'quad with ⟨rq', _, hrq', _⟩
  have h1w_quad : IsQuad (fun y => 1 + w' y) := isQuad_add (isQuad_const 1) hw'
  have h1w_rank : 6 ≤ Matrix.rank (polarMatrix (fun y => 1 + w' y)) := by
    rw [polarMatrix_one_add, hrank_w']; omega
  have hupper := f2Weight_rank_ge_six_le h1w_quad h1w_rank
  have hpow_pos : 0 < 2 ^ N := Nat.two_pow_pos N
  by_cases hrq2 : 2 ≤ rq
  · have hlb1 := f2Weight_rank_ge_four hq (by omega)
    have hlb2 := f2Weight_nonzero_quad_ge hq'quad hq'0
    omega
  · have hrq'2 : 2 ≤ rq' := by omega
    have hlb1 := f2Weight_nonzero_quad_ge hq hq0
    have hlb2 := f2Weight_rank_ge_four hq'quad (by omega)
    omega

/-- For `r = 2, tail = 1`, every degree-`≤ 2` annihilator is trivial (`0` or `1 + w`). -/
lemma ann2_dickson_2_one_trivial {N : ℕ} (hr : 2 * 2 ≤ N)
    {q : (Fin N → ZMod 2) → ZMod 2} (hq : IsQuad q)
    (hqann : ∀ y, q y * dicksonCanonical N 2 hr .one y = 0) :
    q = 0 ∨ q = fun y => 1 + dicksonCanonical N 2 hr .one y := by
  let w' := dicksonCanonical N 2 hr .one
  have hw' : IsQuad w' := dicksonCanonical_isQuad hr .one
  by_contra hnt
  push Not at hnt
  rcases hnt with ⟨hq0, hqne⟩
  let q' : (Fin N → ZMod 2) → ZMod 2 := fun y => (1 + w' y) + q y
  have hq'quad : IsQuad q' := isQuad_add (isQuad_add (isQuad_const 1) hw') hq
  have hq'0 : q' ≠ 0 := by
    intro h0; apply hqne; funext y
    have hy := congrFun h0 y
    change (1 + w' y) + q y = 0 at hy
    calc q y = (1 + w' y) + ((1 + w' y) + q y) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = 1 + w' y := by rw [hy, add_zero]
  have hdisj : ∀ y, q y * q' y = 0 := fun y => by
    dsimp [q']
    have h1 : q y * w' y = 0 := hqann y
    have h2 := zmod2_mul_self (q y)
    calc q y * (1 + w' y + q y) = (q y + q y * q y) + q y * w' y := by ring
      _ = (q y + q y) + 0 := by rw [h2, h1]
      _ = 0 := by rw [zmod2_add_self, add_zero]
  have hsum_fn : q + q' = fun y => 1 + w' y := by
    funext y; simp only [Pi.add_apply, q']
    calc q y + (1 + w' y + q y) = (q y + q y) + (1 + w' y) := by ring
      _ = 1 + w' y := by rw [zmod2_add_self, zero_add]
  have hwt_add : f2Weight q + f2Weight q' = f2Weight (fun y => 1 + w' y) := by
    rw [← f2Weight_disjoint_add hdisj, hsum_fn]
  have h1w : (fun y => 1 + w' y) = dicksonCanonical N 2 hr .zero := by
    funext y; unfold w' dicksonCanonical
    calc 1 + ((∑ k : Fin 2, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩) + 1)
        = (1 + 1) + ∑ k : Fin 2, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩ := by ring
      _ = (∑ k : Fin 2, y ⟨2 * k.1, by omega⟩ * y ⟨2 * k.1 + 1, by omega⟩) + 0 := by
          rw [zmod2_one_add_one, zero_add, add_zero]
  rw [h1w] at hwt_add
  have hwt0 := f2Weight_dicksonCanonical_zero N 2 hr
  have hlb1 := f2Weight_nonzero_quad_ge hq hq0
  have hlb2 := f2Weight_nonzero_quad_ge hq'quad hq'0
  have hpow : 4 * 2 ^ (N - 2) = 2 ^ N := by
    have hsub : N - 2 + 2 = N := by omega
    calc 4 * 2 ^ (N - 2) = 2 ^ (N - 2 + 2) := by rw [pow_add]; ring
      _ = 2 ^ N := by rw [hsub]
  have hpos : 0 < 2 ^ (N - 2) := Nat.two_pow_pos _
  omega

/-- For `r = 2, tail = y_4`, every degree-`≤ 2` annihilator is trivial (`0` or `1 + w`). -/
lemma ann2_dickson_2_var_trivial {N : ℕ} (hr : 2 * 2 ≤ N) (hlt5 : 2 * 2 < N)
    {q : (Fin N → ZMod 2) → ZMod 2} (hq : IsQuad q)
    (hqann : ∀ y, q y * dicksonCanonical N 2 hr (.var hlt5) y = 0) :
    q = 0 ∨ q = fun y => 1 + dicksonCanonical N 2 hr (.var hlt5) y := by
  let w' := dicksonCanonical N 2 hr (.var hlt5)
  have hw' : IsQuad w' := dicksonCanonical_isQuad hr (.var hlt5)
  by_contra hnt
  push Not at hnt
  rcases hnt with ⟨hq0, hqne⟩
  let q' : (Fin N → ZMod 2) → ZMod 2 := fun y => (1 + w' y) + q y
  have hq'quad : IsQuad q' := isQuad_add (isQuad_add (isQuad_const 1) hw') hq
  have hq'0 : q' ≠ 0 := by
    intro h0; apply hqne; funext y
    have hy := congrFun h0 y
    change (1 + w' y) + q y = 0 at hy
    calc q y = (1 + w' y) + ((1 + w' y) + q y) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = 1 + w' y := by rw [hy, add_zero]
  have hdisj : ∀ y, q y * q' y = 0 := fun y => by
    dsimp [q']
    have h1 : q y * w' y = 0 := hqann y
    have h2 := zmod2_mul_self (q y)
    calc q y * (1 + w' y + q y) = (q y + q y * q y) + q y * w' y := by ring
      _ = (q y + q y) + 0 := by rw [h2, h1]
      _ = 0 := by rw [zmod2_add_self, add_zero]
  have hsum_fn : q + q' = fun y => 1 + w' y := by
    funext y; simp only [Pi.add_apply, q']
    calc q y + (1 + w' y + q y) = (q y + q y) + (1 + w' y) := by ring
      _ = 1 + w' y := by rw [zmod2_add_self, zero_add]
  have hwt_add : f2Weight q + f2Weight q' = f2Weight (fun y => 1 + w' y) := by
    rw [← f2Weight_disjoint_add hdisj, hsum_fn]
  have hwt_w' : 2 * f2Weight w' = 2 ^ N := f2Weight_dicksonCanonical_var hr hlt5
  have hwt_1w := f2Weight_add_one w'
  have hlb1 := f2Weight_nonzero_quad_ge hq hq0
  have hlb2 := f2Weight_nonzero_quad_ge hq'quad hq'0
  have hq_exact : 4 * f2Weight q = 2 ^ N := by omega
  have hq'_exact : 4 * f2Weight q' = 2 ^ N := by omega
  rcases isQuad_weight_quarter_eq_prod_affine hq hq_exact with ⟨c1, c2, L1, L2, hq_prod⟩
  rcases isQuad_weight_quarter_eq_prod_affine hq'quad hq'_exact with ⟨c3, c4, L3, L4, hq'_prod⟩
  let emb5 : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    { toFun := fun a i => if hi : i.1 < 5 then a ⟨i.1, hi⟩ else 0
      map_add' := fun a b => by funext i; by_cases hi : i.1 < 5 <;> simp only [hi, ↓reduceDIte, Pi.add_apply, add_zero]
      map_smul' := fun c a => by funext i; by_cases hi : i.1 < 5 <;> simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero] }
  let proj4 : (Fin 5 → ZMod 2) → (Fin 4 → ZMod 2) :=
    fun a => ![L1 (emb5 a), L2 (emb5 a), L3 (emb5 a), L4 (emb5 a)]
  have hcard : Fintype.card (Fin 4 → ZMod 2) < Fintype.card (Fin 5 → ZMod 2) := by
    simp [ZMod.card]
  rcases Fintype.exists_ne_map_eq_of_card_lt proj4 hcard with ⟨a₁, a₂, hne, hpeq⟩
  let a : Fin 5 → ZMod 2 := a₁ + a₂
  have ha_ne : a ≠ 0 := by
    intro h0; apply hne; funext k
    have hk := congrFun h0 k
    simp only [a, Pi.add_apply, Pi.zero_apply] at hk
    calc a₁ k = a₁ k + a₂ k + a₂ k := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = a₂ k := by rw [hk, zero_add]
  let z : Fin N → ZMod 2 := emb5 a
  have hL1z : L1 z = 0 := by
    have h0 := congrFun hpeq 0
    simp only [proj4, Matrix.cons_val_zero] at h0
    simp only [z, a, map_add, h0, zmod2_add_self]
  have hL2z : L2 z = 0 := by
    have h1 := congrFun hpeq 1
    simp only [proj4, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    simp only [z, a, map_add, h1, zmod2_add_self]
  have hL3z : L3 z = 0 := by
    have h2 := congrFun hpeq 2
    simp only [proj4, Matrix.cons_val] at h2
    simp only [z, a, map_add, h2, zmod2_add_self]
  have hL4z : L4 z = 0 := by
    have h3 := congrFun hpeq 3
    simp only [proj4, Matrix.cons_val] at h3
    simp only [z, a, map_add, h3, zmod2_add_self]
  have hw_inv : ∀ y : Fin N → ZMod 2, w' (y + z) = w' y := by
    intro y
    have h1 : 1 + w' (y + z) = 1 + w' y := by
      have hs1 := congrFun hsum_fn (y + z)
      have hs2 := congrFun hsum_fn y
      simp only [Pi.add_apply] at hs1 hs2
      rw [← hs1, ← hs2, hq_prod, hq_prod, hq'_prod, hq'_prod,
        map_add, map_add, map_add, map_add, hL1z, hL2z, hL3z, hL4z]
      simp
    calc w' (y + z) = 1 + (1 + w' (y + z)) := by rw [← add_assoc, zmod2_one_add_one, zero_add]
      _ = 1 + (1 + w' y) := by rw [h1]
      _ = w' y := by rw [← add_assoc, zmod2_one_add_one, zero_add]
  have hpf_z : ∀ y, polarForm w' y z = 0 := fun y => by
    have hy := hw_inv y
    have h0 := hw_inv 0
    rw [zero_add] at h0
    unfold polarForm; rw [hy, h0]
    calc w' y + w' y + w' 0 + w' 0 = (w' y + w' y) + (w' 0 + w' 0) := by ring
      _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
  have hz_at : ∀ k : Fin 5, z ⟨k.1, by omega⟩ = a k := fun k => by
    simp [z, emb5, k.isLt]
  have ha0 : a 0 = 0 := by
    have h := hpf_z (Pi.single ⟨1, by omega⟩ 1)
    rw [polarForm_dicksonCanonical, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Pi.single_apply,
      Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, add_zero] at h
    rw [← hz_at 0]; exact h
  have ha1 : a 1 = 0 := by
    have h := hpf_z (Pi.single ⟨0, by omega⟩ 1)
    rw [polarForm_dicksonCanonical, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Pi.single_apply,
      Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, add_zero] at h
    rw [← hz_at 1]; exact h
  have ha2 : a 2 = 0 := by
    have h := hpf_z (Pi.single ⟨3, by omega⟩ 1)
    rw [polarForm_dicksonCanonical, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Pi.single_apply,
      Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, add_zero] at h
    rw [← hz_at 2]; exact h
  have ha3 : a 3 = 0 := by
    have h := hpf_z (Pi.single ⟨2, by omega⟩ 1)
    rw [polarForm_dicksonCanonical, Fin.sum_univ_two] at h
    simp only [Fin.val_zero, Fin.val_one, mul_zero, zero_add, mul_one, Pi.single_apply,
      Fin.ext_iff, Nat.reduceEqDiff, ↓reduceIte, zero_mul, one_mul, add_zero] at h
    rw [← hz_at 3]; exact h
  have ha4 : a 4 = 0 := by
    have h := hw_inv 0
    rw [zero_add] at h
    have hw_eval : ∀ x : Fin N → ZMod 2,
        w' x = x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + x ⟨2, by omega⟩ * x ⟨3, by omega⟩ + x ⟨4, by omega⟩ := by
      intro x; unfold w' dicksonCanonical; rw [Fin.sum_univ_two]; simp
    rw [hw_eval z, hw_eval 0] at h
    simp only [Pi.zero_apply, mul_zero, add_zero] at h
    simpa [z, emb5, ha0, ha1, ha2, ha3] using h
  apply ha_ne
  funext k; fin_cases k <;> assumption

/-- Pure 10-bit algebraic classification for pairs in `Ann_2(y_0 y_1 + y_2 y_3)`. -/
lemma ann4_pair_classify (tg a02 a03 a12 a13 th b02 b03 b12 b13 : ZMod 2)
    (ht_or : (1 + tg) * (1 + th) = 0)
    (e02 : (1 + tg + a02) * (1 + th + b02) = 0)
    (e03 : (1 + tg + a03) * (1 + th + b03) = 0)
    (e12 : (1 + tg + a12) * (1 + th + b12) = 0)
    (e13 : (1 + tg + a13) * (1 + th + b13) = 0)
    (er0 : (1 + tg + a02 + a03) * (1 + th + b02 + b03) = 0)
    (er1 : (1 + tg + a12 + a13) * (1 + th + b12 + b13) = 0)
    (ec0 : (1 + tg + a02 + a12) * (1 + th + b02 + b12) = 0)
    (ec1 : (1 + tg + a03 + a13) * (1 + th + b03 + b13) = 0)
    (eall : (1 + tg + a02 + a03 + a12 + a13) * (1 + th + b02 + b03 + b12 + b13) = 0) :
    (tg = 1 ∧ a02 = 0 ∧ a03 = 0 ∧ a12 = 0 ∧ a13 = 0) ∨
    (th = 1 ∧ b02 = 0 ∧ b03 = 0 ∧ b12 = 0 ∧ b13 = 0) ∨
    (tg + th = 1 ∧ a02 = b02 ∧ a03 = b03 ∧ a12 = b12 ∧ a13 = b13) := by
  have htrick : ∀ x y : ZMod 2, x * (1 + y) = x * (x + y) := fun x y => by
    calc x * (1 + y) = x + x * y := by ring
      _ = x * x + x * y := by rw [zmod2_mul_self]
      _ = x * (x + y) := by ring
  rcases zmod2_eq_zero_or_one tg with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one th with rfl | rfl
  · simp at ht_or
  · simp only [add_zero, zmod2_one_add_one, zero_add] at e02 e03 e12 e13 er0 er1 ec0 ec1 eall
    have h00 : b02 * (b02 + a02) = 0 := by rw [← htrick, mul_comm]; exact e02
    have h01 : b03 * (b03 + a03) = 0 := by rw [← htrick, mul_comm]; exact e03
    have h10 : b12 * (b12 + a12) = 0 := by rw [← htrick, mul_comm]; exact e12
    have h11 : b13 * (b13 + a13) = 0 := by rw [← htrick, mul_comm]; exact e13
    have hr0 : (b02 + b03) * ((b02 + a02) + (b03 + a03)) = 0 := by
      have heq : (b02 + a02) + (b03 + a03) = (b02 + b03) + (a02 + a03) := by ring
      rw [heq, ← htrick, mul_comm]; simpa [add_assoc] using er0
    have hr1 : (b12 + b13) * ((b12 + a12) + (b13 + a13)) = 0 := by
      have heq : (b12 + a12) + (b13 + a13) = (b12 + b13) + (a12 + a13) := by ring
      rw [heq, ← htrick, mul_comm]; simpa [add_assoc] using er1
    have hc0 : (b02 + b12) * ((b02 + a02) + (b12 + a12)) = 0 := by
      have heq : (b02 + a02) + (b12 + a12) = (b02 + b12) + (a02 + a12) := by ring
      rw [heq, ← htrick, mul_comm]; simpa [add_assoc] using ec0
    have hc1 : (b03 + b13) * ((b03 + a03) + (b13 + a13)) = 0 := by
      have heq : (b03 + a03) + (b13 + a13) = (b03 + b13) + (a03 + a13) := by ring
      rw [heq, ← htrick, mul_comm]; simpa [add_assoc] using ec1
    have hall' : (b02 + b03 + b12 + b13) *
        ((b02 + a02) + (b03 + a03) + (b12 + a12) + (b13 + a13)) = 0 := by
      have heq : (b02 + a02) + (b03 + a03) + (b12 + a12) + (b13 + a13) =
          (b02 + b03 + b12 + b13) + (a02 + a03 + a12 + a13) := by ring
      rw [heq, ← htrick, mul_comm]; simpa [add_assoc] using eall
    rcases ann4_zero_pair_lemma _ _ _ _ _ _ _ _ h00 h01 h10 h11 hr0 hr1 hc0 hc1 hall' with
      hb0 | hba
    · right; left; exact ⟨rfl, hb0⟩
    · right; right
      have eq_of_add : ∀ x y : ZMod 2, y + x = 0 → x = y := fun x y h => by
        calc x = y + (y + x) := by rw [← add_assoc, zmod2_add_self, zero_add]
          _ = y := by rw [h, add_zero]
      exact ⟨by decide, eq_of_add _ _ hba.1, eq_of_add _ _ hba.2.1,
        eq_of_add _ _ hba.2.2.1, eq_of_add _ _ hba.2.2.2⟩
  · simp only [add_zero, zmod2_one_add_one, zero_add] at e02 e03 e12 e13 er0 er1 ec0 ec1 eall
    have h00 : a02 * (a02 + b02) = 0 := by rw [← htrick]; exact e02
    have h01 : a03 * (a03 + b03) = 0 := by rw [← htrick]; exact e03
    have h10 : a12 * (a12 + b12) = 0 := by rw [← htrick]; exact e12
    have h11 : a13 * (a13 + b13) = 0 := by rw [← htrick]; exact e13
    have hr0 : (a02 + a03) * ((a02 + b02) + (a03 + b03)) = 0 := by
      have heq : (a02 + b02) + (a03 + b03) = (a02 + a03) + (b02 + b03) := by ring
      rw [heq, ← htrick]; simpa [add_assoc] using er0
    have hr1 : (a12 + a13) * ((a12 + b12) + (a13 + b13)) = 0 := by
      have heq : (a12 + b12) + (a13 + b13) = (a12 + a13) + (b12 + b13) := by ring
      rw [heq, ← htrick]; simpa [add_assoc] using er1
    have hc0 : (a02 + a12) * ((a02 + b02) + (a12 + b12)) = 0 := by
      have heq : (a02 + b02) + (a12 + b12) = (a02 + a12) + (b02 + b12) := by ring
      rw [heq, ← htrick]; simpa [add_assoc] using ec0
    have hc1 : (a03 + a13) * ((a03 + b03) + (a13 + b13)) = 0 := by
      have heq : (a03 + b03) + (a13 + b13) = (a03 + a13) + (b03 + b13) := by ring
      rw [heq, ← htrick]; simpa [add_assoc] using ec1
    have hall' : (a02 + a03 + a12 + a13) *
        ((a02 + b02) + (a03 + b03) + (a12 + b12) + (a13 + b13)) = 0 := by
      have heq : (a02 + b02) + (a03 + b03) + (a12 + b12) + (a13 + b13) =
          (a02 + a03 + a12 + a13) + (b02 + b03 + b12 + b13) := by ring
      rw [heq, ← htrick]; simpa [add_assoc] using eall
    rcases ann4_zero_pair_lemma _ _ _ _ _ _ _ _ h00 h01 h10 h11 hr0 hr1 hc0 hc1 hall' with
      ha0 | hab
    · left; exact ⟨rfl, ha0⟩
    · right; right
      have eq_of_add : ∀ x y : ZMod 2, x + y = 0 → x = y := fun x y h => by
        calc x = x + y + y := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = y := by rw [h, zero_add]
      exact ⟨by decide, eq_of_add _ _ hab.1, eq_of_add _ _ hab.2.1,
        eq_of_add _ _ hab.2.2.1, eq_of_add _ _ hab.2.2.2⟩
  · simp only [zmod2_one_add_one, zero_add] at e02 e03 e12 e13 er0 er1 ec0 ec1 eall
    rcases ann4_zero_pair_lemma a02 a03 a12 a13 b02 b03 b12 b13
        e02 e03 e12 e13 er0 er1 ec0 ec1 eall with ha0 | hb0
    · left; exact ⟨rfl, ha0⟩
    · right; left; exact ⟨rfl, hb0⟩

/-- For `r = 2, tail = 0` (`y_0 y_1 + y_2 y_3`), every degree-`≤ 2` factorization `u' * v' = w'`
has `polarForm w' ∈ {polarForm u', polarForm v', polarForm u' + polarForm v'}`. -/
lemma deg2_product_dickson_2_zero {N : ℕ} (hr : 2 * 2 ≤ N)
    {u' v' : (Fin N → ZMod 2) → ZMod 2} (hu' : IsQuad u') (hv' : IsQuad v')
    (hmul' : ∀ y, u' y * v' y = dicksonCanonical N 2 hr .zero y) :
    polarForm (dicksonCanonical N 2 hr .zero) = polarForm u' ∨
    polarForm (dicksonCanonical N 2 hr .zero) = polarForm v' ∨
    polarForm (dicksonCanonical N 2 hr .zero) = polarForm u' + polarForm v' := by
  let w' := dicksonCanonical N 2 hr .zero
  let g : (Fin N → ZMod 2) → ZMod 2 := fun y => 1 + u' y
  let h : (Fin N → ZMod 2) → ZMod 2 := fun y => 1 + v' y
  have hg_quad : IsQuad g := isQuad_add (isQuad_const 1) hu'
  have hh_quad : IsQuad h := isQuad_add (isQuad_const 1) hv'
  have hg_ann : ∀ y, g y * w' y = 0 := fun y => by
    change (1 + u' y) * dicksonCanonical N 2 hr .zero y = 0
    rw [← hmul' y]
    calc (1 + u' y) * (u' y * v' y) = (u' y + u' y * u' y) * v' y := by ring
      _ = (u' y + u' y) * v' y := by rw [zmod2_mul_self]
      _ = 0 := by rw [zmod2_add_self, zero_mul]
  have hh_ann : ∀ y, h y * w' y = 0 := fun y => by
    change (1 + v' y) * dicksonCanonical N 2 hr .zero y = 0
    rw [← hmul' y]
    calc (1 + v' y) * (u' y * v' y) = u' y * (v' y + v' y * v' y) := by ring
      _ = u' y * (v' y + v' y) := by rw [zmod2_mul_self]
      _ = 0 := by rw [zmod2_add_self, mul_zero]
  have hg_dep := ann2_dickson2_zero_depends_on_first4 (by omega : 4 ≤ N) hg_quad hg_ann
  have hh_dep := ann2_dickson2_zero_depends_on_first4 (by omega : 4 ≤ N) hh_quad hh_ann
  let emb4 : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) :=
    { toFun := fun a i => if hi : i.1 < 4 then a ⟨i.1, hi⟩ else 0
      map_add' := fun a b => by funext i; by_cases hi : i.1 < 4 <;> simp only [hi, ↓reduceDIte, Pi.add_apply, add_zero]
      map_smul' := fun c a => by funext i; by_cases hi : i.1 < 4 <;> simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_zero] }
  let proj4 : (Fin N → ZMod 2) → (Fin 4 → ZMod 2) := fun y k => y ⟨k.1, by omega⟩
  let g4 : (Fin 4 → ZMod 2) → ZMod 2 := fun a => g (emb4 a)
  let h4 : (Fin 4 → ZMod 2) → ZMod 2 := fun a => h (emb4 a)
  have hg4_quad : IsQuad g4 := by
    have h1 : g4 = fun a => g (emb4 a + 0) := by funext a; simp [g4]
    rw [h1]; exact isQuad_comp_affine emb4 0 hg_quad
  have hh4_quad : IsQuad h4 := by
    have h1 : h4 = fun a => h (emb4 a + 0) := by funext a; simp [h4]
    rw [h1]; exact isQuad_comp_affine emb4 0 hh_quad
  have hw4_emb : ∀ a : Fin 4 → ZMod 2, w' (emb4 a) = a 0 * a 1 + a 2 * a 3 := by
    intro a; unfold w' dicksonCanonical; rw [Fin.sum_univ_two]; simp [emb4]
  have hg4_ann : ∀ a : Fin 4 → ZMod 2, g4 a * (a 0 * a 1 + a 2 * a 3) = 0 := fun a => by
    rw [← hw4_emb a]; exact hg_ann (emb4 a)
  have hh4_ann : ∀ a : Fin 4 → ZMod 2, h4 a * (a 0 * a 1 + a 2 * a 3) = 0 := fun a => by
    rw [← hw4_emb a]; exact hh_ann (emb4 a)
  have hg_eq_g4 : ∀ y : Fin N → ZMod 2, g y = g4 (proj4 y) := by
    intro y
    let z : Fin N → ZMod 2 := y + emb4 (proj4 y)
    have hyz : y = emb4 (proj4 y) + z := by
      funext i; simp only [z, Pi.add_apply]
      calc y i = (emb4 (proj4 y) i + emb4 (proj4 y) i) + y i := by rw [zmod2_add_self, zero_add]
        _ = emb4 (proj4 y) i + (y i + emb4 (proj4 y) i) := by ring
    have hz : ∀ k : Fin 4, z ⟨k.1, by omega⟩ = 0 := fun k => by
      simp [z, emb4, proj4, k.isLt, zmod2_add_self]
    conv_lhs => rw [hyz]
    exact hg_dep _ z (hz 0) (hz 1) (hz 2) (hz 3)
  have hh_eq_h4 : ∀ y : Fin N → ZMod 2, h y = h4 (proj4 y) := by
    intro y
    let z : Fin N → ZMod 2 := y + emb4 (proj4 y)
    have hyz : y = emb4 (proj4 y) + z := by
      funext i; simp only [z, Pi.add_apply]
      calc y i = (emb4 (proj4 y) i + emb4 (proj4 y) i) + y i := by rw [zmod2_add_self, zero_add]
        _ = emb4 (proj4 y) i + (y i + emb4 (proj4 y) i) := by ring
    have hz : ∀ k : Fin 4, z ⟨k.1, by omega⟩ = 0 := fun k => by
      simp [z, emb4, proj4, k.isLt, zmod2_add_self]
    conv_lhs => rw [hyz]
    exact hh_dep _ z (hz 0) (hz 1) (hz 2) (hz 3)
  rcases ann2_4var_basis hg4_quad hg4_ann with ⟨tg, a02, a03, a12, a13, hg4_form⟩
  rcases ann2_4var_basis hh4_quad hh4_ann with ⟨th, b02, b03, b12, b13, hh4_form⟩
  have hprod4 : ∀ a : Fin 4 → ZMod 2,
      (1 + g4 a) * (1 + h4 a) = a 0 * a 1 + a 2 * a 3 := by
    intro a
    have h1 : 1 + g4 a = u' (emb4 a) := by
      dsimp [g4, g]; rw [← add_assoc, zmod2_one_add_one, zero_add]
    have h2 : 1 + h4 a = v' (emb4 a) := by
      dsimp [h4, h]; rw [← add_assoc, zmod2_one_add_one, zero_add]
    rw [h1, h2, hmul']
    exact hw4_emb a
  have hz_pt : ∀ x0 x1 x2 x3 : ZMod 2, x0 * x1 + x2 * x3 = 0 →
      (1 + g4 ![x0, x1, x2, x3]) * (1 + h4 ![x0, x1, x2, x3]) = 0 := by
    intro x0 x1 x2 x3 h0
    have := hprod4 ![x0, x1, x2, x3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    rw [h0] at this; exact this
  have ht_or : (1 + tg) * (1 + th) = 0 := by
    have := hz_pt 1 1 1 1 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one] using this
  have e02 : (1 + tg + a02) * (1 + th + b02) = 0 := by
    have := hz_pt 0 1 0 1 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have e03 : (1 + tg + a03) * (1 + th + b03) = 0 := by
    have := hz_pt 0 1 1 0 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have e12 : (1 + tg + a12) * (1 + th + b12) = 0 := by
    have := hz_pt 1 0 0 1 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have e13 : (1 + tg + a13) * (1 + th + b13) = 0 := by
    have := hz_pt 1 0 1 0 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have er0 : (1 + tg + a02 + a03) * (1 + th + b02 + b03) = 0 := by
    have := hz_pt 0 1 0 0 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have er1 : (1 + tg + a12 + a13) * (1 + th + b12 + b13) = 0 := by
    have := hz_pt 1 0 0 0 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have ec0 : (1 + tg + a02 + a12) * (1 + th + b02 + b12) = 0 := by
    have := hz_pt 0 0 0 1 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have ec1 : (1 + tg + a03 + a13) * (1 + th + b03 + b13) = 0 := by
    have := hz_pt 0 0 1 0 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have eall : (1 + tg + a02 + a03 + a12 + a13) * (1 + th + b02 + b03 + b12 + b13) = 0 := by
    have := hz_pt 0 0 0 0 (by decide)
    rw [hg4_form, hh4_form] at this; simpa [zmod2_one_add_one, add_assoc] using this
  have hclass := ann4_pair_classify tg a02 a03 a12 a13 th b02 b03 b12 b13
    ht_or e02 e03 e12 e13 er0 er1 ec0 ec1 eall
  have hw'_eq_proj : ∀ y, w' y = proj4 y 0 * proj4 y 1 + proj4 y 2 * proj4 y 3 := by
    intro y; unfold w' dicksonCanonical proj4; rw [Fin.sum_univ_two]; simp
  have hpf_one_add : ∀ f : (Fin N → ZMod 2) → ZMod 2, polarForm (fun y => 1 + f y) = polarForm f := by
    intro f; funext x y
    have h1 := polarForm_add_fn (fun _ : Fin N → ZMod 2 => (1 : ZMod 2)) f x y
    rw [polarForm_const, zero_add] at h1
    exact h1
  have hpf_g : polarForm g = polarForm u' := hpf_one_add u'
  have hpf_h : polarForm h = polarForm v' := hpf_one_add v'
  have hpf_1w : polarForm (fun y => 1 + w' y) = polarForm w' := hpf_one_add w'
  rcases hclass with ⟨htg, ha02, ha03, ha12, ha13⟩ | ⟨hth, hb02, hb03, hb12, hb13⟩ |
      ⟨htsum, h02, h03, h12, h13⟩
  · left
    have hgw : g = fun y => 1 + w' y := by
      funext y
      rw [hg_eq_g4, hg4_form, htg, ha02, ha03, ha12, ha13, hw'_eq_proj]
      ring
    change polarForm w' = polarForm u'
    rw [← hpf_1w, ← hgw, hpf_g]
  · right; left
    have hhw : h = fun y => 1 + w' y := by
      funext y
      rw [hh_eq_h4, hh4_form, hth, hb02, hb03, hb12, hb13, hw'_eq_proj]
      ring
    change polarForm w' = polarForm v'
    rw [← hpf_1w, ← hhw, hpf_h]
  · right; right
    have hghw : g + h = fun y => 1 + w' y := by
      funext y
      simp only [Pi.add_apply]
      rw [hg_eq_g4, hh_eq_h4, hg4_form, hh4_form, h02, h03, h12, h13, hw'_eq_proj]
      calc (tg * (1 + proj4 y 0 * proj4 y 1 + proj4 y 2 * proj4 y 3) +
            b02 * (1 + proj4 y 0) * (1 + proj4 y 2) +
            b03 * (1 + proj4 y 0) * (1 + proj4 y 3) +
            b12 * (1 + proj4 y 1) * (1 + proj4 y 2) +
            b13 * (1 + proj4 y 1) * (1 + proj4 y 3)) +
           (th * (1 + proj4 y 0 * proj4 y 1 + proj4 y 2 * proj4 y 3) +
            b02 * (1 + proj4 y 0) * (1 + proj4 y 2) +
            b03 * (1 + proj4 y 0) * (1 + proj4 y 3) +
            b12 * (1 + proj4 y 1) * (1 + proj4 y 2) +
            b13 * (1 + proj4 y 1) * (1 + proj4 y 3))
          = (tg + th) * (1 + proj4 y 0 * proj4 y 1 + proj4 y 2 * proj4 y 3) +
            (b02 * (1 + proj4 y 0) * (1 + proj4 y 2) + b02 * (1 + proj4 y 0) * (1 + proj4 y 2)) +
            (b03 * (1 + proj4 y 0) * (1 + proj4 y 3) + b03 * (1 + proj4 y 0) * (1 + proj4 y 3)) +
            (b12 * (1 + proj4 y 1) * (1 + proj4 y 2) + b12 * (1 + proj4 y 1) * (1 + proj4 y 2)) +
            (b13 * (1 + proj4 y 1) * (1 + proj4 y 3) + b13 * (1 + proj4 y 1) * (1 + proj4 y 3)) := by ring
        _ = 1 + (proj4 y 0 * proj4 y 1 + proj4 y 2 * proj4 y 3) := by
            rw [htsum, one_mul, zmod2_add_self, zmod2_add_self, zmod2_add_self,
              zmod2_add_self, add_zero, add_zero, add_zero, add_zero]; ring
    change polarForm w' = polarForm u' + polarForm v'
    rw [← hpf_1w, ← hghw]
    funext x y
    rw [polarForm_add_fn, hpf_g, hpf_h]
    rfl

/-- **Key Algebraic Lemma (Dickson Annihilator Dichotomy):**
If `u, v, u * v : (Fin N → 𝔽₂) → 𝔽₂` all have semantic Boolean degree `≤ 2`, then EITHER
`polarForm (u * v) ∈ span {polarForm u, polarForm v}`, OR `polarForm (u * v)` has symplectic
rank `≤ 2` (explicitly `L₁ x * L₂ y + L₂ x * L₁ y`). -/
theorem deg2_product_dichotomy {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsQuad u) (hv : IsQuad v) (hw : IsQuad (fun x => u x * v x)) :
    (polarForm (fun x => u x * v x) = 0 ∨
     polarForm (fun x => u x * v x) = polarForm u ∨
     polarForm (fun x => u x * v x) = polarForm v ∨
     polarForm (fun x => u x * v x) = polarForm u + polarForm v) ∨
    (∃ (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2),
      ∀ x y, polarForm (fun z => u z * v z) x y = L₁ x * L₂ y + L₂ x * L₁ y) := by
  let w : (Fin N → ZMod 2) → ZMod 2 := fun x => u x * v x
  rcases dickson_normal_form N w hw with ⟨r, hr, t, Φ, s, hΦ⟩
  let u' : (Fin N → ZMod 2) → ZMod 2 := fun y => u (Φ y + s)
  let v' : (Fin N → ZMod 2) → ZMod 2 := fun y => v (Φ y + s)
  have hu' : IsQuad u' := isQuad_comp_affine Φ.toLinearMap s hu
  have hv' : IsQuad v' := isQuad_comp_affine Φ.toLinearMap s hv
  have hmul' : ∀ y, u' y * v' y = dicksonCanonical N r hr t y := hΦ
  have lift_pf :
      (polarForm (dicksonCanonical N r hr t) = 0 ∨
       polarForm (dicksonCanonical N r hr t) = polarForm u' ∨
       polarForm (dicksonCanonical N r hr t) = polarForm v' ∨
       polarForm (dicksonCanonical N r hr t) = polarForm u' + polarForm v') →
      (polarForm w = 0 ∨ polarForm w = polarForm u ∨
       polarForm w = polarForm v ∨ polarForm w = polarForm u + polarForm v) := by
    have hpf_u : ∀ x y, polarForm u' x y = polarForm u (Φ x) (Φ y) :=
      polarForm_comp_affine Φ.toLinearMap s hu
    have hpf_v : ∀ x y, polarForm v' x y = polarForm v (Φ x) (Φ y) :=
      polarForm_comp_affine Φ.toLinearMap s hv
    have hpf_w : ∀ x y, polarForm (dicksonCanonical N r hr t) x y = polarForm w (Φ x) (Φ y) := by
      have hw_eq : dicksonCanonical N r hr t = fun y => w (Φ y + s) := funext fun y => (hΦ y).symm
      rw [hw_eq]
      exact polarForm_comp_affine Φ.toLinearMap s hw
    intro h
    rcases h with h0 | h1 | h2 | h3
    · left; funext x y
      have := congrFun (congrFun h0 (Φ.symm x)) (Φ.symm y)
      rw [hpf_w, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
      exact this
    · right; left; funext x y
      have := congrFun (congrFun h1 (Φ.symm x)) (Φ.symm y)
      rw [hpf_w, hpf_u, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
      exact this
    · right; right; left; funext x y
      have := congrFun (congrFun h2 (Φ.symm x)) (Φ.symm y)
      rw [hpf_w, hpf_v, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
      exact this
    · right; right; right; funext x y
      have := congrFun (congrFun h3 (Φ.symm x)) (Φ.symm y)
      simp only [Pi.add_apply] at this
      rw [hpf_w, hpf_u, hpf_v, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
      exact this
  have finish_trivial_ann :
      (∀ q : (Fin N → ZMod 2) → ZMod 2, IsQuad q → (∀ y, q y * dicksonCanonical N r hr t y = 0) →
        q = 0 ∨ q = fun y => 1 + dicksonCanonical N r hr t y) →
      (dicksonCanonical N r hr t ≠ fun _ => 1) →
      polarForm w = 0 ∨ polarForm w = polarForm u ∨
      polarForm w = polarForm v ∨ polarForm w = polarForm u + polarForm v := by
    intro htriv hwne1
    have hg_ann : ∀ y, (1 + u' y) * dicksonCanonical N r hr t y = 0 := fun y => by
      rw [← hmul' y]
      calc (1 + u' y) * (u' y * v' y) = (u' y + u' y * u' y) * v' y := by ring
        _ = (u' y + u' y) * v' y := by rw [zmod2_mul_self]
        _ = 0 := by rw [zmod2_add_self, zero_mul]
    have hh_ann : ∀ y, (1 + v' y) * dicksonCanonical N r hr t y = 0 := fun y => by
      rw [← hmul' y]
      calc (1 + v' y) * (u' y * v' y) = u' y * (v' y + v' y * v' y) := by ring
        _ = u' y * (v' y + v' y) := by rw [zmod2_mul_self]
        _ = 0 := by rw [zmod2_add_self, mul_zero]
    have hgu : u' = (fun _ => 1) ∨ u' = dicksonCanonical N r hr t := by
      rcases htriv (fun y => 1 + u' y) (isQuad_add (isQuad_const 1) hu') hg_ann with hg0 | hgw
      · left; funext y
        have hy := congrFun hg0 y
        change 1 + u' y = 0 at hy
        calc u' y = 1 + (1 + u' y) := by rw [← add_assoc, zmod2_one_add_one, zero_add]
          _ = 1 := by rw [hy, add_zero]
      · right; funext y
        have hy := congrFun hgw y
        change 1 + u' y = 1 + dicksonCanonical N r hr t y at hy
        calc u' y = 1 + (1 + u' y) := by rw [← add_assoc, zmod2_one_add_one, zero_add]
          _ = 1 + (1 + dicksonCanonical N r hr t y) := by rw [hy]
          _ = dicksonCanonical N r hr t y := by rw [← add_assoc, zmod2_one_add_one, zero_add]
    have hhv : v' = (fun _ => 1) ∨ v' = dicksonCanonical N r hr t := by
      rcases htriv (fun y => 1 + v' y) (isQuad_add (isQuad_const 1) hv') hh_ann with hh0 | hhw
      · left; funext y
        have hy := congrFun hh0 y
        change 1 + v' y = 0 at hy
        calc v' y = 1 + (1 + v' y) := by rw [← add_assoc, zmod2_one_add_one, zero_add]
          _ = 1 := by rw [hy, add_zero]
      · right; funext y
        have hy := congrFun hhw y
        change 1 + v' y = 1 + dicksonCanonical N r hr t y at hy
        calc v' y = 1 + (1 + v' y) := by rw [← add_assoc, zmod2_one_add_one, zero_add]
          _ = 1 + (1 + dicksonCanonical N r hr t y) := by rw [hy]
          _ = dicksonCanonical N r hr t y := by rw [← add_assoc, zmod2_one_add_one, zero_add]
    rcases hgu with hu1 | huw
    · rcases hhv with hv1 | hvw
      · exfalso; apply hwne1; funext y
        rw [← hmul' y, hu1, hv1]; ring
      · exact lift_pf (Or.inr (Or.inr (Or.inl (by rw [hvw]))))
    · exact lift_pf (Or.inr (Or.inl (by rw [huw])))
  rcases r with _ | _ | _ | r'
  · left
    refine lift_pf (Or.inl ?_)
    funext x y
    rw [polarForm_dicksonCanonical]; simp
  · right
    let L₁ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨0, by omega⟩).comp Φ.symm.toLinearMap
    let L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 := (coordLin ⟨1, by omega⟩).comp Φ.symm.toLinearMap
    refine ⟨L₁, L₂, fun x y => ?_⟩
    have hw_eq : dicksonCanonical N 1 hr t = fun z => w (Φ z + s) := funext fun z => (hΦ z).symm
    have hc := polarForm_comp_affine Φ.toLinearMap s hw (Φ.symm x) (Φ.symm y)
    have h1 : Φ.toLinearMap (Φ.symm x) = x := LinearEquiv.apply_symm_apply Φ x
    have h2 : Φ.toLinearMap (Φ.symm y) = y := LinearEquiv.apply_symm_apply Φ y
    rw [h1, h2] at hc
    rw [← hc]
    change polarForm (fun z => w (Φ z + s)) (Φ.symm x) (Φ.symm y) = L₁ x * L₂ y + L₂ x * L₁ y
    rw [← hw_eq, polarForm_dicksonCanonical]
    simp [L₁, L₂, coordLin]
  · left
    have hwne1 : dicksonCanonical N 2 hr t ≠ fun _ => 1 := by
      intro h1
      have hrk := polarMatrix_dicksonCanonical_rank hr t
      rw [h1] at hrk
      have hz : polarMatrix (fun _ : Fin N → ZMod 2 => (1 : ZMod 2)) = 0 := by
        ext i j; exact polarForm_const 1 _ _
      rw [hz, Matrix.rank_zero] at hrk; omega
    cases t with
    | one => exact finish_trivial_ann (fun _ hq hqa => ann2_dickson_2_one_trivial hr hq hqa) hwne1
    | var hlt5 => exact finish_trivial_ann (fun _ hq hqa => ann2_dickson_2_var_trivial hr hlt5 hq hqa) hwne1
    | zero => exact lift_pf (Or.inr (deg2_product_dickson_2_zero hr hu' hv' hmul'))
  · left
    have hwne1 : dicksonCanonical N (r' + 3) hr t ≠ fun _ => 1 := by
      intro h1
      have hrk := polarMatrix_dicksonCanonical_rank hr t
      rw [h1] at hrk
      have hz : polarMatrix (fun _ : Fin N → ZMod 2 => (1 : ZMod 2)) = 0 := by
        ext i j; exact polarForm_const 1 _ _
      rw [hz, Matrix.rank_zero] at hrk; omega
    exact finish_trivial_ann (fun _ hq hqa => ann2_dickson_ge3_trivial hr t hq hqa) hwne1

/-! ### 2.4 Matrix-Rank Corollaries & The Unconditional `F2MM_n` Bilinear-Rank Reduction -/

/-- A rank-1 outer product matrix over `𝔽₂` has `Matrix.rank ≤ 1`. -/
lemma matrix_rank_outer_le_one {m n : ℕ} (u : Fin m → ZMod 2) (v : Fin n → ZMod 2) :
    Matrix.rank (Matrix.of fun i j => u i * v j) ≤ 1 := by
  rw [Matrix.rank]
  have hle : LinearMap.range (Matrix.of fun i j => u i * v j).mulVecLin ≤
      Submodule.span (ZMod 2) {u} := by
    rintro y ⟨x, rfl⟩
    have hmul : (Matrix.of fun i j => u i * v j).mulVecLin x = (∑ j : Fin n, v j * x j) • u := by
      funext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  refine le_trans (Submodule.finrank_mono hle) ?_
  by_cases hu : u = 0
  · subst hu
    have hbot : Submodule.span (ZMod 2) ({0} : Set (Fin m → ZMod 2)) = ⊥ :=
      Submodule.span_eq_bot.mpr (by simp)
    rw [hbot, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hu]

/-- Cross-bilinear `kA × kB` submatrix of `polarMatrix f` on `Fin (kA + kB) → 𝔽₂`. -/
def crossMatrix (kA kB : ℕ) (f : (Fin (kA + kB) → ZMod 2) → ZMod 2) :
    Matrix (Fin kA) (Fin kB) (ZMod 2) :=
  fun i j => polarMatrix f (Fin.castAdd kB i) (Fin.natAdd kA j)

/-- Any symplectic rank-1 form `L₁ x * L₂ y + L₂ x * L₁ y` has polar matrix rank `≤ 2`
and cross-bilinear submatrix rank `≤ 2`. -/
lemma polarMatrix_rank_le_two_of_symp_pair {N : ℕ} {f : (Fin N → ZMod 2) → ZMod 2}
    (L₁ L₂ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hpf : ∀ x y, polarForm f x y = L₁ x * L₂ y + L₂ x * L₁ y) :
    Matrix.rank (polarMatrix f) ≤ 2 := by
  let u₁ : Fin N → ZMod 2 := fun i => L₁ (Pi.single i 1)
  let u₂ : Fin N → ZMod 2 := fun i => L₂ (Pi.single i 1)
  have hmat : polarMatrix f = (Matrix.of fun i j => u₁ i * u₂ j) +
      (Matrix.of fun i j => u₂ i * u₁ j) := by
    ext i j
    exact hpf (Pi.single i 1) (Pi.single j 1)
  rw [hmat]
  calc Matrix.rank ((Matrix.of fun i j => u₁ i * u₂ j) + (Matrix.of fun i j => u₂ i * u₁ j))
      ≤ Matrix.rank (Matrix.of fun i j => u₁ i * u₂ j) +
        Matrix.rank (Matrix.of fun i j => u₂ i * u₁ j) := matrix_rank_add_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (matrix_rank_outer_le_one u₁ u₂) (matrix_rank_outer_le_one u₂ u₁)
    _ = 2 := rfl

lemma crossMatrix_rank_le_two_of_symp_pair {kA kB : ℕ} {f : (Fin (kA + kB) → ZMod 2) → ZMod 2}
    (L₁ L₂ : (Fin (kA + kB) → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hpf : ∀ x y, polarForm f x y = L₁ x * L₂ y + L₂ x * L₁ y) :
    Matrix.rank (crossMatrix kA kB f) ≤ 2 := by
  let u₁ : Fin kA → ZMod 2 := fun i => L₁ (Pi.single (Fin.castAdd kB i) 1)
  let u₂ : Fin kA → ZMod 2 := fun i => L₂ (Pi.single (Fin.castAdd kB i) 1)
  let v₁ : Fin kB → ZMod 2 := fun j => L₁ (Pi.single (Fin.natAdd kA j) 1)
  let v₂ : Fin kB → ZMod 2 := fun j => L₂ (Pi.single (Fin.natAdd kA j) 1)
  have hmat : crossMatrix kA kB f = (Matrix.of fun i j => u₁ i * v₂ j) +
      (Matrix.of fun i j => u₂ i * v₁ j) := by
    ext i j
    exact hpf (Pi.single (Fin.castAdd kB i) 1) (Pi.single (Fin.natAdd kA j) 1)
  rw [hmat]
  calc Matrix.rank ((Matrix.of fun i j => u₁ i * v₂ j) + (Matrix.of fun i j => u₂ i * v₁ j))
      ≤ Matrix.rank (Matrix.of fun i j => u₁ i * v₂ j) +
        Matrix.rank (Matrix.of fun i j => u₂ i * v₁ j) := matrix_rank_add_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (matrix_rank_outer_le_one u₁ v₂) (matrix_rank_outer_le_one u₂ v₁)
    _ = 2 := rfl

/-- **Matrix-Rank Form of the Key Algebraic Lemma:**
If `u, v, u * v` all have Boolean degree `≤ 2`, then either `polarMatrix (u * v)` lies in
`span {polarMatrix u, polarMatrix v}`, or `Matrix.rank (polarMatrix (u * v)) ≤ 2`. -/
theorem deg2_product_dichotomy_rank {N : ℕ} {u v : (Fin N → ZMod 2) → ZMod 2}
    (hu : IsQuad u) (hv : IsQuad v) (hw : IsQuad (fun x => u x * v x)) :
    polarMatrix (fun x => u x * v x) ∈
        Submodule.span (ZMod 2) ({polarMatrix u, polarMatrix v} : Set (Matrix (Fin N) (Fin N) (ZMod 2))) ∨
      Matrix.rank (polarMatrix (fun x => u x * v x)) ≤ 2 := by
  rcases deg2_product_dichotomy hu hv hw with hspan | ⟨L₁, L₂, hsymp⟩
  · left
    rcases hspan with h0 | hu' | hv' | huv
    · have hmat : polarMatrix (fun x => u x * v x) = 0 := by
        ext i j; exact congrFun (congrFun h0 (Pi.single i 1)) (Pi.single j 1)
      rw [hmat]; exact Submodule.zero_mem _
    · have hmat : polarMatrix (fun x => u x * v x) = polarMatrix u := by
        ext i j; exact congrFun (congrFun hu' (Pi.single i 1)) (Pi.single j 1)
      rw [hmat]; exact Submodule.subset_span (Set.mem_insert _ _)
    · have hmat : polarMatrix (fun x => u x * v x) = polarMatrix v := by
        ext i j; exact congrFun (congrFun hv' (Pi.single i 1)) (Pi.single j 1)
      rw [hmat]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · have hmat : polarMatrix (fun x => u x * v x) = polarMatrix u + polarMatrix v := by
        ext i j
        have := congrFun (congrFun huv (Pi.single i 1)) (Pi.single j 1)
        exact this
      rw [hmat]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · right
    exact polarMatrix_rank_le_two_of_symp_pair L₁ L₂ hsymp

/-- **Cross-Bilinear Form of the Key Algebraic Lemma:**
If `u, v, u * v` on `Fin (kA + kB) → 𝔽₂` all have degree `≤ 2`, then either
`crossMatrix (u * v) ∈ span {crossMatrix u, crossMatrix v}` or `Matrix.rank (crossMatrix (u * v)) ≤ 2`. -/
theorem deg2_product_dichotomy_cross_rank {kA kB : ℕ}
    {u v : (Fin (kA + kB) → ZMod 2) → ZMod 2}
    (hu : IsQuad u) (hv : IsQuad v) (hw : IsQuad (fun x => u x * v x)) :
    crossMatrix kA kB (fun x => u x * v x) ∈
        Submodule.span (ZMod 2) ({crossMatrix kA kB u, crossMatrix kA kB v} :
          Set (Matrix (Fin kA) (Fin kB) (ZMod 2))) ∨
      Matrix.rank (crossMatrix kA kB (fun x => u x * v x)) ≤ 2 := by
  rcases deg2_product_dichotomy hu hv hw with hspan | ⟨L₁, L₂, hsymp⟩
  · left
    rcases hspan with h0 | hu' | hv' | huv
    · have hmat : crossMatrix kA kB (fun x => u x * v x) = 0 := by
        ext i j; exact congrFun (congrFun h0 _ ) _
      rw [hmat]; exact Submodule.zero_mem _
    · have hmat : crossMatrix kA kB (fun x => u x * v x) = crossMatrix kA kB u := by
        ext i j; exact congrFun (congrFun hu' _) _
      rw [hmat]; exact Submodule.subset_span (Set.mem_insert _ _)
    · have hmat : crossMatrix kA kB (fun x => u x * v x) = crossMatrix kA kB v := by
        ext i j; exact congrFun (congrFun hv' _) _
      rw [hmat]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · have hmat : crossMatrix kA kB (fun x => u x * v x) =
          crossMatrix kA kB u + crossMatrix kA kB v := by
        ext i j; exact congrFun (congrFun huv _) _
      rw [hmat]
      exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  · right
    exact crossMatrix_rank_le_two_of_symp_pair L₁ L₂ hsymp

/-- A formal bilinear tensor decomposition of `⟨n, n, n⟩` over `𝔽₂` of rank `R`. -/
structure F2MMBilinearDecomp (n R : ℕ) : Type where
  U : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  V : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  W : Fin R → Matrix (Fin n) (Fin n) (ZMod 2)
  spec : ∀ i j a b c d : Fin n,
    ∑ t : Fin R, U t a b * V t c d * W t i j =
      if i = a ∧ b = c ∧ d = j then 1 else 0

/-- Equivalence with bilinear matrix-multiplication evaluation `(A * B)_{i,j}` for all `A, B`. -/
theorem f2MMBilinearDecomp_eval {n R : ℕ} (D : F2MMBilinearDecomp n R)
    (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : Fin n) :
    ∑ t : Fin R, D.W t i j *
      (∑ a : Fin n, ∑ b : Fin n, D.U t a b * A a b) *
      (∑ c : Fin n, ∑ d : Fin n, D.V t c d * B c d) =
    (A * B) i j := by
  have hexpand : ∀ t : Fin R,
      D.W t i j * (∑ a : Fin n, ∑ b : Fin n, D.U t a b * A a b) *
        (∑ c : Fin n, ∑ d : Fin n, D.V t c d * B c d) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (D.U t a b * D.V t c d * D.W t i j) * (A a b * B c d) := by
    intro t
    have h1 : D.W t i j * (∑ a : Fin n, ∑ b : Fin n, D.U t a b * A a b) =
        ∑ a : Fin n, ∑ b : Fin n, D.W t i j * (D.U t a b * A a b) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hswap1 : ∀ a : Fin n,
      (∑ t : Fin R, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (D.U t a b * D.V t c d * D.W t i j) * (A a b * B c d)) =
      ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
        (∑ t : Fin R, D.U t a b * D.V t c d * D.W t i j) * (A a b * B c d) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hswap1, D.spec]
  rw [Finset.sum_eq_single i]
  · simp only [true_and, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [true_and]
      rw [Finset.sum_eq_single j]
      · simp
      · intro d _ hdj; simp [hdj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro c _ hcb
      refine Finset.sum_eq_zero fun d _ => ?_
      have hbc : b ≠ c := hcb.symm
      simp [hbc]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
    have hia : i ≠ a := hai.symm
    simp [hia]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Schoolbook rank-`n³` bilinear decomposition of `⟨n, n, n⟩` over `𝔽₂` (witnessing nonemptiness). -/
def f2MMBilinearDecomp_schoolbook (n : ℕ) : F2MMBilinearDecomp n (n * n * n) :=
  let e : Fin (n * n * n) ≃ (Fin n × Fin n × Fin n) :=
    (finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)
  { U := fun t a b => if a = (e t).1 ∧ b = (e t).2.1 then 1 else 0
    V := fun t c d => if c = (e t).2.1 ∧ d = (e t).2.2 then 1 else 0
    W := fun t i j => if i = (e t).1 ∧ j = (e t).2.2 then 1 else 0
    spec := fun i j a b c d => by
      rw [← Equiv.sum_comp e.symm]
      simp only [Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single (i, b, j)]
      · by_cases h : i = a ∧ b = c ∧ d = j
        · rcases h with ⟨rfl, rfl, rfl⟩; simp
        · simp only [h, ↓reduceIte]
          by_cases h1 : a = i ∧ b = b
          · by_cases h2 : c = b ∧ d = j
            · exfalso; exact h ⟨h1.1.symm, h2.1.symm, h2.2⟩
            · simp [h1, h2]
          · have hne : a ≠ i := fun ha => h1 ⟨ha, rfl⟩
            simp [hne]
      · intro p _ hp
        by_cases h1 : a = p.1 ∧ b = p.2.1
        · by_cases h2 : c = p.2.1 ∧ d = p.2.2
          · by_cases h3 : i = p.1 ∧ j = p.2.2
            · exfalso; apply hp
              exact Prod.ext h3.1.symm (Prod.ext h1.2.symm h3.2.symm)
            · simp [h3]
          · simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ (i, b, j)) h }

/-- Formal bilinear tensor rank `R_{𝔽₂}(⟨n, n, n⟩)` of `n × n` matrix multiplication over `𝔽₂`. -/
noncomputable def f2MMTensorRank (n : ℕ) : ℕ :=
  sInf { R : ℕ | Nonempty (F2MMBilinearDecomp n R) }

lemma f2MMTensorRank_le_of_decomp {n R : ℕ} (D : F2MMBilinearDecomp n R) :
    f2MMTensorRank n ≤ R :=
  Nat.sInf_le ⟨D⟩

/-- Every wire of an `m`-gate `IsDeg2Program` has its polar form in the span of `m`
rank-`≤ 2` alternating bilinear forms `L₁_k(x) L₂_k(y) + L₂_k(x) L₁_k(y)`. -/
theorem deg2_program_polarForm_span {d : ℕ} :
    ∀ {m : ℕ} (P : MCProgram d m), IsDeg2Program P →
      ∃ (L₁ L₂ : Fin m → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
        ∀ w : Fin (d + m), ∃ c : Fin m → ZMod 2,
          ∀ x y : Fin d → ZMod 2,
            polarForm (fun z => boolToZ2 (P.allWires (fun j => z2ToBool (z j)) w)) x y =
              ∑ k : Fin m, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
  intro m P
  induction P with
  | empty =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun w => ⟨Fin.elim0, fun x y => ?_⟩⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hw : (fun z : Fin d → ZMod 2 =>
          boolToZ2 (MCProgram.empty.allWires (fun j => z2ToBool (z j)) w)) =
          (coordLin w) := by
        funext z
        simp only [MCProgram.allWires, boolToZ2_z2ToBool, coordLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw]
      exact polarForm_linear (coordLin w) x y
  | @gate g prev line ih =>
      intro hdeg
      have hdeg_prev : IsDeg2Program prev := by
        intro i
        have h := hdeg i.castSucc
        have heq : (fun x : Fin d → ZMod 2 =>
            boolToZ2 ((MCProgram.gate prev line).allWires (fun j => z2ToBool (x j)) i.castSucc)) =
            (fun x : Fin d → ZMod 2 => boolToZ2 (prev.allWires (fun j => z2ToBool (x j)) i)) := by
          funext x
          simp only [MCProgram.allWires, Fin.snoc_castSucc]
        rw [heq] at h
        exact h
      rcases ih hdeg_prev with ⟨L₁, L₂, hspan⟩
      let wirePrev : Fin (d + g) → (Fin d → ZMod 2) → ZMod 2 :=
        fun i z => boolToZ2 (prev.allWires (fun j => z2ToBool (z j)) i)
      let u : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.lhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      let v : (Fin d → ZMod 2) → ZMod 2 :=
        fun z => line.rhs.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))
      let w_last : (Fin d → ZMod 2) → ZMod 2 := fun z => u z * v z
      have hlast_eq : (fun z : Fin d → ZMod 2 =>
          boolToZ2 ((MCProgram.gate prev line).allWires (fun j => z2ToBool (z j)) (Fin.last (d + g)))) =
          w_last := by
        funext z
        simp only [MCProgram.allWires]
        have hsn : Fin.snoc (α := fun _ => Bool) (prev.allWires (fun j => z2ToBool (z j)))
            (line.lhs.eval (prev.allWires (fun j => z2ToBool (z j))) &&
              line.rhs.eval (prev.allWires (fun j => z2ToBool (z j)))) (Fin.last (d + g)) =
            (line.lhs.eval (prev.allWires (fun j => z2ToBool (z j))) &&
              line.rhs.eval (prev.allWires (fun j => z2ToBool (z j)))) :=
          Fin.snoc_last _ _
        rw [hsn, boolToZ2_and]
        simp only [MCAffine.eval, boolToZ2_z2ToBool, w_last, u, v]
      have hu_quad : IsQuad u := by
        have hu_fn : u = (fun _ => boolToZ2 line.lhs.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (line.lhs.mask i) * wirePrev i z) := rfl
        rw [hu_fn]
        exact isQuad_add (isQuad_const _) (isQuad_sum Finset.univ _ fun i _ =>
          isQuad_smul _ (hdeg_prev i))
      have hv_quad : IsQuad v := by
        have hv_fn : v = (fun _ => boolToZ2 line.rhs.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (line.rhs.mask i) * wirePrev i z) := rfl
        rw [hv_fn]
        exact isQuad_add (isQuad_const _) (isQuad_sum Finset.univ _ fun i _ =>
          isQuad_smul _ (hdeg_prev i))
      have hw_quad : IsQuad w_last := by
        rw [← hlast_eq]; exact hdeg (Fin.last (d + g))
      -- Polar forms of u and v lie in span of L₁, L₂
      have aff_in_span : ∀ A : MCAffine (d + g),
          ∃ c : Fin g → ZMod 2, ∀ x y : Fin d → ZMod 2,
            polarForm (fun z => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) x y =
              ∑ k : Fin g, c k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
        intro A
        choose coeff hcoeff using hspan
        refine ⟨fun k => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * coeff i k, fun x y => ?_⟩
        have hA : (fun z : Fin d → ZMod 2 => A.evalZ2 (prev.allWires (fun j => z2ToBool (z j)))) =
            (fun _ => boolToZ2 A.const) +
            (fun z => ∑ i : Fin (d + g), boolToZ2 (A.mask i) * wirePrev i z) := rfl
        rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
        have hterm : ∀ i : Fin (d + g),
            polarForm (fun z => boolToZ2 (A.mask i) * wirePrev i z) x y =
            ∑ k : Fin g, (boolToZ2 (A.mask i) * coeff i k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
          intro i
          rw [polarForm_smul_fn, hcoeff i x y, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      rcases aff_in_span line.lhs with ⟨cu, hcu⟩
      rcases aff_in_span line.rhs with ⟨cv, hcv⟩
      -- Apply Key Algebraic Lemma (deg2_product_dichotomy) to w_last = u * v!
      rcases deg2_product_dichotomy hu_quad hv_quad hw_quad with hlin | ⟨L₁new, L₂new, hsymp⟩
      · -- Case A: polarForm w_last already in span {polarForm u, polarForm v}; append (0, 0)
        refine ⟨Fin.snoc L₁ 0, Fin.snoc L₂ 0, fun w => ?_⟩
        refine Fin.lastCases ?_ ?_ w
        · -- Last wire
          have ⟨cw, hcw⟩ : ∃ cw : Fin g → ZMod 2, ∀ x y,
              polarForm w_last x y = ∑ k : Fin g, cw k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
            rcases hlin with h0 | hu' | hv' | huv
            · exact ⟨0, fun x y => by
                have hxy : polarForm w_last x y = 0 := congrFun (congrFun h0 x) y
                simp [hxy]⟩
            · exact ⟨cu, fun x y => by
                have hxy : polarForm w_last x y = polarForm u x y := congrFun (congrFun hu' x) y
                rw [hxy]; exact hcu x y⟩
            · exact ⟨cv, fun x y => by
                have hxy : polarForm w_last x y = polarForm v x y := congrFun (congrFun hv' x) y
                rw [hxy]; exact hcv x y⟩
            · refine ⟨cu + cv, fun x y => ?_⟩
              have hxy := congrFun (congrFun huv x) y
              change polarForm w_last x y = polarForm u x y + polarForm v x y at hxy
              rw [hxy, hcu x y, hcv x y, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun k _ => by simp only [Pi.add_apply]; ring
          refine ⟨Fin.snoc cw 0, fun x y => ?_⟩
          change polarForm (fun z => boolToZ2 ((MCProgram.gate prev line).allWires
            (fun j => z2ToBool (z j)) (Fin.last (d + g)))) x y = _
          rw [hlast_eq, hcw x y, Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        · -- Previous wire i.castSucc
          intro i
          rcases hspan i with ⟨ci, hci⟩
          refine ⟨Fin.snoc ci 0, fun x y => ?_⟩
          have heq : (fun z : Fin d → ZMod 2 =>
              boolToZ2 ((MCProgram.gate prev line).allWires (fun j => z2ToBool (z j)) i.castSucc)) =
              wirePrev i := by
            funext z; simp [MCProgram.allWires, wirePrev]
          rw [heq, hci x y, Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
      · -- Case B: polarForm w_last has symplectic rank ≤ 2; append (L₁new, L₂new)
        refine ⟨Fin.snoc L₁ L₁new, Fin.snoc L₂ L₂new, fun w => ?_⟩
        refine Fin.lastCases ?_ ?_ w
        · refine ⟨Fin.snoc 0 1, fun x y => ?_⟩
          change polarForm (fun z => boolToZ2 ((MCProgram.gate prev line).allWires
            (fun j => z2ToBool (z j)) (Fin.last (d + g)))) x y = _
          rw [hlast_eq, hsymp x y, Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]
        · intro i
          rcases hspan i with ⟨ci, hci⟩
          refine ⟨Fin.snoc ci 0, fun x y => ?_⟩
          have heq : (fun z : Fin d → ZMod 2 =>
              boolToZ2 ((MCProgram.gate prev line).allWires (fun j => z2ToBool (z j)) i.castSucc)) =
              wirePrev i := by
            funext z; simp [MCProgram.allWires, wirePrev]
          rw [heq, hci x y, Fin.sum_univ_castSucc]
          simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **[ADVANCE 1 — Main Constructive Reduction]:**
Every `m`-AND arbitrary-depth semantic `deg ≤ 2` Boolean circuit (`IsDeg2Program`) computing `F2MM_n`
over `𝔽₂` unconditionally induces an explicit formal bilinear tensor decomposition of `⟨n, n, n⟩`
over `𝔽₂` of rank at most `2 * m`! -/
theorem deg2_mc_f2mm_yields_bilinear_decomp {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDeg2Program C.program)
    (hcomp : C.computes (f2MM n)) :
    Nonempty (F2MMBilinearDecomp n (2 * C.mcSize)) := by
  rcases deg2_program_polarForm_span C.program hdeg with ⟨L₁, L₂, hspan⟩
  choose wireCoeff hwireCoeff using hspan
  -- Output (i, j) index in Fin (n * n)
  let outIdx : Fin n → Fin n → Fin (n * n) := fun i j =>
    ⟨i.1 * n + j.1, by
      have hi := i.isLt; have hj := j.isLt
      calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left hj _
        _ = (i.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hi⟩
  -- For each output (i, j), express its polarForm as ∑ k < C.mcSize, c_{i,j,k} * (L₁ k x * L₂ k y + L₂ k x * L₁ k y)
  let cOut : Fin n → Fin n → Fin C.mcSize → ZMod 2 := fun i j k =>
    ∑ w : Fin (n * n + n * n + C.mcSize),
      boolToZ2 ((C.outputs (outIdx i j)).mask w) * wireCoeff w k
  have hout_pf : ∀ (i j : Fin n) (x y : Fin (n * n + n * n) → ZMod 2),
      polarForm (fun z => boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (outIdx i j))) x y =
        ∑ k : Fin C.mcSize, cOut i j k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
    intro i j x y
    have hcomp_z : (fun z : Fin (n * n + n * n) → ZMod 2 =>
        boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (outIdx i j))) =
        (fun z => (C.outputs (outIdx i j)).evalZ2 (C.program.allWires (fun r => z2ToBool (z r)))) := by
      funext z
      have h := congrFun (hcomp (fun r => z2ToBool (z r))) (outIdx i j)
      rw [← h]
      simp only [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool]
    rw [hcomp_z]
    let A := C.outputs (outIdx i j)
    have hA : (fun z : Fin (n * n + n * n) → ZMod 2 => A.evalZ2 (C.program.allWires (fun r => z2ToBool (z r)))) =
        (fun _ => boolToZ2 A.const) +
        (fun z => ∑ w : Fin (n * n + n * n + C.mcSize),
          boolToZ2 (A.mask w) * boolToZ2 (C.program.allWires (fun r => z2ToBool (z r)) w)) := rfl
    rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    have hterm : ∀ w : Fin (n * n + n * n + C.mcSize),
        polarForm (fun z => boolToZ2 (A.mask w) * boolToZ2 (C.program.allWires (fun r => z2ToBool (z r)) w)) x y =
        ∑ k : Fin C.mcSize, (boolToZ2 (A.mask w) * wireCoeff w k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
      intro w
      rw [polarForm_smul_fn, hwireCoeff w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  -- Basis vectors for A_{a,b} and B_{c,d}
  let eA : Fin n → Fin n → (Fin (n * n + n * n) → ZMod 2) := fun a b =>
    Pi.single (Fin.castAdd (n * n) (outIdx a b)) 1
  let eB : Fin n → Fin n → (Fin (n * n + n * n) → ZMod 2) := fun c d =>
    Pi.single (Fin.natAdd (n * n) (outIdx c d)) 1
  have hpf_f2mm_basis : ∀ i j a b c d : Fin n,
      polarForm (fun z => boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (outIdx i j))) (eA a b) (eB c d) =
        if i = a ∧ b = c ∧ d = j then 1 else 0 := by
    intro i j a b c d
    unfold polarForm
    dsimp only
    have hev : ∀ z : Fin (n * n + n * n) → ZMod 2,
        boolToZ2 (f2MM n (fun r => z2ToBool (z r)) (outIdx i j)) =
          ∑ r : Fin n, z (Fin.castAdd (n * n) (outIdx i r)) * z (Fin.natAdd (n * n) (outIdx r j)) :=
      fun z => boolToZ2_f2MM_eq_sum n z i j
    rw [hev, hev, hev, hev]
    have h0 : (∑ r : Fin n, (0 : Fin (n * n + n * n) → ZMod 2) (Fin.castAdd (n * n) (outIdx i r)) *
        (0 : Fin (n * n + n * n) → ZMod 2) (Fin.natAdd (n * n) (outIdx r j))) = 0 := by simp
    have hA0 : (∑ r : Fin n, eA a b (Fin.castAdd (n * n) (outIdx i r)) *
        eA a b (Fin.natAdd (n * n) (outIdx r j))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : Fin.natAdd (n * n) (outIdx r j) ≠ Fin.castAdd (n * n) (outIdx a b) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [show eA a b (Fin.natAdd (n * n) (outIdx r j)) = 0 from
        Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2), mul_zero]
    have hB0 : (∑ r : Fin n, eB c d (Fin.castAdd (n * n) (outIdx i r)) *
        eB c d (Fin.natAdd (n * n) (outIdx r j))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : Fin.castAdd (n * n) (outIdx i r) ≠ Fin.natAdd (n * n) (outIdx c d) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [show eB c d (Fin.castAdd (n * n) (outIdx i r)) = 0 from
        Pi.single_eq_of_ne (M := fun _ => ZMod 2) hne (1 : ZMod 2), zero_mul]
    rw [h0, hA0, hB0, add_zero, add_zero, add_zero]
    have hterm : ∀ r : Fin n,
        (eA a b + eB c d) (Fin.castAdd (n * n) (outIdx i r)) *
        (eA a b + eB c d) (Fin.natAdd (n * n) (outIdx r j)) =
        if (i = a ∧ r = b) ∧ (r = c ∧ j = d) then 1 else 0 := by
      intro r
      have hne1 : Fin.castAdd (n * n) (outIdx i r) ≠ Fin.natAdd (n * n) (outIdx c d) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : Fin.natAdd (n * n) (outIdx r j) ≠ Fin.castAdd (n * n) (outIdx a b) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hidx_eq : ∀ p₁ q₁ p₂ q₂ : Fin n, outIdx p₁ q₁ = outIdx p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ := by
        intro p₁ q₁ p₂ q₂
        constructor
        · intro heq
          have hv : p₁.1 * n + q₁.1 = p₂.1 * n + q₂.1 := congrArg Fin.val heq
          have hd1 : (p₁.1 * n + q₁.1) / n = p₁.1 := by
            rw [mul_comm p₁.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt q₁.isLt, add_zero]
          have hd2 : (p₂.1 * n + q₂.1) / n = p₂.1 := by
            rw [mul_comm p₂.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt q₂.isLt, add_zero]
          have hm1 : (p₁.1 * n + q₁.1) % n = q₁.1 := by
            rw [mul_comm p₁.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt q₁.isLt]
          have hm2 : (p₂.1 * n + q₂.1) % n = q₂.1 := by
            rw [mul_comm p₂.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt q₂.isLt]
          exact ⟨Fin.ext (by rw [← hd1, hv, hd2]), Fin.ext (by rw [← hm1, hv, hm2])⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp only [Pi.add_apply, eA, eB, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2,
        add_zero, zero_add, Pi.single_apply, Fin.castAdd_inj, Fin.natAdd_inj, hidx_eq]
      by_cases h1 : i = a ∧ r = b <;> by_cases h2 : r = c ∧ j = d <;> simp [h1, h2]
    simp_rw [hterm]
    rw [Finset.sum_eq_single b]
    · by_cases h : i = a ∧ b = c ∧ d = j
      · rcases h with ⟨rfl, rfl, rfl⟩; simp
      · have hnot : ¬ ((i = a ∧ b = b) ∧ (b = c ∧ j = d)) := by
          rintro ⟨⟨h1, _⟩, ⟨h2, h3⟩⟩; exact h ⟨h1, h2, h3.symm⟩
        rw [ite_eq_right_iff.mpr (fun hh => absurd hh hnot),
            ite_eq_right_iff.mpr (fun hh => absurd hh h)]
    · intro r _ hrb; simp [hrb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  -- Pack the 2 * C.mcSize rank-1 terms via equivalence Fin (2 * m) ≃ Fin m × Fin 2
  let m := C.mcSize
  let e2 : Fin (2 * m) ≃ Fin 2 × Fin m := finProdFinEquiv.symm
  refine ⟨{
    U := fun t a b =>
      if (e2 t).1 = 0 then L₁ (e2 t).2 (eA a b) else L₂ (e2 t).2 (eA a b)
    V := fun t c d =>
      if (e2 t).1 = 0 then L₂ (e2 t).2 (eB c d) else L₁ (e2 t).2 (eB c d)
    W := fun t i j => cOut i j (e2 t).2
    spec := fun i j a b c d => by
      rw [← hpf_f2mm_basis i j a b c d, hout_pf i j (eA a b) (eB c d)]
      rw [← Equiv.sum_comp e2.symm]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
  }⟩

/-- **[ADVANCE 1 — Unconditional Tensor-Rank Floor]:**
`R_{𝔽₂}(⟨n, n, n⟩) ≤ 2 * C.mcSize` for EVERY `IsDeg2Program` computing `F2MM_n`. -/
theorem deg2_mc_f2mm_ge_half_tensor_rank {n : ℕ}
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDeg2Program C.program)
    (hcomp : C.computes (f2MM n)) :
    f2MMTensorRank n ≤ 2 * C.mcSize := by
  rcases deg2_mc_f2mm_yields_bilinear_decomp C hdeg hcomp with ⟨D⟩
  exact f2MMTensorRank_le_of_decomp D

/-- **[ADVANCE 1 — OpenAI `ω_{𝔽₂} = 9/4` Bridge Corollary]:**
Any formal bilinear tensor-rank lower bound `R ≤ R_{𝔽₂}(⟨n, n, n⟩)` (such as OpenAI's
Lean-verified `ω_{𝔽₂} = 9/4` exponent bound) immediately transfers to arbitrary-depth semantic
`deg ≤ 2` Boolean circuits computing `F2MM_n`: `R ≤ 2 * C.mcSize`. -/
theorem deg2_mc_f2mm_of_tensor_rank_lb {n R : ℕ}
    (hR : R ≤ f2MMTensorRank n)
    (C : MCCircuit (n * n + n * n) (n * n))
    (hdeg : IsDeg2Program C.program)
    (hcomp : C.computes (f2MM n)) :
    R ≤ 2 * C.mcSize :=
  le_trans hR (deg2_mc_f2mm_ge_half_tensor_rank C hdeg hcomp)

/-! ## Section 3: [ADVANCE 2] Track 3 Four-Gate Sum-Free Label Lemma & 9-Gate Post-Prefix Consequence -/

/-- A subset `S` of an `𝔽₂`-vector space is sum-free if `a, b ∈ S → a + b ∉ S`. -/
def IsSumFree {d : ℕ} (S : Finset (Fin d → ZMod 2)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

/-- Equivalent formulation: `0 ∉ S` and `S` contains no pairwise-distinct zero-sum triple. -/
theorem isSumFree_iff_no_zero_no_triple {d : ℕ} (S : Finset (Fin d → ZMod 2)) :
    IsSumFree S ↔
      (0 ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0) := by
  constructor
  · intro hsf
    constructor
    · intro h0
      have h := hsf 0 h0 0 h0
      rw [add_zero] at h
      exact h h0
    · intro a ha b hb c hc _ _ _ hsum
      have hab : a + b = c := by
        funext i
        have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        calc a i + b i = a i + b i + c i + c i := by rw [add_assoc, zmod2_add_self, add_zero]
          _ = c i := by rw [hi, zero_add]
      exact hsf a ha b hb (hab.symm ▸ hc)
  · rintro ⟨h0, htrip⟩ a ha b hb hab
    by_cases heq : a = b
    · subst heq
      have hzero : a + a = 0 := by funext i; exact zmod2_add_self (a i)
      rw [hzero] at hab
      exact h0 hab
    · have hca : a ≠ a + b := by
        intro h
        have hb0 : b = 0 := by
          funext i
          have hi := congrFun h i
          simp only [Pi.add_apply] at hi
          calc b i = a i + (a i + b i) := by rw [← add_assoc, zmod2_add_self, zero_add]
            _ = a i + a i := by rw [← hi]
            _ = 0 := zmod2_add_self _
        exact h0 (hb0 ▸ hb)
      have hcb : b ≠ a + b := by
        intro h
        have ha0 : a = 0 := by
          funext i
          have hi := congrFun h i
          simp only [Pi.add_apply] at hi
          calc a i = (a i + b i) + b i := by rw [add_assoc, zmod2_add_self, add_zero]
            _ = b i + b i := by rw [← hi]
            _ = 0 := zmod2_add_self _
        exact h0 (ha0 ▸ ha)
      have hsum : a + b + (a + b) = 0 := by funext i; exact zmod2_add_self _
      exact htrip a ha b hb (a + b) hab heq hca hcb hsum

/-- **[ADVANCE 2 — General Sum-Free Bound over `𝔽₂ᵈ`]:**
Every sum-free subset `S ⊆ 𝔽₂ᵈ` satisfies `2 * |S| ≤ 2^d`. -/
theorem sumFree_zmod2_card_le {d : ℕ} (S : Finset (Fin d → ZMod 2)) (hsf : IsSumFree S) :
    2 * S.card ≤ 2 ^ d := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let T : Finset (Fin d → ZMod 2) := S.image (fun y => x₀ + y)
    have hT_card : T.card = S.card := by
      refine Finset.card_image_of_injective S ?_
      intro y₁ y₂ h
      funext i
      have hi := congrFun h i
      simp only [Pi.add_apply] at hi
      calc y₁ i = x₀ i + (x₀ i + y₁ i) := by rw [← add_assoc, zmod2_add_self, zero_add]
        _ = x₀ i + (x₀ i + y₂ i) := by rw [hi]
        _ = y₂ i := by rw [← add_assoc, zmod2_add_self, zero_add]
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro z hzS hzT
      rcases Finset.mem_image.mp hzT with ⟨y, hyS, rfl⟩
      exact hsf x₀ hx₀ y hyS hzS
    have hle : (S ∪ T).card ≤ 2 ^ d := by
      calc (S ∪ T).card ≤ (Finset.univ : Finset (Fin d → ZMod 2)).card := Finset.card_le_univ _
        _ = 2 ^ d := by rw [Finset.card_univ, card_fin_fun_zmod2]
    rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- **[ADVANCE 2 — Track 3 Four-Gate Sum-Free Label Lemma (`d = 3`)]:**
Any subset `S ⊆ 𝔽₂³` avoiding `0` and containing no distinct triple `a + b + c = 0` has `|S| ≤ 4`. -/
theorem sumFree_fin3_card_le_four (S : Finset (Fin 3 → ZMod 2))
    (h0 : 0 ∉ S)
    (htrip : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0) :
    S.card ≤ 4 := by
  have hsf : IsSumFree S := (isSumFree_iff_no_zero_no_triple S).mpr ⟨h0, htrip⟩
  have h := sumFree_zmod2_card_le S hsf
  omega

/-- **Sharpness Witness at `d = 3`:** The 4 odd-Hamming-weight vectors in `𝔽₂³` achieve `|S| = 4`. -/
def oddWeightFin3 : Finset (Fin 3 → ZMod 2) :=
  Finset.univ.filter fun v : Fin 3 → ZMod 2 => v 0 + v 1 + v 2 = 1

theorem sumFree_fin3_odd_weight_sharp :
    IsSumFree oddWeightFin3 ∧
    (0 : Fin 3 → ZMod 2) ∉ oddWeightFin3 ∧
    oddWeightFin3.card = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [oddWeightFin3, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at ha hb hab
    have hsum : (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0 := by
      calc (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2)
          = (a 0 + a 1 + a 2) + (b 0 + b 1 + b 2) := by ring
        _ = 1 + 1 := by rw [ha, hb]
        _ = 0 := zmod2_one_add_one
    rw [hsum] at hab
    exact absurd hab (by decide)
  · simp [oddWeightFin3]
  · -- Algebraic bijection with Fin 2 → ZMod 2
    have hbij : oddWeightFin3.card = Fintype.card (Fin 2 → ZMod 2) := by
      symm
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun p _ => ![p 0, p 1, 1 + p 0 + p 1]) ?_ ?_ ?_
      · intro p _
        simp only [oddWeightFin3, Finset.mem_filter, Finset.mem_univ, true_and,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        calc p 0 + p 1 + (1 + p 0 + p 1) = (p 0 + p 0) + (p 1 + p 1) + 1 := by ring
          _ = 1 := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
      · intro p₁ _ p₂ _ h
        funext i
        fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
      · intro v hv
        simp only [oddWeightFin3, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨![v 0, v 1], Finset.mem_univ _, ?_⟩
        funext i
        fin_cases i
        · rfl
        · rfl
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          calc 1 + v 0 + v 1 = (v 0 + v 1 + v 2) + v 0 + v 1 := by rw [hv]
            _ = (v 0 + v 0) + (v 1 + v 1) + v 2 := by ring
            _ = v 2 := by rw [zmod2_add_self, zmod2_add_self, add_zero, zero_add]
    rw [hbij, card_fin_fun_zmod2]
    norm_num

/-- **Equality Characterization (Affine Hyperplane Coset):**
Any maximum-size sum-free set `S ⊆ 𝔽₂ᵈ` (`2 * |S| = 2^d`, `S` nonempty) has complement `Sᶜ`
closed under `+` (a linear hyperplane), and `S` is its unique nonzero affine coset `x₀ + Sᶜ`. -/
theorem sumFree_max_eq_affine_hyperplane {d : ℕ} (S : Finset (Fin d → ZMod 2))
    (hsf : IsSumFree S) (hne : S.Nonempty) (hmax : 2 * S.card = 2 ^ d) :
    (0 : Fin d → ZMod 2) ∉ S ∧
    (∀ u v : Fin d → ZMod 2, u ∉ S → v ∉ S → u + v ∉ S) ∧
    ∃ x₀ ∈ S, ∀ y : Fin d → ZMod 2, y ∈ S ↔ x₀ + y ∉ S := by
  rcases hne with ⟨x₀, hx₀⟩
  let T : Finset (Fin d → ZMod 2) := S.image (fun y => x₀ + y)
  have hT_card : T.card = S.card := by
    refine Finset.card_image_of_injective S fun y₁ y₂ h => ?_
    funext i
    have hi := congrFun h i
    simp only [Pi.add_apply] at hi
    calc y₁ i = x₀ i + (x₀ i + y₁ i) := by rw [← add_assoc, zmod2_add_self, zero_add]
      _ = x₀ i + (x₀ i + y₂ i) := by rw [hi]
      _ = y₂ i := by rw [← add_assoc, zmod2_add_self, zero_add]
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro z hzS hzT
    rcases Finset.mem_image.mp hzT with ⟨y, hyS, rfl⟩
    exact hsf x₀ hx₀ y hyS hzS
  have hunion : S ∪ T = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hT_card, card_fin_fun_zmod2]
    omega
  have hmem_T : ∀ z : Fin d → ZMod 2, z ∉ S ↔ z ∈ T := by
    intro z
    constructor
    · intro hzS
      have hu : z ∈ S ∪ T := hunion.symm ▸ Finset.mem_univ z
      exact (Finset.mem_union.mp hu).resolve_left hzS
    · intro hzT hzS
      exact (Finset.disjoint_left.mp hdisj) hzS hzT
  refine ⟨((isSumFree_iff_no_zero_no_triple S).mp hsf).1, ?_, x₀, hx₀, ?_⟩
  · intro u v hu hv
    rcases Finset.mem_image.mp ((hmem_T u).mp hu) with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp ((hmem_T v).mp hv) with ⟨s₂, hs₂, rfl⟩
    have heq : (x₀ + s₁) + (x₀ + s₂) = s₁ + s₂ := by
      funext i; simp only [Pi.add_apply]
      calc x₀ i + s₁ i + (x₀ i + s₂ i) = (x₀ i + x₀ i) + (s₁ i + s₂ i) := by ring
        _ = s₁ i + s₂ i := by rw [zmod2_add_self, zero_add]
    rw [heq]
    exact hsf s₁ hs₁ s₂ hs₂
  · intro y
    constructor
    · intro hyS
      exact (hmem_T (x₀ + y)).mpr (Finset.mem_image.mpr ⟨y, hyS, rfl⟩)
    · intro hxy
      rcases Finset.mem_image.mp ((hmem_T (x₀ + y)).mp hxy) with ⟨s, hsS, hs⟩
      have hys : y = s := by
        funext i
        have hi := congrFun hs i
        simp only [Pi.add_apply] at hi
        calc y i = x₀ i + (x₀ i + y i) := by rw [← add_assoc, zmod2_add_self, zero_add]
          _ = x₀ i + (x₀ i + s i) := by rw [← hi]
          _ = s i := by rw [← add_assoc, zmod2_add_self, zero_add]
      exact hys ▸ hsS

/-- **[ADVANCE 2 — Post-Prefix 9-Gate Consequence for Track 3 (`Mul_5`)]:**
In any 9-gate post-prefix circuit whose direct-gate labels lie in a 3D `𝔽₂`-space (`Fin 3 → 𝔽₂`)
with no zero label, no equal pair, and no zero-sum triple, at most 4 gates can be direct,
forcing at least 5 nested/consumer gates! -/
theorem postPrefix_nine_gates_at_least_five_nested
    (direct : Finset (Fin 9))
    (label : Fin 9 → (Fin 3 → ZMod 2))
    (hno0 : ∀ g ∈ direct, label g ≠ 0)
    (hinj : ∀ g₁ ∈ direct, ∀ g₂ ∈ direct, g₁ ≠ g₂ → label g₁ ≠ label g₂)
    (htrip : ∀ g₁ ∈ direct, ∀ g₂ ∈ direct, ∀ g₃ ∈ direct,
      g₁ ≠ g₂ → g₁ ≠ g₃ → g₂ ≠ g₃ → label g₁ + label g₂ + label g₃ ≠ 0) :
    direct.card ≤ 4 ∧ 5 ≤ (Finset.univ \ direct).card := by
  let S : Finset (Fin 3 → ZMod 2) := direct.image label
  have hcard_eq : S.card = direct.card :=
    Finset.card_image_of_injOn fun g₁ hg₁ g₂ hg₂ heq => by
      by_contra hne; exact hinj g₁ hg₁ g₂ hg₂ hne heq
  have hS0 : 0 ∉ S := by
    intro h0
    rcases Finset.mem_image.mp h0 with ⟨g, hg, hlg⟩
    exact hno0 g hg hlg
  have hStrip : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0 := by
    intro a ha b hb c hc hab hac hbc
    rcases Finset.mem_image.mp ha with ⟨g₁, hg₁, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨g₂, hg₂, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨g₃, hg₃, rfl⟩
    exact htrip g₁ hg₁ g₂ hg₂ g₃ hg₃
      (fun h => hab (congrArg label h))
      (fun h => hac (congrArg label h))
      (fun h => hbc (congrArg label h))
  have hle4 : direct.card ≤ 4 := by
    rw [← hcard_eq]
    exact sumFree_fin3_card_le_four S hS0 hStrip
  have hge5 : 5 ≤ (Finset.univ \ direct).card := by
    have hsdiff := Finset.card_sdiff (s := direct) (t := Finset.univ)
    have hinter : direct ∩ Finset.univ = direct := Finset.inter_univ direct
    rw [hinter, Finset.card_univ, Fintype.card_fin] at hsdiff
    omega
  exact ⟨hle4, hge5⟩

/-! ## Section 4: [ADVANCE 3] Track 3 Affine-Square Four-Product Collapse Identity -/

/-- **[ADVANCE 3A — Axis-Aligned Affine-Square Four-Product Identity]:**
Over `𝔽₂`, for arbitrary Boolean functions `X, Y, a, b, c, d`:
`(X + a)(Y + b) + (X + a + c)(Y + b) + (X + a)(Y + b + d) + (X + a + c)(Y + b + d) = c * d`. -/
theorem affine_square_axis_four_product_identity {α : Type*}
    (X Y a b c d : α → ZMod 2) (x : α) :
    (X x + a x) * (Y x + b x) +
    (X x + a x + c x) * (Y x + b x) +
    (X x + a x) * (Y x + b x + d x) +
    (X x + a x + c x) * (Y x + b x + d x) = c x * d x := by
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  simp [h2, h4]

/-- **[ADVANCE 3A' — Axis-Aligned Radical Collapse]:**
On the common zero set `{x | c x = 0 ∧ d x = 0}`, all four axis-aligned products coincide identically. -/
theorem affine_square_axis_radical_collapse {α : Type*}
    (X Y a b c d : α → ZMod 2) {x : α} (hc : c x = 0) (hd : d x = 0) :
    (X x + a x + c x) * (Y x + b x) = (X x + a x) * (Y x + b x) ∧
    (X x + a x) * (Y x + b x + d x) = (X x + a x) * (Y x + b x) ∧
    (X x + a x + c x) * (Y x + b x + d x) = (X x + a x) * (Y x + b x) := by
  simp [hc, hd]

/-- **[ADVANCE 3B — Generalized Affine-Square Four-Product Identity (`MORNING.md` line 40)]:**
Over `𝔽₂`, for arbitrary Boolean functions `X, Y, u, v, a, b, c, d`:
the four products at corners `(0,0), (a,b), (c,d), (a+c,b+d)` sum identically to `a * d + b * c`. -/
theorem affine_square_general_four_product_identity {α : Type*}
    (X Y u v a b c d : α → ZMod 2) (x : α) :
    (X x + u x) * (Y x + v x) +
    (X x + u x + a x) * (Y x + v x + b x) +
    (X x + u x + c x) * (Y x + v x + d x) +
    (X x + u x + a x + c x) * (Y x + v x + b x + d x) =
      a x * d x + b x * c x := by
  ring_nf
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  simp [h2, h4]

/-- **[ADVANCE 3B' — Generalized Radical Collapse (`MORNING.md` line 44)]:**
On the common radical `{x | a x = 0 ∧ b x = 0 ∧ c x = 0 ∧ d x = 0}`, all four generalized
affine-square products collapse identically to `(X x + u x) * (Y x + v x)`. -/
theorem affine_square_general_radical_collapse {α : Type*}
    (X Y u v a b c d : α → ZMod 2) {x : α}
    (ha : a x = 0) (hb : b x = 0) (hc : c x = 0) (hd : d x = 0) :
    (X x + u x + a x) * (Y x + v x + b x) = (X x + u x) * (Y x + v x) ∧
    (X x + u x + c x) * (Y x + v x + d x) = (X x + u x) * (Y x + v x) ∧
    (X x + u x + a x + c x) * (Y x + v x + b x + d x) = (X x + u x) * (Y x + v x) := by
  simp [ha, hb, hc, hd]

/-- **[ADVANCE 3C — Polar-Rank `≤ 4` & Radical-Inclusion Lemma (`MORNING.md` line 42)]:**
For linear forms `a, b, c, d : (Fin N → 𝔽₂) →ₗ 𝔽₂`, the affine-square sum `Q(x) = a(x)d(x) + b(x)c(x)`
has `polarMatrix` rank `≤ 4`, and the common zero subspace `{a = b = c = d = 0}` is contained in
`ker (polarMatrix Q).mulVecLin`, with exact equality whenever `Matrix.rank (polarMatrix Q) = 4`. -/
theorem affine_square_sum_polar_rank_and_radical {N : ℕ}
    (a b c d : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    let Q : (Fin N → ZMod 2) → ZMod 2 := fun x => a x * d x + b x * c x
    let R : Submodule (ZMod 2) (Fin N → ZMod 2) :=
      LinearMap.ker a ⊓ LinearMap.ker b ⊓ LinearMap.ker c ⊓ LinearMap.ker d
    Matrix.rank (polarMatrix Q) ≤ 4 ∧
    R ≤ LinearMap.ker (polarMatrix Q).mulVecLin ∧
    (Matrix.rank (polarMatrix Q) = 4 → R = LinearMap.ker (polarMatrix Q).mulVecLin) := by
  intro Q R
  have hQ_pf : ∀ x y, polarForm Q x y =
      (a x * d y + d x * a y) + (b x * c y + c x * b y) := by
    intro x y
    change polarForm ((fun z => a z * d z) + (fun z => b z * c z)) x y = _
    rw [polarForm_add_fn, polarForm_mul_linear, polarForm_mul_linear]
  have hQ_quad : IsQuad Q :=
    isQuad_add (isQuad_mul_linear a d) (isQuad_mul_linear b c)
  have hrank_le : Matrix.rank (polarMatrix Q) ≤ 4 := by
    have hmat : polarMatrix Q = polarMatrix (fun z => a z * d z) + polarMatrix (fun z => b z * c z) :=
      polarMatrix_add_fn _ _
    rw [hmat]
    calc Matrix.rank (polarMatrix (fun z => a z * d z) + polarMatrix (fun z => b z * c z))
        ≤ Matrix.rank (polarMatrix (fun z => a z * d z)) +
          Matrix.rank (polarMatrix (fun z => b z * c z)) := matrix_rank_add_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add
            (polarMatrix_rank_le_two_of_symp_pair a d (polarForm_mul_linear a d))
            (polarMatrix_rank_le_two_of_symp_pair b c (polarForm_mul_linear b c))
      _ = 4 := rfl
  have hR_le : R ≤ LinearMap.ker (polarMatrix Q).mulVecLin := by
    intro x hx
    simp only [R, Submodule.mem_inf, LinearMap.mem_ker] at hx
    rcases hx with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
    rw [LinearMap.mem_ker]
    funext i
    have hmv : (polarMatrix Q).mulVecLin x i = polarForm Q (Pi.single i 1) x := by
      rw [polarForm_eq_sum_polarMatrix hQ_quad]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      symm
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      · intro k _ hki
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Pi.single_eq_of_ne hki, zero_mul, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hmv, hQ_pf, ha, hb, hc, hd]
    simp
  refine ⟨hrank_le, hR_le, fun hrank4 => ?_⟩
  -- Compare finranks: codim R ≤ 4 and codim (ker M) = rank M = 4!
  let Φ4 : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun x => ![a x, b x, c x, d x]
      map_add' := fun x y => by funext k; fin_cases k <;> simp
      map_smul' := fun r x => by funext k; fin_cases k <;> simp }
  have hkerΦ4 : LinearMap.ker Φ4 = R := by
    ext x
    simp only [LinearMap.mem_ker, R, Submodule.mem_inf]
    constructor
    · intro hx
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact congrFun hx 0
      · exact congrFun hx 1
      · exact congrFun hx 2
      · exact congrFun hx 3
    · rintro ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
      funext k; fin_cases k <;> simp [Φ4, ha, hb, hc, hd]
  have hdim_Φ4 := LinearMap.finrank_range_add_finrank_ker Φ4
  have hdim_M := LinearMap.finrank_range_add_finrank_ker (polarMatrix Q).mulVecLin
  have hrange_le4 : Module.finrank (ZMod 2) (LinearMap.range Φ4) ≤ 4 := by
    calc Module.finrank (ZMod 2) (LinearMap.range Φ4)
        ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := Submodule.finrank_le _
      _ = 4 := Module.finrank_fin_fun (ZMod 2)
  rw [hkerΦ4] at hdim_Φ4
  rw [Matrix.rank] at hrank4
  have hfin_ge : Module.finrank (ZMod 2) (LinearMap.ker (polarMatrix Q).mulVecLin) ≤
      Module.finrank (ZMod 2) R := by omega
  exact Submodule.eq_of_le_of_finrank_eq hR_le (le_antisymm (Submodule.finrank_mono hR_le) hfin_ge)

/-! ## Section 5: [WALL 1] Single-Output Degree-2 Wall — Dickson's Theorem `MC(f) ≤ n / 2` -/

/-- Lift an input-only affine form `MCAffine n` to `MCAffine (n + g)` by ignoring gate wires. -/
def MCAffine.padInputs {n g : ℕ} (a : MCAffine n) : MCAffine (n + g) where
  const := a.const
  mask i := if h : i.1 < n then a.mask ⟨i.1, h⟩ else false

lemma MCAffine.evalZ2_padInputs {n g : ℕ} (a : MCAffine n) (w : Fin (n + g) → Bool) :
    (a.padInputs (g := g)).evalZ2 w = a.evalZ2 (fun i => w (Fin.castAdd g i)) := by
  unfold MCAffine.evalZ2 MCAffine.padInputs
  congr 1
  rw [Fin.sum_univ_add]
  have hright : (∑ i : Fin g, boolToZ2 (if h : (Fin.natAdd n i).1 < n then a.mask ⟨(Fin.natAdd n i).1, h⟩ else false) *
      boolToZ2 (w (Fin.natAdd n i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (Fin.natAdd n i).1 < n := by simp
    simp [boolToZ2]
  rw [hright, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : (Fin.castAdd g i).1 < n := i.isLt
  simp only [hlt, ↓reduceDIte]
  rfl

lemma MCAffine.eval_padInputs {n g : ℕ} (a : MCAffine n) (w : Fin (n + g) → Bool) :
    (a.padInputs (g := g)).eval w = a.eval (fun i => w (Fin.castAdd g i)) := by
  simp only [MCAffine.eval, MCAffine.evalZ2_padInputs]

/-- Build a multiplicative-depth-1 `MCProgram n r` computing `r` products of input-only affine forms. -/
def depthOneProgram {n : ℕ} : ∀ {r : ℕ}, (Fin r → MCAffine n) → (Fin r → MCAffine n) → MCProgram n r
  | 0, _, _ => .empty
  | _ + 1, L, R =>
      .gate (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc))
        ⟨(L (Fin.last _)).padInputs, (R (Fin.last _)).padInputs⟩

lemma depthOneProgram_allWires_input {n : ℕ} :
    ∀ {r : ℕ} (L R : Fin r → MCAffine n) (x : Fin n → Bool) (i : Fin n),
      (depthOneProgram L R).allWires x (Fin.castAdd r i) = x i := by
  intro r
  induction r with
  | zero => intro L R x i; rfl
  | succ r ih =>
      intro L R x i
      simp only [depthOneProgram, MCProgram.allWires]
      have hcast : Fin.castAdd (r + 1) i = (Fin.castAdd r i).castSucc := by
        exact Fin.ext (by simp)
      rw [hcast, Fin.snoc_castSucc, ih]

lemma depthOneProgram_allWires_gate {n : ℕ} :
    ∀ {r : ℕ} (L R : Fin r → MCAffine n) (x : Fin n → Bool) (k : Fin r),
      (depthOneProgram L R).allWires x (Fin.natAdd n k) = ((L k).eval x && (R k).eval x) := by
  intro r
  induction r with
  | zero => intro _ _ _ k; exact Fin.elim0 k
  | succ r ih =>
      intro L R x k
      refine Fin.lastCases ?_ ?_ k
      · simp only [depthOneProgram, MCProgram.allWires]
        have hlast : Fin.natAdd n (Fin.last r) = Fin.last (n + r) := Fin.ext (by simp)
        rw [hlast]
        have hsn : Fin.snoc (α := fun _ => Bool)
            ((depthOneProgram (fun j => L j.castSucc) (fun j => R j.castSucc)).allWires x)
            ((L (Fin.last r)).padInputs.eval
              ((depthOneProgram (fun j => L j.castSucc) (fun j => R j.castSucc)).allWires x) &&
             (R (Fin.last r)).padInputs.eval
              ((depthOneProgram (fun j => L j.castSucc) (fun j => R j.castSucc)).allWires x))
            (Fin.last (n + r)) =
            ((L (Fin.last r)).padInputs.eval
              ((depthOneProgram (fun j => L j.castSucc) (fun j => R j.castSucc)).allWires x) &&
             (R (Fin.last r)).padInputs.eval
              ((depthOneProgram (fun j => L j.castSucc) (fun j => R j.castSucc)).allWires x)) :=
          Fin.snoc_last _ _
        rw [hsn, MCAffine.eval_padInputs, MCAffine.eval_padInputs]
        have hx : (fun i : Fin n =>
            (depthOneProgram (fun j => L j.castSucc) (fun j => R j.castSucc)).allWires x (Fin.castAdd r i)) = x := by
          funext i; exact depthOneProgram_allWires_input _ _ x i
        rw [hx]
      · intro k'
        simp only [depthOneProgram, MCProgram.allWires]
        have hcast : Fin.natAdd n k'.castSucc = (Fin.natAdd n k').castSucc := Fin.ext (by simp)
        rw [hcast, Fin.snoc_castSucc, ih]

lemma depthOneProgram_wireDepth_input {n : ℕ} :
    ∀ {r : ℕ} (L R : Fin r → MCAffine n) (i : Fin n),
      progWireDepth (depthOneProgram L R) (Fin.castAdd r i) = 0 := by
  intro r
  induction r with
  | zero => intro _ _ _; rfl
  | succ r ih =>
      intro L R i
      simp only [depthOneProgram, progWireDepth]
      have hcast : Fin.castAdd (r + 1) i = (Fin.castAdd r i).castSucc := Fin.ext (by simp)
      rw [hcast, Fin.snoc_castSucc, ih]

lemma affDepth_padInputs_eq_zero {n r : ℕ} (L R : Fin r → MCAffine n) (a : MCAffine n) :
    affDepth (progWireDepth (depthOneProgram L R)) (a.padInputs (g := r)) = 0 := by
  unfold affDepth
  change (Finset.univ.filter fun i : Fin (n + r) => (a.padInputs (g := r)).mask i = true).sup
    (progWireDepth (depthOneProgram L R)) = ⊥
  rw [Finset.sup_eq_bot_iff]
  intro i hi
  have hmask : (a.padInputs (g := r)).mask i = true := (Finset.mem_filter.mp hi).2
  by_cases hlt : i.1 < n
  · have hi_eq : i = Fin.castAdd r ⟨i.1, hlt⟩ := Fin.ext (by simp)
    rw [hi_eq, depthOneProgram_wireDepth_input]
    rfl
  · simp only [MCAffine.padInputs, hlt, ↓reduceDIte] at hmask
    exact Bool.noConfusion hmask

lemma depthOneProgram_multDepth_le_one {n : ℕ} :
    ∀ {r : ℕ} (L R : Fin r → MCAffine n),
      progMultDepth (depthOneProgram L R) ≤ 1 := by
  intro r L R
  unfold progMultDepth
  rw [Finset.sup_le_iff]
  intro w _
  induction r with
  | zero => simp [depthOneProgram, progWireDepth]
  | succ r ih =>
      refine Fin.lastCases ?_ ?_ w
      · simp only [depthOneProgram, progWireDepth]
        have hsn : Fin.snoc (α := fun _ => ℕ)
            (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
            (1 + max
              (affDepth (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
                (L (Fin.last r)).padInputs)
              (affDepth (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
                (R (Fin.last r)).padInputs))
            (Fin.last (n + r)) =
            1 + max
              (affDepth (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
                (L (Fin.last r)).padInputs)
              (affDepth (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
                (R (Fin.last r)).padInputs) :=
          Fin.snoc_last _ _
        change Fin.snoc (α := fun _ => ℕ)
            (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
            (1 + max
              (affDepth (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
                (L (Fin.last r)).padInputs)
              (affDepth (progWireDepth (depthOneProgram (fun k => L k.castSucc) (fun k => R k.castSucc)))
                (R (Fin.last r)).padInputs))
            (Fin.last (n + r)) ≤ 1
        rw [hsn, affDepth_padInputs_eq_zero, affDepth_padInputs_eq_zero]
        simp
      · intro w'
        simp only [depthOneProgram, progWireDepth, Fin.snoc_castSucc]
        exact ih (fun k => L k.castSucc) (fun k => R k.castSucc) w' (Finset.mem_univ w')

lemma mcAffine_evalZ2_isQuad {n : ℕ} (a : MCAffine n) :
    IsQuad (fun x : Fin n → ZMod 2 => a.evalZ2 (fun j => z2ToBool (x j))) := by
  have h : (fun x : Fin n → ZMod 2 => a.evalZ2 (fun j => z2ToBool (x j))) =
      (fun _ => boolToZ2 a.const) +
      (fun x => ∑ i : Fin n, boolToZ2 (a.mask i) * x i) := by
    funext x
    simp only [MCAffine.evalZ2, Pi.add_apply, boolToZ2_z2ToBool]
  rw [h]
  exact isQuad_add (isQuad_const _) (isQuad_sum Finset.univ _ fun i _ =>
    isQuad_smul _ (isQuad_linear (coordLin i)))

lemma depthOneProgram_isDeg2 {n r : ℕ} (L R : Fin r → MCAffine n) :
    IsDeg2Program (depthOneProgram L R) := by
  intro w
  by_cases hlt : w.1 < n
  · have hw : w = Fin.castAdd r ⟨w.1, hlt⟩ := Fin.ext (by simp)
    rw [hw]
    have hfn : (fun x : Fin n → ZMod 2 =>
        boolToZ2 ((depthOneProgram L R).allWires (fun j => z2ToBool (x j)) (Fin.castAdd r ⟨w.1, hlt⟩))) =
        coordLin ⟨w.1, hlt⟩ := by
      funext x
      rw [depthOneProgram_allWires_input, boolToZ2_z2ToBool]; rfl
    rw [hfn]
    exact isQuad_linear (coordLin ⟨w.1, hlt⟩)
  · have hw : w = Fin.natAdd n ⟨w.1 - n, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hw]
    let k : Fin r := ⟨w.1 - n, by omega⟩
    let Llin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin n, boolToZ2 ((L k).mask i) * x i
        map_add' := fun x y => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    let Rlin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x => ∑ i : Fin n, boolToZ2 ((R k).mask i) * x i
        map_add' := fun x y => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
        map_smul' := fun c x => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    have hfn : (fun x : Fin n → ZMod 2 =>
        boolToZ2 ((depthOneProgram L R).allWires (fun j => z2ToBool (x j)) (Fin.natAdd n k))) =
        (fun x => (boolToZ2 (L k).const + Llin x) * (boolToZ2 (R k).const + Rlin x)) := by
      funext x
      rw [depthOneProgram_allWires_gate, boolToZ2_and]
      simp only [MCAffine.eval, MCAffine.evalZ2, boolToZ2_z2ToBool, Llin, Rlin, LinearMap.coe_mk,
        AddHom.coe_mk]
    rw [hfn]
    exact isQuad_mul_affine _ _ Llin Rlin

/-- Convert an affine functional `c + L x` on `Fin n → 𝔽₂` into an `MCAffine n`. -/
def affineToMCAffine {n : ℕ} (c : ZMod 2) (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) : MCAffine n where
  const := z2ToBool c
  mask i := z2ToBool (L (Pi.single i 1))

lemma affineToMCAffine_evalZ2 {n : ℕ} (c : ZMod 2) (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : Fin n → Bool) :
    (affineToMCAffine c L).evalZ2 x = c + L (fun i => boolToZ2 (x i)) := by
  unfold MCAffine.evalZ2 affineToMCAffine
  simp only [boolToZ2_z2ToBool]
  congr 1
  conv_rhs => rw [pi_eq_sum_single (fun i => boolToZ2 (x i))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **[WALL 1 — Single-Output Degree-2 Wall (Dickson's Theorem `MC(f) ≤ n / 2`)]:**
Every single-output quadratic Boolean function `f : (Fin n → 𝔽₂) → 𝔽₂` is computed by a
depth-`≤ 1` `IsDeg2Program` `MCCircuit n 1` using at most `n / 2` `AND` gates (in fact exactly
`Matrix.rank (polarMatrix f) / 2` gates). Chasing single-output `MC(f) > n` inside `deg ≤ 2`
is unconditionally impossible! -/
theorem dickson_single_output_mc_le_half {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsQuad f) :
    ∃ C : MCCircuit n 1,
      C.computes (fun x _ => z2ToBool (f (fun i => boolToZ2 (x i)))) ∧
      C.mcSize ≤ n / 2 ∧
      2 * C.mcSize = Matrix.rank (polarMatrix f) ∧
      mcCircuit_multDepth C ≤ 1 ∧
      IsDeg2Program C.program := by
  rcases dickson_normal_form n f hf with ⟨r, hr, t, Φ, s, hΦ⟩
  have hrank : Matrix.rank (polarMatrix f) = 2 * r := by
    have h1 := polarMatrix_rank_comp_affine hf Φ s (fun y => (hΦ y).symm)
    rw [polarMatrix_dicksonCanonical_rank hr t] at h1
    exact h1.symm
  -- Build the r affine pairs from Φ.symm (x + s)
  let Llin : Fin r → ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun k =>
    (coordLin ⟨2 * k.1, by omega⟩).comp Φ.symm.toLinearMap
  let Rlin : Fin r → ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun k =>
    (coordLin ⟨2 * k.1 + 1, by omega⟩).comp Φ.symm.toLinearMap
  let Laff : Fin r → MCAffine n := fun k => affineToMCAffine (Llin k s) (Llin k)
  let Raff : Fin r → MCAffine n := fun k => affineToMCAffine (Rlin k s) (Rlin k)
  let tailConst : ZMod 2 :=
    match t with
    | .zero => 0
    | .one => 1
    | .var h => Φ.symm s ⟨2 * r, h⟩
  let tailLin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    match t with
    | .zero => 0
    | .one => 0
    | .var h => (coordLin ⟨2 * r, h⟩).comp Φ.symm.toLinearMap
  let outForm : MCAffine (n + r) :=
    { const := z2ToBool tailConst
      mask := fun w =>
        if hw : w.1 < n then z2ToBool (tailLin (Pi.single ⟨w.1, hw⟩ 1))
        else true }
  let C : MCCircuit n 1 :=
    { mcSize := r
      program := depthOneProgram Laff Raff
      outputs := fun _ => outForm }
  refine ⟨C, ?_, (by change r ≤ n / 2; omega), hrank.symm, depthOneProgram_multDepth_le_one Laff Raff,
    depthOneProgram_isDeg2 Laff Raff⟩
  intro x
  funext _
  simp only [MCCircuit.eval, C, MCAffine.eval, z2ToBool_eq_iff]
  let xv : Fin n → ZMod 2 := fun i => boolToZ2 (x i)
  have harg : Φ (Φ.symm (xv + s)) + s = xv := by
    rw [LinearEquiv.apply_symm_apply]
    funext i; simp only [Pi.add_apply]; rw [add_assoc, zmod2_add_self, add_zero]
  have hfxv : f xv = dicksonCanonical n r hr t (Φ.symm (xv + s)) := by
    have h := hΦ (Φ.symm (xv + s))
    rw [harg] at h
    exact h
  rw [hfxv]
  unfold MCAffine.evalZ2 outForm
  simp only [boolToZ2_z2ToBool]
  rw [Fin.sum_univ_add]
  have hleft : (∑ i : Fin n,
      boolToZ2 (if hw : (Fin.castAdd r i).1 < n then z2ToBool (tailLin (Pi.single ⟨(Fin.castAdd r i).1, hw⟩ 1)) else true) *
      boolToZ2 ((depthOneProgram Laff Raff).allWires x (Fin.castAdd r i))) = tailLin xv := by
    conv_rhs => rw [pi_eq_sum_single xv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt : (Fin.castAdd r i).1 < n := i.isLt
    simp only [hlt, ↓reduceDIte, boolToZ2_z2ToBool, depthOneProgram_allWires_input, map_smul,
      smul_eq_mul, xv]
    exact mul_comm _ _
  have hright : (∑ k : Fin r,
      boolToZ2 (if hw : (Fin.natAdd n k).1 < n then z2ToBool (tailLin (Pi.single ⟨(Fin.natAdd n k).1, hw⟩ 1)) else true) *
      boolToZ2 ((depthOneProgram Laff Raff).allWires x (Fin.natAdd n k))) =
      ∑ k : Fin r, Φ.symm (xv + s) ⟨2 * k.1, by omega⟩ * Φ.symm (xv + s) ⟨2 * k.1 + 1, by omega⟩ := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnot : ¬ (Fin.natAdd n k).1 < n := by simp
    simp only [hnot, ↓reduceDIte]
    have h1 : boolToZ2 true = 1 := rfl
    rw [h1, one_mul, depthOneProgram_allWires_gate, boolToZ2_and]
    simp only [MCAffine.eval, boolToZ2_z2ToBool]
    rw [affineToMCAffine_evalZ2, affineToMCAffine_evalZ2]
    have hL : Llin k s + Llin k xv = Φ.symm (xv + s) ⟨2 * k.1, by omega⟩ := by
      simp only [Llin, LinearMap.comp_apply, LinearEquiv.coe_coe, coordLin, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, Pi.add_apply]; ring
    have hR : Rlin k s + Rlin k xv = Φ.symm (xv + s) ⟨2 * k.1 + 1, by omega⟩ := by
      simp only [Rlin, LinearMap.comp_apply, LinearEquiv.coe_coe, coordLin, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, Pi.add_apply]; ring
    rw [hL, hR]
  rw [hleft, hright]
  unfold dicksonCanonical
  cases t with
  | zero =>
      simp only [tailConst, tailLin, LinearMap.zero_apply, zero_add, add_zero]
  | one =>
      simp only [tailConst, tailLin, LinearMap.zero_apply, zero_add]
      ring
  | var h =>
      simp only [tailConst, tailLin, LinearMap.comp_apply, LinearEquiv.coe_coe, coordLin,
        LinearMap.coe_mk, AddHom.coe_mk, map_add, Pi.add_apply]
      ring

/-- **Sharpness of Wall 1 inside `IsDeg2Program`:**
Every `IsDeg2Program` computing a single quadratic Boolean function `f` satisfies
`Matrix.rank (polarMatrix f) ≤ 2 * C.mcSize`, matching Wall 1's `2 * C.mcSize = Matrix.rank (polarMatrix f)`. -/
theorem deg2_single_output_mc_ge_half_polar_rank {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (C : MCCircuit n 1) (hdeg : IsDeg2Program C.program)
    (hcomp : C.computes (fun x _ => z2ToBool (f (fun i => boolToZ2 (x i))))) :
    Matrix.rank (polarMatrix f) ≤ 2 * C.mcSize := by
  rcases deg2_program_polarForm_span C.program hdeg with ⟨L₁, L₂, hspan⟩
  choose wireCoeff hwireCoeff using hspan
  let A := C.outputs 0
  let cOut : Fin C.mcSize → ZMod 2 := fun k =>
    ∑ w : Fin (n + C.mcSize), boolToZ2 (A.mask w) * wireCoeff w k
  have hf_eq : f = fun z => A.evalZ2 (C.program.allWires (fun j => z2ToBool (z j))) := by
    funext z
    have h := congrFun (hcomp (fun j => z2ToBool (z j))) 0
    have h1 := congrArg boolToZ2 h
    simp only [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool] at h1
    rw [h1]
  have hf_pf : ∀ x y : Fin n → ZMod 2,
      polarForm f x y = ∑ k : Fin C.mcSize, cOut k * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
    intro x y
    rw [hf_eq]
    have hA : (fun z : Fin n → ZMod 2 => A.evalZ2 (C.program.allWires (fun j => z2ToBool (z j)))) =
        (fun _ => boolToZ2 A.const) +
        (fun z => ∑ w : Fin (n + C.mcSize),
          boolToZ2 (A.mask w) * boolToZ2 (C.program.allWires (fun j => z2ToBool (z j)) w)) := rfl
    rw [hA, polarForm_add_fn, polarForm_const, zero_add, polarForm_sum_fn]
    have hterm : ∀ w : Fin (n + C.mcSize),
        polarForm (fun z => boolToZ2 (A.mask w) * boolToZ2 (C.program.allWires (fun j => z2ToBool (z j)) w)) x y =
        ∑ k : Fin C.mcSize, (boolToZ2 (A.mask w) * wireCoeff w k) * (L₁ k x * L₂ k y + L₂ k x * L₁ k y) := by
      intro w
      rw [polarForm_smul_fn, hwireCoeff w x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  let termMat : Fin C.mcSize → Matrix (Fin n) (Fin n) (ZMod 2) := fun k i j =>
    cOut k * (L₁ k (Pi.single i 1) * L₂ k (Pi.single j 1) + L₂ k (Pi.single i 1) * L₁ k (Pi.single j 1))
  have hmat : polarMatrix f = ∑ k : Fin C.mcSize, termMat k := by
    ext i j
    have hsum_apply : ∀ s : Finset (Fin C.mcSize),
        (∑ k ∈ s, termMat k) i j = ∑ k ∈ s, termMat k i j := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_apply, ih]
    rw [hsum_apply]
    exact hf_pf (Pi.single i 1) (Pi.single j 1)
  rw [hmat]
  have hsum_rank : ∀ (s : Finset (Fin C.mcSize)),
      Matrix.rank (∑ k ∈ s, termMat k) ≤ ∑ k ∈ s, Matrix.rank (termMat k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add_left ih _)
  have hterm_le : ∀ k : Fin C.mcSize, Matrix.rank (termMat k) ≤ 2 := by
    intro k
    let u₁ : Fin n → ZMod 2 := fun i => cOut k * L₁ k (Pi.single i 1)
    let u₂ : Fin n → ZMod 2 := fun i => cOut k * L₂ k (Pi.single i 1)
    let v₁ : Fin n → ZMod 2 := fun j => L₁ k (Pi.single j 1)
    let v₂ : Fin n → ZMod 2 := fun j => L₂ k (Pi.single j 1)
    have htk : termMat k = (Matrix.of fun i j => u₁ i * v₂ j) + (Matrix.of fun i j => u₂ i * v₁ j) := by
      ext i j; simp only [termMat, Matrix.add_apply, Matrix.of_apply, u₁, u₂, v₁, v₂]; ring
    rw [htk]
    calc Matrix.rank ((Matrix.of fun i j => u₁ i * v₂ j) + (Matrix.of fun i j => u₂ i * v₁ j))
        ≤ Matrix.rank (Matrix.of fun i j => u₁ i * v₂ j) +
          Matrix.rank (Matrix.of fun i j => u₂ i * v₁ j) := matrix_rank_add_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (matrix_rank_outer_le_one u₁ v₂) (matrix_rank_outer_le_one u₂ v₁)
      _ = 2 := rfl
  calc Matrix.rank (∑ k : Fin C.mcSize, termMat k)
      ≤ ∑ k : Fin C.mcSize, Matrix.rank (termMat k) := hsum_rank Finset.univ
    _ ≤ ∑ _k : Fin C.mcSize, 2 := Finset.sum_le_sum fun k _ => hterm_le k
    _ = 2 * C.mcSize := by simp [mul_comm]

/-! ## Section 6: [WALL 2] Idempotence, Degree-3 Breakdown, Cross-Rank-2 Sharpness, & Nonlinear Reuse Walls -/

/-- **[WALL 2A — Idempotence Degree-4 → Degree-2 Collapse & Sharpness of Advance 1's Rank-2 Branch]:**
On `𝔽₂³`, two genuinely quadratic functions `u, v` multiply via `x_i² = x_i` back to a degree-2
function `u * v = x_0 * x_1` whose quadratic part lies OUTSIDE `span {quad u, quad v}`,
witnessing both idempotent degree collapse and that the `rank ≤ 2` branch of Advance 1 is
strictly necessary. -/
theorem idempotence_deg2_times_deg2_new_quad_witness :
    let u : (Fin 3 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 + x 0 * x 2 + x 2
    let v : (Fin 3 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 + x 0 * x 2 + x 0 + x 2 + 1
    let w : (Fin 3 → ZMod 2) → ZMod 2 := fun x => u x * v x
    IsQuad u ∧ IsQuad v ∧ IsQuad w ∧
    (∀ x, w x = x 0 * x 1) ∧
    polarMatrix u ≠ 0 ∧ polarMatrix v ≠ 0 ∧
    polarMatrix w ∉
      Submodule.span (ZMod 2) ({polarMatrix u, polarMatrix v} : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) ∧
    Matrix.rank (polarMatrix w) = 2 := by
  intro u v w
  have hu : IsQuad u := by
    have h : u = (fun x => coordLin (0 : Fin 3) x * coordLin (1 : Fin 3) x) +
        (fun x => coordLin (0 : Fin 3) x * coordLin (2 : Fin 3) x) +
        (fun x => coordLin (2 : Fin 3) x) := rfl
    rw [h]
    exact isQuad_add (isQuad_add (isQuad_mul_linear _ _) (isQuad_mul_linear _ _))
      (isQuad_linear (coordLin (2 : Fin 3)))
  have hv : IsQuad v := by
    have h : v = u + (fun x => coordLin (0 : Fin 3) x) + fun _ => 1 := by
      funext x; simp only [Pi.add_apply, u, v, coordLin, LinearMap.coe_mk, AddHom.coe_mk]; ring
    rw [h]
    exact isQuad_add (isQuad_add hu (isQuad_linear (coordLin (0 : Fin 3)))) (isQuad_const 1)
  have hw_eq : ∀ x, w x = x 0 * x 1 := by
    intro x
    dsimp only [w, u, v]
    rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (x 2) with h2 | h2 <;>
    (rw [h0, h1, h2]; decide)
  have hw : IsQuad w := by
    have h : w = fun x => coordLin (0 : Fin 3) x * coordLin (1 : Fin 3) x := funext hw_eq
    rw [h]; exact isQuad_mul_linear _ _
  have hpu_01 : polarMatrix u 0 1 = 1 := by decide
  have hpu_02 : polarMatrix u 0 2 = 1 := by decide
  have hpv_eq : polarMatrix v = polarMatrix u := by
    ext i j
    have h : v = u + (fun x => coordLin (0 : Fin 3) x) + fun _ => 1 := by
      funext x; simp only [Pi.add_apply, u, v, coordLin, LinearMap.coe_mk, AddHom.coe_mk]; ring
    unfold polarMatrix
    rw [h, polarForm_add_fn, polarForm_add_fn, polarForm_linear (coordLin (0 : Fin 3)),
      polarForm_const, add_zero, add_zero]
  have hpw_01 : polarMatrix w 0 1 = 1 := by
    unfold polarMatrix polarForm; rw [hw_eq, hw_eq, hw_eq, hw_eq]; decide
  have hpw_02 : polarMatrix w 0 2 = 0 := by
    unfold polarMatrix polarForm; rw [hw_eq, hw_eq, hw_eq, hw_eq]; decide
  have hpu_ne : polarMatrix u ≠ 0 := fun h => by
    have := congrFun (congrFun h 0) 1; rw [hpu_01] at this; exact absurd this (by decide)
  have hpv_ne : polarMatrix v ≠ 0 := by rw [hpv_eq]; exact hpu_ne
  have hnot_span : polarMatrix w ∉
      Submodule.span (ZMod 2) ({polarMatrix u, polarMatrix v} : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) := by
    intro hmem
    rw [hpv_eq, Set.pair_eq_singleton, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h1 := congrFun (congrFun hc 0) 1
    have h2 := congrFun (congrFun hc 0) 2
    simp only [Matrix.smul_apply, smul_eq_mul, hpu_01, hpu_02, hpw_01, hpw_02, mul_one] at h1 h2
    rw [h2] at h1
    exact absurd h1 (by decide)
  have hrank : Matrix.rank (polarMatrix w) = 2 := by
    have hd : w = dicksonCanonical 3 1 (by omega) .zero := by
      funext x; rw [hw_eq]; unfold dicksonCanonical; simp
    rw [hd, polarMatrix_dicksonCanonical_rank]
  exact ⟨hu, hv, hw, hw_eq, hpu_ne, hpv_ne, hnot_span, hrank⟩

/-- **[WALL 2B — Exact Degree-3 Breakdown of Advance 1 (Guard against Unrestricted `F2MM_n` Overclaims)]:**
On `𝔽₂⁴`, two degree-3 Boolean functions `u, v` (`¬ IsQuad u`, `¬ IsQuad v`) multiply via
idempotence back to the symplectic-rank-4 quadratic `w(x) = x_0 x_1 + x_2 x_3`, with
`Matrix.rank (polarMatrix w) = 4 > 2` AND `w ∉ span {u, v} + Affine`.
This proves Advance 1's Dickson Annihilator Dichotomy fails strictly at degree 3, isolating the
exact algebraic boundary between `IsDeg2Program` and unrestricted `MCCircuit` (cf. Obuchi's
unrestricted `F2MM_n` phenomenon). -/
theorem cubic_idempotence_breaks_deg2_annihilator_wall :
    let w : (Fin 4 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 + x 2 * x 3
    let g₁ : (Fin 4 → ZMod 2) → ZMod 2 := fun x => (1 + x 0) * (1 + x 1) * (1 + x 2)
    let g₂ : (Fin 4 → ZMod 2) → ZMod 2 := fun x => (1 + x 0) * x 1 * (1 + x 2)
    let u : (Fin 4 → ZMod 2) → ZMod 2 := fun x => w x + g₁ x
    let v : (Fin 4 → ZMod 2) → ZMod 2 := fun x => w x + g₂ x
    ¬ IsQuad u ∧ ¬ IsQuad v ∧ IsQuad w ∧
    (∀ x, u x * v x = w x) ∧
    Matrix.rank (polarMatrix w) = 4 ∧
    (∀ (c₀ c₁ c₂ : ZMod 2) (l : Fin 4 → ZMod 2),
      (fun x => c₀ + c₁ * u x + c₂ * v x + ∑ i : Fin 4, l i * x i) ≠ w) := by
  intro w g₁ g₂ u v
  have hw : IsQuad w := by
    have h : w = dicksonCanonical 4 2 (by omega) .zero := by
      funext x; unfold dicksonCanonical; rw [Fin.sum_univ_two]; simp [w]
    rw [h]; exact dicksonCanonical_isQuad (by omega) .zero
  have hrank : Matrix.rank (polarMatrix w) = 4 := by
    have h : w = dicksonCanonical 4 2 (by omega) .zero := by
      funext x; unfold dicksonCanonical; rw [Fin.sum_univ_two]; simp [w]
    rw [h, polarMatrix_dicksonCanonical_rank]
  have hg1_d3 : f2Deriv (Pi.single 0 1) (f2Deriv (Pi.single 1 1) (f2Deriv (Pi.single 2 1) g₁)) 0 = 1 := by
    rw [f2Deriv_three_eq]; decide
  have hg2_d3 : f2Deriv (Pi.single 0 1) (f2Deriv (Pi.single 1 1) (f2Deriv (Pi.single 2 1) g₂)) 0 = 1 := by
    rw [f2Deriv_three_eq]; decide
  have hnot_g1 : ¬ IsQuad g₁ := fun hq => by
    have h0 := congrFun (hq (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 0
    rw [hg1_d3] at h0; exact absurd h0 (by decide)
  have hnot_g2 : ¬ IsQuad g₂ := fun hq => by
    have h0 := congrFun (hq (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 0
    rw [hg2_d3] at h0; exact absurd h0 (by decide)
  have hnot_u : ¬ IsQuad u := fun hq => by
    apply hnot_g1
    have h : g₁ = u + w := by
      funext x; simp only [Pi.add_apply, u]
      calc g₁ x = (w x + w x) + g₁ x := by rw [zmod2_add_self, zero_add]
        _ = (w x + g₁ x) + w x := by ring
    rw [h]; exact isQuad_add hq hw
  have hnot_v : ¬ IsQuad v := fun hq => by
    apply hnot_g2
    have h : g₂ = v + w := by
      funext x; simp only [Pi.add_apply, v]
      calc g₂ x = (w x + w x) + g₂ x := by rw [zmod2_add_self, zero_add]
        _ = (w x + g₂ x) + w x := by ring
    rw [h]; exact isQuad_add hq hw
  have hmul : ∀ x, u x * v x = w x := by
    intro x
    dsimp only [u, v, w, g₁, g₂]
    rcases zmod2_eq_zero_or_one (x 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (x 2) with h2 | h2 <;>
    rcases zmod2_eq_zero_or_one (x 3) with h3 | h3 <;>
    (rw [h0, h1, h2, h3]; decide)
  have hnot_span : ∀ (c₀ c₁ c₂ : ZMod 2) (l : Fin 4 → ZMod 2),
      (fun x => c₀ + c₁ * u x + c₂ * v x + ∑ i : Fin 4, l i * x i) ≠ w := by
    intro c₀ c₁ c₂ l heq
    let aff : (Fin 4 → ZMod 2) → ZMod 2 := fun x => c₀ + ∑ i : Fin 4, l i * x i
    have haff_quad : IsQuad aff :=
      isQuad_add (isQuad_const c₀) (isQuad_sum Finset.univ _ fun i _ =>
        isQuad_smul (l i) (isQuad_linear (coordLin i)))
    have haff_pf : polarForm aff = 0 := isAffine_iff_polarForm_eq_zero.mp ⟨c₀, l, fun _ => rfl⟩
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
    · -- (0, 0): w = aff -> polarMatrix w = 0, contradicting rank 4
      have hwa : w = aff := by
        rw [← heq]; funext x; simp [aff]
      have hpm0 : polarMatrix w = 0 := by
        ext i j; unfold polarMatrix; rw [hwa, haff_pf]; rfl
      rw [hpm0, Matrix.rank_zero] at hrank; omega
    · -- (0, 1): v = w + aff -> IsQuad v, contradicting ¬ IsQuad v
      apply hnot_v
      have hv_eq : v = w + aff := by
        funext x; simp only [Pi.add_apply]
        have hx := congrFun heq x
        simp only [zero_mul, add_zero, one_mul] at hx
        calc v x = (c₀ + v x + ∑ i : Fin 4, l i * x i) + (c₀ + ∑ i : Fin 4, l i * x i) := by
              set S := ∑ i : Fin 4, l i * x i
              calc v x = v x + (c₀ + c₀) + (S + S) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
                _ = (c₀ + v x + S) + (c₀ + S) := by ring
          _ = w x + aff x := by rw [hx]
      rw [hv_eq]; exact isQuad_add hw haff_quad
    · -- (1, 0): u = w + aff -> IsQuad u, contradicting ¬ IsQuad u
      apply hnot_u
      have hu_eq : u = w + aff := by
        funext x; simp only [Pi.add_apply]
        have hx := congrFun heq x
        simp only [zero_mul, add_zero, one_mul] at hx
        calc u x = (c₀ + u x + ∑ i : Fin 4, l i * x i) + (c₀ + ∑ i : Fin 4, l i * x i) := by
              set S := ∑ i : Fin 4, l i * x i
              calc u x = u x + (c₀ + c₀) + (S + S) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
                _ = (c₀ + u x + S) + (c₀ + S) := by ring
          _ = w x + aff x := by rw [hx]
      rw [hu_eq]; exact isQuad_add hw haff_quad
    · -- (1, 1): w = (u + v) + aff, yet polarMatrix (u + v) 2 3 = 0 while polarMatrix w 2 3 = 1!
      have huv_eq : ∀ x, u x + v x = (1 + x 0) * (1 + x 2) := by
        intro x; dsimp only [u, v, g₁, g₂]
        have hw0 : w x + w x = 0 := zmod2_add_self _
        calc (w x + (1 + x 0) * (1 + x 1) * (1 + x 2)) + (w x + (1 + x 0) * x 1 * (1 + x 2))
            = (w x + w x) + (1 + x 0) * (1 + x 2) * (1 + (x 1 + x 1)) := by ring
          _ = (1 + x 0) * (1 + x 2) := by rw [hw0, zmod2_add_self, add_zero, zero_add, mul_one]
      have hw_eq' : w = (fun x => (1 + x 0) * (1 + x 2)) + aff := by
        funext x; simp only [Pi.add_apply]
        have hx := congrFun heq x
        simp only [one_mul] at hx
        rw [← hx, ← huv_eq x]; dsimp only [aff]; ring
      have h23_w : polarMatrix w 2 3 = 1 := by decide
      have h23_rhs : polarMatrix ((fun x : Fin 4 → ZMod 2 => (1 + x 0) * (1 + x 2)) + aff) 2 3 = 0 := by
        unfold polarMatrix
        rw [polarForm_add_fn, haff_pf]
        simp only [Pi.zero_apply, add_zero]
        decide
      rw [hw_eq', h23_rhs] at h23_w
      exact absurd h23_w (by decide)
  exact ⟨hnot_u, hnot_v, hw, hmul, hrank, hnot_span⟩

/-- **[WALL 2C — Sharpness of the `1/2` Factor in Advance 1 (`A ⊕ B` Free-XOR Mixing)]:**
On `A × B = 𝔽₂² × 𝔽₂²`, a SINGLE `AND` gate `f(A, B) = (a_0 + b_0)(a_1 + b_1)` (computed by a
1-gate depth-1 `IsDeg2Program`) achieves `A × B` cross-bilinear matrix rank `2 = 2 * C.mcSize`,
witnessing why free XORs mixing `A` and `B` allow each `AND` gate to contribute rank `2` (rather
than rank `1`) to bilinear tensor rank. -/
theorem single_and_cross_rank_two_witness :
    let f : (Fin (2 + 2) → ZMod 2) → ZMod 2 := fun x => (x 0 + x 2) * (x 1 + x 3)
    ∃ C : MCCircuit (2 + 2) 1,
      C.mcSize = 1 ∧
      mcCircuit_multDepth C ≤ 1 ∧
      IsDeg2Program C.program ∧
      C.computes (fun x _ => z2ToBool (f (fun i => boolToZ2 (x i)))) ∧
      Matrix.rank (crossMatrix 2 2 f) = 2 * C.mcSize := by
  intro f
  let L0 : MCAffine (2 + 2) := ⟨false, ![true, false, true, false]⟩
  let R0 : MCAffine (2 + 2) := ⟨false, ![false, true, false, true]⟩
  let P : MCProgram (2 + 2) 1 := depthOneProgram (fun _ => L0) (fun _ => R0)
  let out : MCAffine (2 + 2 + 1) := ⟨false, ![false, false, false, false, true]⟩
  let C : MCCircuit (2 + 2) 1 := ⟨1, P, fun _ => out⟩
  have hcomp : C.computes (fun x _ => z2ToBool (f (fun i => boolToZ2 (x i)))) := by
    intro x; funext _
    simp only [MCCircuit.eval, C, P, MCAffine.eval, z2ToBool_eq_iff]
    unfold MCAffine.evalZ2 out
    have hsum : ∀ w : Fin (2 + 2 + 1) → Bool,
        (∑ i : Fin (2 + 2 + 1), boolToZ2 (out.mask i) * boolToZ2 (w i)) =
          boolToZ2 (w (Fin.natAdd (2 + 2) (0 : Fin 1))) := by
      intro w
      rw [Fin.sum_univ_five]
      change (0 : ZMod 2) * boolToZ2 (w 0) + 0 * boolToZ2 (w 1) + 0 * boolToZ2 (w 2) +
        0 * boolToZ2 (w 3) + 1 * boolToZ2 (w 4) = boolToZ2 (w 4)
      ring
    change boolToZ2 false + ∑ i : Fin (2 + 2 + 1), boolToZ2 (out.mask i) *
      boolToZ2 ((depthOneProgram (fun _ : Fin 1 => L0) (fun _ : Fin 1 => R0)).allWires x i) = _
    have hf0 : boolToZ2 false = 0 := rfl
    rw [hsum, hf0, zero_add, depthOneProgram_allWires_gate, boolToZ2_and]
    simp only [MCAffine.eval, boolToZ2_z2ToBool]
    unfold MCAffine.evalZ2 L0 R0
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    change (0 + (1 * boolToZ2 (x 0) + 0 * boolToZ2 (x 1) + 1 * boolToZ2 (x 2) + 0 * boolToZ2 (x 3))) *
      (0 + (0 * boolToZ2 (x 0) + 1 * boolToZ2 (x 1) + 0 * boolToZ2 (x 2) + 1 * boolToZ2 (x 3))) =
      (boolToZ2 (x 0) + boolToZ2 (x 2)) * (boolToZ2 (x 1) + boolToZ2 (x 3))
    ring
  have hf_pf : ∀ x y : Fin 4 → ZMod 2,
      polarForm f x y = (x 0 + x 2) * (y 1 + y 3) + (y 0 + y 2) * (x 1 + x 3) := by
    intro x y
    unfold polarForm
    dsimp only [f, Pi.add_apply, Pi.zero_apply]
    have hring :
        ((x 0 + y 0) + (x 2 + y 2)) * ((x 1 + y 1) + (x 3 + y 3)) +
          (x 0 + x 2) * (x 1 + x 3) + (y 0 + y 2) * (y 1 + y 3) + (0 + 0) * (0 + 0) =
        (x 0 + x 2) * (y 1 + y 3) + (y 0 + y 2) * (x 1 + x 3) +
          ((x 0 + x 2) * (x 1 + x 3) + (x 0 + x 2) * (x 1 + x 3)) +
          ((y 0 + y 2) * (y 1 + y 3) + (y 0 + y 2) * (y 1 + y 3)) := by ring
    rw [hring, zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have hcross : crossMatrix 2 2 f = !![(0 : ZMod 2), 1; 1, 0] := by
    ext i j
    unfold crossMatrix polarMatrix
    rw [hf_pf]
    fin_cases i <;> fin_cases j <;> simp
  have hrank : Matrix.rank (crossMatrix 2 2 f) = 2 := by
    rw [hcross, Matrix.rank]
    have hsurj : Function.Surjective (!![(0 : ZMod 2), 1; 1, 0]).mulVecLin := by
      intro y
      refine ⟨![y 1, y 0], ?_⟩
      funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hdepth : mcCircuit_multDepth C ≤ 1 := by
    change progMultDepth P ≤ 1
    exact depthOneProgram_multDepth_le_one (fun _ : Fin 1 => L0) (fun _ : Fin 1 => R0)
  have hdeg : IsDeg2Program C.program :=
    depthOneProgram_isDeg2 (fun _ : Fin 1 => L0) (fun _ : Fin 1 => R0)
  exact ⟨C, rfl, hdepth, hdeg, hcomp, hrank⟩

/-- **[WALL 2D — Nonlinear Wire Reuse + Idempotence Beyond `IsDeg2Program`]:**
On `𝔽₂³`, the 3-output system `F(x) = (x_0 x_1, x_1 x_2, x_0 x_1 x_2)` is computed by an explicit
3-`AND`-gate unrestricted `MCCircuit 3 3` reusing both nonlinear gates via `x_1² = x_1`
(`g₂ = g₀ * g₁ = (x_0 x_1)(x_1 x_2) = x_0 x_1 x_2`), whereas NO `IsDeg2Program` of ANY size can
compute its cubic third output `x_0 x_1 x_2`. -/
theorem nonlinear_reuse_idempotence_beyond_deg2_wall :
    let F : (Fin 3 → Bool) → Fin 3 → Bool :=
      fun x => ![x 0 && x 1, x 1 && x 2, x 0 && x 1 && x 2]
    (∃ C : MCCircuit 3 3, C.mcSize = 3 ∧ C.computes F) ∧
    (¬ ∃ C : MCCircuit 3 1, IsDeg2Program C.program ∧
      C.computes (fun x _ => x 0 && x 1 && x 2)) := by
  intro F
  constructor
  · -- Explicit 3-gate nonlinear-reuse circuit: g0 = x0*x1, g1 = x1*x2, g2 = g0*g1 = x0*x1*x2
    let gate0 : MCGate 3 0 := ⟨⟨false, ![true, false, false]⟩, ⟨false, ![false, true, false]⟩⟩
    let gate1 : MCGate 3 1 := ⟨⟨false, ![false, true, false, false]⟩, ⟨false, ![false, false, true, false]⟩⟩
    let gate2 : MCGate 3 2 := ⟨⟨false, ![false, false, false, true, false]⟩, ⟨false, ![false, false, false, false, true]⟩⟩
    let P : MCProgram 3 3 := ((MCProgram.empty.gate gate0).gate gate1).gate gate2
    let outs : Fin 3 → MCAffine (3 + 3) :=
      ![⟨false, ![false, false, false, true, false, false]⟩,
        ⟨false, ![false, false, false, false, true, false]⟩,
        ⟨false, ![false, false, false, false, false, true]⟩]
    refine ⟨⟨3, P, outs⟩, rfl, fun x => ?_⟩
    -- Exhaustive verification on the 8 inputs of Fin 3 → Bool
    funext j
    have hx0 := x 0; have hx1 := x 1; have hx2 := x 2
    have hx : x = ![x 0, x 1, x 2] := by
      funext k; fin_cases k <;> rfl
    rw [hx]
    revert hx0 hx1 hx2
    cases x 0 <;> cases x 1 <;> cases x 2 <;> fin_cases j <;> decide
  · rintro ⟨C, hdeg, hcomp⟩
    -- Every output of an IsDeg2Program is IsQuad, yet x_0 x_1 x_2 is not IsQuad!
    let cube : (Fin 3 → ZMod 2) → ZMod 2 := fun x => x 0 * x 1 * x 2
    have hcube_eq : cube = fun z => (C.outputs 0).evalZ2 (C.program.allWires (fun j => z2ToBool (z j))) := by
      funext z
      have h := congrFun (hcomp (fun j => z2ToBool (z j))) 0
      have h1 := congrArg boolToZ2 h
      simp only [MCCircuit.eval, MCAffine.eval, boolToZ2_z2ToBool, boolToZ2_and] at h1
      exact h1.symm
    have hcube_quad : IsQuad cube := by
      rw [hcube_eq]
      have hA : (fun z : Fin 3 → ZMod 2 => (C.outputs 0).evalZ2 (C.program.allWires (fun j => z2ToBool (z j)))) =
          (fun _ => boolToZ2 (C.outputs 0).const) +
          (fun z => ∑ w : Fin (3 + C.mcSize),
            boolToZ2 ((C.outputs 0).mask w) * boolToZ2 (C.program.allWires (fun j => z2ToBool (z j)) w)) := rfl
      rw [hA]
      exact isQuad_add (isQuad_const _) (isQuad_sum Finset.univ _ fun w _ =>
        isQuad_smul _ (hdeg w))
    have hd3 : f2Deriv (Pi.single 0 1) (f2Deriv (Pi.single 1 1) (f2Deriv (Pi.single 2 1) cube)) 0 = 1 := by
      rw [f2Deriv_three_eq]; decide
    have h0 := congrFun (hcube_quad (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 0
    rw [hd3] at h0
    exact absurd h0 (by decide)

end RhoFloor.Frontier.Track3Bridge
