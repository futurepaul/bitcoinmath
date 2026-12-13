module

public import RhoFloor.CircuitDefs
public import Cslib.Computability.Circuit.Composition
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Complexity Bridge: `AsymptoticExpECDLP` Implies `ECDLPBit ∉ P/poly`

This module formalizes the complexity-theoretic significance of `AsymptoticExpECDLP` (and hence
`AsymptoticRhoFloor`) from `RhoFloor.CircuitDefs`:

1. `HasPolySizeCircuits`: non-uniform polynomial-size De Morgan fan-in-2 Boolean circuits (`P/poly`).
2. `stackBoolCircuits` & `fixRightInputsBool`: exact parallel stacking (`size = ∑ (Cs j).size`)
   and 2-gate constant-input specialization on `Cslib.Circuits.Circuit Boolean.signature`.
3. `ECDLPBitFunc`: an explicit `NP ∩ coNP`-style Boolean decision problem (given a curve instance
   `(p, W, G, Q)` and a one-hot bit index `j`, decide the `j`-th bit of the unique discrete
   logarithm `x ∈ [0, r)` such that `x • G = Q`), proved well-defined via
   `encodeCurveInstance_dlog_unique` and `ECDLPBitFunc_eq_testBit`.
4. `asymptoticExpECDLP_implies_ECDLPBit_not_Ppoly` (and `asymptoticRhoFloor_implies_ECDLPBit_not_Ppoly`):
   proving `AsymptoticExpECDLP kMin` is unconditionally at least as strong as separating the
   explicit decision problem `ECDLPBitFunc kMin` from `P/poly` (a known complexity-theoretic wall
   stronger than `P ≠ NP`).
5. `asymptoticExpECDLP_implies_goodCurves_eventually_nonempty`: sanity check showing that
   `AsymptoticExpECDLP kMin` automatically forces `GoodCurve kMin ℓ` to be nonempty for all
   sufficiently large `ℓ` (otherwise a 0-gate circuit would vacuously solve all good curves).
-/

@[expose] public section

namespace RhoFloor.ComplexityBridge

open Cslib.Circuits
open RhoFloor.CircuitDefs

/-! ## 1. Non-uniform polynomial-size Boolean circuits (`P/poly`) -/

/-- A family of Boolean decision functions `f ℓ : (Fin (inBits ℓ) → Bool) → Bool` has
non-uniform polynomial-size De Morgan fan-in-2 circuits (`P/poly`). -/
def HasPolySizeCircuits (inBits : ℕ → ℕ)
    (f : ∀ ℓ : ℕ, (Fin (inBits ℓ) → Bool) → Bool) : Prop :=
  ∃ c d : ℕ, ∀ ℓ : ℕ, ∃ C : BoolCircuit (inBits ℓ) 1,
    C.size ≤ c * ℓ ^ d + c ∧ ∀ x : Fin (inBits ℓ) → Bool, evalBool C x 0 = f ℓ x

/-! ## 2. Circuit stacking and constant-input specialization -/

/-- Parallel composition of `k` single-output Boolean circuits sharing the same `m` input bits
into a single `k`-output Boolean circuit whose gate count is the exact sum of the component
gate counts. -/
def stackBoolCircuits (m : ℕ) : ∀ (k : ℕ), (Fin k → BoolCircuit m 1) → BoolCircuit m k
  | 0, _ => Circuit.wiring Boolean.signature Fin.elim0
  | k + 1, Cs =>
    (stackBoolCircuits m k (fun j => Cs j.castSucc)).append (Cs (Fin.last k))

theorem size_stackBoolCircuits (m : ℕ) (k : ℕ) (Cs : Fin k → BoolCircuit m 1) :
    (stackBoolCircuits m k Cs).size = ∑ j : Fin k, (Cs j).size := by
  induction k with
  | zero =>
    simp [stackBoolCircuits]
  | succ k ih =>
    simp only [stackBoolCircuits, Circuit.size_append]
    rw [ih (fun j => Cs j.castSucc), ← Fin.sum_univ_castSucc (fun j => (Cs j).size)]

theorem eval_stackBoolCircuits (m : ℕ) (k : ℕ) (Cs : Fin k → BoolCircuit m 1)
    (x : Fin m → Bool) (j : Fin k) :
    evalBool (stackBoolCircuits m k Cs) x j = evalBool (Cs j) x 0 := by
  induction k with
  | zero =>
    exact Fin.elim0 j
  | succ k ih =>
    simp only [stackBoolCircuits, evalBool, Circuit.eval_append]
    induction j using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      have hrec := ih (fun r => Cs r.castSucc) i
      have hcast : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
      rw [hcast]
      exact hrec
    | right i =>
      rw [Fin.append_right]
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hlast : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
      rw [hlast]

/-- A 2-gate Boolean circuit that forwards its `m` input bits unchanged and appends a fixed
`k`-bit constant vector `y : Fin k → Bool` (using one `const false` gate and one `const true`
gate). -/
def constPadBool (m k : ℕ) (y : Fin k → Bool) : BoolCircuit m (m + k) where
  size := 2
  program :=
    let p0 : Program Boolean.signature m 0 := .empty
    let p1 : Program Boolean.signature m 1 := p0.gate ⟨Boolean.Op.const false, Fin.elim0⟩
    p1.gate ⟨Boolean.Op.const true, Fin.elim0⟩
  outputs :=
    Fin.append (fun i : Fin m => Wire.input i)
      (fun j : Fin k => if y j then Wire.gate (Fin.last 1)
                        else Wire.gate (Fin.castSucc (Fin.last 0)))

@[simp] theorem size_constPadBool (m k : ℕ) (y : Fin k → Bool) :
    (constPadBool m k y).size = 2 := rfl

theorem eval_constPadBool (m k : ℕ) (y : Fin k → Bool) (x : Fin m → Bool) :
    evalBool (constPadBool m k y) x = Fin.append x y := by
  funext o
  induction o using Fin.addCases with
  | left i =>
    simp only [evalBool, Circuit.eval, constPadBool, Function.comp_apply,
      Fin.append_left, Program.trace_input]
  | right j =>
    simp only [evalBool, Circuit.eval, constPadBool, Function.comp_apply, Fin.append_right]
    cases hy : y j
    · simp only [Bool.false_eq_true, ↓reduceIte, Program.trace, Wire.elim_gate,
        Program.eval_gate_castSucc, Program.eval_gate_last, Line.eval, Boolean.interpretation]
    · simp only [↓reduceIte, Program.trace, Wire.elim_gate,
        Program.eval_gate_last, Line.eval, Boolean.interpretation]

/-- Hardcode the right `k` inputs of a Boolean circuit `D : BoolCircuit (m + k) r` to a fixed
bit-vector `y : Fin k → Bool`, adding exactly `2` constant gates. -/
def fixRightInputsBool {m k r : ℕ} (D : BoolCircuit (m + k) r) (y : Fin k → Bool) :
    BoolCircuit m r :=
  D.comp (constPadBool m k y)

@[simp] theorem size_fixRightInputsBool {m k r : ℕ} (D : BoolCircuit (m + k) r)
    (y : Fin k → Bool) :
    (fixRightInputsBool D y).size = 2 + D.size := rfl

theorem eval_fixRightInputsBool {m k r : ℕ} (D : BoolCircuit (m + k) r)
    (y : Fin k → Bool) (x : Fin m → Bool) :
    evalBool (fixRightInputsBool D y) x = evalBool D (Fin.append x y) := by
  simp only [fixRightInputsBool, evalBool, Circuit.eval_comp]
  rw [show (constPadBool m k y).eval Boolean.interpretation x = Fin.append x y from
    eval_constPadBool m k y x]

/-! ## 3. The `ECDLPBit` decision problem and uniqueness of encoded discrete logs -/

private theorem weierstrassCurve_ext {R : Type*} {W₁ W₂ : WeierstrassCurve R}
    (h1 : W₁.a₁ = W₂.a₁) (h2 : W₁.a₂ = W₂.a₂) (h3 : W₁.a₃ = W₂.a₃)
    (h4 : W₁.a₄ = W₂.a₄) (h6 : W₁.a₆ = W₂.a₆) : W₁ = W₂ := by
  cases W₁
  cases W₂
  dsimp only at h1 h2 h3 h4 h6
  subst h1; subst h2; subst h3; subst h4; subst h6
  rfl

/-- The raw bit-encoding `encodeCurveInstance E (x.val • E.G)` uniquely determines the discrete
logarithm `x.val` across all `E : GoodCurve kMin ℓ`. -/
theorem encodeCurveInstance_dlog_unique {kMin : ℕ → ℕ} {ℓ : ℕ}
    (E₁ E₂ : GoodCurve kMin ℓ) (x₁ : Fin E₁.r) (x₂ : Fin E₂.r)
    (h : encodeCurveInstance E₁ (x₁.val • E₁.G) = encodeCurveInstance E₂ (x₂.val • E₂.G)) :
    x₁.val = x₂.val := by
  cases E₁ with
  | @mk p₁ hp₁_pr hp₁_b W₁ _ G₁ hG₁ r₁ hr₁_pr _ hr₁_G _ _ =>
  cases E₂ with
  | @mk p₂ hp₂_pr hp₂_b W₂ _ G₂ _ r₂ hr₂_pr _ hr₂_G _ _ =>
  dsimp only at x₁ x₂ h
  -- Step 1: recover `p₁ = p₂` from bits `0 .. ℓ - 1`.
  have hp : p₁ = p₂ := by
    apply encodeNat_injective_on (w := ℓ) hp₁_b.2 hp₂_b.2
    funext i
    have hi := congrFun h ⟨i.val, by have := i.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hi
    have hlt : i.val < ℓ := i.isLt
    simpa only [encodeNat, hlt, ↓reduceIte] using hi
  subst hp
  have hpr_eq : hp₁_pr = hp₂_pr := Subsingleton.elim _ _
  subst hpr_eq
  let : Fact p₁.Prime := hp₁_pr
  -- Step 2: recover `W₁ = W₂` from bits `ℓ .. 6ℓ - 1`.
  have hcoeff : ∀ (c₁ c₂ : ZMod p₁),
      (∀ i : Fin ℓ, c₁.val.testBit i.val = c₂.val.testBit i.val) → c₁ = c₂ := by
    intro c₁ c₂ hbits
    apply ZMod.val_injective p₁
    apply encodeNat_injective_on (w := ℓ)
      (lt_trans (ZMod.val_lt c₁) hp₁_b.2) (lt_trans (ZMod.val_lt c₂) hp₁_b.2)
    funext i
    exact hbits i
  have ha₁ : W₁.a₁ = W₂.a₁ := hcoeff W₁.a₁ W₂.a₁ fun i => by
    have hi := congrFun h ⟨ℓ + i.val, by have := i.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hi
    have h1 : ¬(ℓ + i.val < ℓ) := by omega
    have h2 : ℓ + i.val < 2 * ℓ := by have := i.isLt; omega
    have hsub : ℓ + i.val - ℓ = i.val := by omega
    simpa only [h1, h2, ↓reduceIte, hsub] using hi
  have ha₂ : W₁.a₂ = W₂.a₂ := hcoeff W₁.a₂ W₂.a₂ fun i => by
    have hi := congrFun h ⟨2 * ℓ + i.val, by have := i.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hi
    have h1 : ¬(2 * ℓ + i.val < ℓ) := by omega
    have h2 : ¬(2 * ℓ + i.val < 2 * ℓ) := by omega
    have h3 : 2 * ℓ + i.val < 3 * ℓ := by have := i.isLt; omega
    have hsub : 2 * ℓ + i.val - 2 * ℓ = i.val := by omega
    simpa only [h1, h2, h3, ↓reduceIte, hsub] using hi
  have ha₃ : W₁.a₃ = W₂.a₃ := hcoeff W₁.a₃ W₂.a₃ fun i => by
    have hi := congrFun h ⟨3 * ℓ + i.val, by have := i.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hi
    have h1 : ¬(3 * ℓ + i.val < ℓ) := by omega
    have h2 : ¬(3 * ℓ + i.val < 2 * ℓ) := by omega
    have h3 : ¬(3 * ℓ + i.val < 3 * ℓ) := by omega
    have h4 : 3 * ℓ + i.val < 4 * ℓ := by have := i.isLt; omega
    have hsub : 3 * ℓ + i.val - 3 * ℓ = i.val := by omega
    simpa only [h1, h2, h3, h4, ↓reduceIte, hsub] using hi
  have ha₄ : W₁.a₄ = W₂.a₄ := hcoeff W₁.a₄ W₂.a₄ fun i => by
    have hi := congrFun h ⟨4 * ℓ + i.val, by have := i.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hi
    have h1 : ¬(4 * ℓ + i.val < ℓ) := by omega
    have h2 : ¬(4 * ℓ + i.val < 2 * ℓ) := by omega
    have h3 : ¬(4 * ℓ + i.val < 3 * ℓ) := by omega
    have h4 : ¬(4 * ℓ + i.val < 4 * ℓ) := by omega
    have h5 : 4 * ℓ + i.val < 5 * ℓ := by have := i.isLt; omega
    have hsub : 4 * ℓ + i.val - 4 * ℓ = i.val := by omega
    simpa only [h1, h2, h3, h4, h5, ↓reduceIte, hsub] using hi
  have ha₆ : W₁.a₆ = W₂.a₆ := hcoeff W₁.a₆ W₂.a₆ fun i => by
    have hi := congrFun h ⟨5 * ℓ + i.val, by have := i.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hi
    have h1 : ¬(5 * ℓ + i.val < ℓ) := by omega
    have h2 : ¬(5 * ℓ + i.val < 2 * ℓ) := by omega
    have h3 : ¬(5 * ℓ + i.val < 3 * ℓ) := by omega
    have h4 : ¬(5 * ℓ + i.val < 4 * ℓ) := by omega
    have h5 : ¬(5 * ℓ + i.val < 5 * ℓ) := by omega
    have h6 : 5 * ℓ + i.val < 6 * ℓ := by have := i.isLt; omega
    have hsub : 5 * ℓ + i.val - 5 * ℓ = i.val := by omega
    simpa only [h1, h2, h3, h4, h5, h6, ↓reduceIte, ↓reduceDIte, hsub] using hi
  have hW : W₁ = W₂ := weierstrassCurve_ext ha₁ ha₂ ha₃ ha₄ ha₆
  subst hW
  -- Step 3: recover `G₁ = G₂` from bits `6ℓ .. 8ℓ`.
  have hG : G₁ = G₂ := by
    apply encodeAffinePoint_injective ℓ hp₁_b.2
    funext j
    have hj := congrFun h ⟨6 * ℓ + j.val, by have := j.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hj
    have h1 : ¬(6 * ℓ + j.val < ℓ) := by omega
    have h2 : ¬(6 * ℓ + j.val < 2 * ℓ) := by omega
    have h3 : ¬(6 * ℓ + j.val < 3 * ℓ) := by omega
    have h4 : ¬(6 * ℓ + j.val < 4 * ℓ) := by omega
    have h5 : ¬(6 * ℓ + j.val < 5 * ℓ) := by omega
    have h6 : ¬(6 * ℓ + j.val < 6 * ℓ) := by omega
    have h7 : 6 * ℓ + j.val < 8 * ℓ + 1 := by have := j.isLt; omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte, ↓reduceIte] at hj
    have hidx : ∀ hlt, (⟨6 * ℓ + j.val - 6 * ℓ, hlt⟩ : Fin (2 * ℓ + 1)) = j :=
      fun _ => Fin.ext (by dsimp only; omega)
    rw [hidx] at hj
    exact hj
  subst hG
  -- Step 4: recover `x₁.val • G₁ = x₂.val • G₁` from bits `8ℓ + 1 .. 10ℓ + 1`.
  have hQ : x₁.val • G₁ = x₂.val • G₁ := by
    apply encodeAffinePoint_injective ℓ hp₁_b.2
    funext j
    have hj := congrFun h ⟨8 * ℓ + 1 + j.val, by have := j.isLt; unfold curveInputBits; omega⟩
    dsimp only [encodeCurveInstance] at hj
    have h1 : ¬(8 * ℓ + 1 + j.val < ℓ) := by omega
    have h2 : ¬(8 * ℓ + 1 + j.val < 2 * ℓ) := by omega
    have h3 : ¬(8 * ℓ + 1 + j.val < 3 * ℓ) := by omega
    have h4 : ¬(8 * ℓ + 1 + j.val < 4 * ℓ) := by omega
    have h5 : ¬(8 * ℓ + 1 + j.val < 5 * ℓ) := by omega
    have h6 : ¬(8 * ℓ + 1 + j.val < 6 * ℓ) := by omega
    have h7 : ¬(8 * ℓ + 1 + j.val < 8 * ℓ + 1) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceDIte, ↓reduceIte] at hj
    have hidx : ∀ hlt, (⟨8 * ℓ + 1 + j.val - (8 * ℓ + 1), hlt⟩ : Fin (2 * ℓ + 1)) = j :=
      fun _ => Fin.ext (by dsimp only; omega)
    rw [hidx] at hj
    exact hj
  -- Step 5: `addOrderOf G₁ = r₁` and `addOrderOf G₁ = r₂`, hence `r₁ = r₂`.
  have hord₁ : addOrderOf G₁ = r₁ := by
    have hdvd : addOrderOf G₁ ∣ r₁ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr₁_G
    rcases hr₁_pr.out.eq_one_or_self_of_dvd (addOrderOf G₁) hdvd with h1 | hr
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG₁
    · exact hr
  have hord₂ : addOrderOf G₁ = r₂ := by
    have hdvd : addOrderOf G₁ ∣ r₂ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hr₂_G
    rcases hr₂_pr.out.eq_one_or_self_of_dvd (addOrderOf G₁) hdvd with h1 | hr
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG₁
    · exact hr
  have hr_eq : r₁ = r₂ := hord₁.symm.trans hord₂
  -- Step 6: `x₁.val • G₁ = x₂.val • G₁` with both `< r₁ = addOrderOf G₁` forces `x₁.val = x₂.val`.
  have hx₁_lt : x₁.val < r₁ := x₁.isLt
  have hx₂_lt : x₂.val < r₁ := hr_eq ▸ x₂.isLt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : (x₂.val - x₁.val) • G₁ = 0 := by
      have hadd : (x₂.val - x₁.val) • G₁ + x₁.val • G₁ = x₂.val • G₁ := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
      rw [← hQ] at hadd
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hdvd : r₁ ∣ x₂.val - x₁.val := by
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
      rwa [hord₁] at hd
    have hle : r₁ ≤ x₂.val - x₁.val := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hsub : (x₁.val - x₂.val) • G₁ = 0 := by
      have hadd : (x₁.val - x₂.val) • G₁ + x₂.val • G₁ = x₁.val • G₁ := by
        rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
      rw [hQ] at hadd
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hdvd : r₁ ∣ x₁.val - x₂.val := by
      have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hsub
      rwa [hord₁] at hd
    have hle : r₁ ≤ x₁.val - x₂.val := Nat.le_of_dvd (by omega) hdvd
    omega

/-- One-hot selector encoding bit position `j : Fin ℓ` in `ℓ` Boolean inputs. -/
def oneHot (ℓ : ℕ) (j : Fin ℓ) : Fin ℓ → Bool :=
  fun i => decide (i = j)

/-- Input bit-width for the `ECDLPBit` decision problem at security parameter `ℓ`:
`curveInputBits ℓ` bits for `(p, W, G, Q)` plus `ℓ` one-hot bit-index selector bits. -/
abbrev ecdlpBitInputBits (ℓ : ℕ) : ℕ := curveInputBits ℓ + ℓ

/-- The **`ECDLPBit` decision family** (`NP ∩ coNP` on valid good-curve instances):
given `(inst, sel)` of length `10ℓ + 2 + ℓ`, returns `true` iff `inst` encodes a valid
`GoodCurve kMin ℓ` ECDLP instance `(p, W, G, x • G)` with `x ∈ [0, r)` and `sel` is the
one-hot encoding of a bit index `j : Fin ℓ` whose bit `x.testBit j` is `true`. -/
noncomputable def ECDLPBitFunc (kMin : ℕ → ℕ) (ℓ : ℕ)
    (inp : Fin (ecdlpBitInputBits ℓ) → Bool) : Bool :=
  open Classical in
  decide (∃ (E : GoodCurve kMin ℓ) (x : Fin E.r) (j : Fin ℓ),
    inp = Fin.append (encodeCurveInstance E (x.val • E.G)) (oneHot ℓ j) ∧
    x.val.testBit j.val = true)

/-- On every valid good-curve instance `(E, x • G)` and bit index `j : Fin ℓ`,
`ECDLPBitFunc` returns the exact `j`-th bit of the unique discrete logarithm `x`. -/
theorem ECDLPBitFunc_eq_testBit {kMin : ℕ → ℕ} {ℓ : ℕ}
    (E : GoodCurve kMin ℓ) (x : Fin E.r) (j : Fin ℓ) :
    ECDLPBitFunc kMin ℓ (Fin.append (encodeCurveInstance E (x.val • E.G)) (oneHot ℓ j)) =
      x.val.testBit j.val := by
  unfold ECDLPBitFunc
  classical
  cases hbit : x.val.testBit j.val
  · rw [decide_eq_false_iff_not]
    rintro ⟨E', x', j', happ, htrue⟩
    have hj_eq : j' = j := by
      have hsel := congrFun happ (Fin.natAdd (curveInputBits ℓ) j')
      rw [Fin.append_right, Fin.append_right] at hsel
      unfold oneHot at hsel
      rw [decide_eq_true (rfl : j' = j')] at hsel
      exact of_decide_eq_true hsel
    subst hj_eq
    have hinst : encodeCurveInstance E (x.val • E.G) =
        encodeCurveInstance E' (x'.val • E'.G) := by
      funext i
      have hi := congrFun happ (Fin.castAdd ℓ i)
      rwa [Fin.append_left, Fin.append_left] at hi
    have hx_eq : x.val = x'.val :=
      encodeCurveInstance_dlog_unique E E' x x' hinst
    rw [hx_eq, htrue] at hbit
    exact Bool.noConfusion hbit
  · exact decide_eq_true ⟨E, x, j, rfl, hbit⟩

/-! ## 4. Turning a bit-decider circuit into a full curve-as-input ECDLP solver -/

/-- Given a single-output Boolean circuit `D` deciding `ECDLPBitFunc kMin ℓ`, construct a
multi-output circuit of size `ℓ * (2 + D.size)` solving ECDLP exactly on every
`GoodCurve kMin ℓ`. -/
def ecdlpSolverOfBitDecider (ℓ : ℕ) (D : BoolCircuit (ecdlpBitInputBits ℓ) 1) :
    BoolCircuit (curveInputBits ℓ) ℓ :=
  stackBoolCircuits (curveInputBits ℓ) ℓ
    (fun j : Fin ℓ => fixRightInputsBool D (oneHot ℓ j))

theorem size_ecdlpSolverOfBitDecider (ℓ : ℕ) (D : BoolCircuit (ecdlpBitInputBits ℓ) 1) :
    (ecdlpSolverOfBitDecider ℓ D).size = ℓ * (2 + D.size) := by
  unfold ecdlpSolverOfBitDecider
  rw [size_stackBoolCircuits]
  simp only [size_fixRightInputsBool, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem solvesAllGoodCurves_of_bitDecider {kMin : ℕ → ℕ} {ℓ : ℕ}
    (D : BoolCircuit (ecdlpBitInputBits ℓ) 1)
    (hD : ∀ inp : Fin (ecdlpBitInputBits ℓ) → Bool,
      evalBool D inp 0 = ECDLPBitFunc kMin ℓ inp) :
    SolvesAllGoodCurves (kMin := kMin) (ecdlpSolverOfBitDecider ℓ D) 1 2 := by
  intro E
  have hcount : curveSuccessCount E (ecdlpSolverOfBitDecider ℓ D) = E.r := by
    unfold curveSuccessCount
    classical
    have hall : ∀ x : Fin E.r,
        decodeNat (evalBool (ecdlpSolverOfBitDecider ℓ D)
          (encodeCurveInstance E (x.val • E.G))) % E.r = x.val := by
      intro x
      have heval : evalBool (ecdlpSolverOfBitDecider ℓ D)
          (encodeCurveInstance E (x.val • E.G)) = encodeNat ℓ x.val := by
        funext j
        unfold ecdlpSolverOfBitDecider
        rw [eval_stackBoolCircuits]
        have hfix := congrFun
          (eval_fixRightInputsBool D (oneHot ℓ j) (encodeCurveInstance E (x.val • E.G))) 0
        rw [hfix, hD, ECDLPBitFunc_eq_testBit E x j]
        rfl
      rw [heval, decodeNat_encodeNat ℓ x.val (lt_trans x.isLt E.r_bounds.2),
        Nat.mod_eq_of_lt x.isLt]
    rw [Finset.filter_true_of_mem (fun x _ => hall x), Finset.card_univ, Fintype.card_fin]
  rw [hcount]
  omega

/-! ## 5. Exponential ECDLP hardness implies `ECDLPBit ∉ P/poly` (and nonemptiness of `GoodCurve`) -/

private theorem two_mul_le_two_pow {u : ℕ} (hu : 2 ≤ u) : 2 * u ≤ 2 ^ u := by
  induction u with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      rw [pow_succ']
      omega

private theorem nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ']
    omega

private theorem exists_pow_lt_two_pow (A m T : ℕ) :
    ∃ t : ℕ, T ≤ t ∧ A * t ^ m < 2 ^ t := by
  let u : ℕ := max (m + 1) (max A (max T 2))
  let r : ℕ := 2 ^ u
  let t : ℕ := 2 ^ r
  have hu2 : 2 ≤ u := le_trans (le_max_right T 2)
    (le_trans (le_max_right A _) (le_max_right (m + 1) _))
  have h2u : 2 * u ≤ r := two_mul_le_two_pow hu2
  have hm_le_r : m + 1 ≤ r :=
    le_of_lt (lt_of_le_of_lt (le_max_left _ _) (nat_lt_two_pow u))
  have hA_lt_t : A < t := by
    have hAu : A ≤ u := le_trans (le_max_left _ _) (le_max_right _ _)
    exact lt_trans (lt_of_le_of_lt hAu (nat_lt_two_pow u)) (nat_lt_two_pow r)
  have hT_le_t : T ≤ t := by
    have hTu : T ≤ u :=
      le_trans (le_max_left T 2) (le_trans (le_max_right A _) (le_max_right (m + 1) _))
    exact le_of_lt (lt_trans (lt_of_le_of_lt hTu (nat_lt_two_pow u)) (nat_lt_two_pow r))
  have hr_mul_le : r * (m + 1) ≤ t := by
    calc
      r * (m + 1) ≤ r * r := Nat.mul_le_mul_left r hm_le_r
      _ = 2 ^ (u + u) := by dsimp only [r]; rw [← pow_add]
      _ = 2 ^ (2 * u) := by rw [← two_mul]
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) h2u
      _ = t := rfl
  have ht_pos : 0 < t ^ m := Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))
  refine ⟨t, hT_le_t, ?_⟩
  calc
    A * t ^ m < t * t ^ m := Nat.mul_lt_mul_of_pos_right hA_lt_t ht_pos
    _ = t ^ (m + 1) := by rw [← pow_succ']
    _ = (2 ^ r) ^ (m + 1) := rfl
    _ = 2 ^ (r * (m + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) hr_mul_le

/-- **Complexity Bridge Theorem (`AsymptoticExpECDLP` ⇒ `ECDLPBit ∉ P/poly`):**
If classical Boolean circuits solving ECDLP across all good `ℓ`-bit curves require exponential
size `2^(cℓ)`, then the explicit `NP ∩ coNP`-style bit-decision problem `ECDLPBitFunc kMin`
cannot have non-uniform polynomial-size Boolean circuits (`HasPolySizeCircuits`). -/
theorem asymptoticExpECDLP_implies_ECDLPBit_not_Ppoly (kMin : ℕ → ℕ)
    (hExp : AsymptoticExpECDLP kMin) :
    ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin) := by
  intro hPoly
  obtain ⟨c₀, hc₀, L₀, hL₀⟩ := hExp
  obtain ⟨c, d, hPolyC⟩ := hPoly
  -- Choose `q ≥ 1` such that `1 ≤ c₀ * q`.
  obtain ⟨q, hq⟩ := Archimedean.arch (1 : ℝ) hc₀
  rw [nsmul_eq_mul, mul_comm] at hq
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.cast_zero, mul_zero] at hq
    exact not_lt_of_ge hq zero_lt_one
  -- Let `K = 2 + 2 * c`, `m = d + 1`, and `A = K * q ^ m`.
  let K : ℕ := 2 + 2 * c
  let m : ℕ := d + 1
  let A : ℕ := K * q ^ m
  obtain ⟨t, ht_ge, ht_lt⟩ := exists_pow_lt_two_pow A m (max L₀ 1)
  let ℓ : ℕ := q * t
  have hℓ_ge_t : t ≤ ℓ := by
    calc
      t = 1 * t := (one_mul t).symm
      _ ≤ q * t := Nat.mul_le_mul_right t hq_pos
  have hℓ_ge_L₀ : L₀ ≤ ℓ := le_trans (le_max_left L₀ 1) (le_trans ht_ge hℓ_ge_t)
  have hℓ_ge_1 : 1 ≤ ℓ := le_trans (le_max_right L₀ 1) (le_trans ht_ge hℓ_ge_t)
  -- Instantiate the poly-size bit-decider at security parameter `ℓ` and stack it `ℓ` times.
  obtain ⟨D, hD_size, hD_eval⟩ := hPolyC ℓ
  let C : BoolCircuit (curveInputBits ℓ) ℓ := ecdlpSolverOfBitDecider ℓ D
  have hSolves : SolvesAllGoodCurves (kMin := kMin) C 1 2 :=
    solvesAllGoodCurves_of_bitDecider D hD_eval
  -- Lower bound from `AsymptoticExpECDLP`: `2^(c₀ * ℓ) ≤ C.size`.
  have hLower : (2 : ℝ) ^ (c₀ * (ℓ : ℝ)) ≤ (C.size : ℝ) := hL₀ ℓ hℓ_ge_L₀ C hSolves
  -- Upper bound from polynomial size: `C.size ≤ A * t ^ m`.
  have hC_size_le : C.size ≤ A * t ^ m := by
    have hpow_ge1 : 1 ≤ ℓ ^ d := Nat.pow_pos (by omega : 0 < ℓ)
    have hinner : 2 + D.size ≤ K * ℓ ^ d := by
      have h1 : 2 + D.size ≤ 2 + (c * ℓ ^ d + c) := by omega
      have h2 : 2 + c ≤ (2 + c) * ℓ ^ d := by
        calc
          2 + c = (2 + c) * 1 := (mul_one _).symm
          _ ≤ (2 + c) * ℓ ^ d := Nat.mul_le_mul_left (2 + c) hpow_ge1
      have h3 : 2 + (c * ℓ ^ d + c) ≤ K * ℓ ^ d := by
        dsimp only [K]
        have hdist : (2 + 2 * c) * ℓ ^ d = (2 + c) * ℓ ^ d + c * ℓ ^ d := by ring
        omega
      exact le_trans h1 h3
    calc
      C.size = ℓ * (2 + D.size) := size_ecdlpSolverOfBitDecider ℓ D
      _ ≤ ℓ * (K * ℓ ^ d) := Nat.mul_le_mul_left ℓ hinner
      _ = K * (ℓ * ℓ ^ d) := by ring
      _ = K * ℓ ^ m := by dsimp only [m]; rw [← pow_succ']
      _ = K * (q * t) ^ m := rfl
      _ = K * (q ^ m * t ^ m) := by rw [mul_pow]
      _ = A * t ^ m := by dsimp only [A]; ring
  -- Compare `2 ^ t ≤ 2 ^ (c₀ * ℓ) ≤ C.size ≤ A * t ^ m < 2 ^ t`.
  have hexp_le : (t : ℝ) ≤ c₀ * (ℓ : ℝ) := by
    have h1 : 1 * (t : ℝ) ≤ (c₀ * (q : ℝ)) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg t)
    simpa only [ℓ, Nat.cast_mul, one_mul, mul_assoc] using h1
  have h2t_le : ((2 ^ t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (c₀ * (ℓ : ℝ)) := by
    have h1 : (2 : ℝ) ^ (t : ℝ) ≤ (2 : ℝ) ^ (c₀ * (ℓ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using h1
  have hC_lt : (C.size : ℝ) < ((2 ^ t : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (lt_of_le_of_lt hC_size_le ht_lt)
  exact not_lt_of_ge (le_trans h2t_le hLower) hC_lt

/-- Corollary: tight Pollard's Rho optimality (`AsymptoticRhoFloor kMin`) implies
`ECDLPBitFunc kMin ∉ P/poly`. -/
theorem asymptoticRhoFloor_implies_ECDLPBit_not_Ppoly (kMin : ℕ → ℕ)
    (hRho : AsymptoticRhoFloor kMin) :
    ¬ HasPolySizeCircuits ecdlpBitInputBits (ECDLPBitFunc kMin) :=
  asymptoticExpECDLP_implies_ECDLPBit_not_Ppoly kMin (asymptoticRhoFloor_implies_exp kMin hRho)

/-- Sanity-check theorem: `AsymptoticExpECDLP kMin` automatically forces `GoodCurve kMin ℓ`
to be nonempty for all sufficiently large `ℓ`. Otherwise a 0-gate wiring circuit would vacuously
satisfy `SolvesAllGoodCurves C 1 2`, contradicting `0 < 2^(c * ℓ) ≤ 0`. -/
theorem asymptoticExpECDLP_implies_goodCurves_eventually_nonempty (kMin : ℕ → ℕ)
    (hExp : AsymptoticExpECDLP kMin) :
    ∃ L₀ : ℕ, ∀ ℓ ≥ L₀, Nonempty (GoodCurve kMin ℓ) := by
  obtain ⟨c, _, L₀, hL₀⟩ := hExp
  refine ⟨L₀, fun ℓ hℓ => ?_⟩
  by_contra hEmpty
  have hno : ∀ E : GoodCurve kMin ℓ, False := fun E => hEmpty ⟨E⟩
  let C : BoolCircuit (curveInputBits ℓ) ℓ :=
    Circuit.wiring Boolean.signature (fun _ => ⟨0, by unfold curveInputBits; omega⟩)
  have hSolves : SolvesAllGoodCurves (kMin := kMin) C 1 2 :=
    fun E => False.elim (hno E)
  have hBound := hL₀ ℓ hℓ C hSolves
  have hSize : (C.size : ℝ) = 0 := by
    simp [C]
  rw [hSize] at hBound
  have hPos : (0 : ℝ) < (2 : ℝ) ^ (c * (ℓ : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  exact not_lt_of_ge hBound hPos

end RhoFloor.ComplexityBridge
