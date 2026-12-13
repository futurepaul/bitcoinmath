module

public import RhoFloor.RationalHalfFloor
public import RhoFloor.RationalBitFloor
public import RhoFloor.InnerProdAlgFloor
public import RhoFloor.WeakCurveEdge
public import RhoFloor.PadicTwoClockFloor
public import RhoFloor.Secp384k1CurveFloor

/-!
# The Algebraic–Boolean Suspension Bridge ("Rubber Sheet + `k` Scissor Cuts")

This module formalizes an unconditional hybrid complexity floor bridging finite-field rational
arithmetic (`+`, `-`, `*`, `/` over `𝔽_p = ZMod p`) and **completely unrestricted Boolean
"scissor cut" gates** (bit-extraction `x.val.testBit j`, parity, threshold comparisons, carry
flags, arbitrary `B_2` Boolean subcircuits, or even uncomputable Boolean oracles), proving
exponential degree and arithmetic-depth lower bounds on Bitcoin's `secp256k1` and all five
384-bit `secp384k1` candidates — while cleanly passing the anomalous `n = p` loophole test and
establishing an exact knife-edge `r`-bit vs `k`-cut sharpness dichotomy.

## Architecture

1. **Section 1 — Hybrid Circuit & Sequential Adaptive DAG Models (`HybridAlgBoolCircuit`,
   `MixedArithBoolDAG`, `MixedPolyBoolDAG`) and Exact `2^k`-Piecewise Collapse:**
   * Defines field-polymorphic rational expressions `RatExpr p` (with division `/`) and pure
     polynomial expressions `PolyExpr p` (with free `+`/`-` multiplicative depth `mulDepth`),
     embedding `RationalFloor.RatArithCircuit` and `AlgebraicFloor.ArithCircuit` at
     `p = Secp256k1.p`.
   * Defines `HybridAlgBoolCircuit p k` and `HybridPolyBoolCircuit p k` (`k` arbitrary Boolean
     cuts selecting among `2^k` bivariate rational/polynomial branches).
   * Defines true fan-out **Sequential / Adaptive Mixed Arithmetic–Boolean DAGs**
     `MixedArithBoolDAG p w k` and `MixedPolyBoolDAG p w k`, where `k` arbitrary adaptive Boolean
     MUX gates `pred : (Fin w → Option (ZMod p)) → Bool` (including bit-extraction, parity,
     threshold, and carry gates) can sit *anywhere* inside the DAG and depend on all earlier
     arithmetic wires.
   * Proves `hybrid_dag_collapses_to_2pow_k_regions`: every `k`-cut `MixedArithBoolDAG` compiles
     with **zero arithmetic-depth overhead** into a `HybridAlgBoolCircuit p k` of degree
     `≤ 2 ^ wireDepth`, and proves the Pigeonhole Surviving-Piece Theorem
     `exists_large_pure_rational_piece` (`Ω.card ≤ 2 ^ k * |S_{b*}|`).

2. **Section 2 — Unconditional `secp256k1` Suspension Bridge & `r`-Bit vs `k`-Cut Dichotomy:**
   * Wires Section 1 directly into `RationalHalfFloor.secp256k1_lange_winterhof_rat_bound`,
     proving `n - 1 ≤ 2^(2k + 1) * (12 * D + 2) + 2^k` for ALL `k : ℕ`, hence
     **`2^(251 - 2k) < D`** and **`252 - 2k ≤ depth`** for EVERY `k ≤ 125` (including concrete
     Bitcoin milestones at `k = 0, 1, 10, 32, 60, 100, 120, 124, 125`), plus the `1 / 2^a`
     approximate bridge (`2^(251 - 2(k + a)) < D` for `k + a ≤ 125`).
   * Wires directly into `RationalFloor.secp256k1_lange_winterhof_poly_bound` and
     `RationalHalfFloor` for division-free `MixedPolyBoolDAG` free-addition `mulDepth`.
   * **Single-Bit Honesty Check (`single_bit_one_cut_trivial_counterexample`):** proves that
     `k = 1` arbitrary Boolean cut collapses EVERY single-bit predicate (`LSB`, every `keyBit j`,
     every Goldreich–Levin `glBit r`) to `maxDeg = 0` and `arithDepth = 0`, in stark contrast to
     `k = 0` (`D > 2^252` / `D > 2^251`).
   * **Knife-Edge `r`-Bit Output vs `k`-Cut Dichotomy (`secp256k1_r_bit_vs_k_cut_dichotomy`):**
     for `m % 2^r`, `k = r` cuts give `D = 0`, whereas ANY `k < r` cuts (with `r + 2k ≤ 252`)
     force **`2^(252 - r - 2k) < D`** and **`253 - r - 2k ≤ depth`** (wired directly into
     `InnerProdAlgFloor.secp256k1_shift_flipUp_rat_bound`), demonstrated at `r = 2, 8, 32, 64`.

3. **Section 3 — General Prime-Order `j = 0` Sharp `6D + 2` Engine, `+1`-Bit `secp256k1` Upgrade,
   and All Five 384-Bit `secp384k1` Suspension Bridges:**
   * Formalizes the full general-`b` Lange–Winterhof rational-function obstruction over any prime
     field `𝔽_p` (`p ≥ 5`) and prime-order `j = 0` curve `y² = x³ + b` (`b ≠ 0`, `n` prime `> 3`,
     `n ≠ p`, `n < 2p`), using a purely algebraic 3-torsion proof of `j0PtX_ne_zero` and exact
     multiplicity-2 Riemann–Roch root counting (`6 * D + 2`), supporting both `n < p` (`M(M-1)`)
     and `p < n < 2p` (`M(M-3)`).
   * Upgrades `secp256k1` by **`+1` full bit** (`secp256k1_hybrid_sharp_deg_floor`,
     `secp256k1_hybrid_sharp_arith_depth_floor`, `secp256k1_hybrid_poly_sharp_mulDepth_floor`):
     **`2^(252 - 2k) < D`** and **`253 - 2k ≤ depth`** (and `mulDepth` for division-free DAGs)
     for EVERY `k ≤ 125`, sharpening `k = 124` to `21 ≤ D` (`5 ≤ depth`) and `k = 125` to `5 ≤ D`
     (`3 ≤ depth`).
   * Proves the unconditional **384-bit `secp384k1` Suspension Bridge** across ALL FIVE candidates
     in `Secp384k1CurveFloor.allSecp384k1Candidates` (`secp384k1_hybrid_rat_deg_floor`,
     `secp384k1_hybrid_arith_depth_floor`, `secp384k1_hybrid_milestones`): **`2^(380 - 2k) < D`**
     and **`381 - 2k ≤ depth`** for EVERY **`k ≤ 189`** (`21 ≤ D` at `k = 188`, `5 ≤ D` at
     `k = 189`).

4. **Section 4 — Passing Paul's Anomalous `n = p` Loophole Test & Smooth-Order Contrast:**
   * **Part A — Anomalous `n = p` Collapse (`anomalous_zero_cut_degree_one_collapse`):** constructs
     explicit **`k = 0`-cut, `maxDeg = 1`, `wireDepth = 1`** `MixedArithBoolDAG` and
     `HybridAlgBoolCircuit` witnesses (a single field division!) wired directly into `WeakCurveEdge`
     and `PadicTwoClockFloor`, feeding the post-isomorphism additive coordinate
     `anomCurve5Iso (x • anomG5)` (and more generally `φ (x • G)` or Smart's lifted quotient):
     - Universal additive group `(ZMod p, +)` for any prime `p` (`additive_dlog_linear_formula`),
     - Any anomalous group isomorphism `φ : A ≃+ ZMod p` (`anomalous_group_dlog_via_iso`),
     - Smart's `ℤ/p²ℤ` non-split one-clock lift `oneClockNonSplitExt hp` (`padic_two_clock_dichotomy`),
     - Concrete anomalous elliptic curve `WeakCurveEdge.anomCurve5` (`y² = x³ + 3x + 2` over `𝔽_5`,
       `#E(𝔽_5) = 5 = p`), evaluated at the post-isomorphism additive coordinate
       `anomCurve5Iso (x • anomG5)`.
   * **Part B — Smooth-Order Pohlig–Hellman Contrast (`smooth_order_few_cuts_contrast`):** on
     `WeakCurveEdge.smoothCurve5` (`y² = x³ + 7` over `𝔽_5`, `#E(𝔽_5) = 6 = 2 * 3`), explicitly
     constructs a **`k = 3`-cut, `maxDeg = 0`** `HybridAlgBoolCircuit 5 3` fed raw affine `(x, y)`
     coordinates, splitting into order-`2` (`1` cut) and order-`3` (`2` cuts) subgroups and
     recombining via `ZMod.chineseRemainder`.
   * **Master Dichotomy (`paul_loophole_test_master_dichotomy`):** unites the `secp256k1` &
     `secp384k1` exponential suspension bridges, the anomalous `n = p` `k = 0, deg = 1` collapse,
     the smooth-order Pohlig–Hellman CRT collapse, and the single-bit / `r`-bit sharpness law.
-/

@[expose] public section

set_option exponentiation.threshold 1024

namespace RhoFloor.AlgebraicBooleanBridgeFloor

open scoped Polynomial

/-! ## Section 1: Field-Polymorphic Expressions, Hybrid Circuits & Sequential Adaptive DAGs -/

/-! ### 1A. Polymorphic Rational (`+`, `-`, `*`, `/`) & Polynomial (`+`, `-`, `*`) Expressions -/

/-- Fan-in-2 rational arithmetic expression over `𝔽_p = ZMod p` with constants, variables `(X, Y)`,
and `+`, `-`, `*`, `/` gates. -/
inductive RatExpr (p : ℕ) : Type where
  | const (c : ZMod p) : RatExpr p
  | varX : RatExpr p
  | varY : RatExpr p
  | add (l r : RatExpr p) : RatExpr p
  | sub (l r : RatExpr p) : RatExpr p
  | mul (l r : RatExpr p) : RatExpr p
  | div (l r : RatExpr p) : RatExpr p

/-- Fan-in-2 algebraic depth of a `RatExpr p`. -/
def RatExpr.depth {p : ℕ} : RatExpr p → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .add l r => max l.depth r.depth + 1
  | .sub l r => max l.depth r.depth + 1
  | .mul l r => max l.depth r.depth + 1
  | .div l r => max l.depth r.depth + 1

/-- Exact semantics of `RatExpr p`, returning `none` if any division encounters `0`. -/
def RatExpr.evalOpt {p : ℕ} [Fact p.Prime] (x y : ZMod p) : RatExpr p → Option (ZMod p)
  | .const c => some c
  | .varX => some x
  | .varY => some y
  | .add l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => some (a + b)
      | _, _ => none
  | .sub l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => some (a - b)
      | _, _ => none
  | .mul l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => some (a * b)
      | _, _ => none
  | .div l r =>
      match l.evalOpt x y, r.evalOpt x y with
      | some a, some b => if b = 0 then none else some (a / b)
      | _, _ => none

/-- Strassen division elimination compiling any `RatExpr p` to `(num, den) ∈ 𝔽_p[X, Y]²`. -/
noncomputable def RatExpr.toRat {p : ℕ} :
    RatExpr p → MvPolynomial (Fin 2) (ZMod p) × MvPolynomial (Fin 2) (ZMod p)
  | .const c => (MvPolynomial.C c, 1)
  | .varX => (MvPolynomial.X 0, 1)
  | .varY => (MvPolynomial.X 1, 1)
  | .add l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * q₂ + p₂ * q₁, q₁ * q₂)
  | .sub l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * q₂ - p₂ * q₁, q₁ * q₂)
  | .mul l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * p₂, q₁ * q₂)
  | .div l r =>
      let (p₁, q₁) := l.toRat
      let (p₂, q₂) := r.toRat
      (p₁ * q₂, q₁ * p₂)

/-- Every depth-`d` `RatExpr p` compiles to `(num, den)` with `max deg(num) deg(den) ≤ 2 ^ d`. -/
theorem RatExpr.maxDegree_le_two_pow_depth {p : ℕ} (E : RatExpr p) :
    max E.toRat.1.totalDegree E.toRat.2.totalDegree ≤ 2 ^ E.depth := by
  induction E with
  | const c => simp [toRat, depth]
  | varX =>
    simp only [toRat, depth, pow_zero, MvPolynomial.totalDegree_one, max_le_iff]
    refine ⟨?_, Nat.zero_le 1⟩
    unfold MvPolynomial.X
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
  | varY =>
    simp only [toRat, depth, pow_zero, MvPolynomial.totalDegree_one, max_le_iff]
    refine ⟨?_, Nat.zero_le 1⟩
    unfold MvPolynomial.X
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
  | add l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | sub l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
    refine max_le ?_ ?_
    · refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
      · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | mul l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
    refine max_le ?_ ?_
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
  | div l r ihl ihr =>
    dsimp only [toRat, depth]
    have hl1 : l.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hl2 : l.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihl) (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr1 : r.toRat.1.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_left _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hr2 : r.toRat.2.totalDegree ≤ 2 ^ max l.depth r.depth :=
      le_trans (le_trans (le_max_right _ _) ihr) (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have h2pow : 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth =
        2 ^ (max l.depth r.depth + 1) := by rw [pow_succ']; ring
    refine max_le ?_ ?_
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
    · exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

/-- Correctness of Strassen division elimination for `RatExpr p`. -/
theorem RatExpr.evalOpt_eq_div {p : ℕ} [Fact p.Prime] (E : RatExpr p) (x y val : ZMod p)
    (h : E.evalOpt x y = some val) :
    MvPolynomial.eval ![x, y] E.toRat.2 ≠ 0 ∧
    MvPolynomial.eval ![x, y] E.toRat.1 / MvPolynomial.eval ![x, y] E.toRat.2 = val := by
  induction E generalizing val with
  | const c =>
    simp only [evalOpt, Option.some.injEq] at h
    subst h; simp [toRat]
  | varX =>
    simp only [evalOpt, Option.some.injEq] at h
    subst h; simp [toRat]
  | varY =>
    simp only [evalOpt, Option.some.injEq] at h
    subst h; simp [toRat]
  | add l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_add, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | sub l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_sub, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | mul l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    subst h
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hq2, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2]
  | div l r ihl ihr =>
    dsimp only [evalOpt] at h
    cases hl : l.evalOpt x y <;> cases hr : r.evalOpt x y <;> simp [hl, hr] at h
    rename_i a b
    rcases h with ⟨hb0, rfl⟩
    obtain ⟨hq1, hdiv1⟩ := ihl a hl
    obtain ⟨hq2, hdiv2⟩ := ihr b hr
    have hp2_ne : MvPolynomial.eval ![x, y] r.toRat.1 ≠ 0 := by
      intro hp0
      rw [hp0, zero_div] at hdiv2
      exact hb0 hdiv2.symm
    simp only [toRat, map_mul]
    refine ⟨mul_ne_zero hq1 hp2_ne, ?_⟩
    rw [← hdiv1, ← hdiv2]; field_simp [hq1, hq2, hp2_ne]

/-- Exact embedding of `RationalFloor.RatArithCircuit` into `RatExpr Secp256k1.p`. -/
def RatExpr.ofRatArithCircuit : RhoFloor.RationalFloor.RatArithCircuit → RatExpr Secp256k1.p
  | .const c => .const c
  | .varX => .varX
  | .varY => .varY
  | .add l r => .add (ofRatArithCircuit l) (ofRatArithCircuit r)
  | .sub l r => .sub (ofRatArithCircuit l) (ofRatArithCircuit r)
  | .mul l r => .mul (ofRatArithCircuit l) (ofRatArithCircuit r)
  | .div l r => .div (ofRatArithCircuit l) (ofRatArithCircuit r)

theorem RatExpr.ofRatArithCircuit_depth (C : RhoFloor.RationalFloor.RatArithCircuit) :
    (RatExpr.ofRatArithCircuit C).depth = C.depth := by
  induction C with
  | const _ | varX | varY => rfl
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr | div _ _ ihl ihr =>
    simp [ofRatArithCircuit, depth, RhoFloor.RationalFloor.RatArithCircuit.depth, ihl, ihr]

theorem RatExpr.ofRatArithCircuit_evalOpt (C : RhoFloor.RationalFloor.RatArithCircuit)
    (x y : ZMod Secp256k1.p) :
    (RatExpr.ofRatArithCircuit C).evalOpt x y = C.evalOpt x y := by
  induction C with
  | const _ | varX | varY => rfl
  | add l r ihl ihr =>
    dsimp only [ofRatArithCircuit, evalOpt, RhoFloor.RationalFloor.RatArithCircuit.evalOpt]
    rw [ihl, ihr]
    cases l.evalOpt x y <;> cases r.evalOpt x y <;> rfl
  | sub l r ihl ihr =>
    dsimp only [ofRatArithCircuit, evalOpt, RhoFloor.RationalFloor.RatArithCircuit.evalOpt]
    rw [ihl, ihr]
    cases l.evalOpt x y <;> cases r.evalOpt x y <;> rfl
  | mul l r ihl ihr =>
    dsimp only [ofRatArithCircuit, evalOpt, RhoFloor.RationalFloor.RatArithCircuit.evalOpt]
    rw [ihl, ihr]
    cases l.evalOpt x y <;> cases r.evalOpt x y <;> rfl
  | div l r ihl ihr =>
    dsimp only [ofRatArithCircuit, evalOpt, RhoFloor.RationalFloor.RatArithCircuit.evalOpt]
    rw [ihl, ihr]
    cases l.evalOpt x y <;> cases r.evalOpt x y <;> rfl

/-- Division-free arithmetic expression over `𝔽_p = ZMod p` (`+`, `-`, `*`, constants). -/
inductive PolyExpr (p : ℕ) : Type where
  | const (c : ZMod p) : PolyExpr p
  | varX : PolyExpr p
  | varY : PolyExpr p
  | add (l r : PolyExpr p) : PolyExpr p
  | sub (l r : PolyExpr p) : PolyExpr p
  | mul (l r : PolyExpr p) : PolyExpr p

/-- Free-addition multiplicative depth (`+` and `-` cost `0`; only `*` increments depth). -/
def PolyExpr.mulDepth {p : ℕ} : PolyExpr p → ℕ
  | .const _ => 0
  | .varX => 0
  | .varY => 0
  | .add l r => max l.mulDepth r.mulDepth
  | .sub l r => max l.mulDepth r.mulDepth
  | .mul l r => max l.mulDepth r.mulDepth + 1

/-- Direct field evaluation of a `PolyExpr p`. -/
def PolyExpr.eval {p : ℕ} (x y : ZMod p) : PolyExpr p → ZMod p
  | .const c => c
  | .varX => x
  | .varY => y
  | .add l r => l.eval x y + r.eval x y
  | .sub l r => l.eval x y - r.eval x y
  | .mul l r => l.eval x y * r.eval x y

/-- Formal polynomial in `𝔽_p[X, Y]` computed by a `PolyExpr p`. -/
noncomputable def PolyExpr.toPoly {p : ℕ} : PolyExpr p → MvPolynomial (Fin 2) (ZMod p)
  | .const c => MvPolynomial.C c
  | .varX => MvPolynomial.X 0
  | .varY => MvPolynomial.X 1
  | .add l r => l.toPoly + r.toPoly
  | .sub l r => l.toPoly - r.toPoly
  | .mul l r => l.toPoly * r.toPoly

theorem PolyExpr.eval_eq_toPoly {p : ℕ} (E : PolyExpr p) (x y : ZMod p) :
    E.eval x y = MvPolynomial.eval ![x, y] E.toPoly := by
  induction E with
  | const c => simp [eval, toPoly]
  | varX => simp [eval, toPoly]
  | varY => simp [eval, toPoly]
  | add l r ihl ihr => simp [eval, toPoly, ihl, ihr]
  | sub l r ihl ihr => simp [eval, toPoly, ihl, ihr]
  | mul l r ihl ihr => simp [eval, toPoly, ihl, ihr]

theorem PolyExpr.totalDegree_le_two_pow_mulDepth {p : ℕ} (E : PolyExpr p) :
    E.toPoly.totalDegree ≤ 2 ^ E.mulDepth := by
  induction E with
  | const c => simp [toPoly, mulDepth]
  | varX =>
    simp only [toPoly, mulDepth, pow_zero]
    unfold MvPolynomial.X
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
  | varY =>
    simp only [toPoly, mulDepth, pow_zero]
    unfold MvPolynomial.X
    exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
  | add l r ihl ihr =>
    dsimp only [toPoly, mulDepth]
    have hl : l.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : r.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hl hr)
  | sub l r ihl ihr =>
    dsimp only [toPoly, mulDepth]
    have hl : l.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : r.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    exact le_trans (MvPolynomial.totalDegree_sub _ _) (max_le hl hr)
  | mul l r ihl ihr =>
    dsimp only [toPoly, mulDepth]
    have hl : l.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
      le_trans ihl (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hr : r.toPoly.totalDegree ≤ 2 ^ max l.mulDepth r.mulDepth :=
      le_trans ihr (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    calc (l.toPoly * r.toPoly).totalDegree
        ≤ l.toPoly.totalDegree + r.toPoly.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 2 ^ max l.mulDepth r.mulDepth + 2 ^ max l.mulDepth r.mulDepth := Nat.add_le_add hl hr
      _ = 2 ^ (max l.mulDepth r.mulDepth + 1) := by rw [pow_succ']; ring

/-- Exact embedding of `AlgebraicFloor.ArithCircuit` into `PolyExpr Secp256k1.p`. -/
def PolyExpr.ofArithCircuit : RhoFloor.AlgebraicFloor.ArithCircuit → PolyExpr Secp256k1.p
  | .const c => .const c
  | .varX => .varX
  | .varY => .varY
  | .add l r => .add (ofArithCircuit l) (ofArithCircuit r)
  | .sub l r => .sub (ofArithCircuit l) (ofArithCircuit r)
  | .mul l r => .mul (ofArithCircuit l) (ofArithCircuit r)

theorem PolyExpr.ofArithCircuit_mulDepth (C : RhoFloor.AlgebraicFloor.ArithCircuit) :
    (PolyExpr.ofArithCircuit C).mulDepth = C.mulDepth := by
  induction C with
  | const _ | varX | varY => rfl
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr =>
    simp [ofArithCircuit, mulDepth, RhoFloor.AlgebraicFloor.ArithCircuit.mulDepth, ihl, ihr]

theorem PolyExpr.ofArithCircuit_eval (C : RhoFloor.AlgebraicFloor.ArithCircuit)
    (x y : ZMod Secp256k1.p) :
    (PolyExpr.ofArithCircuit C).eval x y = C.eval x y := by
  induction C with
  | const _ | varX | varY => rfl
  | add _ _ ihl ihr | sub _ _ ihl ihr | mul _ _ ihl ihr =>
    simp [ofArithCircuit, eval, RhoFloor.AlgebraicFloor.ArithCircuit.eval, ihl, ihr]

/-! ### 1B. Piecewise "Rubber Sheet + `k` Scissor Cuts" Hybrid Circuit Models -/

/-- **The Hybrid Algebraic–Boolean ("Rubber Sheet + `k` Scissor Cuts") Circuit Model:**
Combines `k` **completely unrestricted** Boolean cut predicates on `(x, y) ∈ 𝔽_p × 𝔽_p`
(bit-extractions, carries, parity, threshold comparisons, arbitrary `B_2` Boolean subcircuits, or
even uncomputable Boolean oracles) with `2^k` finite-field rational branches `num b / den b`. -/
structure HybridAlgBoolCircuit (p k : ℕ) where
  /-- The `k` unrestricted Boolean scissor-cut predicates on `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
  cuts : Fin k → (ZMod p × ZMod p → Bool)
  /-- Rational numerator polynomial for each Boolean cut signature `b : Fin k → Bool`. -/
  num : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)
  /-- Rational denominator polynomial for each Boolean cut signature `b : Fin k → Bool`. -/
  den : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)

namespace HybridAlgBoolCircuit

/-- The `k`-bit Boolean cut signature of an affine input `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
def signature {p k : ℕ} (H : HybridAlgBoolCircuit p k) (x y : ZMod p) : Fin k → Bool :=
  fun i => H.cuts i (x, y)

/-- Maximum bivariate total degree across all `2^k` rational branches `(num b, den b)`. -/
noncomputable def maxDeg {p k : ℕ} (H : HybridAlgBoolCircuit p k) : ℕ :=
  Finset.univ.sup fun b : Fin k → Bool => max (H.num b).totalDegree (H.den b).totalDegree

theorem branch_maxDeg_le {p k : ℕ} (H : HybridAlgBoolCircuit p k) (b : Fin k → Bool) :
    max (H.num b).totalDegree (H.den b).totalDegree ≤ H.maxDeg :=
  Finset.le_sup (f := fun b : Fin k → Bool => max (H.num b).totalDegree (H.den b).totalDegree)
    (Finset.mem_univ b)

theorem maxDeg_le_iff {p k : ℕ} (H : HybridAlgBoolCircuit p k) (D : ℕ) :
    H.maxDeg ≤ D ↔ ∀ b : Fin k → Bool, max (H.num b).totalDegree (H.den b).totalDegree ≤ D := by
  simp [maxDeg]

/-- Exact evaluation of a `HybridAlgBoolCircuit p k` on `(x, y)`, returning `none` if the
selected branch's denominator vanishes at `(x, y)`. -/
noncomputable def evalOpt {p k : ℕ} [Fact p.Prime]
    (H : HybridAlgBoolCircuit p k) (x y : ZMod p) : Option (ZMod p) :=
  let b := H.signature x y
  let q := MvPolynomial.eval ![x, y] (H.den b)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (H.num b) / q)

theorem evalOpt_eq_some_iff {p k : ℕ} [Fact p.Prime]
    (H : HybridAlgBoolCircuit p k) (x y val : ZMod p) :
    H.evalOpt x y = some val ↔
      MvPolynomial.eval ![x, y] (H.den (H.signature x y)) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (H.num (H.signature x y)) /
        MvPolynomial.eval ![x, y] (H.den (H.signature x y)) = val := by
  unfold evalOpt
  dsimp only
  split_ifs with hq
  · simp [hq]
  · simp [hq]

end HybridAlgBoolCircuit

/-- **Division-Free Pure-Polynomial + `k` Scissor Cuts Hybrid Model:**
Combines `k` unrestricted Boolean scissor cuts with `2^k` bivariate polynomial branches
(`+`, `-`, `*` only, no field divisions). -/
structure HybridPolyBoolCircuit (p k : ℕ) where
  cuts : Fin k → (ZMod p × ZMod p → Bool)
  branch : (Fin k → Bool) → MvPolynomial (Fin 2) (ZMod p)

namespace HybridPolyBoolCircuit

def signature {p k : ℕ} (H : HybridPolyBoolCircuit p k) (x y : ZMod p) : Fin k → Bool :=
  fun i => H.cuts i (x, y)

noncomputable def maxDeg {p k : ℕ} (H : HybridPolyBoolCircuit p k) : ℕ :=
  Finset.univ.sup fun b : Fin k → Bool => (H.branch b).totalDegree

theorem branch_totalDegree_le {p k : ℕ} (H : HybridPolyBoolCircuit p k) (b : Fin k → Bool) :
    (H.branch b).totalDegree ≤ H.maxDeg :=
  Finset.le_sup (f := fun b : Fin k → Bool => (H.branch b).totalDegree) (Finset.mem_univ b)

theorem maxDeg_le_iff {p k : ℕ} (H : HybridPolyBoolCircuit p k) (D : ℕ) :
    H.maxDeg ≤ D ↔ ∀ b : Fin k → Bool, (H.branch b).totalDegree ≤ D := by
  simp [maxDeg]

noncomputable def eval {p k : ℕ} (H : HybridPolyBoolCircuit p k) (x y : ZMod p) : ZMod p :=
  MvPolynomial.eval ![x, y] (H.branch (H.signature x y))

/-- Embed any pure-polynomial hybrid circuit into `HybridAlgBoolCircuit p k` with denominator `1`. -/
noncomputable def toHybridRat {p k : ℕ} (H : HybridPolyBoolCircuit p k) :
    HybridAlgBoolCircuit p k where
  cuts := H.cuts
  num := H.branch
  den := fun _ => 1

theorem toHybridRat_maxDeg {p k : ℕ} (H : HybridPolyBoolCircuit p k) :
    H.toHybridRat.maxDeg = H.maxDeg := by
  unfold HybridAlgBoolCircuit.maxDeg maxDeg toHybridRat
  congr 1
  funext b
  simp

theorem toHybridRat_evalOpt {p k : ℕ} [Fact p.Prime] (H : HybridPolyBoolCircuit p k)
    (x y : ZMod p) :
    H.toHybridRat.evalOpt x y = some (H.eval x y) := by
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  have hsig : H.toHybridRat.signature x y = H.signature x y := rfl
  rw [hsig]
  simp [toHybridRat, eval]

end HybridPolyBoolCircuit

/-! ### 1C. Sequential / Adaptive Mixed Arithmetic–Boolean DAGs & Exact `2^k`-Piece Collapse -/

/-- A single gate in a sequential / adaptive mixed arithmetic–Boolean DAG with `w` existing wires.
The Boolean index `isCut` tracks whether the gate is a pure finite-field gate (`false`) or an
arbitrary adaptive Boolean MUX / scissor-cut gate (`true`) that may inspect **all `w` earlier
wires** via an arbitrary predicate `pred : (Fin w → Option (ZMod p)) → Bool` (covering bit
extractions, parity, threshold comparisons, carries, arbitrary `B_2` Boolean subcircuits, or even
uncomputable Boolean oracles). -/
inductive MixedGate (p w : ℕ) : Bool → Type where
  | const (c : ZMod p) : MixedGate p w false
  | add (i j : Fin w) : MixedGate p w false
  | sub (i j : Fin w) : MixedGate p w false
  | mul (i j : Fin w) : MixedGate p w false
  | div (i j : Fin w) : MixedGate p w false
  | mux (pred : (Fin w → Option (ZMod p)) → Bool) (thenW elseW : Fin w) : MixedGate p w true

namespace MixedGate

/-- Bit-extraction scissor-cut MUX gate: tests bit `bitIdx` of wire `condW`. -/
def bitCut {p w : ℕ} (condW thenW elseW : Fin w) (bitIdx : ℕ) : MixedGate p w true :=
  .mux (fun env => match env condW with | some v => v.val.testBit bitIdx | none => false)
    thenW elseW

/-- Parity scissor-cut MUX gate: tests `v.val % 2 = 1` on wire `condW`. -/
def parityCut {p w : ℕ} (condW thenW elseW : Fin w) : MixedGate p w true :=
  .mux (fun env => match env condW with | some v => decide (v.val % 2 = 1) | none => false)
    thenW elseW

/-- Threshold comparison scissor-cut MUX gate: tests `v.val ≥ θ` on wire `condW`. -/
def thresholdCut {p w : ℕ} (condW thenW elseW : Fin w) (θ : ℕ) : MixedGate p w true :=
  .mux (fun env => match env condW with | some v => decide (θ ≤ v.val) | none => false)
    thenW elseW

/-- Modular addition carry-flag scissor-cut MUX gate: tests `a.val + b.val ≥ p` on wires `i, j`. -/
def carryCut {p w : ℕ} (i j thenW elseW : Fin w) : MixedGate p w true :=
  .mux (fun env =>
    match env i, env j with
    | some a, some b => decide (p ≤ a.val + b.val)
    | _, _ => false) thenW elseW

/-- Exact semantics of a `MixedGate`. -/
def eval {p w : ℕ} [Fact p.Prime] {isCut : Bool}
    (env : Fin w → Option (ZMod p)) : MixedGate p w isCut → Option (ZMod p)
  | .const c => some c
  | .add i j =>
      match env i, env j with
      | some a, some b => some (a + b)
      | _, _ => none
  | .sub i j =>
      match env i, env j with
      | some a, some b => some (a - b)
      | _, _ => none
  | .mul i j =>
      match env i, env j with
      | some a, some b => some (a * b)
      | _, _ => none
  | .div i j =>
      match env i, env j with
      | some a, some b => if b = 0 then none else some (a / b)
      | _, _ => none
  | .mux pred thenW elseW =>
      if pred env then env thenW else env elseW

/-- Arithmetic depth contribution of a `MixedGate`: field gates increment depth by `1`, while
Boolean MUX scissor-cut gates add **zero** arithmetic depth (`max (d thenW) (d elseW)`). -/
def depth {p w : ℕ} {isCut : Bool} (d : Fin w → ℕ) : MixedGate p w isCut → ℕ
  | .const _ => 0
  | .add i j => max (d i) (d j) + 1
  | .sub i j => max (d i) (d j) + 1
  | .mul i j => max (d i) (d j) + 1
  | .div i j => max (d i) (d j) + 1
  | .mux _ thenW elseW => max (d thenW) (d elseW)

/-- Compile a pure arithmetic gate (`isCut = false`) against previously compiled `RatExpr p` wires. -/
def compileArith {p w : ℕ} (wires : Fin w → RatExpr p) : MixedGate p w false → RatExpr p
  | .const c => .const c
  | .add i j => .add (wires i) (wires j)
  | .sub i j => .sub (wires i) (wires j)
  | .mul i j => .mul (wires i) (wires j)
  | .div i j => .div (wires i) (wires j)

end MixedGate

/-- **Sequential / Adaptive Mixed Arithmetic–Boolean DAG (`MixedArithBoolDAG p w k`):**
A fan-out DAG over `𝔽_p = ZMod p` starting from input wires `0 = X`, `1 = Y` (`w = 2, k = 0`),
with arbitrary sequences of finite-field gates (`+`, `-`, `*`, `/`, constants) interleaved with
`k` arbitrary adaptive Boolean MUX / scissor-cut gates at *any* intermediate layer. -/
inductive MixedArithBoolDAG (p : ℕ) : (w : ℕ) → (k : ℕ) → Type where
  | inputs : MixedArithBoolDAG p 2 0
  | arith {w k : ℕ} (prev : MixedArithBoolDAG p w k) (g : MixedGate p w false) :
      MixedArithBoolDAG p (w + 1) k
  | cut {w k : ℕ} (prev : MixedArithBoolDAG p w k) (g : MixedGate p w true) :
      MixedArithBoolDAG p (w + 1) (k + 1)

namespace MixedArithBoolDAG

/-- Evaluate all `w` wires of a `MixedArithBoolDAG` on `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
def evalWires {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ}, MixedArithBoolDAG p w k → ZMod p → ZMod p → (Fin w → Option (ZMod p))
  | _, _, .inputs, x, y => ![some x, some y]
  | _, _, .arith prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env
  | _, _, .cut prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env

/-- Record the actual Boolean outcomes taken by all `k` adaptive MUX gates during execution on
`(x, y) ∈ 𝔽_p × 𝔽_p`. -/
def actualSig {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ}, MixedArithBoolDAG p w k → ZMod p → ZMod p → (Fin k → Bool)
  | _, _, .inputs, _, _ => Fin.elim0
  | _, _, .arith prev _, x, y => prev.actualSig x y
  | _, _, .cut prev (.mux pred _ _), x, y =>
      Fin.lastCases (pred (prev.evalWires x y)) (prev.actualSig x y)

/-- Arithmetic depth of every wire in a `MixedArithBoolDAG` (MUX cuts contribute `0` depth). -/
def wireDepth {p : ℕ} : ∀ {w k : ℕ}, MixedArithBoolDAG p w k → (Fin w → ℕ)
  | _, _, .inputs => ![0, 0]
  | _, _, .arith prev g => Fin.lastCases (g.depth prev.wireDepth) prev.wireDepth
  | _, _, .cut prev g => Fin.lastCases (g.depth prev.wireDepth) prev.wireDepth

/-- Statically specialize every wire of a `MixedArithBoolDAG` for a fixed Boolean cut vector
`b : Fin k → Bool` into a pure division-only `RatExpr p` with **zero** Boolean gates! -/
def compileWires {p : ℕ} :
    ∀ {w k : ℕ}, MixedArithBoolDAG p w k → (Fin k → Bool) → (Fin w → RatExpr p)
  | _, _, .inputs, _ => ![.varX, .varY]
  | _, _, .arith prev g, b =>
      let ws := prev.compileWires b
      Fin.lastCases (g.compileArith ws) ws
  | _, _, .cut prev (.mux _ thenW elseW), b =>
      let bPrev : Fin _ → Bool := fun i => b i.castSucc
      let ws := prev.compileWires bPrev
      Fin.lastCases (if b (Fin.last _) then ws thenW else ws elseW) ws

/-- **Exact Adaptive-DAG Compilation Theorem (`evalWires_eq_compileWires`):**
On EVERY input `(x, y) ∈ 𝔽_p × 𝔽_p`, EVERY wire `i : Fin w` of a `k`-cut `MixedArithBoolDAG`
evaluates **identically** to the pure rational expression `D.compileWires (D.actualSig x y) i`. -/
theorem evalWires_eq_compileWires {p : ℕ} [Fact p.Prime] :
    ∀ {w k : ℕ} (D : MixedArithBoolDAG p w k) (x y : ZMod p) (i : Fin w),
      (D.compileWires (D.actualSig x y) i).evalOpt x y = D.evalWires x y i
  | _, _, .inputs, x, y, i => by
    fin_cases i <;> rfl
  | _, _, .arith prev g, x, y, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, actualSig, evalWires, Fin.lastCases_last]
      cases g with
      | const c => rfl
      | add a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | sub a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | mul a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | div a b =>
        simp [MixedGate.compileArith, RatExpr.evalOpt, MixedGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
    · intro j
      simp only [compileWires, actualSig, evalWires, Fin.lastCases_castSucc]
      exact evalWires_eq_compileWires prev x y j
  | _, _, .cut prev (.mux pred thenW elseW), x, y, i => by
    have hpre : (fun j => (prev.cut (.mux pred thenW elseW)).actualSig x y j.castSucc) =
        prev.actualSig x y := by
      funext j
      simp [actualSig]
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, evalWires, Fin.lastCases_last, hpre]
      have hlast : (prev.cut (.mux pred thenW elseW)).actualSig x y (Fin.last _) =
          pred (prev.evalWires x y) := by simp [actualSig]
      rw [hlast]
      dsimp only [MixedGate.eval]
      split_ifs
      · exact evalWires_eq_compileWires prev x y thenW
      · exact evalWires_eq_compileWires prev x y elseW
    · intro j
      simp only [compileWires, evalWires, Fin.lastCases_castSucc, hpre]
      exact evalWires_eq_compileWires prev x y j

/-- **Zero-Overhead Depth Preservation (`compileWires_depth_le`):**
For EVERY Boolean branch `b : Fin k → Bool` and EVERY wire `i : Fin w`, the compiled pure-rational
expression `D.compileWires b i` has arithmetic depth `≤ D.wireDepth i`. -/
theorem compileWires_depth_le {p : ℕ} :
    ∀ {w k : ℕ} (D : MixedArithBoolDAG p w k) (b : Fin k → Bool) (i : Fin w),
      (D.compileWires b i).depth ≤ D.wireDepth i
  | _, _, .inputs, _, i => by
    fin_cases i <;> simp [compileWires, wireDepth, RatExpr.depth]
  | _, _, .arith prev g, b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last]
      cases g with
      | const c => simp [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
      | add l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev b l
        have hr := compileWires_depth_le prev b r
        omega
      | sub l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev b l
        have hr := compileWires_depth_le prev b r
        omega
      | mul l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev b l
        have hr := compileWires_depth_le prev b r
        omega
      | div l r =>
        dsimp only [MixedGate.compileArith, RatExpr.depth, MixedGate.depth]
        have hl := compileWires_depth_le prev b l
        have hr := compileWires_depth_le prev b r
        omega
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev b j
  | _, _, .cut prev (.mux pred thenW elseW), b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireDepth, Fin.lastCases_last, MixedGate.depth]
      split_ifs
      · exact le_trans (compileWires_depth_le prev _ thenW) (le_max_left _ _)
      · exact le_trans (compileWires_depth_le prev _ elseW) (le_max_right _ _)
    · intro j
      simp only [compileWires, wireDepth, Fin.lastCases_castSucc]
      exact compileWires_depth_le prev _ j

/-- Compile any output wire `out : Fin w` of a `k`-cut `MixedArithBoolDAG` into an equivalent
`HybridAlgBoolCircuit p k` with `2^k` pure rational branches! -/
noncomputable def toHybrid {p w k : ℕ} [Fact p.Prime]
    (D : MixedArithBoolDAG p w k) (out : Fin w) : HybridAlgBoolCircuit p k where
  cuts := fun j xy => D.actualSig xy.1 xy.2 j
  num := fun b => (D.compileWires b out).toRat.1
  den := fun b => (D.compileWires b out).toRat.2

/-- **Exact `k`-Cut Piecewise Collapse Lemma (`hybrid_dag_collapses_to_2pow_k_regions`):**
Every sequential/adaptive `MixedArithBoolDAG p w k` with `k` arbitrary Boolean MUX / bit-extraction
gates collapses into `D.toHybrid out : HybridAlgBoolCircuit p k` with:
1. Degree bound `(D.toHybrid out).maxDeg ≤ 2 ^ (D.wireDepth out)`, AND
2. Exact pointwise agreement: whenever `D.evalWires x y out = some val`,
   `(D.toHybrid out).evalOpt x y = some val`. -/
theorem hybrid_dag_collapses_to_2pow_k_regions {p w k : ℕ} [Fact p.Prime]
    (D : MixedArithBoolDAG p w k) (out : Fin w) :
    (D.toHybrid out).maxDeg ≤ 2 ^ (D.wireDepth out) ∧
    ∀ x y val : ZMod p, D.evalWires x y out = some val →
      (D.toHybrid out).evalOpt x y = some val := by
  constructor
  · rw [HybridAlgBoolCircuit.maxDeg_le_iff]
    intro b
    exact le_trans (D.compileWires b out).maxDegree_le_two_pow_depth
      (Nat.pow_le_pow_right (by decide) (D.compileWires_depth_le b out))
  · intro x y val hval
    have hcomp : (D.compileWires (D.actualSig x y) out).evalOpt x y = some val :=
      (D.evalWires_eq_compileWires x y out).trans hval
    have hdiv := (D.compileWires (D.actualSig x y) out).evalOpt_eq_div x y val hcomp
    rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
    exact hdiv

end MixedArithBoolDAG

/-! ### 1D. Division-Free Mixed Polynomial–Boolean DAG (`MixedPolyBoolDAG`) with Free `+`/`-` -/

/-- A gate in a division-free mixed polynomial–Boolean DAG (`+`, `-`, `*`, constants, plus
arbitrary adaptive Boolean MUX scissor cuts). -/
inductive MixedPolyGate (p w : ℕ) : Bool → Type where
  | const (c : ZMod p) : MixedPolyGate p w false
  | add (i j : Fin w) : MixedPolyGate p w false
  | sub (i j : Fin w) : MixedPolyGate p w false
  | mul (i j : Fin w) : MixedPolyGate p w false
  | mux (pred : (Fin w → ZMod p) → Bool) (thenW elseW : Fin w) : MixedPolyGate p w true

namespace MixedPolyGate

def eval {p w : ℕ} {isCut : Bool} (env : Fin w → ZMod p) : MixedPolyGate p w isCut → ZMod p
  | .const c => c
  | .add i j => env i + env j
  | .sub i j => env i - env j
  | .mul i j => env i * env j
  | .mux pred thenW elseW => if pred env then env thenW else env elseW

/-- Free-addition multiplicative depth contribution (`+`, `-`, `const`, `mux` add `0`; only `*`
adds `1`). -/
def mulDepth {p w : ℕ} {isCut : Bool} (d : Fin w → ℕ) : MixedPolyGate p w isCut → ℕ
  | .const _ => 0
  | .add i j => max (d i) (d j)
  | .sub i j => max (d i) (d j)
  | .mul i j => max (d i) (d j) + 1
  | .mux _ thenW elseW => max (d thenW) (d elseW)

def compilePoly {p w : ℕ} (wires : Fin w → PolyExpr p) : MixedPolyGate p w false → PolyExpr p
  | .const c => .const c
  | .add i j => .add (wires i) (wires j)
  | .sub i j => .sub (wires i) (wires j)
  | .mul i j => .mul (wires i) (wires j)

end MixedPolyGate

/-- Sequential / adaptive division-free polynomial–Boolean DAG with `k` arbitrary Boolean MUX cuts. -/
inductive MixedPolyBoolDAG (p : ℕ) : (w : ℕ) → (k : ℕ) → Type where
  | inputs : MixedPolyBoolDAG p 2 0
  | poly {w k : ℕ} (prev : MixedPolyBoolDAG p w k) (g : MixedPolyGate p w false) :
      MixedPolyBoolDAG p (w + 1) k
  | cut {w k : ℕ} (prev : MixedPolyBoolDAG p w k) (g : MixedPolyGate p w true) :
      MixedPolyBoolDAG p (w + 1) (k + 1)

namespace MixedPolyBoolDAG

def evalWires {p : ℕ} :
    ∀ {w k : ℕ}, MixedPolyBoolDAG p w k → ZMod p → ZMod p → (Fin w → ZMod p)
  | _, _, .inputs, x, y => ![x, y]
  | _, _, .poly prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env
  | _, _, .cut prev g, x, y =>
      let env := prev.evalWires x y
      Fin.lastCases (g.eval env) env

def actualSig {p : ℕ} :
    ∀ {w k : ℕ}, MixedPolyBoolDAG p w k → ZMod p → ZMod p → (Fin k → Bool)
  | _, _, .inputs, _, _ => Fin.elim0
  | _, _, .poly prev _, x, y => prev.actualSig x y
  | _, _, .cut prev (.mux pred _ _), x, y =>
      Fin.lastCases (pred (prev.evalWires x y)) (prev.actualSig x y)

def wireMulDepth {p : ℕ} : ∀ {w k : ℕ}, MixedPolyBoolDAG p w k → (Fin w → ℕ)
  | _, _, .inputs => ![0, 0]
  | _, _, .poly prev g => Fin.lastCases (g.mulDepth prev.wireMulDepth) prev.wireMulDepth
  | _, _, .cut prev g => Fin.lastCases (g.mulDepth prev.wireMulDepth) prev.wireMulDepth

def compileWires {p : ℕ} :
    ∀ {w k : ℕ}, MixedPolyBoolDAG p w k → (Fin k → Bool) → (Fin w → PolyExpr p)
  | _, _, .inputs, _ => ![.varX, .varY]
  | _, _, .poly prev g, b =>
      let ws := prev.compileWires b
      Fin.lastCases (g.compilePoly ws) ws
  | _, _, .cut prev (.mux _ thenW elseW), b =>
      let bPrev : Fin _ → Bool := fun i => b i.castSucc
      let ws := prev.compileWires bPrev
      Fin.lastCases (if b (Fin.last _) then ws thenW else ws elseW) ws

theorem evalWires_eq_compileWires {p : ℕ} :
    ∀ {w k : ℕ} (D : MixedPolyBoolDAG p w k) (x y : ZMod p) (i : Fin w),
      (D.compileWires (D.actualSig x y) i).eval x y = D.evalWires x y i
  | _, _, .inputs, x, y, i => by fin_cases i <;> rfl
  | _, _, .poly prev g, x, y, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, actualSig, evalWires, Fin.lastCases_last]
      cases g with
      | const c => rfl
      | add a b =>
        simp [MixedPolyGate.compilePoly, PolyExpr.eval, MixedPolyGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | sub a b =>
        simp [MixedPolyGate.compilePoly, PolyExpr.eval, MixedPolyGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
      | mul a b =>
        simp [MixedPolyGate.compilePoly, PolyExpr.eval, MixedPolyGate.eval,
          evalWires_eq_compileWires prev x y a, evalWires_eq_compileWires prev x y b]
    · intro j
      simp only [compileWires, actualSig, evalWires, Fin.lastCases_castSucc]
      exact evalWires_eq_compileWires prev x y j
  | _, _, .cut prev (.mux pred thenW elseW), x, y, i => by
    have hpre : (fun j => (prev.cut (.mux pred thenW elseW)).actualSig x y j.castSucc) =
        prev.actualSig x y := by
      funext j; simp [actualSig]
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, evalWires, Fin.lastCases_last, hpre]
      have hlast : (prev.cut (.mux pred thenW elseW)).actualSig x y (Fin.last _) =
          pred (prev.evalWires x y) := by simp [actualSig]
      rw [hlast]
      dsimp only [MixedPolyGate.eval]
      split_ifs
      · exact evalWires_eq_compileWires prev x y thenW
      · exact evalWires_eq_compileWires prev x y elseW
    · intro j
      simp only [compileWires, evalWires, Fin.lastCases_castSucc, hpre]
      exact evalWires_eq_compileWires prev x y j

theorem compileWires_mulDepth_le {p : ℕ} :
    ∀ {w k : ℕ} (D : MixedPolyBoolDAG p w k) (b : Fin k → Bool) (i : Fin w),
      (D.compileWires b i).mulDepth ≤ D.wireMulDepth i
  | _, _, .inputs, _, i => by fin_cases i <;> simp [compileWires, wireMulDepth, PolyExpr.mulDepth]
  | _, _, .poly prev g, b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireMulDepth, Fin.lastCases_last]
      cases g with
      | const c => simp [MixedPolyGate.compilePoly, PolyExpr.mulDepth, MixedPolyGate.mulDepth]
      | add l r =>
        dsimp only [MixedPolyGate.compilePoly, PolyExpr.mulDepth, MixedPolyGate.mulDepth]
        have hl := compileWires_mulDepth_le prev b l
        have hr := compileWires_mulDepth_le prev b r
        omega
      | sub l r =>
        dsimp only [MixedPolyGate.compilePoly, PolyExpr.mulDepth, MixedPolyGate.mulDepth]
        have hl := compileWires_mulDepth_le prev b l
        have hr := compileWires_mulDepth_le prev b r
        omega
      | mul l r =>
        dsimp only [MixedPolyGate.compilePoly, PolyExpr.mulDepth, MixedPolyGate.mulDepth]
        have hl := compileWires_mulDepth_le prev b l
        have hr := compileWires_mulDepth_le prev b r
        omega
    · intro j
      simp only [compileWires, wireMulDepth, Fin.lastCases_castSucc]
      exact compileWires_mulDepth_le prev b j
  | _, _, .cut prev (.mux pred thenW elseW), b, i => by
    refine Fin.lastCases ?_ ?_ i
    · simp only [compileWires, wireMulDepth, Fin.lastCases_last, MixedPolyGate.mulDepth]
      split_ifs
      · exact le_trans (compileWires_mulDepth_le prev _ thenW) (le_max_left _ _)
      · exact le_trans (compileWires_mulDepth_le prev _ elseW) (le_max_right _ _)
    · intro j
      simp only [compileWires, wireMulDepth, Fin.lastCases_castSucc]
      exact compileWires_mulDepth_le prev _ j

noncomputable def toHybridPoly {p w k : ℕ}
    (D : MixedPolyBoolDAG p w k) (out : Fin w) : HybridPolyBoolCircuit p k where
  cuts := fun j xy => D.actualSig xy.1 xy.2 j
  branch := fun b => (D.compileWires b out).toPoly

theorem poly_dag_collapses_to_2pow_k_regions {p w k : ℕ}
    (D : MixedPolyBoolDAG p w k) (out : Fin w) :
    (D.toHybridPoly out).maxDeg ≤ 2 ^ (D.wireMulDepth out) ∧
    ∀ x y : ZMod p, (D.toHybridPoly out).eval x y = D.evalWires x y out := by
  constructor
  · rw [HybridPolyBoolCircuit.maxDeg_le_iff]
    intro b
    exact le_trans (D.compileWires b out).totalDegree_le_two_pow_mulDepth
      (Nat.pow_le_pow_right (by decide) (D.compileWires_mulDepth_le b out))
  · intro x y
    unfold HybridPolyBoolCircuit.eval toHybridPoly HybridPolyBoolCircuit.signature
    dsimp only
    rw [← PolyExpr.eval_eq_toPoly]
    exact D.evalWires_eq_compileWires x y out

end MixedPolyBoolDAG

/-! ### 1E. Pigeonhole Surviving-Piece Theorem (`exists_large_pure_rational_piece`) -/

/-- **Pigeonhole Surviving-Piece Theorem (`exists_large_pure_rational_piece`):**
For ANY finite set `Ω : Finset α` and ANY `k`-bit Boolean signature map `sig : α → (Fin k → Bool)`,
there exists a single Boolean cut signature `b* : Fin k → Bool` whose piece
`S_{b*} := Ω.filter (fun a => sig a = b*)` satisfies **`Ω.card ≤ 2 ^ k * S_{b*}.card`**. -/
theorem exists_large_pure_rational_piece {α : Type*} [DecidableEq α] (k : ℕ)
    (Ω : Finset α) (sig : α → (Fin k → Bool)) :
    ∃ b : Fin k → Bool, Ω.card ≤ 2 ^ k * (Ω.filter fun a => sig a = b).card := by
  have huniv_ne : (Finset.univ : Finset (Fin k → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k → Bool))
    (fun c => (Ω.filter fun a => sig a = c).card) huniv_ne
  refine ⟨b, ?_⟩
  have hpart : Ω = (Finset.univ : Finset (Fin k → Bool)).biUnion
      (fun c => Ω.filter fun a => sig a = c) := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ha => ⟨sig a, ha, rfl⟩, fun ⟨_, ha, _⟩ => ha⟩
  have hcard_eq : Ω.card =
      ∑ c : Fin k → Bool, (Ω.filter fun a => sig a = c).card := by
    conv_lhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro c₁ _ c₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hcard_univ : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  calc Ω.card
      = ∑ c : Fin k → Bool, (Ω.filter fun a => sig a = c).card := hcard_eq
    _ ≤ ∑ _c : Fin k → Bool, (Ω.filter fun a => sig a = b).card :=
        Finset.sum_le_sum fun c hc => hb_max c hc
    _ = (Finset.univ : Finset (Fin k → Bool)).card * (Ω.filter fun a => sig a = b).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = 2 ^ k * (Ω.filter fun a => sig a = b).card := by rw [hcard_univ]

/-- Specialization of `exists_large_pure_rational_piece` to a `HybridAlgBoolCircuit p k` on any
finite subset `Ω` mapped into `𝔽_p × 𝔽_p`. -/
theorem hybrid_exists_large_rational_branch {p k : ℕ} [Fact p.Prime]
    {α : Type*} [DecidableEq α] (H : HybridAlgBoolCircuit p k)
    (Ω : Finset α) (coord : α → ZMod p × ZMod p) (target : α → ZMod p)
    (hmatch : ∀ a ∈ Ω, H.evalOpt (coord a).1 (coord a).2 = some (target a)) :
    ∃ (b : Fin k → Bool) (S : Finset α),
      S ⊆ Ω ∧
      Ω.card ≤ 2 ^ k * S.card ∧
      max (H.num b).totalDegree (H.den b).totalDegree ≤ H.maxDeg ∧
      ∀ a ∈ S,
        MvPolynomial.eval ![(coord a).1, (coord a).2] (H.den b) ≠ 0 ∧
        MvPolynomial.eval ![(coord a).1, (coord a).2] (H.num b) /
          MvPolynomial.eval ![(coord a).1, (coord a).2] (H.den b) = target a := by
  obtain ⟨b, hb⟩ := exists_large_pure_rational_piece k Ω (fun a => H.signature (coord a).1 (coord a).2)
  refine ⟨b, Ω.filter fun a => H.signature (coord a).1 (coord a).2 = b,
    Finset.filter_subset _ _, hb, H.branch_maxDeg_le b, fun a ha => ?_⟩
  simp only [Finset.mem_filter] at ha
  have hm := (H.evalOpt_eq_some_iff (coord a).1 (coord a).2 (target a)).mp (hmatch a ha.1)
  rwa [ha.2] at hm

/-! ## Section 2: Unconditional `secp256k1` Suspension Bridge & `r`-Bit vs `k`-Cut Dichotomy -/

section Secp256k1Bridge

open RhoFloor.Secp256k1
open RhoFloor.AlgebraicFloor
open RhoFloor.RationalFloor
open RhoFloor.RationalHalfFloor
open RhoFloor.RationalBitFloor
open RhoFloor.InnerProdAlgFloor

/-! ### 2A. Master Subset, Exact, and Approximate `k`-Cut Rational Floors on `secp256k1` -/

/-- **Master Arbitrary-Subset Hybrid Rational Bound on Bitcoin's `secp256k1`:**
Wired directly into `RationalHalfFloor.secp256k1_lange_winterhof_rat_bound`: for ANY `k : ℕ`, ANY
`H : HybridAlgBoolCircuit p k` with `k` unrestricted Boolean scissor cuts, and ANY subset
`Ω ⊆ {1, ..., n - 1}` on which `H` computes `secp256k1` ECDLP:
**`Ω.card * (Ω.card - 2 ^ k) ≤ 2 ^ (2 * k + 1) * (n - 1) * (12 * H.maxDeg + 2)`**. -/
theorem secp256k1_hybrid_subset_rat_bound {k : ℕ} (H : HybridAlgBoolCircuit p k)
    (Ω : Finset ℕ) (hΩ_sub : Ω ⊆ Finset.Icc 1 (n - 1))
    (hΩ_match : ∀ m ∈ Ω, H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    Ω.card * (Ω.card - 2 ^ k) ≤ 2 ^ (2 * k + 1) * (n - 1) * (12 * H.maxDeg + 2) := by
  by_cases hle : Ω.card ≤ 2 ^ k
  · have hsub0 : Ω.card - 2 ^ k = 0 := Nat.sub_eq_zero_of_le hle
    rw [hsub0, mul_zero]
    exact Nat.zero_le _
  · push Not at hle
    obtain ⟨b, S, hS_Ω, hS_card, hdeg_b, hS_rat⟩ :=
      hybrid_exists_large_rational_branch H Ω (fun m => (ptX m, ptY m)) (fun m => (m : ZMod p))
        hΩ_match
    have hM2 : 2 ≤ S.card := by
      by_contra hlt
      push Not at hlt
      have hmul : 2 ^ k * S.card ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hlw := secp256k1_lange_winterhof_rat_bound (H.num b) (H.den b) S
      (Finset.Subset.trans hS_Ω hΩ_sub) hS_rat hM2
    have hdeg_step : 12 * max (H.num b).totalDegree (H.den b).totalDegree + 2 ≤
        12 * H.maxDeg + 2 := by omega
    have hlw' : S.card * (S.card - 1) ≤ 2 * (n - 1) * (12 * H.maxDeg + 2) :=
      le_trans hlw (Nat.mul_le_mul_left _ hdeg_step)
    have hsub_le : Ω.card - 2 ^ k ≤ 2 ^ k * (S.card - 1) := by
      have hmul_sub : 2 ^ k * (S.card - 1) = 2 ^ k * S.card - 2 ^ k := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    have hmul_lhs : Ω.card * (Ω.card - 2 ^ k) ≤ (2 ^ k * S.card) * (2 ^ k * (S.card - 1)) :=
      Nat.mul_le_mul hS_card hsub_le
    have hmul_eq : (2 ^ k * S.card) * (2 ^ k * (S.card - 1)) =
        2 ^ (2 * k) * (S.card * (S.card - 1)) := by
      have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
      rw [hpow]; ring
    have hmul_rhs : 2 ^ (2 * k) * (S.card * (S.card - 1)) ≤
        2 ^ (2 * k + 1) * (n - 1) * (12 * H.maxDeg + 2) := by
      have h1 := Nat.mul_le_mul_left (2 ^ (2 * k)) hlw'
      have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by rw [pow_succ]
      calc 2 ^ (2 * k) * (S.card * (S.card - 1))
          ≤ 2 ^ (2 * k) * (2 * (n - 1) * (12 * H.maxDeg + 2)) := h1
        _ = (2 ^ (2 * k) * 2) * (n - 1) * (12 * H.maxDeg + 2) := by ring
        _ = 2 ^ (2 * k + 1) * (n - 1) * (12 * H.maxDeg + 2) := by rw [← hpow]
    exact le_trans hmul_lhs (by rw [hmul_eq]; exact hmul_rhs)

/-- **Master Approximate (`1 / 2^a`) Hybrid Rational Inequality on `secp256k1` (All `k, a : ℕ`):**
Whenever a `k`-cut `HybridAlgBoolCircuit p k` computes `secp256k1` ECDLP on a subset
`Ω ⊆ {1, ..., n - 1}` of density `≥ 1 / 2^a` (`n - 1 ≤ 2 ^ a * Ω.card`):
**`n - 1 ≤ 2 ^ (2 * (k + a) + 1) * (12 * H.maxDeg + 2) + 2 ^ (k + a)`**. -/
theorem secp256k1_hybrid_approx_bound {k a : ℕ} (H : HybridAlgBoolCircuit p k)
    (Ω : Finset ℕ) (hΩ_sub : Ω ⊆ Finset.Icc 1 (n - 1))
    (hΩ_match : ∀ m ∈ Ω, H.evalOpt (ptX m) (ptY m) = some (m : ZMod p))
    (hdens : n - 1 ≤ 2 ^ a * Ω.card) :
    n - 1 ≤ 2 ^ (2 * (k + a) + 1) * (12 * H.maxDeg + 2) + 2 ^ (k + a) := by
  by_cases hsmall : n - 1 ≤ 2 ^ (k + a)
  · omega
  · push Not at hsmall
    have hsub := secp256k1_hybrid_subset_rat_bound H Ω hΩ_sub hΩ_match
    have hsub_le : (n - 1) - 2 ^ (k + a) ≤ 2 ^ a * (Ω.card - 2 ^ k) := by
      have hmul_sub : 2 ^ a * (Ω.card - 2 ^ k) = 2 ^ a * Ω.card - 2 ^ (k + a) := by
        rw [Nat.mul_sub_left_distrib, add_comm k a, pow_add]
      omega
    have hmul_lhs : (n - 1) * ((n - 1) - 2 ^ (k + a)) ≤
        (2 ^ a * Ω.card) * (2 ^ a * (Ω.card - 2 ^ k)) :=
      Nat.mul_le_mul hdens hsub_le
    have hmul_eq : (2 ^ a * Ω.card) * (2 ^ a * (Ω.card - 2 ^ k)) =
        2 ^ (2 * a) * (Ω.card * (Ω.card - 2 ^ k)) := by
      have hpow : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
      rw [hpow]; ring
    have hpow_comb : 2 ^ (2 * a) * 2 ^ (2 * k + 1) = 2 ^ (2 * (k + a) + 1) := by
      rw [← pow_add]; congr 1; omega
    have hmul_rhs : (n - 1) * ((n - 1) - 2 ^ (k + a)) ≤
        (n - 1) * (2 ^ (2 * (k + a) + 1) * (12 * H.maxDeg + 2)) := by
      calc (n - 1) * ((n - 1) - 2 ^ (k + a))
          ≤ 2 ^ (2 * a) * (Ω.card * (Ω.card - 2 ^ k)) := by rw [← hmul_eq]; exact hmul_lhs
        _ ≤ 2 ^ (2 * a) * (2 ^ (2 * k + 1) * (n - 1) * (12 * H.maxDeg + 2)) :=
            Nat.mul_le_mul_left _ hsub
        _ = (n - 1) * ((2 ^ (2 * a) * 2 ^ (2 * k + 1)) * (12 * H.maxDeg + 2)) := by ring
        _ = (n - 1) * (2 ^ (2 * (k + a) + 1) * (12 * H.maxDeg + 2)) := by rw [hpow_comb]
    have hnm1_pos : 0 < n - 1 := by decide
    have hcancel : (n - 1) - 2 ^ (k + a) ≤ 2 ^ (2 * (k + a) + 1) * (12 * H.maxDeg + 2) :=
      Nat.le_of_mul_le_mul_left hmul_rhs hnm1_pos
    omega

/-- **Master Exact Full-ECDLP Hybrid Rational Inequality on `secp256k1` (Unconditional for ALL `k`):**
For EVERY `k : ℕ` and EVERY `H : HybridAlgBoolCircuit p k` computing exact `secp256k1` ECDLP on
all `n - 1` nonzero points:
**`n - 1 ≤ 2 ^ (2 * k + 1) * (12 * H.maxDeg + 2) + 2 ^ k`**. -/
theorem secp256k1_hybrid_exact_rat_bound {k : ℕ} (H : HybridAlgBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * k + 1) * (12 * H.maxDeg + 2) + 2 ^ k := by
  have h := secp256k1_hybrid_approx_bound (k := k) (a := 0) H (Finset.Icc 1 (n - 1))
    (Finset.Subset.refl _)
    (fun m hm => by rw [Finset.mem_Icc] at hm; exact hH m hm.1 (by omega))
    (by rw [Nat.card_Icc]; simp)
  simpa using h

/-- Uniform arithmetic threshold certifying `2 ^ (251 - 2 * s) < D` for every `s ≤ 125` from
`n - 1 ≤ 2 ^ (2 * s + 1) * (12 * D + 2) + 2 ^ s`. -/
private theorem secp256k1_rat_deg_gt_of_bound {s D : ℕ} (hs : s ≤ 125)
    (hb : n - 1 ≤ 2 ^ (2 * s + 1) * (12 * D + 2) + 2 ^ s) :
    2 ^ (251 - 2 * s) < D := by
  by_contra hle
  push Not at hle
  have h1 : 2 ^ (2 * s + 1) * (12 * D + 2) + 2 ^ s ≤
      2 ^ (2 * s + 1) * (12 * 2 ^ (251 - 2 * s) + 2) + 2 ^ s := by
    gcongr
  have hpow1 : 2 ^ (2 * s + 1) * (12 * 2 ^ (251 - 2 * s)) = 3 * 2 ^ 254 := by
    have h12 : (12 : ℕ) = 3 * 2 ^ 2 := by decide
    rw [h12]
    calc 2 ^ (2 * s + 1) * (3 * 2 ^ 2 * 2 ^ (251 - 2 * s))
        = 3 * (2 ^ (2 * s + 1) * 2 ^ 2 * 2 ^ (251 - 2 * s)) := by ring
      _ = 3 * 2 ^ ((2 * s + 1) + 2 + (251 - 2 * s)) := by rw [← pow_add, ← pow_add]
      _ = 3 * 2 ^ 254 := by congr 2; omega
  have hpow2 : 2 ^ (2 * s + 1) * 2 ≤ 2 ^ 252 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 2 ^ s ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hs
  have hexpand : 2 ^ (2 * s + 1) * (12 * 2 ^ (251 - 2 * s) + 2) + 2 ^ s =
      2 ^ (2 * s + 1) * (12 * 2 ^ (251 - 2 * s)) + 2 ^ (2 * s + 1) * 2 + 2 ^ s := by ring
  have hcontra : 3 * 2 ^ 254 + 2 ^ 252 + 2 ^ 125 < n - 1 := by decide
  omega

/-- **Unconditional Exponential Hybrid Degree Floor on Bitcoin's `secp256k1` (`∀ k ≤ 125`):**
Every `HybridAlgBoolCircuit p k` with up to **`k ≤ 125`** arbitrary Boolean scissor cuts
computing exact `secp256k1` ECDLP MUST have **`2 ^ (251 - 2 * k) < H.maxDeg`**! -/
theorem secp256k1_hybrid_rat_deg_floor {k : ℕ} (hk : k ≤ 125)
    (H : HybridAlgBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ (251 - 2 * k) < H.maxDeg :=
  secp256k1_rat_deg_gt_of_bound hk (secp256k1_hybrid_exact_rat_bound H hH)

/-- **Unconditional Sequential/Adaptive Mixed-DAG Arithmetic Depth Floor on `secp256k1` (`∀ k ≤ 125`):**
Every sequential/adaptive `MixedArithBoolDAG p w k` with `+`, `-`, `*`, `/` gates AND up to
**`k ≤ 125`** arbitrary adaptive Boolean MUX / bit-extraction / carry / threshold gates computing
exact `secp256k1` ECDLP MUST have **`252 - 2 * k ≤ D.wireDepth out`**! -/
theorem secp256k1_hybrid_arith_depth_floor {w k : ℕ} (hk : k ≤ 125)
    (D : MixedArithBoolDAG p w k) (out : Fin w)
    (hD : ∀ m : ℕ, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) :
    252 - 2 * k ≤ D.wireDepth out := by
  have hcol := D.hybrid_dag_collapses_to_2pow_k_regions out
  have hdeg := secp256k1_hybrid_rat_deg_floor hk (D.toHybrid out)
    (fun m hm1 hmn => hcol.2 (ptX m) (ptY m) (m : ZMod p) (hD m hm1 hmn))
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireDepth out) ≤ 2 ^ (251 - 2 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Approximate (`1 / 2^a`) Hybrid Suspension Bridge on Bitcoin's `secp256k1` (`k + a ≤ 125`):**
Even if a `k`-cut hybrid rational circuit (or adaptive `MixedArithBoolDAG`) succeeds on ONLY a
`1 / 2^a` fraction of `secp256k1` keys (`n - 1 ≤ 2 ^ a * Ω.card`), it STILL requires
**`2 ^ (251 - 2 * (k + a)) < H.maxDeg`** (and **`252 - 2 * (k + a) ≤ D.wireDepth out`**)! -/
theorem secp256k1_hybrid_approx_floor {k a : ℕ} (hka : k + a ≤ 125)
    (H : HybridAlgBoolCircuit p k)
    (Ω : Finset ℕ) (hΩ_sub : Ω ⊆ Finset.Icc 1 (n - 1))
    (hΩ_match : ∀ m ∈ Ω, H.evalOpt (ptX m) (ptY m) = some (m : ZMod p))
    (hdens : n - 1 ≤ 2 ^ a * Ω.card) :
    2 ^ (251 - 2 * (k + a)) < H.maxDeg :=
  secp256k1_rat_deg_gt_of_bound hka (secp256k1_hybrid_approx_bound H Ω hΩ_sub hΩ_match hdens)

theorem secp256k1_hybrid_approx_arith_depth_floor {w k a : ℕ} (hka : k + a ≤ 125)
    (D : MixedArithBoolDAG p w k) (out : Fin w)
    (Ω : Finset ℕ) (hΩ_sub : Ω ⊆ Finset.Icc 1 (n - 1))
    (hΩ_match : ∀ m ∈ Ω, D.evalWires (ptX m) (ptY m) out = some (m : ZMod p))
    (hdens : n - 1 ≤ 2 ^ a * Ω.card) :
    252 - 2 * (k + a) ≤ D.wireDepth out := by
  have hcol := D.hybrid_dag_collapses_to_2pow_k_regions out
  have hdeg := secp256k1_hybrid_approx_floor hka (D.toHybrid out) Ω hΩ_sub
    (fun m hm => hcol.2 (ptX m) (ptY m) (m : ZMod p) (hΩ_match m hm)) hdens
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireDepth out) ≤ 2 ^ (251 - 2 * (k + a)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Non-Constant Branch Boundary (`k ≤ 255`):**
Even with up to `255` arbitrary Boolean scissor cuts (`2^255` smooth pieces), degree-`0` constant
branches CANNOT compute exact `secp256k1` ECDLP (`1 ≤ H.maxDeg`, since `2^255 < n - 1` and each
constant branch matches at most `1` scalar in `{1, ..., n - 1}`). -/
theorem secp256k1_hybrid_nonconstant_up_to_255 {k : ℕ} (hk : k ≤ 255)
    (H : HybridAlgBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    1 ≤ H.maxDeg := by
  by_contra h0
  have hdeg0 : H.maxDeg = 0 := by omega
  obtain ⟨b, S, hS_sub, hS_card, hdeg_b, hS_rat⟩ :=
    hybrid_exists_large_rational_branch H (Finset.Icc 1 (n - 1))
      (fun m => (ptX m, ptY m)) (fun m => (m : ZMod p))
      (fun m hm => by rw [Finset.mem_Icc] at hm; exact hH m hm.1 (by omega))
  have hcard_icc : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  rw [hcard_icc] at hS_card
  have h255 : 2 ^ k < n - 1 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) (by decide : 2 ^ 255 < n - 1)
  have hM2 : 2 ≤ S.card := by
    by_contra hlt
    push Not at hlt
    have hmul : 2 ^ k * S.card ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hnum0 : (H.num b).totalDegree = 0 := by omega
  have hden0 : (H.den b).totalDegree = 0 := by omega
  have hnumC : H.num b = MvPolynomial.C ((H.num b).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hnum0
  have hdenC : H.den b = MvPolynomial.C ((H.den b).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hden0
  have heq1 := (hS_rat m₁ hm₁).2
  have heq2 := (hS_rat m₂ hm₂).2
  rw [hnumC, hdenC, MvPolynomial.eval_C, MvPolynomial.eval_C] at heq1 heq2
  have hzmod : (m₁ : ZMod p) = (m₂ : ZMod p) := heq1.symm.trans heq2
  have h1i := Finset.mem_Icc.mp (hS_sub hm₁)
  have h2i := Finset.mem_Icc.mp (hS_sub hm₂)
  have hlt1 : m₁ < p := lt_trans (by omega : m₁ < n) (by decide : n < p)
  have hlt2 : m₂ < p := lt_trans (by omega : m₂ < n) (by decide : n < p)
  have hval := congrArg ZMod.val hzmod
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
  exact hne hval

/-! ### 2B. Concrete Bitcoin `secp256k1` Milestones (`k = 0, 1, 10, 32, 60, 100, 120, 124, 125`) -/

/-- `k = 0` scissor cuts (recovers `RationalHalfFloor`): `D > 2^251`, `depth ≥ 252`. -/
theorem secp256k1_hybrid_k0 (H : HybridAlgBoolCircuit p 0)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 251 < H.maxDeg :=
  secp256k1_hybrid_rat_deg_floor (k := 0) (by decide) H hH

/-- `k = 1` arbitrary scissor cut: `D > 2^249`, `depth ≥ 250`. -/
theorem secp256k1_hybrid_k1 (H : HybridAlgBoolCircuit p 1)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 249 < H.maxDeg :=
  secp256k1_hybrid_rat_deg_floor (k := 1) (by decide) H hH

/-- `k = 10` arbitrary scissor cuts (`2^10` pieces): `D > 2^231`, `depth ≥ 232`. -/
theorem secp256k1_hybrid_k10 (H : HybridAlgBoolCircuit p 10)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 231 < H.maxDeg :=
  secp256k1_hybrid_rat_deg_floor (k := 10) (by decide) H hH

/-- `k = 32` arbitrary scissor cuts (entire 32-bit word of bit-extractions!): `D > 2^187`. -/
theorem secp256k1_hybrid_k32 (H : HybridAlgBoolCircuit p 32)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 187 < H.maxDeg :=
  secp256k1_hybrid_rat_deg_floor (k := 32) (by decide) H hH

/-- `k = 60` arbitrary scissor cuts (`2^60` pieces): `D > 2^131`, `depth ≥ 132`. -/
theorem secp256k1_hybrid_k60 (H : HybridAlgBoolCircuit p 60)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 131 < H.maxDeg :=
  secp256k1_hybrid_rat_deg_floor (k := 60) (by decide) H hH

/-- `k = 100` arbitrary scissor cuts (`2^100` pieces): `D > 2^51`, `depth ≥ 52`. -/
theorem secp256k1_hybrid_k100 (H : HybridAlgBoolCircuit p 100)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 51 < H.maxDeg :=
  secp256k1_hybrid_rat_deg_floor (k := 100) (by decide) H hH

/-- `k = 120` arbitrary scissor cuts (`2^120` smooth pieces): `2^11 < D` (and exact `2731 ≤ D`). -/
theorem secp256k1_hybrid_k120 (H : HybridAlgBoolCircuit p 120)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    2 ^ 11 < H.maxDeg ∧ 2731 ≤ H.maxDeg := by
  have hb := secp256k1_hybrid_exact_rat_bound H hH
  have hgt : 2 ^ 11 < H.maxDeg := secp256k1_hybrid_rat_deg_floor (k := 120) (by decide) H hH
  refine ⟨hgt, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsmall : 2 ^ (2 * 120 + 1) * (12 * H.maxDeg + 2) + 2 ^ 120 ≤
      2 ^ (2 * 120 + 1) * (12 * 2730 + 2) + 2 ^ 120 := by gcongr; omega
  have hcontra : 2 ^ (2 * 120 + 1) * (12 * 2730 + 2) + 2 ^ 120 < n - 1 := by decide
  omega

/-- `k = 124` arbitrary scissor cuts (`2^124` smooth pieces!): sharp **`11 ≤ H.maxDeg`**
(hence `9 ≤ H.maxDeg` and `2 ^ 3 < H.maxDeg`), and **`4 ≤ depth`** for any `MixedArithBoolDAG`! -/
theorem secp256k1_hybrid_k124 (H : HybridAlgBoolCircuit p 124)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    11 ≤ H.maxDeg := by
  have hb := secp256k1_hybrid_exact_rat_bound H hH
  by_contra hlt
  push Not at hlt
  have hsmall : 2 ^ (2 * 124 + 1) * (12 * H.maxDeg + 2) + 2 ^ 124 ≤
      2 ^ (2 * 124 + 1) * (12 * 10 + 2) + 2 ^ 124 := by gcongr; omega
  have hcontra : 2 ^ (2 * 124 + 1) * (12 * 10 + 2) + 2 ^ 124 < n - 1 := by decide
  omega

/-- `k = 125` arbitrary scissor cuts (`2^125` smooth pieces!): sharp **`3 ≤ H.maxDeg`**
(`2 ^ 1 < H.maxDeg`), and **`2 ≤ depth`** for any `MixedArithBoolDAG`! -/
theorem secp256k1_hybrid_k125 (H : HybridAlgBoolCircuit p 125)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (m : ZMod p)) :
    3 ≤ H.maxDeg := by
  have hb := secp256k1_hybrid_exact_rat_bound H hH
  by_contra hlt
  push Not at hlt
  have hsmall : 2 ^ (2 * 125 + 1) * (12 * H.maxDeg + 2) + 2 ^ 125 ≤
      2 ^ (2 * 125 + 1) * (12 * 2 + 2) + 2 ^ 125 := by gcongr; omega
  have hcontra : 2 ^ (2 * 125 + 1) * (12 * 2 + 2) + 2 ^ 125 < n - 1 := by decide
  omega

/-- Concrete Bitcoin `secp256k1` DAG depth milestones bundle across
`k ∈ {0, 1, 10, 32, 60, 100, 120, 124, 125}`. -/
theorem secp256k1_hybrid_depth_milestones {w : ℕ} :
    (∀ (D : MixedArithBoolDAG p w 0) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      252 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 1) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      250 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 10) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      232 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 32) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      188 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 60) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      132 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 100) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      52 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 120) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      12 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 124) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      4 ≤ D.wireDepth out) ∧
    (∀ (D : MixedArithBoolDAG p w 125) (out : Fin w),
      (∀ m, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = some (m : ZMod p)) →
      2 ≤ D.wireDepth out) :=
  ⟨fun D out h => secp256k1_hybrid_arith_depth_floor (k := 0) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 1) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 10) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 32) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 60) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 100) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 120) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 124) (by decide) D out h,
   fun D out h => secp256k1_hybrid_arith_depth_floor (k := 125) (by decide) D out h⟩

/-! ### 2C. Pure-Polynomial (`+`, `-`, `*`, No `/`) `k`-Cut Floor & Free-Addition `mulDepth` -/

/-- Direct composition with `RationalFloor.secp256k1_lange_winterhof_poly_bound` (`24 * D + 38`)
for division-free `HybridPolyBoolCircuit p k`. -/
theorem secp256k1_hybrid_poly_bound_via_rationalFloor {k : ℕ} (H : HybridPolyBoolCircuit p k)
    (Ω : Finset ℕ) (hΩ_sub : Ω ⊆ Finset.Icc 1 (n - 1))
    (hΩ_match : ∀ m ∈ Ω, H.eval (ptX m) (ptY m) = (m : ZMod p)) :
    Ω.card * (Ω.card - 2 ^ k) ≤ 2 ^ (2 * k + 1) * (n - 1) * (24 * H.maxDeg + 38) := by
  by_cases hle : Ω.card ≤ 2 ^ k
  · rw [Nat.sub_eq_zero_of_le hle, mul_zero]; exact Nat.zero_le _
  · push Not at hle
    obtain ⟨b, hb⟩ := exists_large_pure_rational_piece k Ω (fun m => H.signature (ptX m) (ptY m))
    set S := Ω.filter fun m => H.signature (ptX m) (ptY m) = b
    have hM2 : 2 ≤ S.card := by
      by_contra hlt; push Not at hlt
      have hmul : 2 ^ k * S.card ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hmatchS : ∀ m ∈ S, PolyMatchesAt (H.branch b) m := by
      intro m hm
      simp only [S, Finset.mem_filter] at hm
      have h := hΩ_match m hm.1
      unfold HybridPolyBoolCircuit.eval at h
      rw [hm.2] at h
      exact h
    have hlw := secp256k1_lange_winterhof_poly_bound (H.branch b) S
      (Finset.Subset.trans (Finset.filter_subset _ _) hΩ_sub) hmatchS hM2
    have hdeg_b := H.branch_totalDegree_le b
    have hlw' : S.card * (S.card - 1) ≤ 2 * (n - 1) * (24 * H.maxDeg + 38) :=
      le_trans hlw (Nat.mul_le_mul_left _ (by omega))
    have hsub_le : Ω.card - 2 ^ k ≤ 2 ^ k * (S.card - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]; omega
    have hmul_lhs : Ω.card * (Ω.card - 2 ^ k) ≤ (2 ^ k * S.card) * (2 ^ k * (S.card - 1)) :=
      Nat.mul_le_mul hb hsub_le
    have hmul_eq : (2 ^ k * S.card) * (2 ^ k * (S.card - 1)) =
        2 ^ (2 * k) * (S.card * (S.card - 1)) := by
      have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
      rw [hpow]; ring
    have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by rw [pow_succ]
    calc Ω.card * (Ω.card - 2 ^ k)
        ≤ 2 ^ (2 * k) * (S.card * (S.card - 1)) := by rw [← hmul_eq]; exact hmul_lhs
      _ ≤ 2 ^ (2 * k) * (2 * (n - 1) * (24 * H.maxDeg + 38)) := Nat.mul_le_mul_left _ hlw'
      _ = (2 ^ (2 * k) * 2) * (n - 1) * (24 * H.maxDeg + 38) := by ring
      _ = 2 ^ (2 * k + 1) * (n - 1) * (24 * H.maxDeg + 38) := by rw [← hpow]

/-- **Free-Addition Multiplicative-Depth Floor for Division-Free `MixedPolyBoolDAG` (`∀ k ≤ 125`):**
Even when `+` and `-` gates are completely FREE (`0` depth cost) and up to `k ≤ 125` arbitrary
adaptive Boolean MUX scissor cuts are allowed, exact `secp256k1` ECDLP still requires
**`2 ^ (251 - 2 * k) < H.maxDeg`** and **`252 - 2 * k ≤ D.wireMulDepth out`**!
(Upgraded by `+1` full bit to `2 ^ (252 - 2 * k) < H.maxDeg` and `253 - 2 * k ≤ D.wireMulDepth out`
in Section 3 via our sharp Riemann–Roch multiplicity-2 bound!) -/
theorem secp256k1_hybrid_poly_floor {k : ℕ} (hk : k ≤ 125)
    (H : HybridPolyBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.eval (ptX m) (ptY m) = (m : ZMod p)) :
    2 ^ (251 - 2 * k) < H.maxDeg := by
  rw [← H.toHybridRat_maxDeg]
  exact secp256k1_hybrid_rat_deg_floor hk H.toHybridRat
    (fun m hm1 hmn => by rw [H.toHybridRat_evalOpt, hH m hm1 hmn])

theorem secp256k1_hybrid_poly_mulDepth_floor {w k : ℕ} (hk : k ≤ 125)
    (D : MixedPolyBoolDAG p w k) (out : Fin w)
    (hD : ∀ m : ℕ, 1 ≤ m → m < n → D.evalWires (ptX m) (ptY m) out = (m : ZMod p)) :
    252 - 2 * k ≤ D.wireMulDepth out := by
  have hcol := D.poly_dag_collapses_to_2pow_k_regions out
  have hdeg := secp256k1_hybrid_poly_floor hk (D.toHybridPoly out)
    (fun m hm1 hmn => (hcol.2 (ptX m) (ptY m)).trans (hD m hm1 hmn))
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireMulDepth out) ≤ 2 ^ (251 - 2 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-! ### 2D. Honesty Check (1-Cut Single-Bit Collapse) & Knife-Edge `r`-Bit vs `k`-Cut Dichotomy -/

/-- Exact discrete-logarithm lookup helper on `secp256k1` (mapping `(ptX m, ptY m) ↦ m` for
`1 ≤ m < n`, and `0` outside the nonzero curve points). Used purely to construct unrestricted
Boolean scissor-cut predicates demonstrating sharpness of our `k`-cut model. -/
private noncomputable def secp256k1CoordDLog (xy : ZMod p × ZMod p) : ℕ :=
  open Classical in
  if h : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ptX m = xy.1 ∧ ptY m = xy.2 then
    Classical.choose h
  else 0

private theorem pt_inj {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (hn1 : m₁ < n) (h2 : 1 ≤ m₂) (hn2 : m₂ < n)
    (hx : ptX m₁ = ptX m₂) (hy : ptY m₁ = ptY m₂) : m₁ = m₂ := by
  obtain ⟨hns₁, hP₁, _, _⟩ := pt_spec h1 hn1
  obtain ⟨hns₂, hP₂, _, _⟩ := pt_spec h2 hn2
  have hG : m₁ • G = m₂ • G := by
    rw [hP₁, hP₂]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩
  have hsub : (m₁ : ZMod n) • gen = (m₂ : ZMod n) • gen := by
    ext
    rw [zmod_smul_gen_val, zmod_smul_gen_val, ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hn2]
    exact hG
  have hz := congrArg ZMod.val (smul_gen_bijective.1 hsub)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hn2] at hz

private theorem secp256k1CoordDLog_pt {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    secp256k1CoordDLog (ptX m, ptY m) = m := by
  classical
  unfold secp256k1CoordDLog
  have hex : ∃ m' : ℕ, 1 ≤ m' ∧ m' < n ∧ ptX m' = ptX m ∧ ptY m' = ptY m :=
    ⟨m, hm1, hmn, rfl, rfl⟩
  simp only [hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨h1, h2, hx, hy⟩
  exact pt_inj h1 h2 hm1 hmn hx hy

/-- **Honesty Counterexample — `k = 1` Arbitrary Boolean Cut Trivially Solves ANY Single-Bit Predicate:**
For ANY single-bit predicate `f : ℕ → Bool` on `secp256k1` scalars (such as `LSB`, ANY of the 256
private-key bits `keyBit j`, or ANY Goldreich–Levin inner product `glBit r`) and ANY field
encoding `c₀, c₁ ∈ 𝔽_p`, there exists BOTH:
1. A **`k = 1`-cut `HybridAlgBoolCircuit p 1`** of **`maxDeg = 0`**, AND
2. A **`k = 1`-cut `MixedArithBoolDAG p 5 1`** of **`wireDepth = 0`** (`0` arithmetic gates beyond
   constants!)
computing `boolEnc c₀ c₁ (f m)` with 100% exactness on all `1 ≤ m < n`!

This proves why `RationalBitFloor` / `InnerProdAlgFloor` (`k = 0 ⇒ D > 2^252` / `D > 2^251`)
cannot survive even a SINGLE unrestricted Boolean cut for a 1-bit `{c₀, c₁}` target — whereas for
full `ZMod n` ECDLP, even `k = 125` unrestricted cuts cannot break exponential degree! -/
theorem single_bit_one_cut_trivial_counterexample (f : ℕ → Bool) (c₀ c₁ : ZMod p) :
    (∃ H : HybridAlgBoolCircuit p 1,
      H.maxDeg = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < n →
        H.evalOpt (ptX m) (ptY m) = some (boolEnc c₀ c₁ (f m))) ∧
    (∃ (D : MixedArithBoolDAG p 5 1) (out : Fin 5),
      D.wireDepth out = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < n →
        D.evalWires (ptX m) (ptY m) out = some (boolEnc c₀ c₁ (f m))) := by
  let H : HybridAlgBoolCircuit p 1 := {
    cuts := fun _ xy => f (secp256k1CoordDLog xy)
    num := fun b => MvPolynomial.C (boolEnc c₀ c₁ (b 0))
    den := fun _ => 1
  }
  have hH_deg : H.maxDeg = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [HybridAlgBoolCircuit.maxDeg_le_iff]
    intro b; simp [H]
  have hH_eval : ∀ m : ℕ, 1 ≤ m → m < n →
      H.evalOpt (ptX m) (ptY m) = some (boolEnc c₀ c₁ (f m)) := by
    intro m hm1 hmn
    rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
    simp [H, HybridAlgBoolCircuit.signature, secp256k1CoordDLog_pt hm1 hmn]
  -- Explicit 5-wire, 1-cut DAG: wire 0 = X, wire 1 = Y, wire 2 = const c₁, wire 3 = const c₀,
  -- wire 4 = mux(f(dlog(X, Y)), wire 2, wire 3), arithmetic depth = 0!
  let d2 : MixedArithBoolDAG p 3 0 := MixedArithBoolDAG.inputs.arith (.const c₁)
  let d3 : MixedArithBoolDAG p 4 0 := d2.arith (.const c₀)
  let pred : (Fin 4 → Option (ZMod p)) → Bool := fun env =>
    match env ⟨0, by decide⟩, env ⟨1, by decide⟩ with
    | some x, some y => f (secp256k1CoordDLog (x, y))
    | _, _ => false
  let d4 : MixedArithBoolDAG p 5 1 := d3.cut (.mux pred ⟨2, by decide⟩ ⟨3, by decide⟩)
  have hd4_depth : d4.wireDepth ⟨4, by decide⟩ = 0 := by
    change max (d3.wireDepth ⟨2, by decide⟩) (d3.wireDepth ⟨3, by decide⟩) = 0
    rfl
  have hd4_eval : ∀ m : ℕ, 1 ≤ m → m < n →
      d4.evalWires (ptX m) (ptY m) ⟨4, by decide⟩ = some (boolEnc c₀ c₁ (f m)) := by
    intro m hm1 hmn
    change (if f (secp256k1CoordDLog (ptX m, ptY m)) then some c₁ else some c₀) =
      some (boolEnc c₀ c₁ (f m))
    rw [secp256k1CoordDLog_pt hm1 hmn]
    cases f m <;> rfl
  exact ⟨⟨H, hH_deg, hH_eval⟩, ⟨d4, ⟨4, by decide⟩, hd4_depth, hd4_eval⟩⟩

/-- Concrete contrast: `k = 0` cuts force `D > 2^252` on `LSB` (`RationalBitFloor`) and `D > 2^251`
on every Goldreich–Levin inner product (`InnerProdAlgFloor`), whereas `k = 1` arbitrary Boolean cut
collapses BOTH to `D = 0` and `depth = 0`! -/
theorem single_bit_zero_vs_one_cut_contrast (mask : Fin 256 → Bool) (hmask : ∃ i, mask i = true) :
    (∀ P Q : MvPolynomial (Fin 2) (ZMod p),
      (∀ m, 1 ≤ m → m < n → RatMatchesLSBAt P Q m) → 2 ^ 252 < max P.totalDegree Q.totalDegree) ∧
    (∀ P Q : MvPolynomial (Fin 2) (ZMod p),
      (∀ m, 1 ≤ m → m < n → RatMatchesPredAt P Q 0 1 (glBit mask) m) →
      2 ^ 251 < max P.totalDegree Q.totalDegree) ∧
    (∃ H : HybridAlgBoolCircuit p 1, H.maxDeg = 0 ∧
      ∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 : ℕ) : ZMod p)) ∧
    (∃ H : HybridAlgBoolCircuit p 1, H.maxDeg = 0 ∧
      ∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some (boolEnc 0 1 (glBit mask m))) := by
  refine ⟨fun P Q h => secp256k1_lsb_exact_rat_degree P Q h,
    fun P Q h => secp256k1_gl_inner_prod_exact_rat_degree mask hmask P Q 0 1 zero_ne_one h, ?_, ?_⟩
  · obtain ⟨H, hdeg, heval⟩ :=
      (single_bit_one_cut_trivial_counterexample (fun m => decide (m % 2 = 1)) 0 1).1
    refine ⟨H, hdeg, fun m hm1 hmn => ?_⟩
    rw [heval m hm1 hmn]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [boolEnc, h0]
    · simp [boolEnc, h1]
  · exact (single_bit_one_cut_trivial_counterexample (glBit mask) 0 1).1

/-- **`r`-Bit Upper Bound (`k = r` Cuts Trivially Collapse `m % 2^r` to Degree `0`):**
For EVERY `r : ℕ`, `k = r` arbitrary Boolean scissor cuts (`cuts j := testBit j (dlog(x, y))`)
compute the `r`-bit truncated discrete logarithm `((m % 2 ^ r : ℕ) : ZMod p)` with **`maxDeg = 0`**
across all `1 ≤ m < n`! -/
theorem r_bit_r_cut_trivial_upper_bound (r : ℕ) :
    ∃ H : HybridAlgBoolCircuit p r,
      H.maxDeg = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < n →
        H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ r : ℕ) : ZMod p) := by
  let bitsToNat : (Fin r → Bool) → ℕ := fun b =>
    ∑ i : Fin r, if b i then 2 ^ i.val else 0
  let H : HybridAlgBoolCircuit p r := {
    cuts := fun i xy => (secp256k1CoordDLog xy).testBit i.val
    num := fun b => MvPolynomial.C ((bitsToNat b : ℕ) : ZMod p)
    den := fun _ => 1
  }
  have hdeg : H.maxDeg = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [HybridAlgBoolCircuit.maxDeg_le_iff]
    intro b
    simp only [H, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_one, max_self, le_refl]
  have hbits_eq : ∀ (r' m : ℕ),
      (∑ i ∈ Finset.range r', if m.testBit i then 2 ^ i else 0) = m % 2 ^ r' := by
    intro r'
    induction r' with
    | zero => intro m; simp [Nat.mod_one]
    | succ r' ih =>
      intro m
      rw [Finset.sum_range_succ, ih m]
      have hdiv_mod : m % 2 ^ (r' + 1) = m % 2 ^ r' + (m / 2 ^ r' % 2) * 2 ^ r' := by
        have h1 : m % 2 ^ (r' + 1) = (m % 2 ^ (r' + 1)) % 2 ^ r' +
            ((m % 2 ^ (r' + 1)) / 2 ^ r') * 2 ^ r' := by
          have := (Nat.mod_add_div (m % 2 ^ (r' + 1)) (2 ^ r')).symm
          linarith
        have h2 : (m % 2 ^ (r' + 1)) % 2 ^ r' = m % 2 ^ r' :=
          Nat.mod_mod_of_dvd m ⟨2, by rw [pow_succ]⟩
        have h3 : (m % 2 ^ (r' + 1)) / 2 ^ r' = m / 2 ^ r' % 2 := by
          rw [pow_succ, Nat.mod_mul_right_div_self]
        rw [h1, h2, h3]
      rw [hdiv_mod, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ r') with h0 | h1
      · simp [h0]
      · simp [h1]
  refine ⟨H, hdeg, fun m hm1 hmn => ?_⟩
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  have hsig : H.signature (ptX m) (ptY m) = fun i : Fin r => m.testBit i.val := by
    funext i
    simp [HybridAlgBoolCircuit.signature, H, secp256k1CoordDLog_pt hm1 hmn]
  rw [hsig]
  simp only [H, MvPolynomial.eval_C, map_one, ne_eq, one_ne_zero, not_false_eq_true, div_one,
    true_and]
  congr 1
  dsimp only [bitsToNat]
  rw [Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then 2 ^ i else 0) r]
  exact hbits_eq r m

/-- Elementary Cauchy–Schwarz inequality in `ℕ`: `(∑ i ∈ I, f i)^2 ≤ I.card * ∑ i ∈ I, (f i)^2`. -/
private theorem nat_sq_sum_le_card_mul_sum_sq {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ I, f i) ^ 2 ≤ I.card * ∑ i ∈ I, (f i) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ I, ∑ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand : ∑ i ∈ I, ∑ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * (I.card : ℤ) * (∑ i ∈ I, (f i : ℤ) ^ 2) - 2 * (∑ i ∈ I, (f i : ℤ)) ^ 2 := by
    have hinner : ∀ i ∈ I, ∑ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (I.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ I, (f j : ℤ)) +
          ∑ j ∈ I, (f j : ℤ) ^ 2 := by
      intro i _
      have hterm : ∀ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ i ∈ I, 2 * (f i : ℤ) * ∑ j ∈ I, (f j : ℤ) =
        2 * (∑ i ∈ I, (f i : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul]
      have h2 : ∑ i ∈ I, 2 * (f i : ℤ) = 2 * ∑ i ∈ I, (f i : ℤ) := by rw [← Finset.mul_sum]
      rw [h2]; ring
    rw [hmid]; ring
  have hz : (∑ i ∈ I, (f i : ℤ)) ^ 2 ≤ (I.card : ℤ) * ∑ i ∈ I, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

/-- Pure counting lemma: for any `S : Finset ℕ`, the number of strictly ordered pairs `(a, b) ∈ S²`
with `a < b` satisfies `2 * pairs.card = S.card * (S.card - 1)`. -/
private theorem two_mul_ordered_pairs_card (S : Finset ℕ) :
    2 * ((S ×ˢ S).filter fun ab => ab.1 < ab.2).card = S.card * (S.card - 1) := by
  let pairs := (S ×ˢ S).filter fun ab => ab.1 < ab.2
  let sw := (S ×ˢ S).filter fun ab => ab.2 < ab.1
  let diag := (S ×ˢ S).filter fun ab => ab.1 = ab.2
  have hsw : sw.card = pairs.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp only [sw, pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
    · intro ⟨a, b⟩ h; simp only [sw, pairs, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨(b, a), ⟨⟨h.1.2, h.1.1⟩, h.2⟩, rfl⟩
  have hdiag : diag.card = S.card := by
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp only [diag, Finset.mem_filter, Finset.mem_product] at h; exact h.1.1
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
      simp only [diag, Finset.mem_filter] at h₁ h₂; dsimp only at h
      exact Prod.ext h (h₁.2.symm.trans (h.trans h₂.2))
    · intro a ha; exact ⟨(a, a), by simp [diag, ha], rfl⟩
  have hunion : pairs ∪ sw ∪ diag = S ×ˢ S := by
    ext ⟨a, b⟩
    simp only [pairs, sw, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy a b with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  have hdisj1 : Disjoint pairs sw := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [pairs, sw, Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint (pairs ∪ sw) diag := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [pairs, sw, diag, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    hsw, hdiag, Finset.card_product] at htot
  have hsq : S.card * S.card = S.card * (S.card - 1) + S.card := by
    cases hc : S.card with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  change 2 * pairs.card = S.card * (S.card - 1)
  omega

/-- A rational function `P / Q` matches the `r`-bit low-order truncation `m % 2 ^ r` of `secp256k1`
scalar `m` in `𝔽_p`. -/
def RatMatchesMod2PowAt (P Q : MvPolynomial (Fin 2) (ZMod p)) (r m : ℕ) : Prop :=
  MvPolynomial.eval ![ptX m, ptY m] Q ≠ 0 ∧
  MvPolynomial.eval ![ptX m, ptY m] P / MvPolynomial.eval ![ptX m, ptY m] Q =
    ((m % 2 ^ r : ℕ) : ZMod p)

/-- **Core Subset Bound for `r`-Bit Truncated `secp256k1` ECDLP (`1 ≤ r ≤ 255`):**
Wired directly into `InnerProdAlgFloor.secp256k1_shift_flipUp_rat_bound`: for ANY rational
function `P / Q` matching `m % 2 ^ r` on ANY subset `S ⊆ {1, ..., n - 1}`:
**`S.card * (S.card - 2 ^ (256 - r)) ≤ 2 ^ 256 * (2 ^ r - 1) * (6 * max P.totalDegree Q.totalDegree + 1)`**! -/
theorem secp256k1_r_bit_subset_rat_bound {r : ℕ} (hr1 : 1 ≤ r) (hr255 : r ≤ 255)
    (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ m ∈ S, RatMatchesMod2PowAt P Q r m) :
    S.card * (S.card - 2 ^ (256 - r)) ≤
      2 ^ 256 * (2 ^ r - 1) * (6 * max P.totalDegree Q.totalDegree + 1) := by
  classical
  set Nblk : ℕ := 2 ^ (256 - r)
  set D : ℕ := max P.totalDegree Q.totalDegree
  have h2r_pos : 0 < 2 ^ r := Nat.pos_of_ne_zero (by positivity)
  have h2r_le_n : 2 ^ r < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hr255) (by decide : 2 ^ 255 < n)
  have h2r_le_p : 2 ^ r < p :=
    lt_of_lt_of_le h2r_le_n (by decide : n ≤ p)
  have hn_lt_256 : n < 2 ^ 256 := by decide
  have hmul_256 : Nblk * 2 ^ r = 2 ^ 256 := by
    dsimp only [Nblk]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
  -- Step 1: Partition `S` into `Nblk = 2^(256 - r)` blocks `B q := {m ∈ S | m / 2^r = q}`.
  let B : ℕ → Finset ℕ := fun q => S.filter fun m => m / 2 ^ r = q
  have hS_part : S = (Finset.range Nblk).biUnion B := by
    ext m
    simp only [B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hm
      have hm_i := Finset.mem_Icc.mp (hS_sub hm)
      have hq_lt : m / 2 ^ r < Nblk := by
        rw [Nat.div_lt_iff_lt_mul h2r_pos, hmul_256]
        omega
      exact ⟨m / 2 ^ r, hq_lt, hm, rfl⟩
    · rintro ⟨_, _, hm, _⟩; exact hm
  have hS_sum : S.card = ∑ q ∈ Finset.range Nblk, (B q).card := by
    conv_lhs => rw [hS_part]
    rw [Finset.card_biUnion]
    intro q₁ _ q₂ _ hne
    simp only [Function.onFun, B]
    rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  -- Step 2: Count strictly ordered same-block pairs via Cauchy–Schwarz.
  let sameBlkPairs := (S ×ˢ S).filter fun ab => ab.1 < ab.2 ∧ ab.1 / 2 ^ r = ab.2 / 2 ^ r
  have hsame_part : sameBlkPairs = (Finset.range Nblk).biUnion fun q =>
      ((B q) ×ˢ (B q)).filter fun ab => ab.1 < ab.2 := by
    ext ⟨a, b⟩
    simp only [sameBlkPairs, B, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hqeq⟩
      have ha_i := Finset.mem_Icc.mp (hS_sub ha)
      have hq_lt : a / 2 ^ r < Nblk := by
        rw [Nat.div_lt_iff_lt_mul h2r_pos, hmul_256]; omega
      exact ⟨a / 2 ^ r, hq_lt, ⟨⟨ha, rfl⟩, ⟨hb, hqeq.symm⟩⟩, hlt⟩
    · rintro ⟨q, _, ⟨⟨ha, hqa⟩, ⟨hb, hqb⟩⟩, hlt⟩
      exact ⟨⟨ha, hb⟩, hlt, hqa.trans hqb.symm⟩
  have hsame_card : 2 * sameBlkPairs.card =
      ∑ q ∈ Finset.range Nblk, (B q).card * ((B q).card - 1) := by
    have hbi : sameBlkPairs.card =
        ∑ q ∈ Finset.range Nblk, (((B q) ×ˢ (B q)).filter fun ab => ab.1 < ab.2).card := by
      rw [hsame_part, Finset.card_biUnion]
      intro q₁ _ q₂ _ hne
      simp only [Function.onFun, B]
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
      exact hne (h1.1.1.2.symm.trans h2.1.1.2)
    rw [hbi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => two_mul_ordered_pairs_card (B q)
  have hcs := nat_sq_sum_le_card_mul_sum_sq (Finset.range Nblk) (fun q => (B q).card)
  rw [Finset.card_range, ← hS_sum] at hcs
  have hsum_sq : ∑ q ∈ Finset.range Nblk, (B q).card ^ 2 = 2 * sameBlkPairs.card + S.card := by
    rw [hsame_card, hS_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases hc : (B q).card with
    | zero => simp
    | succ c => simp only [Nat.add_sub_cancel]; ring
  rw [hsum_sq] at hcs
  have hcs_pairs : S.card * (S.card - Nblk) ≤ 2 * Nblk * sameBlkPairs.card := by
    by_cases hSN : S.card ≤ Nblk
    · rw [Nat.sub_eq_zero_of_le hSN, mul_zero]; exact Nat.zero_le _
    · push Not at hSN
      have hmul_sub : S.card * (S.card - Nblk) + Nblk * S.card = S.card ^ 2 := by
        have : S.card * (S.card - Nblk) + S.card * Nblk = S.card * S.card := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hSN)]
        rw [sq]; linarith
      have hmul_rhs : Nblk * (2 * sameBlkPairs.card + S.card) =
          2 * Nblk * sameBlkPairs.card + Nblk * S.card := by ring
      omega
  -- Step 3: Partition `sameBlkPairs` by residue pair `(v₁, v₂) ∈ resPairs` (`0 ≤ v₁ < v₂ < 2^r`)
  -- and bound each bucket via `InnerProdAlgFloor.secp256k1_shift_flipUp_rat_bound`!
  let resPairs := (Finset.range (2 ^ r) ×ˢ Finset.range (2 ^ r)).filter fun vv => vv.1 < vv.2
  have hres_card : 2 * resPairs.card = 2 ^ r * (2 ^ r - 1) := by
    have h := two_mul_ordered_pairs_card (Finset.range (2 ^ r))
    simpa [resPairs, Finset.card_range] using h
  let U : ℕ × ℕ → Finset ℕ := fun vv =>
    S.filter fun m => m % 2 ^ r = vv.1 ∧ m + (vv.2 - vv.1) ∈ S
  have hsame_sub : sameBlkPairs ⊆ resPairs.biUnion fun vv =>
      (U vv).image fun m => (m, m + (vv.2 - vv.1)) := by
    intro ⟨a, b⟩ hab
    simp only [sameBlkPairs, Finset.mem_filter, Finset.mem_product] at hab
    rcases hab with ⟨⟨ha, hb⟩, hlt, hqeq⟩
    have ha_eq : a = 2 ^ r * (a / 2 ^ r) + a % 2 ^ r := (Nat.div_add_mod a (2 ^ r)).symm
    have hb_eq : b = 2 ^ r * (b / 2 ^ r) + b % 2 ^ r := (Nat.div_add_mod b (2 ^ r)).symm
    rw [hqeq] at ha_eq
    have hmod_lt : a % 2 ^ r < b % 2 ^ r := by omega
    have hba : a + (b % 2 ^ r - a % 2 ^ r) = b := by omega
    simp only [Finset.mem_biUnion, resPairs, U, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image]
    exact ⟨(a % 2 ^ r, b % 2 ^ r), ⟨⟨Nat.mod_lt a h2r_pos, Nat.mod_lt b h2r_pos⟩, hmod_lt⟩,
      a, ⟨ha, rfl, hba.symm ▸ hb⟩, Prod.ext rfl hba⟩
  have hU_bound : ∀ vv ∈ resPairs, (U vv).card ≤ 6 * D + 1 := by
    intro ⟨v₁, v₂⟩ hvv
    simp only [resPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hvv
    rcases hvv with ⟨⟨hv₁, hv₂⟩, hvlt⟩
    let c₀ : ZMod p := (v₁ : ZMod p)
    let c₁ : ZMod p := (v₂ : ZMod p)
    have hc : c₀ ≠ c₁ := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_trans hv₁ h2r_le_p),
        Nat.mod_eq_of_lt (lt_trans hv₂ h2r_le_p)] at hval
      omega
    let f : ℕ → Bool := fun m => decide (m % 2 ^ r = v₂)
    let S' : Finset ℕ := S.filter fun m => m % 2 ^ r = v₁ ∨ m % 2 ^ r = v₂
    have hS'_sub : S' ⊆ Finset.Icc 1 (n - 1) :=
      Finset.Subset.trans (Finset.filter_subset _ _) hS_sub
    have hS'_match : ∀ m ∈ S', RatMatchesPredAt P Q c₀ c₁ f m := by
      intro m hm
      simp only [S', Finset.mem_filter] at hm
      have hrat := hS_match m hm.1
      refine ⟨hrat.1, hrat.2.trans ?_⟩
      rcases hm.2 with hm1 | hm2
      · have hne : v₁ ≠ v₂ := by omega
        simp [boolEnc, f, c₀, hm1, hne]
      · simp [boolEnc, f, c₁, hm2]
    have hU_sub : U (v₁, v₂) ⊆ FlipUpSet S' f (v₂ - v₁) := by
      intro m hm
      simp only [U, Finset.mem_filter] at hm
      rcases hm with ⟨hmS, hm1, hmsS⟩
      have hms_mod : (m + (v₂ - v₁)) % 2 ^ r = v₂ := by
        have h1 : m = 2 ^ r * (m / 2 ^ r) + v₁ := by
          have := (Nat.div_add_mod m (2 ^ r)).symm; omega
        have h2 : m + (v₂ - v₁) = 2 ^ r * (m / 2 ^ r) + v₂ := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hv₂]
      have hne : m % 2 ^ r ≠ v₂ := by omega
      simp only [FlipUpSet, S', Finset.mem_filter, f]
      exact ⟨⟨hmS, Or.inl hm1⟩, ⟨hmsS, Or.inr hms_mod⟩, by simp [hne], by simp [hms_mod]⟩
    have hflip := secp256k1_shift_flipUp_rat_bound P Q c₀ c₁ hc f (s := v₂ - v₁)
      (by omega) (by omega) S' hS'_sub hS'_match
    exact le_trans (Finset.card_le_card hU_sub) hflip
  have hsame_le : sameBlkPairs.card ≤ resPairs.card * (6 * D + 1) := by
    calc sameBlkPairs.card
        ≤ (resPairs.biUnion fun vv => (U vv).image fun m => (m, m + (vv.2 - vv.1))).card :=
          Finset.card_le_card hsame_sub
      _ ≤ ∑ vv ∈ resPairs, ((U vv).image fun m => (m, m + (vv.2 - vv.1))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ vv ∈ resPairs, (U vv).card :=
          Finset.sum_le_sum fun vv _ => Finset.card_image_le
      _ ≤ ∑ _vv ∈ resPairs, (6 * D + 1) :=
          Finset.sum_le_sum hU_bound
      _ = resPairs.card * (6 * D + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  calc S.card * (S.card - Nblk)
      ≤ 2 * Nblk * sameBlkPairs.card := hcs_pairs
    _ ≤ 2 * Nblk * (resPairs.card * (6 * D + 1)) := Nat.mul_le_mul_left _ hsame_le
    _ = Nblk * (2 * resPairs.card) * (6 * D + 1) := by ring
    _ = Nblk * (2 ^ r * (2 ^ r - 1)) * (6 * D + 1) := by rw [hres_card]
    _ = (Nblk * 2 ^ r) * (2 ^ r - 1) * (6 * D + 1) := by ring
    _ = 2 ^ 256 * (2 ^ r - 1) * (6 * D + 1) := by rw [hmul_256]

/-- **Master `r`-Bit Truncated ECDLP `k`-Cut Inequality on Bitcoin's `secp256k1` (`1 ≤ r ≤ 255`):**
For ANY `k`-cut `HybridAlgBoolCircuit p k` computing `((m % 2 ^ r : ℕ) : ZMod p)` on all
`1 ≤ m < n`:
**`(n - 1) * ((n - 1) - 2 ^ (256 - r + k)) ≤ 2 ^ (256 + 2 * k) * (2 ^ r - 1) * (6 * H.maxDeg + 1)`**! -/
theorem secp256k1_r_bit_k_cut_bound {r k : ℕ} (hr1 : 1 ≤ r) (hr255 : r ≤ 255)
    (H : HybridAlgBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n →
      H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ r : ℕ) : ZMod p)) :
    (n - 1) * ((n - 1) - 2 ^ (256 - r + k)) ≤
      2 ^ (256 + 2 * k) * (2 ^ r - 1) * (6 * H.maxDeg + 1) := by
  obtain ⟨b, S, hS_sub, hS_card, hdeg_b, hS_rat⟩ :=
    hybrid_exists_large_rational_branch H (Finset.Icc 1 (n - 1))
      (fun m => (ptX m, ptY m)) (fun m => ((m % 2 ^ r : ℕ) : ZMod p))
      (fun m hm => by rw [Finset.mem_Icc] at hm; exact hH m hm.1 (by omega))
  have hcard_icc : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  rw [hcard_icc] at hS_card
  have hcore := secp256k1_r_bit_subset_rat_bound hr1 hr255 (H.num b) (H.den b) S hS_sub hS_rat
  have hcore' : S.card * (S.card - 2 ^ (256 - r)) ≤ 2 ^ 256 * (2 ^ r - 1) * (6 * H.maxDeg + 1) :=
    le_trans hcore (Nat.mul_le_mul_left _ (by omega))
  have hsub_le : (n - 1) - 2 ^ (256 - r + k) ≤ 2 ^ k * (S.card - 2 ^ (256 - r)) := by
    rw [Nat.mul_sub_left_distrib, add_comm (256 - r) k, pow_add]
    omega
  have hmul_lhs : (n - 1) * ((n - 1) - 2 ^ (256 - r + k)) ≤
      (2 ^ k * S.card) * (2 ^ k * (S.card - 2 ^ (256 - r))) :=
    Nat.mul_le_mul hS_card hsub_le
  have hmul_eq : (2 ^ k * S.card) * (2 ^ k * (S.card - 2 ^ (256 - r))) =
      2 ^ (2 * k) * (S.card * (S.card - 2 ^ (256 - r))) := by
    have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
    rw [hpow]; ring
  have hpow256 : 2 ^ (2 * k) * 2 ^ 256 = 2 ^ (256 + 2 * k) := by
    rw [← pow_add, add_comm]
  calc (n - 1) * ((n - 1) - 2 ^ (256 - r + k))
      ≤ 2 ^ (2 * k) * (S.card * (S.card - 2 ^ (256 - r))) := by rw [← hmul_eq]; exact hmul_lhs
    _ ≤ 2 ^ (2 * k) * (2 ^ 256 * (2 ^ r - 1) * (6 * H.maxDeg + 1)) :=
        Nat.mul_le_mul_left _ hcore'
    _ = (2 ^ (2 * k) * 2 ^ 256) * (2 ^ r - 1) * (6 * H.maxDeg + 1) := by ring
    _ = 2 ^ (256 + 2 * k) * (2 ^ r - 1) * (6 * H.maxDeg + 1) := by rw [hpow256]

/-- **Unconditional Exponential `r`-Bit Truncated ECDLP Lower Bound Whenever `k < r`
(`r + 2 * k ≤ 252`):**
For ANY `1 ≤ r ≤ 255` and ANY `k < r` with `r + 2 * k ≤ 252`, EVERY `k`-cut
`HybridAlgBoolCircuit p k` computing `((m % 2 ^ r : ℕ) : ZMod p)` on all `1 ≤ m < n` MUST have
**`2 ^ (252 - r - 2 * k) < H.maxDeg`**! -/
theorem secp256k1_r_bit_k_cut_lower_bound {r k : ℕ} (hr1 : 1 ≤ r) (hr255 : r ≤ 255)
    (hkr : k < r) (hrk : r + 2 * k ≤ 252)
    (H : HybridAlgBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n →
      H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ r : ℕ) : ZMod p)) :
    2 ^ (252 - r - 2 * k) < H.maxDeg := by
  have hb := secp256k1_r_bit_k_cut_bound hr1 hr255 H hH
  by_contra hle
  push Not at hle
  have h1 : 2 ^ (256 - r + k) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
  have hlhs_ge : (n - 1) * ((n - 1) - 2 ^ 255) ≤ (n - 1) * ((n - 1) - 2 ^ (256 - r + k)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hrhs_le : 2 ^ (256 + 2 * k) * (2 ^ r - 1) * (6 * H.maxDeg + 1) ≤ 7 * 2 ^ 508 := by
    have h2r : 2 ^ r - 1 ≤ 2 ^ r := Nat.sub_le _ _
    have hpow_rk : 2 ^ (256 + 2 * k) * 2 ^ r = 2 ^ (256 + r + 2 * k) := by
      rw [← pow_add]; congr 1; omega
    have h6 : 2 ^ (256 + r + 2 * k) * (6 * 2 ^ (252 - r - 2 * k)) = 6 * 2 ^ 508 := by
      calc 2 ^ (256 + r + 2 * k) * (6 * 2 ^ (252 - r - 2 * k))
          = 6 * (2 ^ (256 + r + 2 * k) * 2 ^ (252 - r - 2 * k)) := by ring
        _ = 6 * 2 ^ ((256 + r + 2 * k) + (252 - r - 2 * k)) := by rw [← pow_add]
        _ = 6 * 2 ^ 508 := by congr 2; omega
    have h1pow : 2 ^ (256 + r + 2 * k) ≤ 2 ^ 508 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc 2 ^ (256 + 2 * k) * (2 ^ r - 1) * (6 * H.maxDeg + 1)
        ≤ 2 ^ (256 + 2 * k) * 2 ^ r * (6 * 2 ^ (252 - r - 2 * k) + 1) := by gcongr
      _ = 2 ^ (256 + r + 2 * k) * (6 * 2 ^ (252 - r - 2 * k) + 1) := by rw [hpow_rk]
      _ = 2 ^ (256 + r + 2 * k) * (6 * 2 ^ (252 - r - 2 * k)) + 2 ^ (256 + r + 2 * k) := by ring
      _ = 6 * 2 ^ 508 + 2 ^ (256 + r + 2 * k) := by rw [h6]
      _ ≤ 6 * 2 ^ 508 + 2 ^ 508 := Nat.add_le_add_left h1pow _
      _ = 7 * 2 ^ 508 := by ring
  have hcontra : 7 * 2 ^ 508 < (n - 1) * ((n - 1) - 2 ^ 255) := by decide
  omega

/-- DAG depth version of `secp256k1_r_bit_k_cut_lower_bound`: for ANY `1 ≤ r ≤ 255`, `k < r`,
`r + 2 * k ≤ 252`, every `k`-cut `MixedArithBoolDAG` computing `m % 2 ^ r` needs
**`253 - r - 2 * k ≤ D.wireDepth out`**. -/
theorem secp256k1_r_bit_k_cut_depth_lower_bound {w r k : ℕ} (hr1 : 1 ≤ r) (hr255 : r ≤ 255)
    (hkr : k < r) (hrk : r + 2 * k ≤ 252)
    (D : MixedArithBoolDAG p w k) (out : Fin w)
    (hD : ∀ m : ℕ, 1 ≤ m → m < n →
      D.evalWires (ptX m) (ptY m) out = some ((m % 2 ^ r : ℕ) : ZMod p)) :
    253 - r - 2 * k ≤ D.wireDepth out := by
  have hcol := D.hybrid_dag_collapses_to_2pow_k_regions out
  have hdeg := secp256k1_r_bit_k_cut_lower_bound hr1 hr255 hkr hrk (D.toHybrid out)
    (fun m hm1 hmn => hcol.2 (ptX m) (ptY m) ((m % 2 ^ r : ℕ) : ZMod p) (hD m hm1 hmn))
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireDepth out) ≤ 2 ^ (252 - r - 2 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Knife-Edge `r`-Bit Output vs `k`-Cut Sharpness Dichotomy on Bitcoin's `secp256k1`:**
Simultaneously certifies the exact exponential cliff at `k = r - 1 → r` across `r ∈ {2, 8, 32, 64}`:
* `r = 2` bits (`m % 4`): `k = 1` forces `D > 2^248`; `k = 2` collapses to `D = 0`.
* `r = 8` bits (`m % 256`, 1 byte): `k = 7` forces `D > 2^230`; `k = 8` collapses to `D = 0`.
* `r = 32` bits (`m % 2^32`, 1 word): `k = 31` forces `D > 2^158`; `k = 32` collapses to `D = 0`.
* `r = 64` bits (`m % 2^64`): `k = 63` forces `D > 2^62`; `k = 64` collapses to `D = 0`. -/
theorem secp256k1_r_bit_vs_k_cut_dichotomy :
    ((∀ H : HybridAlgBoolCircuit p 1,
        (∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 2 : ℕ) : ZMod p)) →
        2 ^ 248 < H.maxDeg) ∧
      (∃ H : HybridAlgBoolCircuit p 2, H.maxDeg = 0 ∧
        ∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 2 : ℕ) : ZMod p))) ∧
    ((∀ H : HybridAlgBoolCircuit p 7,
        (∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 8 : ℕ) : ZMod p)) →
        2 ^ 230 < H.maxDeg) ∧
      (∃ H : HybridAlgBoolCircuit p 8, H.maxDeg = 0 ∧
        ∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 8 : ℕ) : ZMod p))) ∧
    ((∀ H : HybridAlgBoolCircuit p 31,
        (∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 32 : ℕ) : ZMod p)) →
        2 ^ 158 < H.maxDeg) ∧
      (∃ H : HybridAlgBoolCircuit p 32, H.maxDeg = 0 ∧
        ∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 32 : ℕ) : ZMod p))) ∧
    ((∀ H : HybridAlgBoolCircuit p 63,
        (∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 64 : ℕ) : ZMod p)) →
        2 ^ 62 < H.maxDeg) ∧
      (∃ H : HybridAlgBoolCircuit p 64, H.maxDeg = 0 ∧
        ∀ m, 1 ≤ m → m < n → H.evalOpt (ptX m) (ptY m) = some ((m % 2 ^ 64 : ℕ) : ZMod p))) :=
  ⟨⟨fun H h => secp256k1_r_bit_k_cut_lower_bound (r := 2) (k := 1) (by decide) (by decide)
      (by decide) (by decide) H h, r_bit_r_cut_trivial_upper_bound 2⟩,
   ⟨fun H h => secp256k1_r_bit_k_cut_lower_bound (r := 8) (k := 7) (by decide) (by decide)
      (by decide) (by decide) H h, r_bit_r_cut_trivial_upper_bound 8⟩,
   ⟨fun H h => secp256k1_r_bit_k_cut_lower_bound (r := 32) (k := 31) (by decide) (by decide)
      (by decide) (by decide) H h, r_bit_r_cut_trivial_upper_bound 32⟩,
   ⟨fun H h => secp256k1_r_bit_k_cut_lower_bound (r := 64) (k := 63) (by decide) (by decide)
      (by decide) (by decide) H h, r_bit_r_cut_trivial_upper_bound 64⟩⟩

end Secp256k1Bridge

/-! ## Section 3: General Prime-Order `j = 0` Curve Riemann–Roch Engine & `secp384k1` Bridge -/

section GeneralJ0CurveEngine

/-! ### 3A. Canonical Coordinates & Non-Zero `X`-Coordinate on Any Prime-Order `j = 0` Subgroup -/

/-- General `j = 0` short Weierstrass curve `y² = x³ + b` over `ZMod p`. -/
abbrev j0Curve (p : ℕ) (b : ZMod p) : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, 0, b⟩

/-- Affine chart of `j0Curve p b`. -/
abbrev j0AffCurve (p : ℕ) (b : ZMod p) : WeierstrassCurve.Affine (ZMod p) :=
  (j0Curve p b).toAffine

/-- `X`-coordinate of `m • G` on `y² = x³ + b` (and `0` if `m • G = 0`). -/
noncomputable def j0PtX {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (m : ℕ) : ZMod p :=
  match m • G with
  | 0 => 0
  | .some x _ _ => x

/-- `Y`-coordinate of `m • G` on `y² = x³ + b` (and `0` if `m • G = 0`). -/
noncomputable def j0PtY {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (m : ℕ) : ZMod p :=
  match m • G with
  | 0 => 0
  | .some _ y _ => y

/-- Rational function `(P, Q)` matches discrete logarithm at scalar `m` with respect to base point
`G` on `y² = x³ + b`. -/
def J0RatMatchesAt {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (P Q : MvPolynomial (Fin 2) (ZMod p)) (m : ℕ) : Prop :=
  MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q ≠ 0 ∧
  MvPolynomial.eval ![j0PtX G m, j0PtY G m] P / MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q =
    (m : ZMod p)

private theorem two_ne_zero_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem three_ne_zero_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem j0_Δ_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p} (hb : b ≠ 0) :
    (j0AffCurve p b).Δ ≠ 0 := by
  have hΔ : (j0AffCurve p b).Δ = -(432 : ZMod p) * b ^ 2 := by
    change (j0Curve p b).Δ = -(432 : ZMod p) * b ^ 2
    simp only [WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h2 := two_ne_zero_of_ge_five hp5
  have h3 := three_ne_zero_of_ge_five hp5
  have h432 : -(432 : ZMod p) ≠ 0 := by
    have heq : -(432 : ZMod p) = -((2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3) := by norm_num
    rw [heq]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 3 h3))
  exact mul_ne_zero h432 (pow_ne_zero 2 hb)

private theorem j0_negY {p : ℕ} {b : ZMod p} (x y : ZMod p) :
    (j0AffCurve p b).negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]
  change -y - 0 * x - 0 = -y
  ring

private theorem j0_equation_iff {p : ℕ} {b : ZMod p} (x y : ZMod p) :
    (j0AffCurve p b).Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + b ↔ y ^ 2 = x ^ 3 + b
  simp only [zero_mul, add_zero]

private theorem j0_nsmul_ne_zero {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    m • G ≠ 0 := by
  intro h0
  have hdvd : n ∣ m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
  have hle : n ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem j0Pt_spec {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ hns : (j0AffCurve p b).Nonsingular (j0PtX G m) (j0PtY G m),
      m • G = WeierstrassCurve.Affine.Point.some (j0PtX G m) (j0PtY G m) hns ∧
      j0PtY G m ≠ 0 ∧ j0PtY G m ^ 2 = j0PtX G m ^ 3 + b := by
  have hne : m • G ≠ 0 := j0_nsmul_ne_zero hord hm1 hmn
  cases hP : m • G with
  | zero => exact absurd hP hne
  | some x y hns =>
    have hx : j0PtX G m = x := by simp [j0PtX, hP]
    have hy : j0PtY G m = y := by simp [j0PtY, hP]
    subst hx; subst hy
    have hy0 : j0PtY G m ≠ 0 := by
      intro h0
      have h2G : (2 : ℕ) • (m • G) = 0 := by
        rw [hP, two_nsmul]
        apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
        rw [j0_negY, h0, neg_zero]
      rw [← mul_nsmul'] at h2G
      have hdvd : n ∣ 2 * m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h2G
      rcases hn_prime.dvd_mul.mp hdvd with h2 | hm
      · have := Nat.le_of_dvd (by decide) h2; omega
      · have := Nat.le_of_dvd (by omega) hm; omega
    exact ⟨hns, rfl, hy0, (j0_equation_iff _ _).mp hns.1⟩

private theorem j0Pt_neg {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    j0PtX G (n - m) = j0PtX G m ∧ j0PtY G (n - m) = -j0PtY G m := by
  obtain ⟨hns, hP, _, _⟩ := j0Pt_spec hn_prime hn3 hord hm1 hmn
  obtain ⟨hns', hP', _, _⟩ := j0Pt_spec hn_prime hn3 hord (m := n - m) (by omega) (by omega)
  have hsum : (n - m) • G + m • G = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hmn), ← hord, addOrderOf_nsmul_eq_zero]
  have hneg : (n - m) • G = -(m • G) := eq_neg_of_add_eq_zero_left hsum
  rw [hP', hP, WeierstrassCurve.Affine.Point.neg_some] at hneg
  have hinj := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hneg
  rwa [j0_negY] at hinj

/-- **10-Line Algebraic Non-Zero `X`-Coordinate Lemma (Zero Quadratic Reciprocity Required!):**
On ANY `j = 0` curve `y² = x³ + b` (`p ≥ 5`), any affine point `(0, y)` has order `3` (since
`slope = 0 ⇒ 2•(0, y) = (0, -y) = -(0, y)`), hence CANNOT lie in any prime-order subgroup
`⟨G⟩` of order `n > 3`! -/
private theorem j0PtX_ne_zero {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    j0PtX G m ≠ 0 := by
  intro hx0
  obtain ⟨hns, hP, hy, _⟩ := j0Pt_spec hn_prime hn3 hord hm1 hmn
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ge_five hp5
  have hy_neg : j0PtY G m ≠ (j0AffCurve p b).negY (j0PtX G m) (j0PtY G m) := by
    rw [j0_negY]
    intro h
    have : (2 : ZMod p) * j0PtY G m = 0 := by linear_combination h
    exact mul_ne_zero h2ne hy this
  have h2m : (2 : ℕ) • (m • G) = -(m • G) := by
    rw [hP, two_nsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_neg,
      WeierstrassCurve.Affine.Point.neg_some]
    have hsl : (j0AffCurve p b).slope (j0PtX G m) (j0PtX G m) (j0PtY G m) (j0PtY G m) = 0 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg, hx0]
      change (3 * 0 ^ 2 + 2 * 0 * 0 + 0 - 0 * j0PtY G m) / _ = 0
      simp
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rw [hsl, WeierstrassCurve.Affine.addX, hx0]
      change 0 ^ 2 + 0 * 0 - 0 - 0 - 0 = 0
      ring
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, j0_negY, hsl, hx0]
      simp
  have h3m : (3 * m) • G = 0 := by
    calc (3 * m) • G = (2 * m + m) • G := by congr 1; omega
      _ = (2 * m) • G + m • G := add_nsmul G (2 * m) m
      _ = (2 : ℕ) • (m • G) + m • G := by rw [mul_nsmul']
      _ = -(m • G) + m • G := by rw [h2m]
      _ = 0 := neg_add_cancel _
  have hdvd : n ∣ 3 * m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h3m
  rcases hn_prime.dvd_mul.mp hdvd with h3 | hm
  · have := Nat.le_of_dvd (by decide) h3; omega
  · have := Nat.le_of_dvd (by omega) hm; omega

private theorem j0_eq_or_eq_sub_of_ptX_eq {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    {k k₀ : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hk₀1 : 1 ≤ k₀) (hk₀n : k₀ < n)
    (hX : j0PtX G k = j0PtX G k₀) :
    k = k₀ ∨ k = n - k₀ := by
  obtain ⟨hns_k, hPk, _, _⟩ := j0Pt_spec hn_prime hn3 hord hk1 hkn
  obtain ⟨hns_0, hP0, _, _⟩ := j0Pt_spec hn_prime hn3 hord hk₀1 hk₀n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns_k) (h₂ := hns_0)).mp hX
  rw [← hPk, ← hP0] at hiff
  rcases hiff with heq | hneg
  · left
    rcases le_total k k₀ with hle | hle
    · have hsub : (k₀ - k) • G = 0 := by
        have hadd : (k₀ - k) • G + k • G = k₀ • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ k₀ - k := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k₀ - k) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hsub : (k - k₀) • G = 0 := by
        have hadd : (k - k₀) • G + k₀ • G = k • G := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [← heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ k - k₀ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (k - k₀) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  · right
    have hsum : (k + k₀) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
    have hdvd : n ∣ k + k₀ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsum
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left n hq2; omega
        · omega
    subst hq1; omega

/-! ### 3B. Function Field `K_b = 𝔽_p(X)[Y] / (Y² - (X³ + b))` & Generic-Point Transcendence -/

private noncomputable def j0hP {p : ℕ} (b : ZMod p) : (ZMod p)[X] :=
  Polynomial.X ^ 3 + Polynomial.C b

private theorem j0hP_natDegree {p : ℕ} [Fact p.Prime] (b : ZMod p) : (j0hP b).natDegree = 3 := by
  unfold j0hP
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

private theorem j0hP_ne_zero {p : ℕ} [Fact p.Prime] (b : ZMod p) : j0hP b ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [j0hP_natDegree b, Polynomial.natDegree_zero] at this
  omega

private theorem j0_curve_norm_ne_zero {p : ℕ} [Fact p.Prime] (b : ZMod p)
    {L₀ L₁ : (ZMod p)[X]} (h : L₀ ≠ 0 ∨ L₁ ≠ 0) :
    L₀ ^ 2 - j0hP b * L₁ ^ 2 ≠ 0 := by
  by_cases hL₁ : L₁ = 0
  · rcases h with hL₀ | hL₁'
    · subst hL₁; simpa using pow_ne_zero 2 hL₀
    · exact absurd hL₁ hL₁'
  · intro h0
    have hEq : L₀ ^ 2 = j0hP b * L₁ ^ 2 := sub_eq_zero.mp h0
    have hRHS_ne : j0hP b * L₁ ^ 2 ≠ 0 := mul_ne_zero (j0hP_ne_zero b) (pow_ne_zero 2 hL₁)
    have hL₀ : L₀ ≠ 0 := by
      intro h0'
      rw [h0', zero_pow (by decide)] at hEq
      exact hRHS_ne hEq.symm
    have hdeg := congrArg Polynomial.natDegree hEq
    rw [Polynomial.natDegree_mul (j0hP_ne_zero b) (pow_ne_zero 2 hL₁),
      j0hP_natDegree b, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
    omega

private noncomputable def j0FIrred {p : ℕ} [Fact p.Prime] (b : ZMod p) : (RatFunc (ZMod p))[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (j0hP b))

private theorem j0FIrred_irreducible {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    Irreducible (j0FIrred b) := by
  have hmon : (j0FIrred b).Monic :=
    Polynomial.monic_X_pow_sub_C (R := RatFunc (ZMod p)) _ (by decide)
  have hdeg : (j0FIrred b).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (R := RatFunc (ZMod p)) _
  have hne : j0FIrred b ≠ 0 := hmon.ne_zero
  refine ⟨fun hu => ?_, fun a₁ a₂ hab => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · by_cases ha : a₁.natDegree = 0
    · left
      have ha_ne : a₁ ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply ha_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]))
    · by_cases hb' : a₂.natDegree = 0
      · right
        have hb_ne : a₂ ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb']
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hb_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hb', hc, map_zero]))
      · exfalso
        have ha_ne : a₁ ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
        have hb_ne : a₂ ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
        have hsum : a₁.natDegree + a₂.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
        have ha1 : a₁.natDegree = 1 := by omega
        obtain ⟨u, hu⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree ha_ne, ha1]; rfl)
        have hroot : (j0FIrred b).eval u = 0 := by
          rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hu, zero_mul]
        simp only [j0FIrred, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        have hnum_div : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u.num /
            algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u.denom = u := RatFunc.num_div_denom u
        have hden_ne : u.denom ≠ 0 := RatFunc.denom_ne_zero u
        have hdenF_ne : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero hden_ne
        rw [← hnum_div] at hroot
        have heqF : algebraMap (ZMod p)[X] (RatFunc (ZMod p))
            (u.num ^ 2 - j0hP b * u.denom ^ 2) = 0 := by
          rw [map_sub, map_pow, map_mul, map_pow, ← hroot]
          field_simp [hdenF_ne]
          ring
        have heqP : u.num ^ 2 - j0hP b * u.denom ^ 2 = 0 :=
          RatFunc.algebraMap_injective (K := ZMod p) (heqF.trans (map_zero _).symm)
        exact j0_curve_norm_ne_zero b (Or.inr hden_ne) heqP

private theorem j0_generic_shift_transcendental {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) (G : (j0AffCurve p b).Point) (r m : ℕ) :
    letI : Fact (Irreducible (j0FIrred b)) := ⟨j0FIrred_irreducible b⟩
    let K := AdjoinRoot (j0FIrred b)
    let E_K := (j0AffCurve p b).baseChange K
    let ι : ZMod p →+* K := algebraMap (ZMod p) K
    let X_K : K := AdjoinRoot.of (j0FIrred b) RatFunc.X
    let Y_K : K := AdjoinRoot.root (j0FIrred b)
    have hYK : Y_K ^ 2 = X_K ^ 3 + ι b := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of (j0FIrred b)) Y_K
          (Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (j0hP b))) = 0 :=
        AdjoinRoot.eval₂_root (j0FIrred b)
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        sub_eq_zero] at h0
      have hhP_F : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (j0hP b) =
          RatFunc.X ^ 3 + RatFunc.C b := by
        simp only [j0hP, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hhP_F, map_add, map_pow] at h0
      exact h0
    have hEK_Δ : E_K.Δ ≠ 0 := by
      have hmap : E_K.Δ = ι (j0AffCurve p b).Δ := WeierstrassCurve.map_Δ (j0AffCurve p b) ι
      rw [hmap]
      intro h0
      exact j0_Δ_ne_zero hp5 hb (ι.injective (h0.trans (map_zero ι).symm))
    have hPgen_ns : E_K.Nonsingular X_K Y_K :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hEK_Δ).mp (by
        rw [WeierstrassCurve.Affine.equation_iff]
        change Y_K ^ 2 + ι 0 * X_K * Y_K + ι 0 * Y_K =
          X_K ^ 3 + ι 0 * X_K ^ 2 + ι 0 * X_K + ι b
        simp only [map_zero, zero_mul, add_zero]
        exact hYK)
    let P_gen : E_K.Point := .some X_K Y_K hPgen_ns
    let liftPt : (j0AffCurve p b).Point →+ E_K.Point :=
      WeierstrassCurve.Affine.Point.baseChange (W' := j0AffCurve p b) (ZMod p) K
    ∃ (x y : K) (hns : E_K.Nonsingular x y),
      P_gen + m • liftPt (r • G) = .some x y hns ∧ ¬ IsAlgebraic (ZMod p) x := by
  let _instIrred : Fact (Irreducible (j0FIrred b)) := ⟨j0FIrred_irreducible b⟩
  set K := AdjoinRoot (j0FIrred b)
  set E_K := (j0AffCurve p b).baseChange K
  set ι : ZMod p →+* K := algebraMap (ZMod p) K
  set X_K : K := AdjoinRoot.of (j0FIrred b) RatFunc.X
  set Y_K : K := AdjoinRoot.root (j0FIrred b)
  have hXK_tr : ¬ IsAlgebraic (ZMod p) X_K := by
    rintro ⟨q, hq_ne, hq_eval⟩
    have haeval_F : Polynomial.aeval RatFunc.X q = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q := by
      have hhom : Polynomial.aeval (R := ZMod p) RatFunc.X =
          IsScalarTower.toAlgHom (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)) := by
        apply Polynomial.algHom_ext; simp [RatFunc.algebraMap_X]
      exact congrArg (fun φ => φ q) hhom
    have haeval_K : Polynomial.aeval X_K q =
        algebraMap (RatFunc (ZMod p)) K (Polynomial.aeval RatFunc.X q) := by
      have hX : X_K = algebraMap (RatFunc (ZMod p)) K RatFunc.X := rfl
      rw [hX, Polynomial.aeval_algebraMap_apply]
    rw [haeval_K, haeval_F] at hq_eval
    have hF0 : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q = 0 :=
      (RingHom.injective (algebraMap (RatFunc (ZMod p)) K)) (hq_eval.trans (map_zero _).symm)
    exact hq_ne (RatFunc.algebraMap_injective (K := ZMod p) (hF0.trans (map_zero _).symm))
  have hEK_a₁ : E_K.a₁ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₂ : E_K.a₂ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₃ : E_K.a₃ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₄ : E_K.a₄ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₆ : E_K.a₆ = ι b := rfl
  have hEK_negY : ∀ x y : K, E_K.negY x y = -y := fun x y => by
    rw [WeierstrassCurve.Affine.negY, hEK_a₁, hEK_a₃]; ring
  have hEK_eq : ∀ x y : K, E_K.Equation x y ↔ y ^ 2 = x ^ 3 + ι b := fun x y => by
    rw [WeierstrassCurve.Affine.equation_iff, hEK_a₁, hEK_a₂, hEK_a₃, hEK_a₄, hEK_a₆]; simp
  let IsAlgPt : E_K.Point → Prop := fun P =>
    match P with
    | 0 => True
    | .some x y _ => IsAlgebraic (ZMod p) x ∧ IsAlgebraic (ZMod p) y
  have hAlg_div : ∀ {x₁ x₂ : K}, IsAlgebraic (ZMod p) x₁ → IsAlgebraic (ZMod p) x₂ →
      IsAlgebraic (ZMod p) (x₁ / x₂) := fun h₁ h₂ => by rw [div_eq_mul_inv]; exact h₁.mul h₂.inv
  have hAlg_sq : ∀ {x y : K}, IsAlgebraic (ZMod p) x → y ^ 2 = x ^ 3 + ι b →
      IsAlgebraic (ZMod p) y := by
    intro x y hx hc
    have hsq : IsAlgebraic (ZMod p) (y ^ 2) := by
      rw [hc]; exact (hx.pow 3).add (isAlgebraic_algebraMap b)
    rcases hsq with ⟨q, hq_ne, hq_eval⟩
    refine ⟨q.comp (Polynomial.X ^ 2), ?_, ?_⟩
    · intro h0
      by_cases hdeg : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.C_comp] at h0
        exact hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0])
      · have hcd := Polynomial.natDegree_comp (p := q) (q := (Polynomial.X ^ 2 : (ZMod p)[X]))
        rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hcd; omega
    · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]; exact hq_eval
  have hAlg_neg : ∀ {P : E_K.Point}, IsAlgPt P → IsAlgPt (-P) := by
    intro P hP
    cases P with
    | zero => trivial
    | some x y h =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact ⟨hP.1, by rw [hEK_negY]; exact hP.2.neg⟩
  have hAlg_add : ∀ {P₁ P₂ : E_K.Point}, IsAlgPt P₁ → IsAlgPt P₂ → IsAlgPt (P₁ + P₂) := by
    intro P₁ P₂ h₁ h₂
    cases P₁ with
    | zero => rw [show (WeierstrassCurve.Affine.Point.zero : E_K.Point) = 0 from rfl, zero_add]; exact h₂
    | some x₁ y₁ hn₁ =>
      cases P₂ with
      | zero => rw [show (WeierstrassCurve.Affine.Point.zero : E_K.Point) = 0 from rfl, add_zero]; exact h₁
      | some x₂ y₂ hn₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = E_K.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; trivial
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hslope : IsAlgebraic (ZMod p) (E_K.slope x₁ x₂ y₁ y₂) := by
            unfold WeierstrassCurve.Affine.slope
            split_ifs
            · exact isAlgebraic_zero
            · rw [hEK_a₁, hEK_a₂, hEK_a₄, hEK_negY]
              exact hAlg_div
                ((((isAlgebraic_natCast 3).mul (h₁.1.pow 2)).add
                  (((isAlgebraic_natCast 2).mul isAlgebraic_zero).mul h₁.1)).add
                  isAlgebraic_zero |>.sub (isAlgebraic_zero.mul h₁.2))
                (h₁.2.sub h₁.2.neg)
            · exact hAlg_div (h₁.2.sub h₂.2) (h₁.1.sub h₂.1)
          have haddX : IsAlgebraic (ZMod p) (E_K.addX x₁ x₂ (E_K.slope x₁ x₂ y₁ y₂)) := by
            rw [WeierstrassCurve.Affine.addX, hEK_a₁, hEK_a₂]
            exact (((hslope.pow 2).add (isAlgebraic_zero.mul hslope)).sub isAlgebraic_zero).sub
              h₁.1 |>.sub h₂.1
          have haddY : IsAlgebraic (ZMod p) (E_K.addY x₁ x₂ y₁ (E_K.slope x₁ x₂ y₁ y₂)) := by
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hEK_negY]
            exact ((hslope.mul (haddX.sub h₁.1)).add h₁.2).neg
          exact ⟨haddX, haddY⟩
  dsimp only
  set liftPt : (j0AffCurve p b).Point →+ E_K.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := j0AffCurve p b) (ZMod p) K
  have hAlg_lift : ∀ Q : (j0AffCurve p b).Point, IsAlgPt (liftPt Q) := by
    intro Q
    cases Q with
    | zero => trivial
    | some x y h =>
      exact ⟨isAlgebraic_algebraMap x, isAlgebraic_algebraMap y⟩
  have hshift_alg : IsAlgPt (-(m • liftPt (r • G))) := by
    apply hAlg_neg
    rw [← map_nsmul]
    exact hAlg_lift _
  set P_gen : E_K.Point := .some X_K Y_K _
  have hgen_not_alg : ¬ IsAlgPt P_gen := fun h => hXK_tr h.1
  have hPm_not_alg : ¬ IsAlgPt (P_gen + m • liftPt (r • G)) := by
    intro hPm
    apply hgen_not_alg
    have hrec : P_gen = (P_gen + m • liftPt (r • G)) + -(m • liftPt (r • G)) :=
      (add_neg_cancel_right _ _).symm
    rw [hrec]
    exact hAlg_add hPm hshift_alg
  cases hPm : P_gen + m • liftPt (r • G) with
  | zero => exact absurd (by rw [hPm]; trivial) hPm_not_alg
  | some x y hns =>
    refine ⟨x, y, hns, rfl, fun hx => ?_⟩
    apply hPm_not_alg
    rw [hPm]
    exact ⟨hx, hAlg_sq hx ((hEK_eq x y).mp hns.1)⟩

/-! ### 3C. Polymorphic Curve-Ring Shift Algebra, General-`b` `VanishesAtR` & Multiplicity-2 Roots -/

private noncomputable def j0ReduceA {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 0 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
    else 0

private noncomputable def j0ReduceB {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) :
    (ZMod p)[X] :=
  ∑ m ∈ P.support,
    if m 1 % 2 = 1 then
      Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) * (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)
    else 0

private theorem j0_eval_reduce_eq {p : ℕ} (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p))
    {x y : ZMod p} (hcurve : y ^ 2 = x ^ 3 + b) :
    MvPolynomial.eval ![x, y] P =
      (j0ReduceA b P).eval x + y * (j0ReduceB b P).eval x := by
  rw [MvPolynomial.eval_eq', j0ReduceA, j0ReduceB, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + b) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, mul_assoc]
  · simp [h1]; ring

private theorem j0_natDegree_sum_le {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem j0_two_mul_natDegree_reduceA_le {p : ℕ} (b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) :
    2 * (j0ReduceA b P).natDegree ≤ 3 * P.totalDegree := by
  have hdeg : (j0ReduceA b P).natDegree ≤ 3 * P.totalDegree / 2 := by
    apply j0_natDegree_sum_le
    intro m hm
    split_ifs
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      have hqpow : ((Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
        Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              have hC0 : (Polynomial.C (P.coeff m) : (ZMod p)[X]).natDegree = 0 :=
                Polynomial.natDegree_C _
              have hX0 : (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree ≤ m 0 :=
                Polynomial.natDegree_X_pow_le _
              rw [hC0]
              exact Nat.add_le_add (Nat.add_le_add_left hX0 0) (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

private theorem j0_two_mul_natDegree_reduceB_add_three_le {p : ℕ} (b : ZMod p)
    (P : MvPolynomial (Fin 2) (ZMod p)) (hB : j0ReduceB b P ≠ 0) :
    2 * (j0ReduceB b P).natDegree + 3 ≤ 3 * P.totalDegree := by
  have hP_pos : 1 ≤ P.totalDegree := by
    by_contra h0
    have htd0 : P.totalDegree = 0 := by omega
    apply hB
    unfold j0ReduceB
    refine Finset.sum_eq_zero fun m hm => ?_
    have hsum : m 0 + m 1 ≤ P.totalDegree := by
      have h := MvPolynomial.le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
    have hm1 : m 1 = 0 := by omega
    simp [hm1]
  have hdeg : (j0ReduceB b P).natDegree ≤ (3 * P.totalDegree - 3) / 2 := by
    apply j0_natDegree_sum_le
    intro m hm
    split_ifs with hodd
    · have hsum : m 0 + m 1 ≤ P.totalDegree := by
        have h := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      have h3 : (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree ≤ 3 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) (by simp))
      have hqpow : ((Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]) ^ (m 1 / 2)).natDegree ≤
          (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
        Polynomial.natDegree_pow_le
      have hterm : (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
          (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree ≤ m 0 + 3 * (m 1 / 2) := by
        calc (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0) *
                (Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree
            ≤ (Polynomial.C (P.coeff m) * Polynomial.X ^ (m 0)).natDegree +
                ((Polynomial.X ^ 3 + Polynomial.C b) ^ (m 1 / 2)).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ ((Polynomial.C (P.coeff m)).natDegree +
                (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree) +
                (m 1 / 2) * (Polynomial.X ^ 3 + Polynomial.C b : (ZMod p)[X]).natDegree :=
              Nat.add_le_add Polynomial.natDegree_mul_le hqpow
          _ ≤ (0 + m 0) + (m 1 / 2) * 3 := by
              have hC0 : (Polynomial.C (P.coeff m) : (ZMod p)[X]).natDegree = 0 :=
                Polynomial.natDegree_C _
              have hX0 : (Polynomial.X ^ (m 0) : (ZMod p)[X]).natDegree ≤ m 0 :=
                Polynomial.natDegree_X_pow_le _
              rw [hC0]
              exact Nat.add_le_add (Nat.add_le_add_left hX0 0) (Nat.mul_le_mul_left _ h3)
          _ = m 0 + 3 * (m 1 / 2) := by ring
      omega
    · simp
  omega

private abbrev J0CE (p : ℕ) : Type := (ZMod p)[X] × (ZMod p)[X]
private noncomputable def j0Add {p : ℕ} (u v : J0CE p) : J0CE p := (u.1 + v.1, u.2 + v.2)
private noncomputable def j0Sub {p : ℕ} (u v : J0CE p) : J0CE p := (u.1 - v.1, u.2 - v.2)
private noncomputable def j0Mul {p : ℕ} (b : ZMod p) (u v : J0CE p) : J0CE p :=
  (u.1 * v.1 + j0hP b * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
private noncomputable def j0Scale {p : ℕ} (s : (ZMod p)[X]) (u : J0CE p) : J0CE p :=
  (s * u.1, s * u.2)
private noncomputable def j0Pow {p : ℕ} (b : ZMod p) (u : J0CE p) : ℕ → J0CE p
  | 0 => (1, 0)
  | i + 1 => j0Mul b (j0Pow b u i) u
private noncomputable def j0Sum {p : ℕ} (m : ℕ) (g : ℕ → J0CE p) : J0CE p :=
  (∑ i ∈ Finset.range m, (g i).1, ∑ i ∈ Finset.range m, (g i).2)
private noncomputable def j0Norm {p : ℕ} (b : ZMod p) (u : J0CE p) : (ZMod p)[X] :=
  u.1 ^ 2 - j0hP b * u.2 ^ 2
private noncomputable def j0EvalHom {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u : J0CE p) (x y : L) : L :=
  u.1.eval₂ φ x + y * u.2.eval₂ φ x
private noncomputable def j0LinR {p : ℕ} (xR : ZMod p) : (ZMod p)[X] :=
  Polynomial.X - Polynomial.C xR
private noncomputable def j0ShiftXNum {p : ℕ} (b xR yR : ZMod p) : J0CE p :=
  (Polynomial.C xR * Polynomial.X ^ 2 + Polynomial.C (xR ^ 2) * Polynomial.X + Polynomial.C (2 * b),
   Polynomial.C (-2 * yR))
private noncomputable def j0ShiftYNum {p : ℕ} (b xR yR : ZMod p) : J0CE p :=
  (Polynomial.C yR * (Polynomial.X ^ 3 + Polynomial.C (3 * xR) * Polynomial.X ^ 2 + Polynomial.C (4 * b)),
   -Polynomial.C (3 * xR ^ 2) * Polynomial.X - Polynomial.C (xR ^ 3 + 4 * b))

private noncomputable def j0LiftShift {p : ℕ} (b xR yR : ZMod p) (E : ℕ) (u : J0CE p) : J0CE p :=
  let tA := j0Sum (u.1.natDegree + 1) fun i =>
    j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i)) (j0Pow b (j0ShiftXNum b xR yR) i)
  let tB :=
    if u.2 = 0 then (0, 0)
    else j0Sum (u.2.natDegree + 1) fun i =>
      j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
        (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))
  j0Add tA tB

private theorem j0Mul_comm {p : ℕ} (b : ZMod p) (u v : J0CE p) : j0Mul b u v = j0Mul b v u := by
  apply Prod.ext <;> dsimp only [j0Mul] <;> ring
private theorem j0Mul_assoc {p : ℕ} (b : ZMod p) (u v w : J0CE p) :
    j0Mul b (j0Mul b u v) w = j0Mul b u (j0Mul b v w) := by
  apply Prod.ext <;> dsimp only [j0Mul] <;> ring
private theorem j0Mul_add {p : ℕ} (b : ZMod p) (u v w : J0CE p) :
    j0Mul b u (j0Add v w) = j0Add (j0Mul b u v) (j0Mul b u w) := by
  apply Prod.ext <;> dsimp only [j0Mul, j0Add] <;> ring
private theorem j0Mul_sub {p : ℕ} (b : ZMod p) (u v w : J0CE p) :
    j0Mul b u (j0Sub v w) = j0Sub (j0Mul b u v) (j0Mul b u w) := by
  apply Prod.ext <;> dsimp only [j0Mul, j0Sub] <;> ring
private theorem j0Mul_scale {p : ℕ} (b : ZMod p) (s : (ZMod p)[X]) (u v : J0CE p) :
    j0Mul b u (j0Scale s v) = j0Scale s (j0Mul b u v) := by
  apply Prod.ext <;> dsimp only [j0Mul, j0Scale] <;> ring
private theorem j0Pow_add {p : ℕ} (b : ZMod p) (u : J0CE p) (a : ℕ) :
    ∀ k : ℕ, j0Pow b u (a + k) = j0Mul b (j0Pow b u a) (j0Pow b u k)
  | 0 => by rw [Nat.add_zero]; apply Prod.ext <;> dsimp only [j0Pow, j0Mul] <;> ring
  | k + 1 => by rw [Nat.add_succ, j0Pow, j0Pow, j0Pow_add b u a k, j0Mul_assoc]
private theorem j0Norm_mul {p : ℕ} (b : ZMod p) (u v : J0CE p) :
    j0Norm b (j0Mul b u v) = j0Norm b u * j0Norm b v := by
  dsimp only [j0Norm, j0Mul]; ring
private theorem j0Norm_pow {p : ℕ} (b : ZMod p) (u : J0CE p) :
    ∀ k : ℕ, j0Norm b (j0Pow b u k) = j0Norm b u ^ k
  | 0 => by dsimp only [j0Pow, j0Norm]; ring
  | k + 1 => by rw [j0Pow, j0Norm_mul, j0Norm_pow b u k, pow_succ]

private theorem j0EvalHom_add {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u v : J0CE p) (x y : L) :
    j0EvalHom φ (j0Add u v) x y = j0EvalHom φ u x y + j0EvalHom φ v x y := by
  simp only [j0EvalHom, j0Add, Polynomial.eval₂_add]; ring
private theorem j0EvalHom_sub {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (u v : J0CE p) (x y : L) :
    j0EvalHom φ (j0Sub u v) x y = j0EvalHom φ u x y - j0EvalHom φ v x y := by
  simp only [j0EvalHom, j0Sub, Polynomial.eval₂_sub]; ring
private theorem j0EvalHom_scale {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (s : (ZMod p)[X]) (u : J0CE p) (x y : L) :
    j0EvalHom φ (j0Scale s u) x y = s.eval₂ φ x * j0EvalHom φ u x y := by
  simp only [j0EvalHom, j0Scale, Polynomial.eval₂_mul]; ring
private theorem j0EvalHom_mul {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (b : ZMod p) (u v : J0CE p) {x y : L} (hcurve : y ^ 2 = x ^ 3 + φ b) :
    j0EvalHom φ (j0Mul b u v) x y = j0EvalHom φ u x y * j0EvalHom φ v x y := by
  simp only [j0EvalHom, j0Mul, j0hP, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  linear_combination -(u.2.eval₂ φ x * v.2.eval₂ φ x) * hcurve
private theorem j0EvalHom_pow {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (b : ZMod p) (u : J0CE p) {x y : L} (hcurve : y ^ 2 = x ^ 3 + φ b) :
    ∀ i : ℕ, j0EvalHom φ (j0Pow b u i) x y = (j0EvalHom φ u x y) ^ i
  | 0 => by simp [j0Pow, j0EvalHom]
  | i + 1 => by rw [j0Pow, j0EvalHom_mul φ b _ _ hcurve, j0EvalHom_pow φ b u hcurve i, pow_succ]
private theorem j0EvalHom_sum {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (m : ℕ) (g : ℕ → J0CE p) (x y : L) :
    j0EvalHom φ (j0Sum m g) x y = ∑ i ∈ Finset.range m, j0EvalHom φ (g i) x y := by
  simp only [j0Sum, j0EvalHom, Polynomial.eval₂_finsetSum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

private theorem j0_affCurve_map_add_coords {p : ℕ} [Fact p.Prime] {b : ZMod p}
    {L : Type*} [Field L] [DecidableEq L] (φ : ZMod p →+* L)
    {x y : L} {xR yR : ZMod p}
    (h₁ : ((j0AffCurve p b).map φ).Nonsingular x y)
    (h₂ : ((j0AffCurve p b).map φ).Nonsingular (φ xR) (φ yR))
    (hxne : x ≠ φ xR) :
    ∃ h₃ : ((j0AffCurve p b).map φ).Nonsingular
      (j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2)
      (j0EvalHom φ (j0ShiftYNum b xR yR) x y / (x - φ xR) ^ 3),
      WeierstrassCurve.Affine.Point.some x y h₁ +
          WeierstrassCurve.Affine.Point.some (φ xR) (φ yR) h₂ =
        WeierstrassCurve.Affine.Point.some
          (j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2)
          (j0EvalHom φ (j0ShiftYNum b xR yR) x y / (x - φ xR) ^ 3) h₃ := by
  have ha₁ : ((j0AffCurve p b).map φ).a₁ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₂ : ((j0AffCurve p b).map φ).a₂ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₃ : ((j0AffCurve p b).map φ).a₃ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₄ : ((j0AffCurve p b).map φ).a₄ = 0 := by change φ 0 = 0; exact map_zero φ
  have ha₆ : ((j0AffCurve p b).map φ).a₆ = φ b := rfl
  have hck : y ^ 2 = x ^ 3 + φ b := by
    have := (WeierstrassCurve.Affine.equation_iff (W := (j0AffCurve p b).map φ) x y).mp h₁.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this; linear_combination this
  have hcr : (φ yR) ^ 2 = (φ xR) ^ 3 + φ b := by
    have := (WeierstrassCurve.Affine.equation_iff (W := (j0AffCurve p b).map φ) (φ xR) (φ yR)).mp h₂.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this; linear_combination this
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  have hsl : ((j0AffCurve p b).map φ).slope x (φ xR) y (φ yR) = (y - φ yR) / (x - φ xR) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hxNum_val : j0EvalHom φ (j0ShiftXNum b xR yR) x y =
      φ xR * x ^ 2 + (φ xR) ^ 2 * x + 2 * φ b - 2 * φ yR * y := by
    simp only [j0EvalHom, j0ShiftXNum, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_ofNat,
      Polynomial.eval₂_neg, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hyNum_val : j0EvalHom φ (j0ShiftYNum b xR yR) x y =
      (y - φ yR) * (x * (x - φ xR) ^ 2 - j0EvalHom φ (j0ShiftXNum b xR yR) x y) -
        y * (x - φ xR) ^ 3 := by
    rw [hxNum_val]
    simp only [j0EvalHom, j0ShiftYNum, Polynomial.eval₂_sub, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_neg, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, Polynomial.eval₂_ofNat, map_add, map_mul, map_pow, map_ofNat]
    linear_combination -2 * φ yR * hck + 2 * y * hcr
  have hx' : ((j0AffCurve p b).map φ).addX x (φ xR)
      (((j0AffCurve p b).map φ).slope x (φ xR) y (φ yR)) =
      j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2 := by
    rw [hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂, hxNum_val]
    apply mul_right_cancel₀ (pow_ne_zero 2 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    have hsq : ((y - φ yR) / (x - φ xR)) ^ 2 * (x - φ xR) ^ 2 = (y - φ yR) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    linear_combination hsq + hck + hcr
  have hy' : ((j0AffCurve p b).map φ).addY x (φ xR) y
      (((j0AffCurve p b).map φ).slope x (φ xR) y (φ yR)) =
      j0EvalHom φ (j0ShiftYNum b xR yR) x y / (x - φ xR) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha₁, ha₃, hx', hsl, hyNum_val]
    apply mul_right_cancel₀ (pow_ne_zero 3 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdx)]
    have h1 : (y - φ yR) / (x - φ xR) * (x - φ xR) = y - φ yR := div_mul_cancel₀ _ hdx
    have h2 : j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2 * (x - φ xR) ^ 2 =
        j0EvalHom φ (j0ShiftXNum b xR yR) x y := div_mul_cancel₀ _ (pow_ne_zero 2 hdx)
    have hprod : (y - φ yR) / (x - φ xR) *
        (j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3 =
        (y - φ yR) * (j0EvalHom φ (j0ShiftXNum b xR yR) x y - x * (x - φ xR) ^ 2) := by
      calc (y - φ yR) / (x - φ xR) *
            (j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3
          = ((y - φ yR) / (x - φ xR) * (x - φ xR)) *
              ((j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2 * (x - φ xR) ^ 2) -
                x * (x - φ xR) ^ 2) := by ring
        _ = (y - φ yR) * (j0EvalHom φ (j0ShiftXNum b xR yR) x y - x * (x - φ xR) ^ 2) := by
            rw [h1, h2]
    linear_combination -hprod
  have hns₃ : ((j0AffCurve p b).map φ).Nonsingular
      (j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2)
      (j0EvalHom φ (j0ShiftYNum b xR yR) x y / (x - φ xR) ^ 3) := by
    rw [← hx', ← hy']
    exact ((j0AffCurve p b).map φ).nonsingular_add h₁ h₂ (fun h => hxne h.1)
  refine ⟨hns₃, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx', hy'⟩

private theorem j0EvalHom_liftShift {p : ℕ} {L : Type*} [Field L] (φ : ZMod p →+* L)
    {b xR yR : ZMod p} {E : ℕ} {u : J0CE p}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E)
    {x y : L} (hcurve : y ^ 2 = x ^ 3 + φ b) (hxne : x ≠ φ xR) :
    j0EvalHom φ (j0LiftShift b xR yR E u) x y =
      (x - φ xR) ^ E *
        j0EvalHom φ u
          (j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2)
          (j0EvalHom φ (j0ShiftYNum b xR yR) x y / (x - φ xR) ^ 3) := by
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  have hlin : (j0LinR xR).eval₂ φ x = x - φ xR := by
    simp [j0LinR, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  set x' := j0EvalHom φ (j0ShiftXNum b xR yR) x y / (x - φ xR) ^ 2
  set y' := j0EvalHom φ (j0ShiftYNum b xR yR) x y / (x - φ xR) ^ 3
  unfold j0LiftShift
  rw [j0EvalHom_add]
  have htA : j0EvalHom φ (j0Sum (u.1.natDegree + 1) fun i =>
      j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
        (j0Pow b (j0ShiftXNum b xR yR) i)) x y = (x - φ xR) ^ E * u.1.eval₂ φ x' := by
    rw [j0EvalHom_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [j0EvalHom_scale, j0EvalHom_pow φ b _ hcurve, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, hlin]
    simp only [x', div_pow, ← pow_mul]
    have hpow : (x - φ xR) ^ E = (x - φ xR) ^ (E - 2 * i) * (x - φ xR) ^ (2 * i) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    have hne : (x - φ xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
    field_simp [hne]
  have htB : j0EvalHom φ (if u.2 = 0 then (0, 0) else j0Sum (u.2.natDegree + 1) fun i =>
      j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
        (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))) x y =
      (x - φ xR) ^ E * (y' * u.2.eval₂ φ x') := by
    by_cases hB0 : u.2 = 0
    · simp [hB0, j0EvalHom]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      rw [j0EvalHom_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [j0EvalHom_scale, j0EvalHom_mul φ b _ _ hcurve, j0EvalHom_pow φ b _ hcurve,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, hlin]
      simp only [x', y', div_pow, ← pow_mul]
      have hpow : (x - φ xR) ^ E =
          (x - φ xR) ^ (E - (2 * i + 3)) * ((x - φ xR) ^ 3 * (x - φ xR) ^ (2 * i)) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]
      have hne3 : (x - φ xR) ^ 3 ≠ 0 := pow_ne_zero 3 hdx
      have hne2i : (x - φ xR) ^ (2 * i) ≠ 0 := pow_ne_zero _ hdx
      field_simp [hne3, hne2i]
  rw [htA, htB]
  unfold j0EvalHom
  ring

private theorem j0LinR_pow_natDegree_le {p : ℕ} (xR : ZMod p) (m : ℕ) :
    (j0LinR xR ^ m).natDegree ≤ m := by
  have h1 : (j0LinR xR).natDegree ≤ 1 := by
    unfold j0LinR
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
  exact le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left m h1)

private theorem j0ShiftXNum_deg {p : ℕ} (b xR yR : ZMod p) :
    (j0ShiftXNum b xR yR).1.natDegree ≤ 2 ∧ (j0ShiftXNum b xR yR).2.natDegree = 0 := by
  dsimp only [j0ShiftXNum]
  refine ⟨?_, Polynomial.natDegree_C _⟩
  refine le_trans (Polynomial.natDegree_add_le _ _)
    (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 2))
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans Polynomial.natDegree_mul_le (by
      rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_pow_le 2)
  · exact le_trans Polynomial.natDegree_mul_le (by
      rw [Polynomial.natDegree_C, zero_add]; exact le_trans Polynomial.natDegree_X_le (by decide))

private theorem j0ShiftYNum_deg {p : ℕ} (b xR yR : ZMod p) :
    (j0ShiftYNum b xR yR).1.natDegree ≤ 3 ∧ (j0ShiftYNum b xR yR).2.natDegree ≤ 1 := by
  dsimp only [j0ShiftYNum]
  constructor
  · refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_add_le _ _)
      (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 3))
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (Polynomial.natDegree_X_pow_le 3) ?_)
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C (3 * xR)) (q := Polynomial.X ^ 2)
    have h2 : (Polynomial.X ^ 2 : (ZMod p)[X]).natDegree ≤ 2 := Polynomial.natDegree_X_pow_le 2
    rw [Polynomial.natDegree_C] at h1; omega
  · refine le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le ?_ (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1))
    have h1 := Polynomial.natDegree_mul_le (p := -Polynomial.C (3 * xR ^ 2)) (q := Polynomial.X)
    have h2 : (Polynomial.X : (ZMod p)[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C] at h1; omega

private theorem j0Pow_shiftXNum_deg {p : ℕ} [Fact p.Prime] (b xR yR : ZMod p) :
    ∀ i : ℕ,
      (j0Pow b (j0ShiftXNum b xR yR) i).1.natDegree ≤ 2 * i ∧
      ((j0Pow b (j0ShiftXNum b xR yR) i).2 = 0 ∨
        (j0Pow b (j0ShiftXNum b xR yR) i).2.natDegree + 2 ≤ 2 * i)
  | 0 => by simp [j0Pow]
  | i + 1 => by
    rcases j0Pow_shiftXNum_deg b xR yR i with ⟨h1, h2⟩
    rcases j0ShiftXNum_deg b xR yR with ⟨hpx, hqx⟩
    dsimp only [j0Pow, j0Mul]
    constructor
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · have := Polynomial.natDegree_mul_le (p := (j0Pow b (j0ShiftXNum b xR yR) i).1)
          (q := (j0ShiftXNum b xR yR).1)
        omega
      · rcases h2 with h20 | h2d
        · simp [h20]
        · have hm1 := Polynomial.natDegree_mul_le
            (p := j0hP b * (j0Pow b (j0ShiftXNum b xR yR) i).2) (q := (j0ShiftXNum b xR yR).2)
          have hm2 := Polynomial.natDegree_mul_le (p := j0hP b)
            (q := (j0Pow b (j0ShiftXNum b xR yR) i).2)
          rw [j0hP_natDegree b] at hm2; omega
    · right
      have hd : ((j0Pow b (j0ShiftXNum b xR yR) i).1 * (j0ShiftXNum b xR yR).2 +
          (j0Pow b (j0ShiftXNum b xR yR) i).2 * (j0ShiftXNum b xR yR).1).natDegree ≤ 2 * i := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · have := Polynomial.natDegree_mul_le (p := (j0Pow b (j0ShiftXNum b xR yR) i).1)
            (q := (j0ShiftXNum b xR yR).2)
          omega
        · rcases h2 with h20 | h2d
          · simp [h20]
          · have := Polynomial.natDegree_mul_le (p := (j0Pow b (j0ShiftXNum b xR yR) i).2)
              (q := (j0ShiftXNum b xR yR).1)
            omega
      omega

private theorem j0Mul_shiftYNum_pow_deg {p : ℕ} [Fact p.Prime] (b xR yR : ZMod p) (i : ℕ) :
    (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i)).1.natDegree ≤ 2 * i + 3 ∧
    (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i)).2.natDegree ≤ 2 * i + 1 := by
  rcases j0Pow_shiftXNum_deg b xR yR i with ⟨h1, h2⟩
  rcases j0ShiftYNum_deg b xR yR with ⟨hy1, hy2⟩
  dsimp only [j0Mul]
  constructor
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_mul_le (p := (j0ShiftYNum b xR yR).1)
        (q := (j0Pow b (j0ShiftXNum b xR yR) i).1)
      omega
    · rcases h2 with h20 | h2d
      · simp [h20]
      · have hm1 := Polynomial.natDegree_mul_le (p := j0hP b * (j0ShiftYNum b xR yR).2)
          (q := (j0Pow b (j0ShiftXNum b xR yR) i).2)
        have hm2 := Polynomial.natDegree_mul_le (p := j0hP b) (q := (j0ShiftYNum b xR yR).2)
        rw [j0hP_natDegree b] at hm2; omega
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · rcases h2 with h20 | h2d
      · simp [h20]
      · have := Polynomial.natDegree_mul_le (p := (j0ShiftYNum b xR yR).1)
          (q := (j0Pow b (j0ShiftXNum b xR yR) i).2)
        omega
    · have := Polynomial.natDegree_mul_le (p := (j0ShiftYNum b xR yR).2)
        (q := (j0Pow b (j0ShiftXNum b xR yR) i).1)
      omega

private theorem j0LiftShift_deg {p : ℕ} [Fact p.Prime] {b xR yR : ZMod p} {E : ℕ} {u : J0CE p}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E) :
    (j0LiftShift b xR yR E u).1.natDegree ≤ E ∧
    ((j0LiftShift b xR yR E u).2 = 0 ∨ (j0LiftShift b xR yR E u).2.natDegree + 2 ≤ E) := by
  unfold j0LiftShift
  dsimp only [j0Add]
  have htA1 : (j0Sum (u.1.natDegree + 1) fun i =>
      j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
        (j0Pow b (j0ShiftXNum b xR yR) i)).1.natDegree ≤ E := by
    apply j0_natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
    dsimp only [j0Scale]
    have h1 := (j0Pow_shiftXNum_deg b xR yR i).1
    have hm1 := Polynomial.natDegree_mul_le
      (p := Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
      (q := (j0Pow b (j0ShiftXNum b xR yR) i).1)
    have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.1.coeff i))
      (q := j0LinR xR ^ (E - 2 * i))
    have hp := j0LinR_pow_natDegree_le xR (E - 2 * i)
    simp only [Polynomial.natDegree_C] at hm2; omega
  have htA2 : (j0Sum (u.1.natDegree + 1) fun i =>
      j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
        (j0Pow b (j0ShiftXNum b xR yR) i)).2 = 0 ∨
      (j0Sum (u.1.natDegree + 1) fun i =>
        j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
          (j0Pow b (j0ShiftXNum b xR yR) i)).2.natDegree + 2 ≤ E := by
    by_cases hE2 : E < 2
    · left
      dsimp only [j0Sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hi0 : i = 0 := by omega
      subst hi0; simp [j0Scale, j0Pow]
    · right
      have hle : (j0Sum (u.1.natDegree + 1) fun i =>
          j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
            (j0Pow b (j0ShiftXNum b xR yR) i)).2.natDegree ≤ E - 2 := by
        apply j0_natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [j0Scale]
        rcases (j0Pow_shiftXNum_deg b xR yR i).2 with h20 | h2d
        · rw [h20, mul_zero, Polynomial.natDegree_zero]; omega
        · have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
            (q := (j0Pow b (j0ShiftXNum b xR yR) i).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.1.coeff i))
            (q := j0LinR xR ^ (E - 2 * i))
          have hp := j0LinR_pow_natDegree_le xR (E - 2 * i)
          simp only [Polynomial.natDegree_C] at hm2; omega
      omega
  have htB : (if u.2 = 0 then (0, 0) else j0Sum (u.2.natDegree + 1) fun i =>
        j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
          (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))).1.natDegree ≤ E ∧
      ((if u.2 = 0 then (0, 0) else j0Sum (u.2.natDegree + 1) fun i =>
        j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
          (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))).2 = 0 ∨
      (if u.2 = 0 then (0, 0) else j0Sum (u.2.natDegree + 1) fun i =>
        j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
          (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))).2.natDegree + 2 ≤ E) := by
    by_cases hB0 : u.2 = 0
    · simp [hB0]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      constructor
      · apply j0_natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
        dsimp only [j0Scale]
        have h1 := (j0Mul_shiftYNum_pow_deg b xR yR i).1
        have hm1 := Polynomial.natDegree_mul_le
          (p := Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
          (q := (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i)).1)
        have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.2.coeff i))
          (q := j0LinR xR ^ (E - (2 * i + 3)))
        have hp := j0LinR_pow_natDegree_le xR (E - (2 * i + 3))
        simp only [Polynomial.natDegree_C] at hm2; omega
      · right
        have hle : (j0Sum (u.2.natDegree + 1) fun i =>
            j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
              (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))).2.natDegree ≤ E - 2 := by
          apply j0_natDegree_sum_le; intro i hi; rw [Finset.mem_range] at hi
          dsimp only [j0Scale]
          have h2 := (j0Mul_shiftYNum_pow_deg b xR yR i).2
          have hm1 := Polynomial.natDegree_mul_le
            (p := Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
            (q := (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i)).2)
          have hm2 := Polynomial.natDegree_mul_le (p := Polynomial.C (u.2.coeff i))
            (q := j0LinR xR ^ (E - (2 * i + 3)))
          have hp := j0LinR_pow_natDegree_le xR (E - (2 * i + 3))
          simp only [Polynomial.natDegree_C] at hm2; omega
        omega
  constructor
  · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le htA1 htB.1)
  · rcases htA2 with hA0 | hAd <;> rcases htB.2 with hB0 | hBd
    · left; rw [hA0, hB0, add_zero]
    · right; rw [hA0, zero_add]; exact hBd
    · right; rw [hB0, add_zero]; exact hAd
    · right
      have := Polynomial.natDegree_add_le
        (j0Sum (u.1.natDegree + 1) fun i =>
          j0Scale (Polynomial.C (u.1.coeff i) * j0LinR xR ^ (E - 2 * i))
            (j0Pow b (j0ShiftXNum b xR yR) i)).2
        (if u.2 = 0 then (0, 0) else j0Sum (u.2.natDegree + 1) fun i =>
          j0Scale (Polynomial.C (u.2.coeff i) * j0LinR xR ^ (E - (2 * i + 3)))
            (j0Mul b (j0ShiftYNum b xR yR) (j0Pow b (j0ShiftXNum b xR yR) i))).2
      omega

private theorem j0Mul_shift_deg {p : ℕ} [Fact p.Prime] {b : ZMod p} {D : ℕ} {u v : J0CE p}
    (hu1 : u.1.natDegree ≤ 3 * D) (hu2 : u.2 = 0 ∨ u.2.natDegree + 2 ≤ 3 * D)
    (hv1 : 2 * v.1.natDegree ≤ 3 * D) (hv2 : v.2 = 0 ∨ 2 * v.2.natDegree + 3 ≤ 3 * D) :
    2 * (j0Mul b u v).1.natDegree ≤ 9 * D ∧
    ((j0Mul b u v).2 = 0 ∨ 2 * (j0Mul b u v).2.natDegree + 3 ≤ 9 * D) := by
  dsimp only [j0Mul]
  constructor
  · have h1 : 2 * (u.1 * v.1).natDegree ≤ 9 * D := by
      have := Polynomial.natDegree_mul_le (p := u.1) (q := v.1); omega
    have h2 : 2 * (j0hP b * u.2 * v.2).natDegree ≤ 9 * D := by
      rcases hu2 with hu0 | hud
      · simp [hu0]
      · rcases hv2 with hv0 | hvd
        · simp [hv0]
        · have hm1 := Polynomial.natDegree_mul_le (p := j0hP b * u.2) (q := v.2)
          have hm2 := Polynomial.natDegree_mul_le (p := j0hP b) (q := u.2)
          rw [j0hP_natDegree b] at hm2; omega
    have := Polynomial.natDegree_add_le (u.1 * v.1) (j0hP b * u.2 * v.2)
    omega
  · rcases hu2 with hu0 | hud <;> rcases hv2 with hv0 | hvd
    · left; simp [hu0, hv0]
    · right; rw [hu0, zero_mul, add_zero]
      have := Polynomial.natDegree_mul_le (p := u.1) (q := v.2); omega
    · right; rw [hv0, mul_zero, zero_add]
      have := Polynomial.natDegree_mul_le (p := u.2) (q := v.1); omega
    · right
      have h1 := Polynomial.natDegree_mul_le (p := u.1) (q := v.2)
      have h2 := Polynomial.natDegree_mul_le (p := u.2) (q := v.1)
      have h3 := Polynomial.natDegree_add_le (u.1 * v.2) (u.2 * v.1)
      omega

private def J0DivByLinPow {p : ℕ} (xR : ZMod p) (k : ℕ) (u : J0CE p) : Prop :=
  j0LinR xR ^ k ∣ u.1 ∧ j0LinR xR ^ k ∣ u.2

private def J0VanishesAtR {p : ℕ} (b xR yR : ZMod p) (k : ℕ) (u : J0CE p) : Prop :=
  J0DivByLinPow xR k (j0Mul b (j0Pow b (Polynomial.C yR, 1) k) u)

private theorem j0VanishesAtR_zero {p : ℕ} (b xR yR : ZMod p) (u : J0CE p) :
    J0VanishesAtR b xR yR 0 u := by simp [J0VanishesAtR, J0DivByLinPow]

private theorem j0VanishesAtR_add {p : ℕ} {b xR yR : ZMod p} {k : ℕ} {u v : J0CE p}
    (hu : J0VanishesAtR b xR yR k u) (hv : J0VanishesAtR b xR yR k v) :
    J0VanishesAtR b xR yR k (j0Add u v) := by
  unfold J0VanishesAtR at hu hv ⊢; rw [j0Mul_add]; exact ⟨dvd_add hu.1 hv.1, dvd_add hu.2 hv.2⟩

private theorem j0VanishesAtR_sub {p : ℕ} {b xR yR : ZMod p} {k : ℕ} {u v : J0CE p}
    (hu : J0VanishesAtR b xR yR k u) (hv : J0VanishesAtR b xR yR k v) :
    J0VanishesAtR b xR yR k (j0Sub u v) := by
  unfold J0VanishesAtR at hu hv ⊢; rw [j0Mul_sub]; exact ⟨dvd_sub hu.1 hv.1, dvd_sub hu.2 hv.2⟩

private theorem j0VanishesAtR_mul_right {p : ℕ} {b xR yR : ZMod p} {k : ℕ} {u v : J0CE p}
    (hu : J0VanishesAtR b xR yR k u) : J0VanishesAtR b xR yR k (j0Mul b u v) := by
  unfold J0VanishesAtR at hu ⊢; rw [← j0Mul_assoc]
  exact ⟨dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu.2 _) _),
    dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left hu.2 _)⟩

private theorem j0VanishesAtR_mul_left {p : ℕ} {b xR yR : ZMod p} {k : ℕ} {u v : J0CE p}
    (hv : J0VanishesAtR b xR yR k v) : J0VanishesAtR b xR yR k (j0Mul b u v) := by
  rw [j0Mul_comm]; exact j0VanishesAtR_mul_right hv

private theorem j0VanishesAtR_mul {p : ℕ} {b xR yR : ZMod p} {k₁ k₂ : ℕ} {u v : J0CE p}
    (hu : J0VanishesAtR b xR yR k₁ u) (hv : J0VanishesAtR b xR yR k₂ v) :
    J0VanishesAtR b xR yR (k₁ + k₂) (j0Mul b u v) := by
  unfold J0VanishesAtR at hu hv ⊢
  have hre : j0Mul b (j0Pow b (Polynomial.C yR, 1) (k₁ + k₂)) (j0Mul b u v) =
      j0Mul b (j0Mul b (j0Pow b (Polynomial.C yR, 1) k₁) u)
              (j0Mul b (j0Pow b (Polynomial.C yR, 1) k₂) v) := by
    rw [j0Pow_add, j0Mul_assoc, ← j0Mul_assoc b (j0Pow b _ k₂) u v,
      j0Mul_comm b (j0Pow b _ k₂) u, j0Mul_assoc b u (j0Pow b _ k₂) v, ← j0Mul_assoc]
  rw [hre, J0DivByLinPow, pow_add]
  refine ⟨dvd_add (mul_dvd_mul hu.1 hv.1) ?_,
    dvd_add (mul_dvd_mul hu.1 hv.2) (mul_dvd_mul hu.2 hv.1)⟩
  rw [mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul hu.2 hv.2) (j0hP b)

private theorem j0VanishesAtR_scale_linPow {p : ℕ} {b xR yR : ZMod p} {k m : ℕ} (s : (ZMod p)[X])
    {u : J0CE p} (hu : J0VanishesAtR b xR yR k u) :
    J0VanishesAtR b xR yR (m + k) (j0Scale (s * j0LinR xR ^ m) u) := by
  unfold J0VanishesAtR at hu ⊢
  rw [j0Mul_scale, j0Pow_add, j0Mul_assoc]
  have hmul : J0DivByLinPow xR k (j0Mul b (j0Pow b (Polynomial.C yR, 1) m)
      (j0Mul b (j0Pow b (Polynomial.C yR, 1) k) u)) := by
    rw [j0Mul_comm]
    exact ⟨dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu.2 _) _),
      dvd_add (dvd_mul_of_dvd_left hu.1 _) (dvd_mul_of_dvd_left hu.2 _)⟩
  rw [J0DivByLinPow, pow_add]
  dsimp only [j0Scale]
  constructor
  · rcases hmul.1 with ⟨q, hq⟩; exact ⟨s * q, by rw [hq]; ring⟩
  · rcases hmul.2 with ⟨q, hq⟩; exact ⟨s * q, by rw [hq]; ring⟩

private theorem j0VanishesAtR_sum {p : ℕ} {b xR yR : ZMod p} {k : ℕ} :
    ∀ (m : ℕ) (g : ℕ → J0CE p),
      (∀ i ∈ Finset.range m, J0VanishesAtR b xR yR k (g i)) →
      J0VanishesAtR b xR yR k (j0Sum m g)
  | 0, _, _ => by unfold J0VanishesAtR J0DivByLinPow j0Sum; simp [j0Mul]
  | m + 1, g, hg => by
    have hsplit : j0Sum (m + 1) g = j0Add (j0Sum m g) (g m) := by
      apply Prod.ext <;> simp [j0Sum, j0Add, Finset.sum_range_succ]
    rw [hsplit]
    exact j0VanishesAtR_add
      (j0VanishesAtR_sum m g fun i hi => hg i (Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi; omega)))
      (hg m (Finset.mem_range.mpr (Nat.lt_succ_self m)))

private theorem j0VanishesAtR_shiftXNum {p : ℕ} {b xR yR : ZMod p}
    (hcurveR : yR ^ 2 = xR ^ 3 + b) :
    J0VanishesAtR b xR yR 2 (j0ShiftXNum b xR yR) := by
  have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C b := by
    rw [hcurveR, map_add]
  unfold J0VanishesAtR J0DivByLinPow
  dsimp only [j0Pow, j0Mul, j0ShiftXNum, j0LinR, j0hP]
  constructor
  · refine ⟨Polynomial.C xR * Polynomial.X ^ 3 + Polynomial.C (3 * xR ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (xR ^ 3 - 2 * b) * Polynomial.X - Polynomial.C (2 * b * xR), ?_⟩
    simp only [map_sub, map_mul, map_neg, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      (Polynomial.C xR * Polynomial.X ^ 2 + Polynomial.C xR ^ 2 * Polynomial.X -
        4 * Polynomial.X ^ 3 - 2 * Polynomial.C b) * hcR
  · refine ⟨-Polynomial.C (2 * yR) * Polynomial.X - Polynomial.C (2 * xR * yR), ?_⟩
    simp only [map_mul, map_neg, map_pow, map_ofNat] at hcR ⊢
    linear_combination -2 * Polynomial.C yR * hcR

private theorem j0VanishesAtR_shiftYNum {p : ℕ} {b xR yR : ZMod p}
    (hcurveR : yR ^ 2 = xR ^ 3 + b) :
    J0VanishesAtR b xR yR 3 (j0ShiftYNum b xR yR) := by
  have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C b := by
    rw [hcurveR, map_add]
  unfold J0VanishesAtR J0DivByLinPow
  dsimp only [j0Pow, j0Mul, j0ShiftYNum, j0LinR, j0hP]
  constructor
  · refine ⟨-Polynomial.C (3 * xR ^ 2) * Polynomial.X ^ 4 -
        Polynomial.C (7 * xR ^ 3 + b) * Polynomial.X ^ 3 +
        Polynomial.C (6 * b * xR - 3 * xR ^ 4) * Polynomial.X ^ 2 +
        Polynomial.C (6 * b * xR ^ 2) * Polynomial.X -
        Polynomial.C (b * xR ^ 3 + 4 * b ^ 2), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      (Polynomial.C yR ^ 2 * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 4 * Polynomial.C b) +
        (Polynomial.C xR ^ 3 + Polynomial.C b) * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 4 * Polynomial.C b) +
        3 * (Polynomial.X ^ 3 + Polynomial.C b) * (-3 * Polynomial.C xR ^ 2 * Polynomial.X - Polynomial.C xR ^ 3 - 4 * Polynomial.C b) +
        3 * (Polynomial.X ^ 3 + Polynomial.C b) * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 4 * Polynomial.C b)) * hcR
  · refine ⟨Polynomial.C yR * Polynomial.X ^ 3 + Polynomial.C (6 * xR * yR) * Polynomial.X ^ 2 +
        Polynomial.C (6 * xR ^ 2 * yR) * Polynomial.X + Polynomial.C ((xR ^ 3 - 4 * b) * yR), ?_⟩
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hcR ⊢
    linear_combination
      Polynomial.C yR * (3 * (Polynomial.X ^ 3 + 3 * Polynomial.C xR * Polynomial.X ^ 2 + 4 * Polynomial.C b) +
        (-3 * Polynomial.C xR ^ 2 * Polynomial.X - Polynomial.C xR ^ 3 - 4 * Polynomial.C b)) * hcR

private theorem j0VanishesAtR_pow_shiftXNum {p : ℕ} {b xR yR : ZMod p}
    (hcurveR : yR ^ 2 = xR ^ 3 + b) :
    ∀ i : ℕ, J0VanishesAtR b xR yR (2 * i) (j0Pow b (j0ShiftXNum b xR yR) i)
  | 0 => j0VanishesAtR_zero b xR yR _
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 2 by omega, j0Pow]
    exact j0VanishesAtR_mul (j0VanishesAtR_pow_shiftXNum hcurveR i)
      (j0VanishesAtR_shiftXNum hcurveR)

private theorem j0VanishesAtR_liftShift {p : ℕ} {b xR yR : ZMod p}
    (hcurveR : yR ^ 2 = xR ^ 3 + b) {E : ℕ} {u : J0CE p}
    (hEA : 2 * u.1.natDegree ≤ E)
    (hEB : u.2 ≠ 0 → 2 * u.2.natDegree + 3 ≤ E) :
    J0VanishesAtR b xR yR E (j0LiftShift b xR yR E u) := by
  unfold j0LiftShift
  refine j0VanishesAtR_add ?_ ?_
  · apply j0VanishesAtR_sum
    intro i hi; rw [Finset.mem_range] at hi
    have hEq : E - 2 * i + 2 * i = E := Nat.sub_add_cancel (by omega)
    have hvan := j0VanishesAtR_scale_linPow (Polynomial.C (u.1.coeff i))
      (m := E - 2 * i) (j0VanishesAtR_pow_shiftXNum hcurveR i)
    rwa [hEq] at hvan
  · by_cases hB0 : u.2 = 0
    · simp only [hB0, ↓reduceIte]; unfold J0VanishesAtR J0DivByLinPow; simp [j0Mul]
    · have hEB' := hEB hB0
      simp only [hB0, ↓reduceIte]
      apply j0VanishesAtR_sum
      intro i hi; rw [Finset.mem_range] at hi
      have hEq : E - (2 * i + 3) + (3 + 2 * i) = E := by omega
      have hvan := j0VanishesAtR_scale_linPow (Polynomial.C (u.2.coeff i))
        (m := E - (2 * i + 3))
        (j0VanishesAtR_mul (j0VanishesAtR_shiftYNum hcurveR)
          (j0VanishesAtR_pow_shiftXNum hcurveR i))
      rwa [hEq] at hvan

private theorem j0_linR_pow_dvd_norm_of_vanishesAtR {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b xR yR : ZMod p} (hcurveR : yR ^ 2 = xR ^ 3 + b) (hxR_ne : xR ≠ 0)
    {E : ℕ} {u : J0CE p} (hvan : J0VanishesAtR b xR yR E u) :
    j0LinR xR ^ E ∣ j0Norm b u := by
  have h3_ne := three_ne_zero_of_ge_five hp5
  have h3x2_ne : (3 * xR ^ 2 : ZMod p) ≠ 0 := mul_ne_zero h3_ne (pow_ne_zero 2 hxR_ne)
  have hdvd2E : j0LinR xR ^ (2 * E) ∣ j0Norm b (j0Mul b (j0Pow b (Polynomial.C yR, 1) E) u) := by
    unfold J0VanishesAtR J0DivByLinPow at hvan
    rcases hvan.1 with ⟨q₁, hq₁⟩
    rcases hvan.2 with ⟨q₂, hq₂⟩
    refine ⟨q₁ ^ 2 - j0hP b * q₂ ^ 2, ?_⟩
    dsimp only [j0Norm]; rw [hq₁, hq₂, two_mul, pow_add]; ring
  rw [j0Norm_mul, j0Norm_pow] at hdvd2E
  set qR : (ZMod p)[X] := Polynomial.X ^ 2 + Polynomial.C xR * Polynomial.X + Polynomial.C (xR ^ 2)
  have hnorm_psi : j0Norm b (Polynomial.C yR, 1) = -(j0LinR xR * qR) := by
    dsimp only [j0Norm, j0LinR, qR, j0hP]
    have hcR : Polynomial.C (yR ^ 2) = Polynomial.C (xR ^ 3) + Polynomial.C b := by
      rw [hcurveR, map_add]
    simp only [map_pow] at hcR ⊢
    linear_combination hcR
  rw [hnorm_psi, neg_pow, mul_pow] at hdvd2E
  have hlin_ne : j0LinR xR ≠ 0 := Polynomial.X_sub_C_ne_zero xR
  have hdvdE_sign : j0LinR xR ^ E ∣ (-1 : (ZMod p)[X]) ^ E * qR ^ E * j0Norm b u := by
    have hre : (-1 : (ZMod p)[X]) ^ E * (j0LinR xR ^ E * qR ^ E) * j0Norm b u =
        j0LinR xR ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * j0Norm b u) := by ring
    rw [two_mul, pow_add, hre] at hdvd2E
    exact (mul_dvd_mul_iff_left (pow_ne_zero E hlin_ne)).mp hdvd2E
  have hdvdE_q : j0LinR xR ^ E ∣ qR ^ E * j0Norm b u := by
    have hmul := dvd_mul_of_dvd_right hdvdE_sign ((-1 : (ZMod p)[X]) ^ E)
    have hcancel : (-1 : (ZMod p)[X]) ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * j0Norm b u) =
        qR ^ E * j0Norm b u := by
      calc (-1 : (ZMod p)[X]) ^ E * ((-1 : (ZMod p)[X]) ^ E * qR ^ E * j0Norm b u)
          = ((-1 : (ZMod p)[X]) * (-1)) ^ E * (qR ^ E * j0Norm b u) := by rw [mul_pow]; ring
        _ = qR ^ E * j0Norm b u := by norm_num
    rwa [hcancel] at hmul
  have hcop : IsCoprime (j0LinR xR) qR := by
    set c : ZMod p := (3 * xR ^ 2)⁻¹
    refine ⟨-Polynomial.C c * (Polynomial.X + Polynomial.C (2 * xR)), Polynomial.C c, ?_⟩
    have hc_mul : c * (3 * xR ^ 2) = 1 := inv_mul_cancel₀ h3x2_ne
    have hc_poly : Polynomial.C c * Polynomial.C (3 * xR ^ 2) = (1 : (ZMod p)[X]) := by
      rw [← map_mul, hc_mul, map_one]
    dsimp only [j0LinR, qR]
    simp only [map_mul, map_pow, map_ofNat] at hc_poly ⊢
    linear_combination hc_poly
  exact (hcop.pow (m := E) (n := E)).dvd_of_dvd_mul_left hdvdE_q

/-- Rational shift obstruction `Φ_b(P, Q, r)` on ANY `j = 0` curve `y² = x³ + b`. -/
private noncomputable def j0RatShiftObs {p : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (P Q : MvPolynomial (Fin 2) (ZMod p)) (r : ℕ) : J0CE p :=
  let D := max P.totalDegree Q.totalDegree
  let uP : J0CE p := (j0ReduceA b P, j0ReduceB b P)
  let uQ : J0CE p := (j0ReduceA b Q, j0ReduceB b Q)
  let P_shift := j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uP
  let Q_shift := j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uQ
  j0Sub (j0Mul b P_shift uQ)
    (j0Mul b (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ)) Q_shift)

/-- **Non-Anomalous Shift-Obstruction Non-Vanishing on ANY Prime-Order `j = 0` Curve:**
Explicitly uses **`hn_ne_zero : (n : ZMod p) ≠ 0`** (`n ≠ p`) and `hr_ne_zero : (r : ZMod p) ≠ 0`! -/
private theorem j0_rat_shift_obstruction_ne_zero {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_zero : (n : ZMod p) ≠ 0)
    (P Q : MvPolynomial (Fin 2) (ZMod p)) {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    (hr_ne_zero : (r : ZMod p) ≠ 0)
    (hQ_ne : j0ReduceA b Q ≠ 0 ∨ j0ReduceB b Q ≠ 0) :
    (j0RatShiftObs G P Q r).1 ≠ 0 ∨ (j0RatShiftObs G P Q r).2 ≠ 0 := by
  by_contra hboth
  push Not at hboth
  let _instIrred : Fact (Irreducible (j0FIrred b)) := ⟨j0FIrred_irreducible b⟩
  set K := AdjoinRoot (j0FIrred b)
  set E_K := (j0AffCurve p b).baseChange K
  set ι : ZMod p →+* K := algebraMap (ZMod p) K
  set D := max P.totalDegree Q.totalDegree
  set uP : J0CE p := (j0ReduceA b P, j0ReduceB b P)
  set uQ : J0CE p := (j0ReduceA b Q, j0ReduceB b Q)
  have hPA : 2 * uP.1.natDegree ≤ 3 * D :=
    le_trans (j0_two_mul_natDegree_reduceA_le b P) (by have := le_max_left P.totalDegree Q.totalDegree; omega)
  have hPB : uP.2 ≠ 0 → 2 * uP.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (j0_two_mul_natDegree_reduceB_add_three_le b P h)
      (by have := le_max_left P.totalDegree Q.totalDegree; omega)
  have hQA : 2 * uQ.1.natDegree ≤ 3 * D :=
    le_trans (j0_two_mul_natDegree_reduceA_le b Q) (by have := le_max_right P.totalDegree Q.totalDegree; omega)
  have hQB : uQ.2 ≠ 0 → 2 * uQ.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (j0_two_mul_natDegree_reduceB_add_three_le b Q h)
      (by have := le_max_right P.totalDegree Q.totalDegree; omega)
  obtain ⟨hns_r, hPr, _, _⟩ := j0Pt_spec hn_prime hn3 hord hr1 hrn
  have horb := fun m => j0_generic_shift_transcendental hp5 hb G r m
  dsimp only at horb
  choose xm ym hnsm hPm htrm using horb
  set liftPt : (j0AffCurve p b).Point →+ E_K.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := j0AffCurve p b) (ZMod p) K
  set R_K : E_K.Point := liftPt (r • G)
  have hRK_eq : R_K = WeierstrassCurve.Affine.Point.some (ι (j0PtX G r)) (ι (j0PtY G r))
      (((j0AffCurve p b).baseChange_nonsingular (A := ZMod p) (B := K)
        (f := Algebra.ofId (ZMod p) K) (RingHom.injective ι) (j0PtX G r) (j0PtY G r)).mpr hns_r) := by
    dsimp only [R_K]; rw [hPr]; rfl
  have htr_eval : ∀ {x : K}, ¬ IsAlgebraic (ZMod p) x → ∀ {q : (ZMod p)[X]}, q ≠ 0 →
      q.eval₂ ι x ≠ 0 := by
    intro x hx q hq h0
    exact hx ⟨q, hq, by simpa [Polynomial.aeval_def] using h0⟩
  have htr_ne : ∀ {x : K}, ¬ IsAlgebraic (ZMod p) x → ∀ c : ZMod p, x ≠ ι c := by
    intro x hx c heq
    have hval := htr_eval hx (Polynomial.X_sub_C_ne_zero c)
    simp [heq] at hval
  have htr_ce : ∀ {x y : K}, ¬ IsAlgebraic (ZMod p) x → y ^ 2 = x ^ 3 + ι b →
      ∀ {u : J0CE p}, (u.1 ≠ 0 ∨ u.2 ≠ 0) → j0EvalHom ι u x y ≠ 0 := by
    intro x y hx hc u hu h0
    have hne := htr_eval hx (j0_curve_norm_ne_zero b hu)
    apply hne
    simp only [j0hP, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    unfold j0EvalHom at h0
    linear_combination (u.1.eval₂ ι x - y * u.2.eval₂ ι x) * h0 + (u.2.eval₂ ι x) ^ 2 * hc
  have hEK_eq : ∀ x y : K, E_K.Equation x y ↔ y ^ 2 = x ^ 3 + ι b := fun x y => by
    rw [WeierstrassCurve.Affine.equation_iff]
    change y ^ 2 + ι 0 * x * y + ι 0 * y = x ^ 3 + ι 0 * x ^ 2 + ι 0 * x + ι b ↔ y ^ 2 = x ^ 3 + ι b
    simp
  let f : ℕ → K := fun m => j0EvalHom ι uP (xm m) (ym m) / j0EvalHom ι uQ (xm m) (ym m)
  have hstep : ∀ m : ℕ, f (m + 1) = f m + ι (r : ZMod p) := by
    intro m
    have hcm : ym m ^ 2 = xm m ^ 3 + ι b := (hEK_eq _ _).mp (hnsm m).1
    have hcm1 : ym (m + 1) ^ 2 = xm (m + 1) ^ 3 + ι b := (hEK_eq _ _).mp (hnsm (m + 1)).1
    have hxne : xm m ≠ ι (j0PtX G r) := htr_ne (htrm m) (j0PtX G r)
    have hdx_ne : xm m - ι (j0PtX G r) ≠ 0 := sub_ne_zero.mpr hxne
    have hQ_m : j0EvalHom ι uQ (xm m) (ym m) ≠ 0 := htr_ce (htrm m) hcm hQ_ne
    have hQ_m1 : j0EvalHom ι uQ (xm (m + 1)) (ym (m + 1)) ≠ 0 := htr_ce (htrm (m + 1)) hcm1 hQ_ne
    obtain ⟨hns_next, hadd_coords⟩ := j0_affCurve_map_add_coords ι (hnsm m)
      (((j0AffCurve p b).baseChange_nonsingular (A := ZMod p) (B := K)
        (f := Algebra.ofId (ZMod p) K) (RingHom.injective ι) (j0PtX G r) (j0PtY G r)).mpr hns_r)
      hxne
    have hsome_eq : WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1)) =
        WeierstrassCurve.Affine.Point.some
          (j0EvalHom ι (j0ShiftXNum b (j0PtX G r) (j0PtY G r)) (xm m) (ym m) /
            (xm m - ι (j0PtX G r)) ^ 2)
          (j0EvalHom ι (j0ShiftYNum b (j0PtX G r) (j0PtY G r)) (xm m) (ym m) /
            (xm m - ι (j0PtX G r)) ^ 3) hns_next := by
      have h1 : WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1)) =
          WeierstrassCurve.Affine.Point.some (xm m) (ym m) (hnsm m) + R_K := by
        calc WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1))
            = _ + (m + 1) • R_K := (hPm (m + 1)).symm
          _ = _ + (m • R_K + R_K) := by rw [succ_nsmul]
          _ = (_ + m • R_K) + R_K := (add_assoc _ _ _).symm
          _ = WeierstrassCurve.Affine.Point.some (xm m) (ym m) (hnsm m) + R_K := by rw [hPm m]
      rw [h1, hRK_eq]
      exact hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsome_eq
    have hPhi0 : j0EvalHom ι (j0RatShiftObs G P Q r) (xm m) (ym m) = 0 := by
      simp [j0EvalHom, hboth.1, hboth.2]
    unfold j0RatShiftObs at hPhi0
    dsimp only at hPhi0
    rw [j0EvalHom_sub, j0EvalHom_mul ι b _ _ hcm, j0EvalHom_mul ι b _ _ hcm,
      j0EvalHom_add, j0EvalHom_scale, Polynomial.eval₂_C,
      j0EvalHom_liftShift ι hPA hPB hcm hxne,
      j0EvalHom_liftShift ι hQA hQB hcm hxne,
      ← hcoords.1, ← hcoords.2] at hPhi0
    have hfac : (xm m - ι (j0PtX G r)) ^ (3 * D) *
        (j0EvalHom ι uP (xm (m + 1)) (ym (m + 1)) * j0EvalHom ι uQ (xm m) (ym m) -
          (j0EvalHom ι uP (xm m) (ym m) + ι (r : ZMod p) * j0EvalHom ι uQ (xm m) (ym m)) *
            j0EvalHom ι uQ (xm (m + 1)) (ym (m + 1))) = 0 := by
      linear_combination hPhi0
    have hinner : j0EvalHom ι uP (xm (m + 1)) (ym (m + 1)) * j0EvalHom ι uQ (xm m) (ym m) -
        (j0EvalHom ι uP (xm m) (ym m) + ι (r : ZMod p) * j0EvalHom ι uQ (xm m) (ym m)) *
          j0EvalHom ι uQ (xm (m + 1)) (ym (m + 1)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hdx_ne)
    dsimp only [f]
    field_simp [hQ_m, hQ_m1]
    linear_combination hinner
  have htelescope : ∀ m : ℕ, f m = f 0 + (m : K) * ι (r : ZMod p) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hstep m, ih, Nat.cast_succ]; ring
  have hnRK : n • R_K = 0 := by
    dsimp only [R_K]
    rw [← map_nsmul, ← mul_nsmul', mul_comm n r, mul_nsmul', ← hord, addOrderOf_nsmul_eq_zero,
      nsmul_zero, map_zero]
  have hPn0 : WeierstrassCurve.Affine.Point.some (xm n) (ym n) (hnsm n) =
      WeierstrassCurve.Affine.Point.some (xm 0) (ym 0) (hnsm 0) := by
    rw [← hPm n, ← hPm 0, hnRK, zero_nsmul]
  have hxy := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hPn0
  have hfn0 : f n = f 0 := by dsimp only [f]; rw [hxy.1, hxy.2]
  have hnrK : (n : K) * ι (r : ZMod p) = 0 := by
    have h := htelescope n; rw [hfn0] at h
    exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
  have hnr_zmod : (n : ZMod p) * (r : ZMod p) = 0 := by
    have hmap : ι ((n : ZMod p) * (r : ZMod p)) = 0 := by rw [map_mul, map_natCast]; exact hnrK
    exact ι.injective (hmap.trans (map_zero ι).symm)
  exact mul_ne_zero hn_ne_zero hr_ne_zero hnr_zmod

private theorem j0_sum_count_le_card {α : Type*} [DecidableEq α] (Z : Finset α) (m : Multiset α) :
    ∑ z ∈ Z, m.count z ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons]
    have hstep : ∑ z ∈ Z, (a ::ₘ s).count z =
        (∑ z ∈ Z, s.count z) + (if a ∈ Z then 1 else 0) := by
      have hterm : ∀ z ∈ Z, (a ::ₘ s).count z = s.count z + (if z = a then 1 else 0) :=
        fun z _ => by rw [Multiset.count_cons]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [hstep]
    split_ifs <;> omega

/-- Sharp multiplicity-2 root-counting bound on ANY prime-order `j = 0` curve (`A.card ≤ Q_Φ.natDegree`). -/
private theorem j0_vanishing_card_le_quot_natDegree {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (Φ : J0CE p) (xR : ZMod p) (E : ℕ) (Q_Φ : (ZMod p)[X])
    (hfac : j0Norm b Φ = j0LinR xR ^ E * Q_Φ) (hQ_ne : Q_Φ ≠ 0)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 (n - 1))
    (hA_ne : ∀ k ∈ A, j0PtX G k ≠ xR)
    (hA_zero : ∀ k ∈ A, Φ.1.eval (j0PtX G k) + j0PtY G k * Φ.2.eval (j0PtX G k) = 0) :
    A.card ≤ Q_Φ.natDegree := by
  classical
  have h2_ne := two_ne_zero_of_ge_five hp5
  let Z : Finset (ZMod p) := A.image (j0PtX G)
  have hpart : A.card = ∑ z ∈ Z, (A.filter fun k => j0PtX G k = z).card := by
    have hbi : A = Z.biUnion fun z => A.filter fun k => j0PtX G k = z := by
      ext k
      simp only [Z, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun hk => ⟨j0PtX G k, ⟨k, hk, rfl⟩, hk, rfl⟩, fun ⟨_, _, hk, _⟩ => hk⟩
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro z₁ _ z₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hfib_le : ∀ z ∈ Z, (A.filter fun k => j0PtX G k = z).card ≤ Q_Φ.roots.count z := by
    intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨k₀, hk₀A, rfl⟩
    have hk₀_i := Finset.mem_Icc.mp (hA_sub hk₀A)
    have hk₀n : k₀ < n := by omega
    obtain ⟨_, _, hy₀, hck₀⟩ := j0Pt_spec hn_prime hn3 hord hk₀_i.1 hk₀n
    have hx₀_ne : j0PtX G k₀ ≠ xR := hA_ne k₀ hk₀A
    have hsub : (A.filter fun k => j0PtX G k = j0PtX G k₀) ⊆ {k₀, n - k₀} := by
      intro k hk
      simp only [Finset.mem_filter] at hk
      have hk_i := Finset.mem_Icc.mp (hA_sub hk.1)
      have hor := j0_eq_or_eq_sub_of_ptX_eq hn_prime hn3 hord hk_i.1 (by omega) hk₀_i.1 hk₀n hk.2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hor
    have hcard_le2 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (by
        calc ({k₀, n - k₀} : Finset ℕ).card ≤ ({n - k₀} : Finset ℕ).card + 1 :=
              Finset.card_insert_le _ _
          _ = 2 := by simp)
    have hNorm0 : (j0Norm b Φ).eval (j0PtX G k₀) = 0 := by
      have hΦ0 := hA_zero k₀ hk₀A
      simp only [j0Norm, j0hP, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      linear_combination (Φ.1.eval (j0PtX G k₀) - j0PtY G k₀ * Φ.2.eval (j0PtX G k₀)) * hΦ0 +
        Φ.2.eval (j0PtX G k₀) ^ 2 * hck₀
    have hQ0 : Q_Φ.eval (j0PtX G k₀) = 0 := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow] at hNorm0
      have hlin_val : (j0LinR xR).eval (j0PtX G k₀) = j0PtX G k₀ - xR := by simp [j0LinR]
      rw [hlin_val] at hNorm0
      exact (mul_eq_zero.mp hNorm0).resolve_left (pow_ne_zero E (sub_ne_zero.mpr hx₀_ne))
    by_cases h2 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card ≤ 1
    · have hmem : j0PtX G k₀ ∈ Q_Φ.roots := (Polynomial.mem_roots hQ_ne).mpr hQ0
      have hpos : 0 < Q_Φ.roots.count (j0PtX G k₀) := Multiset.count_pos.mpr hmem
      omega
    · have hcard2 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card = 2 := by omega
      have hneg_mem : n - k₀ ∈ A := by
        by_contra hnot
        have hsub1 : (A.filter fun k => j0PtX G k = j0PtX G k₀) ⊆ {k₀} := by
          intro k hk
          have hmem2 := hsub hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2 ⊢
          rcases hmem2 with rfl | rfl
          · rfl
          · exact absurd (Finset.mem_filter.mp hk).1 hnot
        have hle1 : (A.filter fun k => j0PtX G k = j0PtX G k₀).card ≤ 1 := by
          simpa using Finset.card_le_card hsub1
        omega
      have hΦ_pos : Φ.1.eval (j0PtX G k₀) + j0PtY G k₀ * Φ.2.eval (j0PtX G k₀) = 0 :=
        hA_zero k₀ hk₀A
      have hΦ_neg : Φ.1.eval (j0PtX G k₀) - j0PtY G k₀ * Φ.2.eval (j0PtX G k₀) = 0 := by
        have h := hA_zero (n - k₀) hneg_mem
        have hpt := j0Pt_neg hn_prime hn3 hord hk₀_i.1 hk₀n
        rw [hpt.1, hpt.2] at h
        linear_combination h
      have hΦ1_zero : Φ.1.eval (j0PtX G k₀) = 0 := by
        have h2a : (2 : ZMod p) * Φ.1.eval (j0PtX G k₀) = 0 := by linear_combination hΦ_pos + hΦ_neg
        exact (mul_eq_zero.mp h2a).resolve_left h2_ne
      have hΦ2_zero : Φ.2.eval (j0PtX G k₀) = 0 := by
        have h2yb : (2 : ZMod p) * j0PtY G k₀ * Φ.2.eval (j0PtX G k₀) = 0 := by
          linear_combination hΦ_pos - hΦ_neg
        exact (mul_eq_zero.mp h2yb).resolve_left (mul_ne_zero h2_ne hy₀)
      have hdvd1 : Polynomial.X - Polynomial.C (j0PtX G k₀) ∣ Φ.1 :=
        Polynomial.dvd_iff_isRoot.mpr hΦ1_zero
      have hdvd2 : Polynomial.X - Polynomial.C (j0PtX G k₀) ∣ Φ.2 :=
        Polynomial.dvd_iff_isRoot.mpr hΦ2_zero
      have hdvd_norm : (Polynomial.X - Polynomial.C (j0PtX G k₀)) ^ 2 ∣ j0LinR xR ^ E * Q_Φ := by
        rw [← hfac]
        rcases hdvd1 with ⟨q₁, hq₁⟩
        rcases hdvd2 with ⟨q₂, hq₂⟩
        refine ⟨q₁ ^ 2 - j0hP b * q₂ ^ 2, ?_⟩
        dsimp only [j0Norm]; rw [hq₁, hq₂]; ring
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (j0PtX G k₀)) (j0LinR xR) := by
        have hne : xR - j0PtX G k₀ ≠ 0 := sub_ne_zero.mpr hx₀_ne.symm
        refine ⟨Polynomial.C ((xR - j0PtX G k₀)⁻¹), -Polynomial.C ((xR - j0PtX G k₀)⁻¹), ?_⟩
        have hinv : (xR - j0PtX G k₀)⁻¹ * (xR - j0PtX G k₀) = 1 := inv_mul_cancel₀ hne
        have hpoly : Polynomial.C ((xR - j0PtX G k₀)⁻¹) * Polynomial.C (xR - j0PtX G k₀) =
            (1 : (ZMod p)[X]) := by rw [← map_mul, hinv, map_one]
        dsimp only [j0LinR]; simp only [map_sub] at hpoly; linear_combination hpoly
      have hdvd_Q : (Polynomial.X - Polynomial.C (j0PtX G k₀)) ^ 2 ∣ Q_Φ :=
        (hcop.pow (m := 2) (n := E)).dvd_of_dvd_mul_left hdvd_norm
      have hmult : 2 ≤ Q_Φ.rootMultiplicity (j0PtX G k₀) :=
        (Polynomial.le_rootMultiplicity_iff hQ_ne).mpr hdvd_Q
      rw [Polynomial.count_roots]
      omega
  calc A.card
      = ∑ z ∈ Z, (A.filter fun k => j0PtX G k = z).card := hpart
    _ ≤ ∑ z ∈ Z, Q_Φ.roots.count z := Finset.sum_le_sum hfib_le
    _ ≤ Q_Φ.roots.card := j0_sum_count_le_card Z Q_Φ.roots
    _ ≤ Q_Φ.natDegree := Polynomial.card_roots' Q_Φ

/-- Per-shift sharp Riemann–Roch bound: for any valid non-zero shift `1 ≤ r < n` with
`(r : ZMod p) ≠ 0`, the shift set `Tr r = {k ∈ S | k + r ∈ S}` has cardinality
**`≤ 6 * max P.totalDegree Q.totalDegree + 2`**! -/
private theorem j0_shift_set_card_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_zero : (n : ZMod p) ≠ 0)
    (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, J0RatMatchesAt G P Q k)
    (hS_ne : S.Nonempty)
    {r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) (hr_ne_zero : (r : ZMod p) ≠ 0) :
    (S.filter fun k => k + r ∈ S).card ≤ 6 * max P.totalDegree Q.totalDegree + 2 := by
  classical
  set D := max P.totalDegree Q.totalDegree
  set Tr := S.filter fun k => k + r ∈ S
  have hQ_ne : j0ReduceA b Q ≠ 0 ∨ j0ReduceB b Q ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := hS_ne
    have hk₀_i := Finset.mem_Icc.mp (hS_sub hk₀)
    obtain ⟨_, _, _, hc₀⟩ := j0Pt_spec hn_prime hn3 hord hk₀_i.1 (by omega)
    have hQ0 := (hS_match k₀ hk₀).1
    by_contra hboth; push Not at hboth; apply hQ0
    rw [j0_eval_reduce_eq b Q hc₀, hboth.1, hboth.2]; simp
  obtain ⟨hns_r, hPr, _, hcR⟩ := j0Pt_spec hn_prime hn3 hord hr1 hrn
  have hxR_ne : j0PtX G r ≠ 0 := j0PtX_ne_zero hp5 hn_prime hn3 hord hr1 hrn
  set Φ := j0RatShiftObs G P Q r
  have hPhi_ne : Φ.1 ≠ 0 ∨ Φ.2 ≠ 0 :=
    j0_rat_shift_obstruction_ne_zero hp5 hb hn_prime hn3 hord hn_ne_zero P Q hr1 hrn hr_ne_zero hQ_ne
  have hNorm_ne : j0Norm b Φ ≠ 0 := j0_curve_norm_ne_zero b hPhi_ne
  set uP : J0CE p := (j0ReduceA b P, j0ReduceB b P)
  set uQ : J0CE p := (j0ReduceA b Q, j0ReduceB b Q)
  have hPA : 2 * uP.1.natDegree ≤ 3 * D :=
    le_trans (j0_two_mul_natDegree_reduceA_le b P) (by have := le_max_left P.totalDegree Q.totalDegree; omega)
  have hPB : uP.2 ≠ 0 → 2 * uP.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (j0_two_mul_natDegree_reduceB_add_three_le b P h)
      (by have := le_max_left P.totalDegree Q.totalDegree; omega)
  have hQA : 2 * uQ.1.natDegree ≤ 3 * D :=
    le_trans (j0_two_mul_natDegree_reduceA_le b Q) (by have := le_max_right P.totalDegree Q.totalDegree; omega)
  have hQB : uQ.2 ≠ 0 → 2 * uQ.2.natDegree + 3 ≤ 3 * D := fun h =>
    le_trans (j0_two_mul_natDegree_reduceB_add_three_le b Q h)
      (by have := le_max_right P.totalDegree Q.totalDegree; omega)
  have hPR_deg : 2 * (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ)).1.natDegree ≤ 3 * D ∧
      ((j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ)).2 = 0 ∨
        2 * (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ)).2.natDegree + 3 ≤ 3 * D) := by
    dsimp only [j0Add, j0Scale]
    constructor
    · have h1 := Polynomial.natDegree_add_le uP.1 (Polynomial.C (r : ZMod p) * uQ.1)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r : ZMod p)) (q := uQ.1)
      simp only [Polynomial.natDegree_C] at h2; omega
    · by_cases hPB0 : uP.2 = 0 <;> by_cases hQB0 : uQ.2 = 0
      · left; simp [hPB0, hQB0]
      · right; have hQB' := hQB hQB0; rw [hPB0, zero_add]
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r : ZMod p)) (q := uQ.2)
        simp only [Polynomial.natDegree_C] at h2; omega
      · right; have hPB' := hPB hPB0; rw [hQB0, mul_zero, add_zero]; omega
      · right; have hPB' := hPB hPB0; have hQB' := hQB hQB0
        have h1 := Polynomial.natDegree_add_le uP.2 (Polynomial.C (r : ZMod p) * uQ.2)
        have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C (r : ZMod p)) (q := uQ.2)
        simp only [Polynomial.natDegree_C] at h2; omega
  have hPshift_deg := j0LiftShift_deg (b := b) (xR := j0PtX G r) (yR := j0PtY G r) hPA hPB
  have hQshift_deg := j0LiftShift_deg (b := b) (xR := j0PtX G r) (yR := j0PtY G r) hQA hQB
  have hT1_deg := j0Mul_shift_deg (b := b) hPshift_deg.1 hPshift_deg.2 hQA
    (by by_cases h : uQ.2 = 0; exact Or.inl h; exact Or.inr (hQB h))
  have hT2_deg := j0Mul_shift_deg (b := b) hQshift_deg.1 hQshift_deg.2 hPR_deg.1 hPR_deg.2
  have hPhi_deg : 2 * Φ.1.natDegree ≤ 9 * D ∧ (Φ.2 = 0 ∨ 2 * Φ.2.natDegree + 3 ≤ 9 * D) := by
    have hPhi_def : Φ = j0Sub
        (j0Mul b (j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uP) uQ)
        (j0Mul b (j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uQ)
          (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ))) := by
      dsimp only [Φ, j0RatShiftObs]
      rw [j0Mul_comm b (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ))]
    rw [hPhi_def]; dsimp only [j0Sub]
    constructor
    · have := Polynomial.natDegree_sub_le
        (j0Mul b (j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uP) uQ).1
        (j0Mul b (j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uQ)
          (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ))).1
      omega
    · rcases hT1_deg.2 with h10 | h1d <;> rcases hT2_deg.2 with h20 | h2d
      · left; rw [h10, h20, sub_zero]
      · right; rw [h10, zero_sub, Polynomial.natDegree_neg]; exact h2d
      · right; rw [h20, sub_zero]; exact h1d
      · right
        have := Polynomial.natDegree_sub_le
          (j0Mul b (j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uP) uQ).2
          (j0Mul b (j0LiftShift b (j0PtX G r) (j0PtY G r) (3 * D) uQ)
            (j0Add uP (j0Scale (Polynomial.C (r : ZMod p)) uQ))).2
        omega
  have hNorm_deg : (j0Norm b Φ).natDegree ≤ 9 * D := by
    dsimp only [j0Norm]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · have := Polynomial.natDegree_pow_le (p := Φ.1) (n := 2); omega
    · rcases hPhi_deg.2 with h20 | h2d
      · simp [h20]
      · have h1 := Polynomial.natDegree_mul_le (p := j0hP b) (q := Φ.2 ^ 2)
        have h2 := Polynomial.natDegree_pow_le (p := Φ.2) (n := 2)
        rw [j0hP_natDegree b] at h1; omega
  have hPhi_van : J0VanishesAtR b (j0PtX G r) (j0PtY G r) (3 * D) Φ := by
    dsimp only [Φ, j0RatShiftObs]
    exact j0VanishesAtR_sub
      (j0VanishesAtR_mul_right (j0VanishesAtR_liftShift hcR hPA hPB))
      (j0VanishesAtR_mul_left (j0VanishesAtR_liftShift hcR hQA hQB))
  obtain ⟨Q_Φ, hQ_Φ_eq⟩ := j0_linR_pow_dvd_norm_of_vanishesAtR hp5 hcR hxR_ne hPhi_van
  have hQ_Φ_ne : Q_Φ ≠ 0 := fun h0 => hNorm_ne (by rw [hQ_Φ_eq, h0, mul_zero])
  have hlin_monic : (j0LinR (j0PtX G r)).Monic := Polynomial.monic_X_sub_C (j0PtX G r)
  have hlinPow_deg : (j0LinR (j0PtX G r) ^ (3 * D)).natDegree = 3 * D := by
    rw [Polynomial.natDegree_pow, j0LinR, Polynomial.natDegree_X_sub_C, mul_one]
  have hQ_Φ_deg : Q_Φ.natDegree ≤ 6 * D := by
    have hmul_deg := congrArg Polynomial.natDegree hQ_Φ_eq
    rw [Polynomial.natDegree_mul (hlin_monic.pow (3 * D)).ne_zero hQ_Φ_ne, hlinPow_deg] at hmul_deg
    omega
  let TrClean := Tr.filter fun k => j0PtX G k ≠ j0PtX G r
  have hclean_sub : TrClean ⊆ Finset.Icc 1 (n - 1) :=
    fun k hk => hS_sub (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
  have hclean_zero : ∀ k ∈ TrClean,
      Φ.1.eval (j0PtX G k) + j0PtY G k * Φ.2.eval (j0PtX G k) = 0 := by
    intro k hk
    simp only [TrClean, Tr, Finset.mem_filter] at hk
    rcases hk with ⟨⟨hkS, hkrS⟩, hxne⟩
    have hk_i := Finset.mem_Icc.mp (hS_sub hkS)
    have hkr_i := Finset.mem_Icc.mp (hS_sub hkrS)
    obtain ⟨hns_k, hPk, _, hck⟩ := j0Pt_spec hn_prime hn3 hord hk_i.1 (by omega)
    obtain ⟨hns_kr, hPkr, _, hckr⟩ := j0Pt_spec hn_prime hn3 hord (m := k + r) (by omega) (by omega)
    obtain ⟨hns_add, hadd_coords⟩ := j0_affCurve_map_add_coords (RingHom.id (ZMod p)) hns_k hns_r hxne
    have hadd_eq : WeierstrassCurve.Affine.Point.some (j0PtX G (k + r)) (j0PtY G (k + r)) hns_kr =
        WeierstrassCurve.Affine.Point.some
          (j0EvalHom (RingHom.id (ZMod p)) (j0ShiftXNum b (j0PtX G r) (j0PtY G r)) (j0PtX G k) (j0PtY G k) /
            (j0PtX G k - j0PtX G r) ^ 2)
          (j0EvalHom (RingHom.id (ZMod p)) (j0ShiftYNum b (j0PtX G r) (j0PtY G r)) (j0PtX G k) (j0PtY G k) /
            (j0PtX G k - j0PtX G r) ^ 3) hns_add := by
      have hsum_G : (k + r) • G = k • G + r • G := add_nsmul G k r
      rw [hPkr, hPk, hPr] at hsum_G
      exact hsum_G.trans hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hadd_eq
    have heval_id : ∀ (u : J0CE p) (x y : ZMod p),
        j0EvalHom (RingHom.id (ZMod p)) u x y = u.1.eval x + y * u.2.eval x :=
      fun u x y => by simp [j0EvalHom, Polynomial.eval₂_id]
    have hPk_eq : j0EvalHom (RingHom.id (ZMod p)) uP (j0PtX G k) (j0PtY G k) =
        MvPolynomial.eval ![j0PtX G k, j0PtY G k] P := by
      rw [heval_id, ← j0_eval_reduce_eq b P hck]
    have hQk_eq : j0EvalHom (RingHom.id (ZMod p)) uQ (j0PtX G k) (j0PtY G k) =
        MvPolynomial.eval ![j0PtX G k, j0PtY G k] Q := by
      rw [heval_id, ← j0_eval_reduce_eq b Q hck]
    have hPkr_eq : j0EvalHom (RingHom.id (ZMod p)) uP (j0PtX G (k + r)) (j0PtY G (k + r)) =
        MvPolynomial.eval ![j0PtX G (k + r), j0PtY G (k + r)] P := by
      rw [heval_id, ← j0_eval_reduce_eq b P hckr]
    have hQkr_eq : j0EvalHom (RingHom.id (ZMod p)) uQ (j0PtX G (k + r)) (j0PtY G (k + r)) =
        MvPolynomial.eval ![j0PtX G (k + r), j0PtY G (k + r)] Q := by
      rw [heval_id, ← j0_eval_reduce_eq b Q hckr]
    have hm1 := hS_match k hkS
    have hm2 := hS_match (k + r) hkrS
    have hP1 : MvPolynomial.eval ![j0PtX G k, j0PtY G k] P =
        (k : ZMod p) * MvPolynomial.eval ![j0PtX G k, j0PtY G k] Q := (div_eq_iff hm1.1).mp hm1.2
    have hP2 : MvPolynomial.eval ![j0PtX G (k + r), j0PtY G (k + r)] P =
        ((k + r : ℕ) : ZMod p) * MvPolynomial.eval ![j0PtX G (k + r), j0PtY G (k + r)] Q :=
      (div_eq_iff hm2.1).mp hm2.2
    rw [← heval_id Φ (j0PtX G k) (j0PtY G k)]
    dsimp only [Φ, j0RatShiftObs]
    rw [j0EvalHom_sub, j0EvalHom_mul _ b _ _ hck, j0EvalHom_mul _ b _ _ hck,
      j0EvalHom_add, j0EvalHom_scale, Polynomial.eval₂_C,
      j0EvalHom_liftShift _ hPA hPB hck hxne,
      j0EvalHom_liftShift _ hQA hQB hck hxne]
    simp only [RingHom.id_apply]
    rw [← hcoords.1, ← hcoords.2, hPk_eq, hQk_eq, hPkr_eq, hQkr_eq, hP1, hP2]
    simp only [Nat.cast_add]
    ring
  have hclean_le : TrClean.card ≤ Q_Φ.natDegree :=
    j0_vanishing_card_le_quot_natDegree hp5 hn_prime hn3 hord Φ (j0PtX G r) (3 * D) Q_Φ
      hQ_Φ_eq hQ_Φ_ne TrClean hclean_sub (fun k hk => (Finset.mem_filter.mp hk).2) hclean_zero
  have hbad_sub : (Tr.filter fun k => j0PtX G k = j0PtX G r) ⊆ {r, n - r} := by
    intro k hk
    simp only [Tr, Finset.mem_filter] at hk
    have hk_i := Finset.mem_Icc.mp (hS_sub hk.1.1)
    have hor := j0_eq_or_eq_sub_of_ptX_eq hn_prime hn3 hord hk_i.1 (by omega) hr1 hrn hk.2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hor
  have hbad_le : (Tr.filter fun k => j0PtX G k = j0PtX G r).card ≤ 2 :=
    le_trans (Finset.card_le_card hbad_sub) (by
      calc ({r, n - r} : Finset ℕ).card ≤ ({n - r} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp)
  have hsplit : Tr.card = TrClean.card + (Tr.filter fun k => j0PtX G k = j0PtX G r).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k; simp only [TrClean, Finset.mem_union, Finset.mem_filter]
      by_cases h : j0PtX G k = j0PtX G r <;> simp [h]
    · rw [Finset.disjoint_left]; intro k h1 h2
      simp only [TrClean, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
  omega

/-- **Master Sharp Riemann–Roch Lange–Winterhof Rational Bound on ANY Prime-Order `j = 0` Curve
(`n < 2 * p`, `n ≠ p` — covers ALL FIVE `secp384k1` candidates AND `secp256k1`!):**
For ANY prime `p ≥ 5`, ANY `b ≠ 0`, ANY generator `G` on `y² = x³ + b` of prime order `n > 3`
with **`n ≠ p`** and `n < 2 * p`, and ANY subset `S ⊆ {1, ..., n - 1}` matched by `P / Q`:
1. Always (`n < 2 * p`, including `n > p` like `roasbeefLeanCert384k1`):
   **`S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * max P.totalDegree Q.totalDegree + 2)`**!
2. When `n < p` (including `secp256k1` and all four `n < p` `secp384k1` curves):
   **`S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * max P.totalDegree Q.totalDegree + 2)`**! -/
theorem j0_lange_winterhof_rat_bound_sharp {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (P Q : MvPolynomial (Fin 2) (ZMod p))
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 (n - 1))
    (hS_match : ∀ k ∈ S, J0RatMatchesAt G P Q k) :
    S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * max P.totalDegree Q.totalDegree + 2) ∧
    (n < p → S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * max P.totalDegree Q.totalDegree + 2)) := by
  classical
  have hn_ne_zero : (n : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h0
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left p hq2; omega
        · omega
    subst hq1; omega
  have hr_ne_zero_of_ne_p : ∀ r : ℕ, 1 ≤ r → r < n → r ≠ p → (r : ZMod p) ≠ 0 := by
    intro r hr1 hrn hrp h0
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left p hq2; omega
        · omega
    subst hq1; omega
  set D := max P.totalDegree Q.totalDegree
  let pairs := (S ×ˢ S).filter fun ab => ab.1 < ab.2
  have hpairs_card : 2 * pairs.card = S.card * (S.card - 1) := two_mul_ordered_pairs_card S
  let Tr : ℕ → Finset ℕ := fun r => S.filter fun k => k + r ∈ S
  have hpart : pairs.card = ∑ r ∈ Finset.Icc 1 (n - 1), (Tr r).card := by
    have hbij : pairs = (Finset.Icc 1 (n - 1)).biUnion fun r =>
        (Tr r).image fun k => (k, k + r) := by
      ext ⟨a, b'⟩
      simp only [pairs, Tr, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb'⟩, hab⟩
        have ha_i := Finset.mem_Icc.mp (hS_sub ha)
        have hb_i := Finset.mem_Icc.mp (hS_sub hb')
        refine ⟨b' - a, ⟨by omega, by omega⟩, a, ⟨ha, by rwa [Nat.add_sub_of_le (le_of_lt hab)]⟩, ?_⟩
        exact Prod.ext rfl (Nat.add_sub_of_le (le_of_lt hab))
      · rintro ⟨r, ⟨hr1, _⟩, k, ⟨hk, hkr⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨hk, hkr⟩, by omega⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_image_of_injective]; intro k₁ k₂ h; exact (Prod.mk.inj h).1
    · intro r₁ _ r₂ _ hne
      simp only [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨a, b'⟩ h1 h2; simp only [Finset.mem_image] at h1 h2
      rcases h1 with ⟨k₁, _, h1⟩; rcases h2 with ⟨k₂, _, h2⟩
      have ha := (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      have hb' := (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
      omega
  constructor
  · by_cases hS3 : S.card ≤ 3
    · rw [Nat.sub_eq_zero_of_le hS3, mul_zero]; exact Nat.zero_le _
    · push Not at hS3
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let goodShifts := (Finset.Icc 1 (n - 1)).filter fun r => r ≠ p
      have hsum_split : pairs.card ≤ (∑ r ∈ goodShifts, (Tr r).card) + S.card := by
        rw [hpart]
        by_cases hp_in : p ∈ Finset.Icc 1 (n - 1)
        · have hIcc : Finset.Icc 1 (n - 1) = insert p goodShifts := by
            ext r; simp only [goodShifts, Finset.mem_insert, Finset.mem_filter]
            by_cases hrp : r = p
            · subst hrp; simp [hp_in]
            · simp [hrp]
          have hp_not : p ∉ goodShifts := by simp [goodShifts]
          rw [hIcc, Finset.sum_insert hp_not]
          have hTrp_le : (Tr p).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
          omega
        · have hgood_eq : goodShifts = Finset.Icc 1 (n - 1) := by
            ext r; simp only [goodShifts, Finset.mem_filter]
            exact ⟨fun h => h.1, fun hr => ⟨hr, fun hEq => hp_in (hEq ▸ hr)⟩⟩
          rw [hgood_eq]; omega
      have hgood_sum : ∑ r ∈ goodShifts, (Tr r).card ≤ (n - 1) * (6 * D + 2) := by
        calc ∑ r ∈ goodShifts, (Tr r).card
            ≤ ∑ _r ∈ goodShifts, (6 * D + 2) := Finset.sum_le_sum fun r hr => by
              simp only [goodShifts, Finset.mem_filter, Finset.mem_Icc] at hr
              exact j0_shift_set_card_le hp5 hb hn_prime hn3 hord hn_ne_zero P Q S hS_sub hS_match
                hS_ne hr.1.1 (by omega) (hr_ne_zero_of_ne_p r hr.1.1 (by omega) hr.2)
          _ = goodShifts.card * (6 * D + 2) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          _ ≤ (Finset.Icc 1 (n - 1)).card * (6 * D + 2) :=
              Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
          _ = (n - 1) * (6 * D + 2) := by rw [Nat.card_Icc]; simp
      have hsub3 : S.card * (S.card - 3) + 2 * S.card = S.card * (S.card - 1) := by
        have : (S.card - 3) + 2 = S.card - 1 := by omega
        calc S.card * (S.card - 3) + 2 * S.card
            = S.card * ((S.card - 3) + 2) := by ring
          _ = S.card * (S.card - 1) := by rw [this]
      have hassoc : 2 * ((n - 1) * (6 * D + 2)) = 2 * (n - 1) * (6 * D + 2) := by ring
      omega
  · intro hn_lt_p
    by_cases hS1 : S.card ≤ 1
    · rw [Nat.sub_eq_zero_of_le hS1, mul_zero]; exact Nat.zero_le _
    · push Not at hS1
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_le : pairs.card ≤ (n - 1) * (6 * D + 2) := by
        rw [hpart]
        calc ∑ r ∈ Finset.Icc 1 (n - 1), (Tr r).card
            ≤ ∑ _r ∈ Finset.Icc 1 (n - 1), (6 * D + 2) := Finset.sum_le_sum fun r hr => by
              rw [Finset.mem_Icc] at hr
              exact j0_shift_set_card_le hp5 hb hn_prime hn3 hord hn_ne_zero P Q S hS_sub hS_match
                hS_ne hr.1 (by omega) (hr_ne_zero_of_ne_p r hr.1 (by omega) (by omega))
          _ = (Finset.Icc 1 (n - 1)).card * (6 * D + 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
          _ = (n - 1) * (6 * D + 2) := by rw [Nat.card_Icc]; simp
      have hassoc : 2 * ((n - 1) * (6 * D + 2)) = 2 * (n - 1) * (6 * D + 2) := by ring
      omega

/-- **Universal General `j = 0` Prime-Order `k`-Cut Suspension Bridge (`j0_hybrid_exact_rat_bound`):**
For EVERY prime-order `j = 0` curve `y² = x³ + b` over `𝔽_p` (`p ≥ 5`, `b ≠ 0`, `n` prime `> 3`,
`n ≠ p`, `n < 2 * p`), EVERY `k : ℕ`, and EVERY `H : HybridAlgBoolCircuit p k` computing exact
ECDLP on `⟨G⟩`:
1. Always (`n < 2 * p`): **`n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ k`**!
2. When `n < p`: **`n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 2 ^ k`**! -/
theorem j0_hybrid_exact_rat_bound {p n k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p)
    (H : HybridAlgBoolCircuit p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < n → H.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ k ∧
    (n < p → n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 2 ^ k) := by
  obtain ⟨bStar, S, hS_sub, hS_card, hdeg_b, hS_rat⟩ :=
    hybrid_exists_large_rational_branch H (Finset.Icc 1 (n - 1))
      (fun m => (j0PtX G m, j0PtY G m)) (fun m => (m : ZMod p))
      (fun m hm => by rw [Finset.mem_Icc] at hm; exact hH m hm.1 (by omega))
  have hcard_icc : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  rw [hcard_icc] at hS_card
  have hlw := j0_lange_winterhof_rat_bound_sharp hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p
    (H.num bStar) (H.den bStar) S hS_sub hS_rat
  have hnm1_pos : 0 < n - 1 := by omega
  have hpow2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  have hpow2k1 : 2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by rw [pow_succ]
  constructor
  · by_cases hsmall : n - 1 ≤ 3 * 2 ^ k
    · omega
    · push Not at hsmall
      have hlw1 : S.card * (S.card - 3) ≤ 2 * (n - 1) * (6 * H.maxDeg + 2) :=
        le_trans hlw.1 (Nat.mul_le_mul_left _ (by omega))
      have hsub_le : (n - 1) - 3 * 2 ^ k ≤ 2 ^ k * (S.card - 3) := by
        rw [Nat.mul_sub_left_distrib]; omega
      have hmul_lhs : (n - 1) * ((n - 1) - 3 * 2 ^ k) ≤
          (2 ^ k * S.card) * (2 ^ k * (S.card - 3)) := Nat.mul_le_mul hS_card hsub_le
      have hmul_rhs : (n - 1) * ((n - 1) - 3 * 2 ^ k) ≤
          (n - 1) * (2 ^ (2 * k + 1) * (6 * H.maxDeg + 2)) := by
        calc (n - 1) * ((n - 1) - 3 * 2 ^ k)
            ≤ 2 ^ (2 * k) * (S.card * (S.card - 3)) := by
              have hre : (2 ^ k * S.card) * (2 ^ k * (S.card - 3)) =
                  2 ^ (2 * k) * (S.card * (S.card - 3)) := by rw [hpow2k]; ring
              rw [← hre]; exact hmul_lhs
          _ ≤ 2 ^ (2 * k) * (2 * (n - 1) * (6 * H.maxDeg + 2)) := Nat.mul_le_mul_left _ hlw1
          _ = (n - 1) * ((2 ^ (2 * k) * 2) * (6 * H.maxDeg + 2)) := by ring
          _ = (n - 1) * (2 ^ (2 * k + 1) * (6 * H.maxDeg + 2)) := by rw [← hpow2k1]
      have hcancel := Nat.le_of_mul_le_mul_left hmul_rhs hnm1_pos
      omega
  · intro hn_lt_p
    by_cases hsmall : n - 1 ≤ 2 ^ k
    · omega
    · push Not at hsmall
      have hlw2 : S.card * (S.card - 1) ≤ 2 * (n - 1) * (6 * H.maxDeg + 2) :=
        le_trans (hlw.2 hn_lt_p) (Nat.mul_le_mul_left _ (by omega))
      have hsub_le : (n - 1) - 2 ^ k ≤ 2 ^ k * (S.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]; omega
      have hmul_lhs : (n - 1) * ((n - 1) - 2 ^ k) ≤
          (2 ^ k * S.card) * (2 ^ k * (S.card - 1)) := Nat.mul_le_mul hS_card hsub_le
      have hmul_rhs : (n - 1) * ((n - 1) - 2 ^ k) ≤
          (n - 1) * (2 ^ (2 * k + 1) * (6 * H.maxDeg + 2)) := by
        calc (n - 1) * ((n - 1) - 2 ^ k)
            ≤ 2 ^ (2 * k) * (S.card * (S.card - 1)) := by
              have hre : (2 ^ k * S.card) * (2 ^ k * (S.card - 1)) =
                  2 ^ (2 * k) * (S.card * (S.card - 1)) := by rw [hpow2k]; ring
              rw [← hre]; exact hmul_lhs
          _ ≤ 2 ^ (2 * k) * (2 * (n - 1) * (6 * H.maxDeg + 2)) := Nat.mul_le_mul_left _ hlw2
          _ = (n - 1) * ((2 ^ (2 * k) * 2) * (6 * H.maxDeg + 2)) := by ring
          _ = (n - 1) * (2 ^ (2 * k + 1) * (6 * H.maxDeg + 2)) := by rw [← hpow2k1]
      have hcancel := Nat.le_of_mul_le_mul_left hmul_rhs hnm1_pos
      omega

/-! ### 3D. `+1`-Bit Sharpened `secp256k1` Upgrade & All Five `secp384k1` Curve Bridges -/

private theorem secp256k1_addOrderOf_G :
    addOrderOf (Secp256k1.G : (j0AffCurve Secp256k1.p 7).Point) = Secp256k1.n := by
  have hdvd : addOrderOf Secp256k1.G ∣ Secp256k1.n :=
    addOrderOf_dvd_of_nsmul_eq_zero Secp256k1.n_nsmul_G
  rcases Secp256k1.n_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) Secp256k1.G_ne_zero
  · exact heq

/-- **`+1`-Bit Sharpened `secp256k1` Suspension Bridge (`6 * D + 2` Riemann–Roch Optimum):**
Upgrades `RationalHalfFloor`'s `12 * D + 2` (`2^(251 - 2k)`) by **`+1` full bit** to
**`2 ^ (252 - 2 * k) < H.maxDeg`** for EVERY `k ≤ 125` (including `21 ≤ H.maxDeg` at `k = 124`
and `5 ≤ H.maxDeg` at `k = 125`)! -/
theorem secp256k1_hybrid_sharp_bound {k : ℕ} (H : HybridAlgBoolCircuit Secp256k1.p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 2 ^ k := by
  have hb7 : (7 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0
    have hdvd : Secp256k1.p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 Secp256k1.p).mp h0
    have hle : Secp256k1.p ≤ 7 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 7 < Secp256k1.p := by decide
    omega
  have hH' : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (j0PtX (b := 7) Secp256k1.G m) (j0PtY (b := 7) Secp256k1.G m) =
        some (m : ZMod Secp256k1.p) := by
    intro m hm1 hmn
    obtain ⟨hns1, hP1, _, _⟩ := j0Pt_spec (b := 7) (G := Secp256k1.G)
      Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G hm1 hmn
    obtain ⟨hns2, hP2, _, _⟩ := AlgebraicFloor.pt_spec hm1 hmn
    have hEq : WeierstrassCurve.Affine.Point.some (j0PtX (b := 7) Secp256k1.G m)
        (j0PtY (b := 7) Secp256k1.G m) hns1 =
        WeierstrassCurve.Affine.Point.some (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) hns2 :=
      hP1.symm.trans hP2
    rcases (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hEq with ⟨hx, hy⟩
    rw [hx, hy]
    exact hH m hm1 hmn
  exact (j0_hybrid_exact_rat_bound (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) hb7 Secp256k1.n_prime (by decide) secp256k1_addOrderOf_G
    Secp256k1.n_ne_p (by decide) H hH').2 (by decide)

theorem secp256k1_hybrid_sharp_deg_floor {k : ℕ} (hk : k ≤ 125)
    (H : HybridAlgBoolCircuit Secp256k1.p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ (252 - 2 * k) < H.maxDeg := by
  have hb := secp256k1_hybrid_sharp_bound H hH
  by_contra hle
  push Not at hle
  have h1 : 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 2 ^ k ≤
      2 ^ (2 * k + 1) * (6 * 2 ^ (252 - 2 * k) + 2) + 2 ^ k := by gcongr
  have hpow1 : 2 ^ (2 * k + 1) * (6 * 2 ^ (252 - 2 * k)) = 3 * 2 ^ 254 := by
    have h6 : (6 : ℕ) = 3 * 2 ^ 1 := by decide
    rw [h6]
    calc 2 ^ (2 * k + 1) * (3 * 2 ^ 1 * 2 ^ (252 - 2 * k))
        = 3 * (2 ^ (2 * k + 1) * 2 ^ 1 * 2 ^ (252 - 2 * k)) := by ring
      _ = 3 * 2 ^ ((2 * k + 1) + 1 + (252 - 2 * k)) := by rw [← pow_add, ← pow_add]
      _ = 3 * 2 ^ 254 := by congr 2; omega
  have hpow2 : 2 ^ (2 * k + 1) * 2 ≤ 2 ^ 252 := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 2 ^ k ≤ 2 ^ 125 := Nat.pow_le_pow_right (by decide) hk
  have hexpand : 2 ^ (2 * k + 1) * (6 * 2 ^ (252 - 2 * k) + 2) + 2 ^ k =
      2 ^ (2 * k + 1) * (6 * 2 ^ (252 - 2 * k)) + 2 ^ (2 * k + 1) * 2 + 2 ^ k := by ring
  have hcontra : 3 * 2 ^ 254 + 2 ^ 252 + 2 ^ 125 < Secp256k1.n - 1 := by decide
  omega

/-- **`+1`-Bit Sharpened Division-Free Free-Addition `MixedPolyBoolDAG` Floor on `secp256k1`:**
Even with FREE `+` and `-` gates and `k ≤ 125` arbitrary adaptive Boolean MUX cuts, exact
`secp256k1` ECDLP requires **`2 ^ (252 - 2 * k) < H.maxDeg`** and
**`253 - 2 * k ≤ D.wireMulDepth out`** (plus `21 ≤ H.maxDeg`, `5 ≤ mulDepth` at `k = 124`)! -/
theorem secp256k1_hybrid_poly_sharp_mulDepth_floor {w k : ℕ} (hk : k ≤ 125)
    (D : MixedPolyBoolDAG Secp256k1.p w k) (out : Fin w)
    (hD : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out = (m : ZMod Secp256k1.p)) :
    253 - 2 * k ≤ D.wireMulDepth out := by
  have hcol := D.poly_dag_collapses_to_2pow_k_regions out
  have hdeg : 2 ^ (252 - 2 * k) < (D.toHybridPoly out).maxDeg := by
    rw [← (D.toHybridPoly out).toHybridRat_maxDeg]
    exact secp256k1_hybrid_sharp_deg_floor hk (D.toHybridPoly out).toHybridRat
      (fun m hm1 hmn => by
        rw [(D.toHybridPoly out).toHybridRat_evalOpt, hcol.2, hD m hm1 hmn])
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireMulDepth out) ≤ 2 ^ (252 - 2 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem secp256k1_hybrid_sharp_k124_and_k125 :
    (∀ H : HybridAlgBoolCircuit Secp256k1.p 124,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      21 ≤ H.maxDeg) ∧
    (∀ H : HybridAlgBoolCircuit Secp256k1.p 125,
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      5 ≤ H.maxDeg) := by
  constructor
  · intro H hH
    have hb := secp256k1_hybrid_sharp_bound H hH
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * 124 + 1) * (6 * H.maxDeg + 2) + 2 ^ 124 ≤
        2 ^ (2 * 124 + 1) * (6 * 20 + 2) + 2 ^ 124 := by gcongr; omega
    have hcontra : 2 ^ (2 * 124 + 1) * (6 * 20 + 2) + 2 ^ 124 < Secp256k1.n - 1 := by decide
    omega
  · intro H hH
    have hb := secp256k1_hybrid_sharp_bound H hH
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * 125 + 1) * (6 * H.maxDeg + 2) + 2 ^ 125 ≤
        2 ^ (2 * 125 + 1) * (6 * 4 + 2) + 2 ^ 125 := by gcongr; omega
    have hcontra : 2 ^ (2 * 125 + 1) * (6 * 4 + 2) + 2 ^ 125 < Secp256k1.n - 1 := by decide
    omega

/-- **Unconditional `secp384k1` Suspension Bridge Across ALL FIVE 384-Bit Candidates (`∀ k ≤ 189`):**
Wired directly into `Secp384k1CurveFloor` (`callebtc384k1`, `roasbeefMain384k1`,
`roasbeefSmallC384k1`, `roasbeefTwistOptB11`, and `roasbeefLeanCert384k1` — parametric only in
384-bit primality of `c.p, c.n` and a nonzero generator `G` with `c.n • G = 0`):
For EVERY **`k ≤ 189`** arbitrary Boolean scissor cuts (`2^189` smooth pieces!), EVERY
`HybridAlgBoolCircuit c.p k` computing exact ECDLP on `⟨G⟩` MUST satisfy:
1. **`c.n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ k`**, AND
2. **`2 ^ (380 - 2 * k) < H.maxDeg`**! -/
theorem secp384k1_hybrid_rat_deg_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {k : ℕ} (hk : k ≤ 189)
    (H : HybridAlgBoolCircuit c.p k)
    (hH : ∀ m : ℕ, 1 ≤ m → m < c.n →
      H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
        some (m : ZMod c.p)) :
    c.n - 1 ≤ 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ k ∧
    2 ^ (380 - 2 * k) < H.maxDeg := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hparams : 5 ≤ c.p ∧ c.b % c.p ≠ 0 ∧ 3 < c.n ∧ c.n ≠ c.p ∧ c.n < 2 * c.p ∧
      3 * 2 ^ 382 + 2 ^ 380 + 3 * 2 ^ 189 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := by
    intro h0
    exact hparams.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hbnd := (j0_hybrid_exact_rat_bound (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hparams.1 hb_ne hn hparams.2.2.1 hord hparams.2.2.2.1 hparams.2.2.2.2.1 H hH).1
  refine ⟨hbnd, ?_⟩
  by_contra hle
  push Not at hle
  have h1 : 2 ^ (2 * k + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ k ≤
      2 ^ (2 * k + 1) * (6 * 2 ^ (380 - 2 * k) + 2) + 3 * 2 ^ k := by gcongr
  have hpow1 : 2 ^ (2 * k + 1) * (6 * 2 ^ (380 - 2 * k)) = 3 * 2 ^ 382 := by
    have h6 : (6 : ℕ) = 3 * 2 ^ 1 := by decide
    rw [h6]
    calc 2 ^ (2 * k + 1) * (3 * 2 ^ 1 * 2 ^ (380 - 2 * k))
        = 3 * (2 ^ (2 * k + 1) * 2 ^ 1 * 2 ^ (380 - 2 * k)) := by ring
      _ = 3 * 2 ^ ((2 * k + 1) + 1 + (380 - 2 * k)) := by rw [← pow_add, ← pow_add]
      _ = 3 * 2 ^ 382 := by congr 2; omega
  have hpow2 : 2 ^ (2 * k + 1) * 2 ≤ 2 ^ 380 := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpow3 : 3 * 2 ^ k ≤ 3 * 2 ^ 189 :=
    Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hk)
  have hexpand : 2 ^ (2 * k + 1) * (6 * 2 ^ (380 - 2 * k) + 2) + 3 * 2 ^ k =
      2 ^ (2 * k + 1) * (6 * 2 ^ (380 - 2 * k)) + 2 ^ (2 * k + 1) * 2 + 3 * 2 ^ k := by ring
  have hcontra := hparams.2.2.2.2.2
  omega

/-- **Sequential/Adaptive `MixedArithBoolDAG` Depth Floor Across ALL FIVE `secp384k1` Curves
(`∀ k ≤ 189`):**
Every `k`-cut `MixedArithBoolDAG` computing exact ECDLP on any of the five 384-bit `secp384k1`
curves MUST have **`381 - 2 * k ≤ D.wireDepth out`** (`≥ 381` at `k = 0`, `≥ 253` at `k = 64`,
`≥ 125` at `k = 128`, `≥ 5` at `k = 188`, `≥ 3` at `k = 189`)! -/
theorem secp384k1_hybrid_arith_depth_floor
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {w k : ℕ} (hk : k ≤ 189)
    (D : MixedArithBoolDAG c.p w k) (out : Fin w)
    (hD : ∀ m : ℕ, 1 ≤ m → m < c.n →
      D.evalWires (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) out =
        some (m : ZMod c.p)) :
    381 - 2 * k ≤ D.wireDepth out := by
  have hcol := D.hybrid_dag_collapses_to_2pow_k_regions out
  have hdeg := (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord hk (D.toHybrid out)
    (fun m hm1 hmn => hcol.2 _ _ (m : ZMod c.p) (hD m hm1 hmn))).2
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireDepth out) ≤ 2 ^ (380 - 2 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **`+1`-Bit Sharpened Sequential/Adaptive `MixedArithBoolDAG` Depth Floor on `secp256k1`:**
Upgrades `252 - 2 * k ≤ D.wireDepth out` to **`253 - 2 * k ≤ D.wireDepth out`** for EVERY
`k ≤ 125` (`≥ 253` at `k = 0`, `≥ 5` at `k = 124`, `≥ 3` at `k = 125`). -/
theorem secp256k1_hybrid_sharp_arith_depth_floor {w k : ℕ} (hk : k ≤ 125)
    (D : MixedArithBoolDAG Secp256k1.p w k) (out : Fin w)
    (hD : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out = some (m : ZMod Secp256k1.p)) :
    253 - 2 * k ≤ D.wireDepth out := by
  have hcol := D.hybrid_dag_collapses_to_2pow_k_regions out
  have hdeg : 2 ^ (252 - 2 * k) < (D.toHybrid out).maxDeg :=
    secp256k1_hybrid_sharp_deg_floor hk (D.toHybrid out)
      (fun m hm1 hmn => hcol.2 _ _ (m : ZMod Secp256k1.p) (hD m hm1 hmn))
  by_contra hlt
  push Not at hlt
  have hpow : 2 ^ (D.wireDepth out) ≤ 2 ^ (252 - 2 * k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Concrete `secp384k1` Milestone Bundle Across ALL FIVE 384-Bit Candidates:**
Certifies exact exponential degree and arithmetic-depth milestones at `k = 0, 32, 64, 128`, plus
exact sharp minimum degrees **`21 ≤ H.maxDeg`** (`5 ≤ wireDepth`) at `k = 188` and
**`5 ≤ H.maxDeg`** (`3 ≤ wireDepth`) at `k = 189` across all five 384-bit curves! -/
theorem secp384k1_hybrid_milestones
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ H : HybridAlgBoolCircuit c.p 0,
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 380 < H.maxDeg) ∧
    (∀ H : HybridAlgBoolCircuit c.p 32,
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 316 < H.maxDeg) ∧
    (∀ H : HybridAlgBoolCircuit c.p 64,
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 252 < H.maxDeg) ∧
    (∀ H : HybridAlgBoolCircuit c.p 128,
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      2 ^ 124 < H.maxDeg) ∧
    (∀ H : HybridAlgBoolCircuit c.p 188,
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      21 ≤ H.maxDeg) ∧
    (∀ H : HybridAlgBoolCircuit c.p 189,
      (∀ m, 1 ≤ m → m < c.n →
        H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
          some (m : ZMod c.p)) →
      5 ≤ H.maxDeg) ∧
    (∀ w (D : MixedArithBoolDAG c.p w 188) (out : Fin w),
      (∀ m, 1 ≤ m → m < c.n →
        D.evalWires (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) out =
          some (m : ZMod c.p)) →
      5 ≤ D.wireDepth out) ∧
    (∀ w (D : MixedArithBoolDAG c.p w 189) (out : Fin w),
      (∀ m, 1 ≤ m → m < c.n →
        D.evalWires (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) out =
          some (m : ZMod c.p)) →
      3 ≤ D.wireDepth out) := by
  have h188_189 :
      2 ^ (2 * 188 + 1) * (6 * 20 + 2) + 3 * 2 ^ 188 < c.n - 1 ∧
      2 ^ (2 * 189 + 1) * (6 * 4 + 2) + 3 * 2 ^ 189 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨fun H hH => (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).2,
    fun H hH => (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).2,
    fun H hH => (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).2,
    fun H hH => (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).2,
    ?_, ?_,
    fun w D out hD => secp384k1_hybrid_arith_depth_floor c hc hn G hG_ne hG_ord (by decide) D out hD,
    fun w D out hD => secp384k1_hybrid_arith_depth_floor c hc hn G hG_ne hG_ord (by decide) D out hD⟩
  · intro H hH
    have hb := (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).1
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * 188 + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ 188 ≤
        2 ^ (2 * 188 + 1) * (6 * 20 + 2) + 3 * 2 ^ 188 := by gcongr; omega
    have := h188_189.1
    omega
  · intro H hH
    have hb := (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord (by decide) H hH).1
    by_contra hlt; push Not at hlt
    have hsmall : 2 ^ (2 * 189 + 1) * (6 * H.maxDeg + 2) + 3 * 2 ^ 189 ≤
        2 ^ (2 * 189 + 1) * (6 * 4 + 2) + 3 * 2 ^ 189 := by gcongr; omega
    have := h188_189.2
    omega

end GeneralJ0CurveEngine

/-! ## Section 4: Passing Paul's Anomalous `n = p` Loophole Test & Smooth-Order Contrast -/

section PaulLoopholeTest

/-! ### 4A. Universal Anomalous `n = p` Zero-Cut Degree-1 Collapse (`k = 0, deg = 1, depth = 1`) -/

/-- Explicit **`k = 0`-cut, `maxDeg = 1`** `HybridAlgBoolCircuit p 0` computing `X / g` in a
single field division — solving discrete logarithm on `(ZMod p, +)` and on ANY anomalous curve
equipped with its additive isomorphism `φ : E(𝔽_p) ≃+ ZMod p` with **zero scissor cuts**. -/
noncomputable def anomalousDivCircuit (p : ℕ) (g : ZMod p) : HybridAlgBoolCircuit p 0 where
  cuts := Fin.elim0
  num := fun _ => MvPolynomial.X 0
  den := fun _ => MvPolynomial.C g

theorem anomalousDivCircuit_maxDeg {p : ℕ} [Fact p.Prime] (g : ZMod p) :
    (anomalousDivCircuit p g).maxDeg = 1 := by
  unfold HybridAlgBoolCircuit.maxDeg
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro b _
    simp [anomalousDivCircuit]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun b : Fin 0 → Bool =>
        max ((anomalousDivCircuit p g).num b).totalDegree
          ((anomalousDivCircuit p g).den b).totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [anomalousDivCircuit]

theorem anomalousDivCircuit_evalOpt {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0)
    (x y : ZMod p) :
    (anomalousDivCircuit p g).evalOpt x y = some (x * g⁻¹) := by
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  simp [anomalousDivCircuit, hg, div_eq_mul_inv]

/-- Explicit **`k = 0`-cut, `wireDepth = 1`** `MixedArithBoolDAG p 4 0` computing `X / g`:
* Wire `0`: input `X` (depth `0`)
* Wire `1`: input `Y` (depth `0`)
* Wire `2`: constant `g` (depth `0`)
* Wire `3`: `div 0 2` = `X / g` (depth `1`, **0 Boolean cuts, 1 field division**!). -/
def anomalousDivDAG (p : ℕ) (g : ZMod p) : MixedArithBoolDAG p 4 0 :=
  MixedArithBoolDAG.arith
    (MixedArithBoolDAG.arith MixedArithBoolDAG.inputs (.const g))
    (.div ⟨0, by decide⟩ ⟨2, by decide⟩)

theorem anomalousDivDAG_wireDepth (p : ℕ) (g : ZMod p) :
    (anomalousDivDAG p g).wireDepth ⟨3, by decide⟩ = 1 := by
  rfl

theorem anomalousDivDAG_evalWires {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0)
    (x y : ZMod p) :
    (anomalousDivDAG p g).evalWires x y ⟨3, by decide⟩ = some (x * g⁻¹) := by
  change (if g = 0 then none else some (x / g)) = some (x * g⁻¹)
  simp [hg, div_eq_mul_inv]

/-- Explicit **`k = 0`-cut, `maxDeg = 1`** two-input `HybridAlgBoolCircuit p 0` computing `X / Y`
for Smart's `ℤ/p²ℤ` one-clock extraction `(smartExtract pLift, smartExtract gLift) ↦ k`. -/
noncomputable def smartTwoInputDivCircuit (p : ℕ) : HybridAlgBoolCircuit p 0 where
  cuts := Fin.elim0
  num := fun _ => MvPolynomial.X 0
  den := fun _ => MvPolynomial.X 1

theorem smartTwoInputDivCircuit_maxDeg {p : ℕ} [Fact p.Prime] :
    (smartTwoInputDivCircuit p).maxDeg = 1 := by
  unfold HybridAlgBoolCircuit.maxDeg
  apply le_antisymm
  · rw [Finset.sup_le_iff]
    intro b _
    simp [smartTwoInputDivCircuit]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun b : Fin 0 → Bool =>
        max ((smartTwoInputDivCircuit p).num b).totalDegree
          ((smartTwoInputDivCircuit p).den b).totalDegree)
      (Finset.mem_univ Fin.elim0))
    simp [smartTwoInputDivCircuit]

theorem smartTwoInputDivCircuit_evalOpt {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hy : y ≠ 0) :
    (smartTwoInputDivCircuit p).evalOpt x y = some (x * y⁻¹) := by
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  simp [smartTwoInputDivCircuit, hy, div_eq_mul_inv]

/-- Explicit **`k = 0`-cut, `wireDepth = 1`** two-input `MixedArithBoolDAG p 3 0` computing `X / Y`:
wire `0 = X`, wire `1 = Y`, wire `2 = div 0 1` (**0 cuts, 1 single division, depth `1`**). -/
def smartTwoInputDivDAG (p : ℕ) : MixedArithBoolDAG p 3 0 :=
  MixedArithBoolDAG.arith MixedArithBoolDAG.inputs (.div ⟨0, by decide⟩ ⟨1, by decide⟩)

theorem smartTwoInputDivDAG_wireDepth (p : ℕ) :
    (smartTwoInputDivDAG p).wireDepth ⟨2, by decide⟩ = 1 := by
  rfl

theorem smartTwoInputDivDAG_evalWires {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hy : y ≠ 0) :
    (smartTwoInputDivDAG p).evalWires x y ⟨2, by decide⟩ = some (x * y⁻¹) := by
  change (if y = 0 then none else some (x / y)) = some (x * y⁻¹)
  simp [hy, div_eq_mul_inv]

/-- **Paul's Anomalous `n = p` Loophole Test — Zero-Cut Degree-1 Collapse
(`anomalous_zero_cut_degree_one_collapse`):**
Proves that our Suspension Bridge proof genuinely uses `n ≠ p` (non-anomalous prime order) and
**cleanly collapses to `k = 0` scissor cuts, `maxDeg = 1`, `wireDepth = 1`** in the anomalous
`n = p` regime across ALL FOUR formalizations:
1. **Universal Additive Group `(ZMod p, +)` (`p` any prime, `g ≠ 0`):** `anomalousDivCircuit p g`
   (`maxDeg = 1`) and `anomalousDivDAG p g` (`wireDepth = 1`, `k = 0`) recover `(x : ZMod p)` from
   `x • g` for ALL `x : ℕ` (via `WeakCurveEdge.additive_dlog_linear_formula`).
2. **Any Anomalous Additive Isomorphism `φ : A ≃+ ZMod p` (`G ≠ 0`):** `anomalousDivDAG p (φ G)`
   (`k = 0, wireDepth = 1`) recovers `(x : ZMod p)` from `φ (x • G)` for ALL `x : ℕ` (via
   `WeakCurveEdge.anomalous_group_dlog_via_iso`).
3. **Smart's `ℤ/p²ℤ` One-Clock Lift (`PadicTwoClockFloor.oneClockNonSplitExt`):** for EVERY prime
   `p`, `smartTwoInputDivCircuit p` (`maxDeg = 1`, `k = 0`) and `smartTwoInputDivDAG p`
   (`wireDepth = 1`, `k = 0`) recover EVERY scalar `k : ZMod p` from
   `(smartExtract pLift, smartExtract gLift)` with 100% accuracy (via
   `PadicTwoClockFloor.padic_two_clock_dichotomy`).
4. **Concrete Anomalous Elliptic Curve Witness over `𝔽_5` (`WeakCurveEdge.anomCurve5`):**
   `y² = x³ + 3x + 2` over `𝔽_5` is nonsingular with `#E(𝔽_5) = 5 = p` and generator `anomG5` of
   order `5`, and our `k = 0`-cut, `maxDeg = 1`, `wireDepth = 1` circuit/DAG recovers exact ECDLP
   for ALL `x : ℕ`! -/
theorem anomalous_zero_cut_degree_one_collapse :
    (∀ {p : ℕ} [Fact p.Prime] (g : ZMod p), g ≠ 0 →
      (anomalousDivCircuit p g).maxDeg = 1 ∧
      (anomalousDivDAG p g).wireDepth ⟨3, by decide⟩ = 1 ∧
      ∀ (x : ℕ) (y : ZMod p),
        (anomalousDivCircuit p g).evalOpt (x • g) y = some (x : ZMod p) ∧
        (anomalousDivDAG p g).evalWires (x • g) y ⟨3, by decide⟩ = some (x : ZMod p)) ∧
    (∀ {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] (φ : A ≃+ ZMod p) (G : A), G ≠ 0 →
      ∀ (x : ℕ) (y : ZMod p),
        (anomalousDivCircuit p (φ G)).evalOpt (φ (x • G)) y = some (x : ZMod p) ∧
        (anomalousDivDAG p (φ G)).evalWires (φ (x • G)) y ⟨3, by decide⟩ = some (x : ZMod p)) ∧
    (∀ {p : ℕ} [hp : Fact p.Prime],
      let ext := PadicTwoClockFloor.oneClockNonSplitExt hp.out
      ¬ ext.Splits ∧
      (smartTwoInputDivCircuit p).maxDeg = 1 ∧
      (smartTwoInputDivDAG p).wireDepth ⟨2, by decide⟩ = 1 ∧
      ∀ (gLift : ZMod (p ^ 2)), ext.π gLift ≠ 0 →
        ∀ (k : ZMod p) (pLift : ZMod (p ^ 2)),
          ext.π pLift = k • ext.π gLift →
            (smartTwoInputDivCircuit p).evalOpt
              (PadicTwoClockFloor.smartExtract ext pLift)
              (PadicTwoClockFloor.smartExtract ext gLift) = some k ∧
            (smartTwoInputDivDAG p).evalWires
              (PadicTwoClockFloor.smartExtract ext pLift)
              (PadicTwoClockFloor.smartExtract ext gLift) ⟨2, by decide⟩ = some k) ∧
    (WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
      Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
      addOrderOf WeakCurveEdge.anomG5 = 5 ∧
      (anomalousDivCircuit 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5)).maxDeg = 1 ∧
      (anomalousDivDAG 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5)).wireDepth
        ⟨3, by decide⟩ = 1 ∧
      ∀ (x : ℕ) (y : ZMod 5),
        (anomalousDivCircuit 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5)).evalOpt
          (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5) ∧
        (anomalousDivDAG 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5)).evalWires
          (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y ⟨3, by decide⟩ =
          some (x : ZMod 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ g hg
    refine ⟨anomalousDivCircuit_maxDeg g, anomalousDivDAG_wireDepth p g, fun x y => ?_⟩
    have hlin := WeakCurveEdge.additive_dlog_linear_formula g hg x (x • g) rfl
    exact ⟨by rw [anomalousDivCircuit_evalOpt g hg, hlin],
      by rw [anomalousDivDAG_evalWires g hg, hlin]⟩
  · intro p _ A _ φ G hG x y
    have hlin := WeakCurveEdge.anomalous_group_dlog_via_iso φ G hG x (x • G) rfl
    exact ⟨by rw [anomalousDivCircuit_evalOpt (φ G) hlin.1, hlin.2],
      by rw [anomalousDivDAG_evalWires (φ G) hlin.1, hlin.2]⟩
  · intro p hp
    have hdich := (PadicTwoClockFloor.padic_two_clock_dichotomy.{0} hp.out).1
    refine ⟨hdich.1, smartTwoInputDivCircuit_maxDeg, smartTwoInputDivDAG_wireDepth p, ?_⟩
    intro gLift hG k pLift hP
    have hne : PadicTwoClockFloor.smartExtract
        (PadicTwoClockFloor.oneClockNonSplitExt hp.out) gLift ≠ 0 := by
      rw [PadicTwoClockFloor.smartExtract_oneClockNonSplitExt hp.out gLift]
      exact hG
    have hrec := hdich.2 gLift hG k pLift hP
    exact ⟨by rw [smartTwoInputDivCircuit_evalOpt _ _ hne, hrec],
      by rw [smartTwoInputDivDAG_evalWires _ _ hne, hrec]⟩
  · have hw := WeakCurveEdge.weak_anomalous_curve_witness
    have hφG : WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5 ≠ 0 :=
      (WeakCurveEdge.anomalous_group_dlog_via_iso WeakCurveEdge.anomCurve5Iso
        WeakCurveEdge.anomG5 WeakCurveEdge.anomG5_ne_zero 0 0 (by simp)).1
    refine ⟨hw.1, hw.2.1, hw.2.2.1,
      anomalousDivCircuit_maxDeg _, anomalousDivDAG_wireDepth _ _, fun x y => ?_⟩
    exact ⟨by rw [anomalousDivCircuit_evalOpt _ hφG, hw.2.2.2 x],
      by rw [anomalousDivDAG_evalWires _ hφG, hw.2.2.2 x]⟩

/-! ### 4B. Smooth-Order Pohlig–Hellman Few-Cut Contrast (`smoothCurve5`, `#E(𝔽_5) = 6 = 2 * 3`) -/

private theorem smooth5_negY (x y : ZMod 5) :
    WeakCurveEdge.smoothCurve5.toAffine.negY x y = -y := by
  rw [WeierstrassCurve.Affine.negY]
  change -y - 0 * x - 0 = -y
  ring

private theorem smooth5_2G_ns :
    WeakCurveEdge.smoothCurve5.toAffine.Nonsingular (3 : ZMod 5) (3 : ZMod 5) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    WeakCurveEdge.smoothCurve5_Δ_ne_zero).mp
    ((WeakCurveEdge.smoothCurve5_equation_iff 3 3).mpr (by decide))

private theorem smooth5_3G_ns :
    WeakCurveEdge.smoothCurve5.toAffine.Nonsingular (2 : ZMod 5) (0 : ZMod 5) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    WeakCurveEdge.smoothCurve5_Δ_ne_zero).mp
    ((WeakCurveEdge.smoothCurve5_equation_iff 2 0).mpr (by decide))

private theorem smooth5_4G_ns :
    WeakCurveEdge.smoothCurve5.toAffine.Nonsingular (3 : ZMod 5) (2 : ZMod 5) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    WeakCurveEdge.smoothCurve5_Δ_ne_zero).mp
    ((WeakCurveEdge.smoothCurve5_equation_iff 3 2).mpr (by decide))

private theorem smooth5_5G_ns :
    WeakCurveEdge.smoothCurve5.toAffine.Nonsingular (4 : ZMod 5) (4 : ZMod 5) :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    WeakCurveEdge.smoothCurve5_Δ_ne_zero).mp
    ((WeakCurveEdge.smoothCurve5_equation_iff 4 4).mpr (by decide))

private theorem smooth5_two_nsmul :
    (2 : ℕ) • WeakCurveEdge.smoothG5 = .some 3 3 smooth5_2G_ns := by
  rw [two_nsmul]
  unfold WeakCurveEdge.smoothG5
  have hneg : (1 : ZMod 5) ≠ WeakCurveEdge.smoothCurve5.toAffine.negY 4 1 := by
    rw [smooth5_negY]; decide
  rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hneg]
  have hsl : WeakCurveEdge.smoothCurve5.toAffine.slope 4 4 1 1 = 4 := by
    have hform : WeakCurveEdge.smoothCurve5.toAffine.slope 4 4 1 1 =
        3 * (4 : ZMod 5) ^ 2 / (2 * 1) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg, smooth5_negY]
      change (3 * (4 : ZMod 5) ^ 2 + 2 * 0 * 4 + 0 - 0 * 1) / (1 - -1) =
        3 * (4 : ZMod 5) ^ 2 / (2 * 1)
      ring
    rw [hform, div_eq_iff (by decide : (2 : ZMod 5) * 1 ≠ 0)]
    decide
  have hx : WeakCurveEdge.smoothCurve5.toAffine.addX 4 4
      (WeakCurveEdge.smoothCurve5.toAffine.slope 4 4 1 1) = 3 := by
    rw [hsl, WeierstrassCurve.Affine.addX]
    change (4 : ZMod 5) ^ 2 + 0 * 4 - 0 - 4 - 4 = 3
    decide
  have hy : WeakCurveEdge.smoothCurve5.toAffine.addY 4 4 1
      (WeakCurveEdge.smoothCurve5.toAffine.slope 4 4 1 1) = 3 := by
    rw [hsl, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      smooth5_negY, WeierstrassCurve.Affine.addX]
    change -(4 * ((4 : ZMod 5) ^ 2 + 0 * 4 - 0 - 4 - 4 - 4) + 1) = 3
    decide
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

private theorem smooth5_three_nsmul :
    (3 : ℕ) • WeakCurveEdge.smoothG5 = .some 2 0 smooth5_3G_ns := by
  have h3 : (3 : ℕ) • WeakCurveEdge.smoothG5 =
      WeakCurveEdge.smoothG5 + (2 : ℕ) • WeakCurveEdge.smoothG5 := by
    rw [show (3 : ℕ) = 1 + 2 by decide, add_nsmul, one_nsmul]
  rw [h3, smooth5_two_nsmul]
  unfold WeakCurveEdge.smoothG5
  have hxne : (4 : ZMod 5) ≠ 3 := by decide
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  have hsl : WeakCurveEdge.smoothCurve5.toAffine.slope 4 3 1 3 = 3 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hxne,
      div_eq_iff (by decide : (4 : ZMod 5) - 3 ≠ 0)]
    decide
  have hx : WeakCurveEdge.smoothCurve5.toAffine.addX 4 3
      (WeakCurveEdge.smoothCurve5.toAffine.slope 4 3 1 3) = 2 := by
    rw [hsl, WeierstrassCurve.Affine.addX]
    change (3 : ZMod 5) ^ 2 + 0 * 3 - 0 - 4 - 3 = 2
    decide
  have hy : WeakCurveEdge.smoothCurve5.toAffine.addY 4 3 1
      (WeakCurveEdge.smoothCurve5.toAffine.slope 4 3 1 3) = 0 := by
    rw [hsl, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      smooth5_negY, WeierstrassCurve.Affine.addX]
    change -(3 * ((3 : ZMod 5) ^ 2 + 0 * 3 - 0 - 4 - 3 - 4) + 1) = 0
    decide
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

private theorem smooth5_six_nsmul : (6 : ℕ) • WeakCurveEdge.smoothG5 = 0 := by
  have h := addOrderOf_nsmul_eq_zero WeakCurveEdge.smoothG5
  rwa [WeakCurveEdge.smoothG5_addOrderOf] at h

private theorem smooth5_four_nsmul :
    (4 : ℕ) • WeakCurveEdge.smoothG5 = .some 3 2 smooth5_4G_ns := by
  have hneg : (4 : ℕ) • WeakCurveEdge.smoothG5 = -((2 : ℕ) • WeakCurveEdge.smoothG5) :=
    eq_neg_of_add_eq_zero_left (by rw [← add_nsmul]; exact smooth5_six_nsmul)
  rw [hneg, smooth5_two_nsmul, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, smooth5_negY]
  exact ⟨trivial, by decide⟩

private theorem smooth5_five_nsmul :
    (5 : ℕ) • WeakCurveEdge.smoothG5 = .some 4 4 smooth5_5G_ns := by
  have hneg : (5 : ℕ) • WeakCurveEdge.smoothG5 = -WeakCurveEdge.smoothG5 := by
    apply eq_neg_of_add_eq_zero_left
    calc (5 : ℕ) • WeakCurveEdge.smoothG5 + WeakCurveEdge.smoothG5
        = (5 : ℕ) • WeakCurveEdge.smoothG5 + (1 : ℕ) • WeakCurveEdge.smoothG5 := by rw [one_nsmul]
      _ = (6 : ℕ) • WeakCurveEdge.smoothG5 := (add_nsmul WeakCurveEdge.smoothG5 5 1).symm
      _ = 0 := smooth5_six_nsmul
  rw [hneg]
  unfold WeakCurveEdge.smoothG5
  rw [WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, smooth5_negY]
  exact ⟨trivial, by decide⟩

/-- **Explicit `k = 3`-Cut, `maxDeg = 0` Pohlig–Hellman CRT Hybrid Circuit on
`WeakCurveEdge.smoothCurve5` (`y² = x³ + 7` over `𝔽_5`, `#E(𝔽_5) = 6 = 2 * 3`):**
* Cut `0`: order-`2` Pohlig–Hellman projection (`m % 2 = 1` iff `3 • P = (2, 0)` iff `x ∈ {4, 2}`).
* Cut `1`: order-`3` Pohlig–Hellman projection (`m % 3 = 1` iff `2 • P = (3, 3)`).
* Cut `2`: order-`3` Pohlig–Hellman projection (`m % 3 = 2` iff `2 • P = (3, 2)`).
* Each of the `2^3 = 8` branches is a **degree-`0` constant** returning the CRT-recombined scalar
  `((ZMod.chineseRemainder (Coprime 2 3)).symm (x₁, x₂)).val`! -/
noncomputable def smoothCurve5CRTCircuit : HybridAlgBoolCircuit 5 3 where
  cuts := fun i xy =>
    match i with
    | ⟨0, _⟩ => decide (xy.1 = 4 ∨ xy.1 = 2)
    | ⟨1, _⟩ => decide (xy = (4, 1) ∨ xy = (3, 2))
    | ⟨2, _⟩ => decide (xy = (3, 3) ∨ xy = (4, 4))
  num := fun b =>
    let x₁ : ZMod 2 := if b ⟨0, by decide⟩ then 1 else 0
    let x₂ : ZMod 3 :=
      if b ⟨1, by decide⟩ then 1 else if b ⟨2, by decide⟩ then 2 else 0
    let z6 : ZMod (2 * 3) :=
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm (x₁, x₂)
    MvPolynomial.C (z6.val : ZMod 5)
  den := fun _ => 1

theorem smoothCurve5CRTCircuit_maxDeg : smoothCurve5CRTCircuit.maxDeg = 0 := by
  apply Nat.le_zero.mp
  rw [HybridAlgBoolCircuit.maxDeg_le_iff]
  intro b
  simp only [smoothCurve5CRTCircuit, MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_one,
    max_self, le_refl]

private theorem smoothCurve5CRTCircuit_evalOpt_eq (x y : ZMod 5) (b0 b1 b2 : Bool)
    (h0 : decide (x = 4 ∨ x = 2) = b0)
    (h1 : decide ((x, y) = (4, 1) ∨ (x, y) = (3, 2)) = b1)
    (h2 : decide ((x, y) = (3, 3) ∨ (x, y) = (4, 4)) = b2) :
    smoothCurve5CRTCircuit.evalOpt x y =
      some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        (if b0 then (1 : ZMod 2) else 0,
         if b1 then (1 : ZMod 3) else if b2 then 2 else 0)).val : ZMod 5) := by
  rw [HybridAlgBoolCircuit.evalOpt_eq_some_iff]
  refine ⟨by simp [smoothCurve5CRTCircuit], ?_⟩
  change MvPolynomial.eval ![x, y]
      (MvPolynomial.C (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        (if smoothCurve5CRTCircuit.signature x y ⟨0, by decide⟩ then (1 : ZMod 2) else 0,
         if smoothCurve5CRTCircuit.signature x y ⟨1, by decide⟩ then (1 : ZMod 3)
         else if smoothCurve5CRTCircuit.signature x y ⟨2, by decide⟩ then 2 else 0)).val : ZMod 5)) /
      MvPolynomial.eval ![x, y] 1 = _
  rw [map_one, div_one, MvPolynomial.eval_C]
  have hs0 : smoothCurve5CRTCircuit.signature x y ⟨0, by decide⟩ = b0 := h0
  have hs1 : smoothCurve5CRTCircuit.signature x y ⟨1, by decide⟩ = b1 := h1
  have hs2 : smoothCurve5CRTCircuit.signature x y ⟨2, by decide⟩ = b2 := h2
  rw [hs0, hs1, hs2]

/-- **Smooth-Order Pohlig–Hellman Few-Cut Contrast (`smooth_order_few_cuts_contrast`):**
On `WeakCurveEdge.smoothCurve5` (`y² = x³ + 7` over `𝔽_5`, smooth composite order `6 = 2 * 3`),
`smoothCurve5CRTCircuit` uses only **`k = 3` subgroup cuts** (`1` cut for `ℤ/2ℤ`, `2` cuts for
`ℤ/3ℤ`) and **`maxDeg = 0`**, recovering the exact discrete log for EVERY nonzero point
`m • smoothG5` (`1 ≤ m < 6`), directly wired into `WeakCurveEdge.weak_smooth_curve_witness` and
`ZMod.chineseRemainder`! -/
theorem smooth_order_few_cuts_contrast :
    WeakCurveEdge.smoothCurve5.Δ ≠ 0 ∧
    Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
    ¬ Nat.Prime (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point) ∧
    addOrderOf WeakCurveEdge.smoothG5 = 2 * 3 ∧
    smoothCurve5CRTCircuit.maxDeg = 0 ∧
    ∀ m : ℕ, 1 ≤ m → m < 6 →
      ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
        m • WeakCurveEdge.smoothG5 = .some x y hns ∧
        smoothCurve5CRTCircuit.evalOpt x y = some (m : ZMod 5) := by
  have hw := WeakCurveEdge.weak_smooth_curve_witness
  refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, smoothCurve5CRTCircuit_maxDeg, ?_⟩
  intro m hm1 hm6
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨4, 1, WeakCurveEdge.smoothG5_ns, one_nsmul _, ?_⟩
    rw [smoothCurve5CRTCircuit_evalOpt_eq 4 1 true true false (by decide) (by decide) (by decide)]
    have hcrt : (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        ((1 : ZMod 2), (1 : ZMod 3)) = (1 : ZMod (2 * 3)) :=
      hw.2.2.2.2 1 1 1 rfl rfl
    change some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
      ((1 : ZMod 2), (1 : ZMod 3))).val : ZMod 5) = some (1 : ZMod 5)
    rw [hcrt]; rfl
  · refine ⟨3, 3, smooth5_2G_ns, smooth5_two_nsmul, ?_⟩
    rw [smoothCurve5CRTCircuit_evalOpt_eq 3 3 false false true (by decide) (by decide) (by decide)]
    have hcrt : (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        ((0 : ZMod 2), (2 : ZMod 3)) = (2 : ZMod (2 * 3)) :=
      hw.2.2.2.2 2 0 2 (by rw [zero_nsmul, smul_smul]; exact smooth5_six_nsmul.symm) rfl
    change some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
      ((0 : ZMod 2), (2 : ZMod 3))).val : ZMod 5) = some (2 : ZMod 5)
    rw [hcrt]; rfl
  · refine ⟨2, 0, smooth5_3G_ns, smooth5_three_nsmul, ?_⟩
    rw [smoothCurve5CRTCircuit_evalOpt_eq 2 0 true false false (by decide) (by decide) (by decide)]
    have hcrt : (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        ((1 : ZMod 2), (0 : ZMod 3)) = (3 : ZMod (2 * 3)) :=
      hw.2.2.2.2 3 1 0
        (by
          rw [one_nsmul, smul_smul]
          calc (3 : ℕ) • WeakCurveEdge.smoothG5
              = (3 : ℕ) • WeakCurveEdge.smoothG5 + 0 := (add_zero _).symm
            _ = (3 : ℕ) • WeakCurveEdge.smoothG5 + (6 : ℕ) • WeakCurveEdge.smoothG5 := by
                rw [smooth5_six_nsmul]
            _ = (3 + 6) • WeakCurveEdge.smoothG5 := (add_nsmul _ _ _).symm)
        (by rw [zero_nsmul, smul_smul]; exact smooth5_six_nsmul.symm)
    change some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
      ((1 : ZMod 2), (0 : ZMod 3))).val : ZMod 5) = some (3 : ZMod 5)
    rw [hcrt]; rfl
  · refine ⟨3, 2, smooth5_4G_ns, smooth5_four_nsmul, ?_⟩
    rw [smoothCurve5CRTCircuit_evalOpt_eq 3 2 false true false (by decide) (by decide) (by decide)]
    have hcrt : (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        ((0 : ZMod 2), (1 : ZMod 3)) = (4 : ZMod (2 * 3)) :=
      hw.2.2.2.2 4 0 1
        (by
          rw [zero_nsmul, smul_smul]
          calc (0 : WeakCurveEdge.smoothCurve5.toAffine.Point)
              = (2 : ℕ) • ((6 : ℕ) • WeakCurveEdge.smoothG5) := by
                  rw [smooth5_six_nsmul, nsmul_zero]
            _ = (2 * 6) • WeakCurveEdge.smoothG5 := smul_smul _ _ _)
        (by
          rw [one_nsmul, smul_smul]
          calc (2 : ℕ) • WeakCurveEdge.smoothG5
              = (2 : ℕ) • WeakCurveEdge.smoothG5 + 0 := (add_zero _).symm
            _ = (2 : ℕ) • WeakCurveEdge.smoothG5 + (6 : ℕ) • WeakCurveEdge.smoothG5 := by
                rw [smooth5_six_nsmul]
            _ = (2 + 6) • WeakCurveEdge.smoothG5 := (add_nsmul _ _ _).symm)
    change some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
      ((0 : ZMod 2), (1 : ZMod 3))).val : ZMod 5) = some (4 : ZMod 5)
    rw [hcrt]; rfl
  · refine ⟨4, 4, smooth5_5G_ns, smooth5_five_nsmul, ?_⟩
    rw [smoothCurve5CRTCircuit_evalOpt_eq 4 4 true false true (by decide) (by decide) (by decide)]
    have hcrt : (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
        ((1 : ZMod 2), (2 : ZMod 3)) = (5 : ZMod (2 * 3)) :=
      hw.2.2.2.2 5 1 2
        (by
          rw [one_nsmul, smul_smul]
          calc (3 : ℕ) • WeakCurveEdge.smoothG5
              = (3 : ℕ) • WeakCurveEdge.smoothG5 + (2 : ℕ) • ((6 : ℕ) • WeakCurveEdge.smoothG5) := by
                  rw [smooth5_six_nsmul, nsmul_zero, add_zero]
            _ = (3 : ℕ) • WeakCurveEdge.smoothG5 + (2 * 6) • WeakCurveEdge.smoothG5 := by
                  rw [smul_smul]
            _ = (3 + 2 * 6) • WeakCurveEdge.smoothG5 := (add_nsmul _ _ _).symm)
        (by
          rw [smul_smul, smul_smul]
          calc (2 * 2) • WeakCurveEdge.smoothG5
              = (2 * 2) • WeakCurveEdge.smoothG5 + (6 : ℕ) • WeakCurveEdge.smoothG5 := by
                  rw [smooth5_six_nsmul, add_zero]
            _ = (2 * 2 + 6) • WeakCurveEdge.smoothG5 := (add_nsmul _ _ _).symm)
    change some (((ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).symm
      ((1 : ZMod 2), (2 : ZMod 3))).val : ZMod 5) = some (5 : ZMod 5)
    rw [hcrt]; decide

/-! ### 4C. Unified Master Dichotomy (`paul_loophole_test_master_dichotomy`) -/

/-- **Wave 19 Moonshot #3A Master Theorem — The Algebraic–Boolean Suspension Bridge &
Paul's Anomalous `n = p` Loophole Dichotomy (`paul_loophole_test_master_dichotomy`):**
Places ALL FIVE headline pillars side by side in a single kernel-verified statement:
1. **Bitcoin `secp256k1` (`n ≠ p`, prime order `n`):**
   * Direct `RationalHalfFloor` bridge: `∀ k ≤ 125`, `2 ^ (251 - 2 * k) < H.maxDeg` and
     `252 - 2 * k ≤ D.wireDepth out`.
   * Sharp `6 * D + 2` Riemann–Roch bridge: `∀ k ≤ 125`, `2 ^ (252 - 2 * k) < H.maxDeg`,
     `253 - 2 * k ≤ D.wireDepth out`, and `253 - 2 * k ≤ P.wireMulDepth out` (free `+`/`-`),
     with `21 ≤ H.maxDeg` at `k = 124` and `5 ≤ H.maxDeg` at `k = 125`.
   * Coupled with `PadicTwoClockFloor.secp256k1_padic_smart_obstruction`: every `ℤ/p²ℤ` extension
     splits unconditionally (`E ≃+ ZMod p × ZMod n`).
2. **All Five 384-Bit `secp384k1` Candidates:**
   * `∀ k ≤ 189`, `2 ^ (380 - 2 * k) < H.maxDeg` and `381 - 2 * k ≤ D.wireDepth out`.
3. **Anomalous `n = p` Loophole Pass (`WeakCurveEdge` + `PadicTwoClockFloor`):**
   * Collapses to **`k = 0` cuts, `maxDeg = 1`, `wireDepth = 1`** universally on `(ZMod p, +)`,
     on Smart's non-split `ℤ/p²ℤ` lift `oneClockNonSplitExt hp` for every prime `p`, and on the
     concrete anomalous elliptic curve `WeakCurveEdge.anomCurve5` (`#E(𝔽_5) = 5 = p`).
4. **Smooth-Order Pohlig–Hellman Contrast (`WeakCurveEdge.smoothCurve5`, `#E(𝔽_5) = 6 = 2 * 3`):**
   * Collapses to **`k = 3` cuts, `maxDeg = 0`** via `ZMod.chineseRemainder`.
5. **Single-Bit & `r`-Bit Sharpness Dichotomy:**
   * `k = 1` cut collapses EVERY single-bit predicate (`LSB`, `keyBit j`, `glBit r`) to
     `maxDeg = 0`, whereas `k < r` cuts on `m % 2^r` (`1 ≤ r ≤ 255, r + 2k ≤ 252`) still force
     `2 ^ (252 - r - 2 * k) < H.maxDeg` and `253 - r - 2 * k ≤ D.wireDepth out`! -/
theorem paul_loophole_test_master_dichotomy :
    -- (1) Bitcoin secp256k1: exponential rubber-sheet + k-scissor-cut bridge + two-clock split
    ((∀ {k : ℕ}, k ≤ 125 → ∀ H : HybridAlgBoolCircuit Secp256k1.p k,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ (251 - 2 * k) < H.maxDeg ∧ 2 ^ (252 - 2 * k) < H.maxDeg) ∧
      (∀ {w k : ℕ}, k ≤ 125 → ∀ (D : MixedArithBoolDAG Secp256k1.p w k) (out : Fin w),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          D.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
            some (m : ZMod Secp256k1.p)) →
        252 - 2 * k ≤ D.wireDepth out ∧ 253 - 2 * k ≤ D.wireDepth out) ∧
      (∀ {w k : ℕ}, k ≤ 125 → ∀ (P : MixedPolyBoolDAG Secp256k1.p w k) (out : Fin w),
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          P.evalWires (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) out =
            (m : ZMod Secp256k1.p)) →
        253 - 2 * k ≤ P.wireMulDepth out) ∧
      (∀ (E : Type) [AddCommGroup E]
        (ext : PadicTwoClockFloor.AbelianExt (ZMod Secp256k1.p) E (ZMod Secp256k1.n)),
        ext.Splits ∧ Nonempty (E ≃+ ZMod Secp256k1.p × ZMod Secp256k1.n))) ∧
    -- (2) All five 384-bit secp384k1 curves: exponential bridge up to k = 189 cuts
    (∀ (c : Secp384k1CurveFloor.J0CurveParams)
        (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
        [Fact c.p.Prime] (_hn : Nat.Prime c.n)
        (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0)
        {k : ℕ}, k ≤ 189 →
      (∀ H : HybridAlgBoolCircuit c.p k,
        (∀ m, 1 ≤ m → m < c.n →
          H.evalOpt (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) =
            some (m : ZMod c.p)) →
        2 ^ (380 - 2 * k) < H.maxDeg) ∧
      (∀ w (D : MixedArithBoolDAG c.p w k) (out : Fin w),
        (∀ m, 1 ≤ m → m < c.n →
          D.evalWires (j0PtX (b := (c.b : ZMod c.p)) G m) (j0PtY (b := (c.b : ZMod c.p)) G m) out =
            some (m : ZMod c.p)) →
        381 - 2 * k ≤ D.wireDepth out)) ∧
    -- (3) Anomalous n = p loophole pass: k = 0, maxDeg = 1, wireDepth = 1 collapse
    ((∀ {p : ℕ} [hp : Fact p.Prime],
        let ext := PadicTwoClockFloor.oneClockNonSplitExt hp.out
        ¬ ext.Splits ∧
        (smartTwoInputDivCircuit p).maxDeg = 1 ∧
        (smartTwoInputDivDAG p).wireDepth ⟨2, by decide⟩ = 1 ∧
        ∀ (gLift : ZMod (p ^ 2)), ext.π gLift ≠ 0 →
          ∀ (k : ZMod p) (pLift : ZMod (p ^ 2)),
            ext.π pLift = k • ext.π gLift →
              (smartTwoInputDivDAG p).evalWires
                (PadicTwoClockFloor.smartExtract ext pLift)
                (PadicTwoClockFloor.smartExtract ext gLift) ⟨2, by decide⟩ = some k) ∧
      (WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        (anomalousDivDAG 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5)).wireDepth
          ⟨3, by decide⟩ = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          (anomalousDivDAG 5 (WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5)).evalWires
            (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y ⟨3, by decide⟩ =
            some (x : ZMod 5))) ∧
    -- (4) Smooth-order contrast: k = 3 Pohlig-Hellman CRT cuts, maxDeg = 0 on smoothCurve5
    (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
      smoothCurve5CRTCircuit.maxDeg = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < 6 →
        ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
          m • WeakCurveEdge.smoothG5 = .some x y hns ∧
          smoothCurve5CRTCircuit.evalOpt x y = some (m : ZMod 5)) ∧
    -- (5) Single-bit & r-bit sharpness dichotomy
    ((∀ (pred : ℕ → Bool) (c₀ c₁ : ZMod Secp256k1.p),
        ∃ H : HybridAlgBoolCircuit Secp256k1.p 1,
          H.maxDeg = 0 ∧
          ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
            H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
              some (InnerProdAlgFloor.boolEnc c₀ c₁ (pred m))) ∧
      (∀ r k : ℕ, 1 ≤ r → r ≤ 255 → k < r → r + 2 * k ≤ 252 →
        (∃ H : HybridAlgBoolCircuit Secp256k1.p r,
          H.maxDeg = 0 ∧
          ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
            H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
              some ((m % 2 ^ r : ℕ) : ZMod Secp256k1.p)) ∧
        (∀ H : HybridAlgBoolCircuit Secp256k1.p k,
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            H.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
              some ((m % 2 ^ r : ℕ) : ZMod Secp256k1.p)) →
          2 ^ (252 - r - 2 * k) < H.maxDeg))) := by
  rcases anomalous_zero_cut_degree_one_collapse with
    ⟨_, _, hsmart, ⟨hΔ, hcard, _, _, hdepth, heval⟩⟩
  rcases smooth_order_few_cuts_contrast with ⟨_, hscard, _, _, hsdeg, hseval⟩
  refine ⟨⟨fun hk H hH => ⟨secp256k1_hybrid_rat_deg_floor hk H hH,
      secp256k1_hybrid_sharp_deg_floor hk H hH⟩,
    fun hk D out hD => ⟨secp256k1_hybrid_arith_depth_floor hk D out hD,
      secp256k1_hybrid_sharp_arith_depth_floor hk D out hD⟩,
    fun hk P out hP => secp256k1_hybrid_poly_sharp_mulDepth_floor hk P out hP,
    fun E _ ext =>
      let hsp := PadicTwoClockFloor.secp256k1_padic_smart_obstruction ext
      ⟨hsp.1, hsp.2.1⟩⟩,
    fun c hc _ hn G hG_ne hG_ord {k} hk =>
      ⟨fun H hH => (secp384k1_hybrid_rat_deg_floor c hc hn G hG_ne hG_ord hk H hH).2,
       fun w D out hD => secp384k1_hybrid_arith_depth_floor c hc hn G hG_ne hG_ord hk D out hD⟩,
    ⟨fun {p} _ =>
      let h3 := @hsmart p _
      ⟨h3.1, h3.2.1, h3.2.2.1, fun gLift hG k pLift hP => (h3.2.2.2 gLift hG k pLift hP).2⟩,
     ⟨hΔ, hcard, hdepth, fun x y => (heval x y).2⟩⟩,
    ⟨hscard, hsdeg, hseval⟩,
    ⟨fun pred c₀ c₁ => (single_bit_one_cut_trivial_counterexample pred c₀ c₁).1,
     fun r k hr1 hr255 hkr hr2k =>
      ⟨r_bit_r_cut_trivial_upper_bound r,
       fun H hH => secp256k1_r_bit_k_cut_lower_bound hr1 hr255 hkr hr2k H hH⟩⟩⟩

end PaulLoopholeTest

end RhoFloor.AlgebraicBooleanBridgeFloor
