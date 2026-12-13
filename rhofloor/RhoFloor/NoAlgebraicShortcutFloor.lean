module

public import RhoFloor.Secp384k1CurveFloor
public import RhoFloor.PadicTwoClockFloor
public import RhoFloor.EquivariantCutFloor
public import RhoFloor.WeakCurveEdge
public import RhoFloor.GenericFloor
public import Mathlib.Tactic.NormNum

/-!
# The Unified Parameterized `NoAlgebraicShortcut` Master Theorem Across 8 Real Curves

This module unifies the algebraic attack barriers and generic-group floors across **eight real
cryptographic elliptic curves** — covering both Koblitz `j = 0` curves (`y² = x³ + b`) and
NIST-style generic short Weierstrass curves (`y² = x³ - 3x + b`):

1. Bitcoin **`secp256k1`** (`256`-bit, `b = 7`, `j = 0`, unconditional Pocklington primality)
2. NIST **`P-256` / `secp256r1`** (`256`-bit, `a = -3`, FIPS 186-4, unconditional Pocklington primality)
3. **`callebtc/secp384k1`** (`384`-bit, `b = 10`, `j = 0`)
4. **`Roasbeef/secp384k1` Main** (`384`-bit, `b = 7`, `j = 0`)
5. **`Roasbeef/secp384k1` Lean-Certified** (`384`-bit, `b = 7`, `j = 0`)
6. **`Roasbeef/secp384k1` Smallest-`c`** (`384`-bit, `b = 7`, `j = 0`)
7. **`Roasbeef/secp384k1` Twist-Optimal `b = 11`** (`384`-bit, `b = 11`, `j = 0` — passes EVERY shield)
8. **`Roasbeef/secp512k1`** (`512`-bit, `c = 314,258,493`, `b = 7`, `j = 0`)

## Architecture

1. **Section 1 — Parameterized `ShortWeierstrassCurveSpec` & 6 Concrete Escape-Hatch Shields:**
   * **Shield 1 (`SmartSafe`):** `n ≠ p` and `Nat.Coprime p n`, wired directly into
     `RhoFloor.PadicTwoClockFloor` (`padic_hensel_tower_splitting` and
     `two_clock_lift_perturbation_bijective`) to prove `Ext¹(ℤ/nℤ, ℤ/p^rℤ) = 0` at every precision `r`.
   * **Shield 2 (`PohligHellmanSafe`):** prime group order `n`, cofactor `h = 1`, and Hasse window
     `p + 1 + 2√p < 2n`, wired directly into `RhoFloor.EquivariantCutFloor` (`I = 0` for every
     homomorphic cut `< n`, plus Cauchy–Davenport defect floors) and `RhoFloor.HasseProof`.
   * **Shield 3 (`MOVSafe B`):** `∀ 1 ≤ k ≤ B, p^k % n ≠ 1`, certified in milliseconds via a
     structurally recursive modular sweep (`movCheckUpTo`) and binary tail-recursive modular
     exponentiation (`natPowMod`), proved equivalent to `¬ (n ∣ p^k - 1)` and `(p : ZMod n)^k ≠ 1`,
     implying `B < orderOf (p : ZMod n)` and ruling out every non-trivial group homomorphism
     `Multiplicative (ZMod n) →* G` into any finite group of order `p^k - 1` (`𝔽_{p^k}^*`).
   * **Shield 4 (`CheonCliff` & `CheonSafe`):** exact divisor-multiplication witnesses for Cheon
     3-element (`√(n/d) + √d`) and `d`-SDH (`√(n/d) + d`) cliffs, alongside the universal prime-cofactor
     safe-floor theorem `cheonSafe_of_cofactor_prime`.
   * **Shield 5 (`QuadraticTwistSafe` & `SexticTwistBundle`):** quadratic twist `E₃ = 2p + 2 - n`
     bounds for every short Weierstrass curve, plus full 6-twist CM closure (`4p = t² + 3s²`, `h₃ ≥ 3`)
     for `j = 0` curves via `RhoFloor.Secp384k1CurveFloor.j0_six_twist_orders_from_cm`.
   * **Shield 6 (`GLVSpecValid` & `SymmetryAccounting`):** exact `σ = 6` (`√6` GLV discount, wired
     into `RhoFloor.GLVGenericVise`) vs. `σ = 2` (`√2` negation-only discount on non-special `j ≠ 0, 1728`
     curves like `P-256`), plus parameterized `VCVio` Shoup–Maurer GGM floors at any bit width.
   * **Master Theorem (`noAlgebraicShortcut_master`):** combines all 6 shields and `VCVio` GGM into
     a single parameterized theorem.

2. **Section 2 — Kernel-Certified Profiles Across All 8 Real Curves:**
   * Unconditional Pocklington primality proofs for NIST `P-256` (`p256_p_prime`, `p256_n_prime`),
     nonsingularity, `j ≠ 0, 1728`, `125.05`-bit smooth Cheon cliff (`< 2^66` / `< 2^87`), and
     `240.91`-bit quadratic twist (`120.45` bits).
   * Full profiles for `secp256k1` and all five `secp384k1` candidates, culminating in the full
     `NoAlgebraicShortcut` master instance for `Roasbeef Twist-Optimal b = 11` (`MOVSafe 100`,
     `> 186`-bit Cheon, `≥ 191`-bit quadratic twist, `> 2^191` GGM).
   * Complete certification of `Roasbeef/secp512k1` (`4p = t² + 3s²`, GLV `(β, λ)`, Hasse `n < p`
     cofactor-`1` closure, `E₃ = 3 · P₅₁₁`, `> 2^255` GGM) together with its **`206.85`-bit smooth
     divisor of `n - 1`** collapsing Cheon 3-element below `2^153` and `d`-SDH below `2^172`.

3. **Section 3 — Headline Cross-Curve Comparison Corollaries:**
   * `roasbeef_twistOpt384_beats_secp512k1_cheon`: 384-bit Twist-Optimal beats 512-bit `secp512k1`
     under Cheon 3-element by strictly more than `2^33×` (`> 33` bits) and under `d`-SDH by `> 2^14×`.
   * `p256_cheon_cliff_vs_secp256k1` & `p256_quadratic_twist_beats_secp256k1`: exact smooth-part
     Cheon contrast (`> 2^49×`) alongside full-factorization honesty on `secp256k1`, plus `P-256`'s
     `> 2^10×` (`> 10`-bit) quadratic-twist Pollard-rho lead over `secp256k1`.
   * `all_eight_curves_smart_and_mov100_safe`: unconditional `SmartSafe ∧ MOVSafe 100` (with
     `100 < orderOf` and `p`-adic Hensel-tower splitting) across all 8 curves simultaneously.
-/

@[expose] public section

set_option exponentiation.threshold 1024
set_option maxRecDepth 16384

namespace RhoFloor.NoAlgebraicShortcutFloor

open RhoFloor.Secp256k1
open RhoFloor.Primality
open RhoFloor.HasseEdge
open RhoFloor.HasseProof
open RhoFloor.Secp384k1CurveFloor
open RhoFloor.PadicTwoClockFloor
open RhoFloor.EquivariantCutFloor
open RhoFloor.SubmodularEntropyFloor
open RhoFloor.GLVGenericVise
open OracleComp OracleSpec GroupModel DiffieHellman
open scoped ENNReal

/-! ## Section 1: Parameterized `ShortWeierstrassCurveSpec`, 6 Shields & Master Theorem -/

/-- Unified algebraic specification for a short Weierstrass curve `y² = x³ + a·x + b (mod p)`
covering both Koblitz `j = 0` curves (`a = 0`, `jZero = true`, with exact CM norm witnesses
`4p = cmT² + 3·cmS²`) and generic prime-field curves such as NIST `P-256` (`a = p - 3`,
`jZero = false`). -/
structure ShortWeierstrassCurveSpec where
  name : String
  p : ℕ
  a : ℕ
  b : ℕ
  n : ℕ
  h : ℕ
  jZero : Bool
  cmT : ℤ
  cmS : ℤ
  deriving DecidableEq, Repr

namespace ShortWeierstrassCurveSpec

/-- Lift any `J0CurveParams` record from `RhoFloor.Secp384k1CurveFloor` with zero duplication. -/
def ofJ0 (name : String) (c : J0CurveParams) : ShortWeierstrassCurveSpec where
  name := name
  p := c.p
  a := 0
  b := c.b
  n := c.n
  h := 1
  jZero := true
  cmT := c.t
  cmS := c.s

/-- Underlying Mathlib short Weierstrass curve `y² = x³ + a·x + b` over `ZMod C.p`. -/
def toWeierstrass (C : ShortWeierstrassCurveSpec) : WeierstrassCurve (ZMod C.p) :=
  ⟨0, 0, 0, (C.a : ZMod C.p), (C.b : ZMod C.p)⟩

/-- Exact discriminant core polynomial `4a³ + 27b²` (since `Δ = -16(4a³ + 27b²)`). -/
def discPoly (C : ShortWeierstrassCurveSpec) : ℕ :=
  4 * C.a ^ 3 + 27 * C.b ^ 2

/-- Signed Frobenius trace `t = p + 1 - n`. -/
def frobeniusTrace (C : ShortWeierstrassCurveSpec) : ℤ :=
  (C.p : ℤ) + 1 - (C.n : ℤ)

/-- Natural-number quadratic twist order `E₃ = 2(p + 1) - n = p + 1 + t`. -/
def quadTwistOrder (C : ShortWeierstrassCurveSpec) : ℕ :=
  2 * (C.p + 1) - C.n

/-- Non-special `j`-invariant condition (`j ≠ 0` and `j ≠ 1728` over `𝔽_p`, `p ≥ 5`):
equivalent to `a ≢ 0 (mod p)` and `b ≢ 0 (mod p)`. -/
def jInvariantNonSpecial (C : ShortWeierstrassCurveSpec) : Prop :=
  C.a % C.p ≠ 0 ∧ C.b % C.p ≠ 0

end ShortWeierstrassCurveSpec

/-! ### 1A. Short Weierstrass Discriminant & `j`-Invariant Lemmas over `ZMod p` -/

private theorem two_ne_zero_zmod_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem three_ne_zero_zmod_of_ge_five {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Closed-form discriminant of `y² = x³ + a·x + b`: `Δ = -16 · (4a³ + 27b²)`. -/
theorem shortWeierstrass_Δ_eq (C : ShortWeierstrassCurveSpec) :
    C.toWeierstrass.Δ = -(16 : ZMod C.p) * (C.discPoly : ZMod C.p) := by
  simp only [ShortWeierstrassCurveSpec.toWeierstrass, ShortWeierstrassCurveSpec.discPoly,
    WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  push_cast
  ring

/-- Closed-form `c₄` invariant of `y² = x³ + a·x + b`: `c₄ = -48 · a`. -/
theorem shortWeierstrass_c₄_eq (C : ShortWeierstrassCurveSpec) :
    C.toWeierstrass.c₄ = -(48 : ZMod C.p) * (C.a : ZMod C.p) := by
  simp only [ShortWeierstrassCurveSpec.toWeierstrass, WeierstrassCurve.c₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- For any prime `p ≥ 5`, `(4a³ + 27b²) % p ≠ 0` certifies nonsingularity `Δ ≠ 0`. -/
theorem shortWeierstrass_Δ_ne_zero_of_discPoly (C : ShortWeierstrassCurveSpec)
    [Fact C.p.Prime] (hp5 : 5 ≤ C.p) (hdisc : C.discPoly % C.p ≠ 0) :
    C.toWeierstrass.Δ ≠ 0 := by
  rw [shortWeierstrass_Δ_eq]
  have h2 : (2 : ZMod C.p) ≠ 0 := two_ne_zero_zmod_of_ge_five hp5
  have h16 : -(16 : ZMod C.p) ≠ 0 := by
    have hpow : -(16 : ZMod C.p) = -((2 : ZMod C.p) ^ 4) := by norm_num
    rw [hpow]
    exact neg_ne_zero.mpr (pow_ne_zero 4 h2)
  have hd : (C.discPoly : ZMod C.p) ≠ 0 := by
    intro h0
    exact hdisc (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff C.discPoly C.p).mp h0))
  exact mul_ne_zero h16 hd

/-- For any nonsingular short Weierstrass curve over a prime field `𝔽_p` (`p ≥ 5`),
`a % p ≠ 0 ∧ b % p ≠ 0` certifies `j ≠ 0` and `j ≠ 1728` in `ZMod p` (ruling out CM `j = 0`
GLV and `j = 1728` quartic automorphisms). -/
theorem shortWeierstrass_j_ne_zero_and_1728 (C : ShortWeierstrassCurveSpec)
    [Fact C.p.Prime] [C.toWeierstrass.IsElliptic] (hp5 : 5 ≤ C.p)
    (hns : C.jInvariantNonSpecial) :
    C.toWeierstrass.j ≠ 0 ∧ C.toWeierstrass.j ≠ 1728 := by
  have h2 : (2 : ZMod C.p) ≠ 0 := two_ne_zero_zmod_of_ge_five hp5
  have h3 : (3 : ZMod C.p) ≠ 0 := three_ne_zero_zmod_of_ge_five hp5
  have ha : (C.a : ZMod C.p) ≠ 0 := by
    intro h0
    exact hns.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff C.a C.p).mp h0))
  have hb : (C.b : ZMod C.p) ≠ 0 := by
    intro h0
    exact hns.2 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff C.b C.p).mp h0))
  have hΔj : C.toWeierstrass.Δ * C.toWeierstrass.j = C.toWeierstrass.c₄ ^ 3 := by
    rw [WeierstrassCurve.j, ← mul_assoc]
    have hu : C.toWeierstrass.Δ * (↑C.toWeierstrass.Δ'⁻¹ : ZMod C.p) = 1 := by
      change (↑C.toWeierstrass.Δ' : ZMod C.p) * (↑C.toWeierstrass.Δ'⁻¹ : ZMod C.p) = 1
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hu, one_mul]
  constructor
  · intro hj0
    rw [hj0, mul_zero, shortWeierstrass_c₄_eq] at hΔj
    have h48 : -(48 : ZMod C.p) ≠ 0 := by
      have heq : -(48 : ZMod C.p) = -((2 : ZMod C.p) ^ 4 * (3 : ZMod C.p)) := by norm_num
      rw [heq]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 h2) h3)
    exact pow_ne_zero 3 (mul_ne_zero h48 ha) hΔj.symm
  · intro hj1728
    rw [hj1728, shortWeierstrass_Δ_eq, shortWeierstrass_c₄_eq] at hΔj
    have hdiff : (746496 : ZMod C.p) * (C.b : ZMod C.p) ^ 2 = 0 := by
      have hid : (746496 : ZMod C.p) * (C.b : ZMod C.p) ^ 2 =
          (-(48 : ZMod C.p) * (C.a : ZMod C.p)) ^ 3 -
          (-(16 : ZMod C.p) * (C.discPoly : ZMod C.p) * 1728) := by
        simp only [ShortWeierstrassCurveSpec.discPoly]
        push_cast
        ring
      rw [hid, ← hΔj, sub_self]
    have hcoeff : (746496 : ZMod C.p) ≠ 0 := by
      have heq : (746496 : ZMod C.p) = (2 : ZMod C.p) ^ 10 * (3 : ZMod C.p) ^ 6 := by norm_num
      rw [heq]
      exact mul_ne_zero (pow_ne_zero 10 h2) (pow_ne_zero 6 h3)
    exact mul_ne_zero hcoeff (pow_ne_zero 2 hb) hdiff

/-! ### 1B. Tail-Recursive Binary Modular Exponentiation & Fast MOV Sweep -/

/-- Tail-recursive binary modular exponentiation accumulator `acc * base ^ e % m` with explicit
bit-budget `fuel` (exact whenever `e < 2 ^ fuel`). -/
def natPowModAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, m => acc % m
  | fuel + 1, base, e, acc, m =>
    if e = 0 then acc % m
    else
      let acc' := if e % 2 = 1 then (acc * base) % m else acc % m
      let base' := (base * base) % m
      natPowModAux fuel base' (e / 2) acc' m

/-- Fast tail-recursive binary modular exponentiation `a ^ e % m` (exact for `e < 2 ^ fuel`).
Never materializes raw `a ^ e`; computes strictly in `O(log e)` modular squarings. -/
def natPowMod (fuel a e m : ℕ) : ℕ :=
  natPowModAux fuel (a % m) e (1 % m) m

private theorem natPowModAux_eq :
    ∀ (fuel base e acc m : ℕ), e < 2 ^ fuel →
      natPowModAux fuel base e acc m = (acc * base ^ e) % m
  | 0, base, e, acc, m, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [natPowModAux]
  | fuel + 1, base, e, acc, m, he => by
    unfold natPowModAux
    split_ifs with he0 hodd
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [natPowModAux_eq fuel ((base * base) % m) (e / 2) ((acc * base) % m) m hlt]
      have hpow : ((base * base) % m) ^ (e / 2) % m = (base * base) ^ (e / 2) % m :=
        (Nat.pow_mod (base * base) (e / 2) m).symm
      have he_eq : 2 * (e / 2) + 1 = e := by omega
      calc (((acc * base) % m) * ((base * base) % m) ^ (e / 2)) % m
          = (((acc * base) % m % m) * (((base * base) % m) ^ (e / 2) % m)) % m :=
              Nat.mul_mod _ _ m
        _ = (((acc * base) % m) * ((base * base) ^ (e / 2) % m)) % m := by
              rw [Nat.mod_mod, hpow]
        _ = ((acc * base) * (base * base) ^ (e / 2)) % m := (Nat.mul_mod _ _ m).symm
        _ = (acc * (base * (base ^ 2) ^ (e / 2))) % m := by ring_nf
        _ = (acc * (base * base ^ (2 * (e / 2)))) % m := by rw [← pow_mul]
        _ = (acc * base ^ (2 * (e / 2) + 1)) % m := by rw [pow_succ']
        _ = (acc * base ^ e) % m := by rw [he_eq]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [natPowModAux_eq fuel ((base * base) % m) (e / 2) (acc % m) m hlt]
      have hpow : ((base * base) % m) ^ (e / 2) % m = (base * base) ^ (e / 2) % m :=
        (Nat.pow_mod (base * base) (e / 2) m).symm
      have he_eq : 2 * (e / 2) = e := by omega
      calc ((acc % m) * ((base * base) % m) ^ (e / 2)) % m
          = (((acc % m) % m) * (((base * base) % m) ^ (e / 2) % m)) % m :=
              Nat.mul_mod _ _ m
        _ = ((acc % m) * ((base * base) ^ (e / 2) % m)) % m := by
              rw [Nat.mod_mod, hpow]
        _ = (acc * (base * base) ^ (e / 2)) % m := (Nat.mul_mod _ _ m).symm
        _ = (acc * (base ^ 2) ^ (e / 2)) % m := by ring_nf
        _ = (acc * base ^ (2 * (e / 2))) % m := by rw [← pow_mul]
        _ = (acc * base ^ e) % m := by rw [he_eq]

/-- Exactness of tail-recursive `natPowMod`: `natPowMod fuel a e m = a ^ e % m` whenever
`e < 2 ^ fuel`. -/
theorem natPowMod_eq {fuel a e m : ℕ} (he : e < 2 ^ fuel) :
    natPowMod fuel a e m = a ^ e % m := by
  unfold natPowMod
  rw [natPowModAux_eq fuel (a % m) e (1 % m) m he]
  calc ((1 % m) * (a % m) ^ e) % m
      = (((1 % m) % m) * ((a % m) ^ e % m)) % m := Nat.mul_mod _ _ m
    _ = ((1 % m) * (a ^ e % m)) % m := by rw [Nat.mod_mod, (Nat.pow_mod a e m).symm]
    _ = (1 * a ^ e) % m := (Nat.mul_mod 1 (a ^ e) m).symm
    _ = a ^ e % m := by rw [one_mul]

/-- Cast of `natPowMod fuel a e m` into `ZMod m` when `e < 2 ^ fuel`. -/
theorem natPowMod_cast_zmod {fuel a e m : ℕ} (he : e < 2 ^ fuel) :
    ((natPowMod fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  rw [natPowMod_eq he, ZMod.natCast_mod, Nat.cast_pow]

/-- Linear incremental sweep checking `p ^ k % n ≠ 1` across `rem` consecutive exponents starting
from `cur = p ^ k₀ % n` (uses only `rem` modular multiplications total). -/
def movSweepLoop (pMod n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, cur =>
    if cur = 1 then false
    else movSweepLoop pMod n rem ((cur * pMod) % n)

/-- Decidable kernel certificate checker for `∀ 1 ≤ k ≤ B, p ^ k % n ≠ 1`. -/
def movCheckUpTo (p n B : ℕ) : Bool :=
  movSweepLoop (p % n) n B (p % n)

private theorem movSweepLoop_sound (p n : ℕ) :
    ∀ (rem k₀ : ℕ), movSweepLoop (p % n) n rem (p ^ k₀ % n) = true →
      ∀ j : ℕ, j < rem → p ^ (k₀ + j) % n ≠ 1
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | rem + 1, k₀, hloop, j, hj => by
    unfold movSweepLoop at hloop
    split_ifs at hloop with h1
    have hstep : ((p ^ k₀ % n) * (p % n)) % n = p ^ (k₀ + 1) % n := by
      rw [← Nat.mul_mod, pow_succ]
    rw [hstep] at hloop
    cases j with
    | zero =>
      simpa using h1
    | succ j' =>
      have hj' : j' < rem := by omega
      have hih := movSweepLoop_sound p n rem (k₀ + 1) hloop j' hj'
      have heq : k₀ + (j' + 1) = (k₀ + 1) + j' := by omega
      rwa [heq]

/-! ### 1C. The 6 Concrete, Non-Vacuous Algebraic Escape-Hatch Shields -/

/-- **Shield 1 — Smart `p`-adic / Anomalous Shield (`SmartSafe`):**
Rules out Smart / Semaev / Satoh–Araki anomalous collapse (`n = p`) via `n ≠ p` and
`Nat.Coprime p n`, wiring directly into `RhoFloor.PadicTwoClockFloor` (`Ext¹ = 0` across every
precision level `r` in the Hensel tower `ℤ/p^rℤ`). -/
def SmartSafe (C : ShortWeierstrassCurveSpec) : Prop :=
  C.n ≠ C.p ∧ Nat.Coprime C.p C.n

theorem SmartSafe.of_primes_ne {C : ShortWeierstrassCurveSpec}
    (hp : Nat.Prime C.p) (hn : Nat.Prime C.n) (hne : C.n ≠ C.p) :
    SmartSafe C :=
  ⟨hne, (Nat.coprime_primes hp hn).mpr hne.symm⟩

/-- Wiring Shield 1 into `RhoFloor.PadicTwoClockFloor.padic_hensel_tower_splitting`:
for EVERY precision `r : ℕ` and EVERY `ℤ/p^rℤ` formal-group lift extension of `C`,
the sequence splits uniquely as `E ≃+ ZMod (p^r) × ZMod n`, every homomorphism into
`ZMod (p^r)` vanishes on the canonical order-`n` lift, and `p • e` misses `range ι` on every
non-identity point. -/
theorem SmartSafe.padic_tower_splits {C : ShortWeierstrassCurveSpec} (h : SmartSafe C)
    (r : ℕ) {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod (C.p ^ r)) E (ZMod C.n)) :
    let hcop_r : Nat.Coprime (C.p ^ r) C.n := h.2.pow_left r
    let σ := twoClockSection ext (zmod_nsmul_self (C.p ^ r)) (zmod_nsmul_self C.n) hcop_r
    ext.Splits ∧
      Nonempty (E ≃+ ZMod (C.p ^ r) × ZMod C.n) ∧
      (∀ e : E, e ∈ Set.range σ ↔ C.n • e = 0) ∧
      (∀ φ : E →+ ZMod (C.p ^ r), ∀ q : ZMod C.n, φ (σ q) = 0) ∧
      (∀ ψ : ZMod C.n →+ ZMod (C.p ^ r), ∀ q : ZMod C.n, ψ q = 0) ∧
      (∀ e : E, ext.π e ≠ 0 → C.p • e ∉ Set.range ext.ι) := by
  have ht := padic_hensel_tower_splitting h.2 r ext
  exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2⟩

/-- Wiring Shield 1 into `RhoFloor.PadicTwoClockFloor.two_clock_lift_perturbation_bijective`:
perturbing any first-order `ℤ/p²ℤ` lift `pLift` by `ι u` (`u : ZMod p`) sweeps the formal-group
lift defect bijectively across all of `ZMod p`, independent of `π pLift`. -/
theorem SmartSafe.padic_lift_perturbation_blind {C : ShortWeierstrassCurveSpec} (h : SmartSafe C)
    {E : Type*} [AddCommGroup E] (ext : AbelianExt (ZMod C.p) E (ZMod C.n)) (pLift : E) :
    (∀ u : ZMod C.p, ext.π (pLift + ext.ι u) = ext.π pLift) ∧
      Function.Bijective (fun u : ZMod C.p => twoClockLiftDefect ext (pLift + ext.ι u)) ∧
      Set.range (fun u : ZMod C.p => twoClockLiftDefect ext (pLift + ext.ι u)) = Set.univ := by
  have hb := two_clock_lift_perturbation_bijective h.2 ext pLift
  exact ⟨hb.1, hb.2.2.2.1, hb.2.2.2.2⟩

/-- **Shield 2 — Pohlig–Hellman Subgroup-Cut Shield (`PohligHellmanSafe`):**
Prime group order `C.n`, cofactor `C.h = 1`, and the Hasse window `p + 1 + 2√p < 2n` (which
forces `#E(𝔽_p) = n` and cofactor `h = 1` via `HasseBound` even when `n < p`!). -/
def PohligHellmanSafe (C : ShortWeierstrassCurveSpec) : Prop :=
  Nat.Prime C.n ∧ C.h = 1 ∧ C.p + 1 + 2 * Nat.sqrt C.p < 2 * C.n

/-- Wiring Shield 2 into `RhoFloor.EquivariantCutFloor`:
on any `PohligHellmanSafe` curve, EVERY additive homomorphic wire cut `φ : ZMod C.n →+ H` into a
finite group of size `< C.n` is identically zero and carries `0` bits of additive mutual
information `I(φ(a + b); φ(a), φ(b)) = 0`. -/
theorem PohligHellmanSafe.no_small_homomorphic_cut {C : ShortWeierstrassCurveSpec}
    (h : PohligHellmanSafe C) {H : Type*} [AddGroup H] [Fintype H]
    (hcard : Fintype.card H < C.n) (φ : ZMod C.n →+ H) :
    haveI : NeZero C.n := ⟨h.1.ne_zero⟩
    (∀ x : ZMod C.n, φ x = 0) ∧
      mutualInfo (uniform (ZMod C.n × ZMod C.n))
        (fun ab => φ (ab.1 + ab.2)) (fun ab => (φ ab.1, φ ab.2)) = 0 :=
  ⟨prime_order_no_nontrivial_homomorphic_cut_of_card_lt h.1 hcard φ,
   prime_order_small_homomorphic_cut_mutualInfo_zero h.1 hcard φ⟩

/-- Wiring Shield 2 into `RhoFloor.EquivariantCutFloor.approx_homomorphic_cut_defect_floor`:
for `3 ≤ C.n`, every non-constant map `h : ZMod C.n → Y` and arbitrary binary combiner
`g : Y → Y → Y` obeys `C.n ≤ Fintype.card Y * (equivDefect h g + 1)`. -/
theorem PohligHellmanSafe.approx_cut_defect_floor {C : ShortWeierstrassCurveSpec}
    (h : PohligHellmanSafe C) (hn3 : 3 ≤ C.n) {Y : Type*} [Fintype Y] [DecidableEq Y]
    (f : ZMod C.n → Y) (hnc : ∃ a b : ZMod C.n, f a ≠ f b) (g : Y → Y → Y) :
    haveI : NeZero C.n := ⟨h.1.ne_zero⟩
    C.n ≤ Fintype.card Y * (equivDefect f g + 1) ∧
      (Fintype.card Y < C.n → 1 ≤ equivDefect f g) :=
  approx_homomorphic_cut_defect_floor h.1 hn3 f hnc g

/-- Wiring Shield 2 into `HasseBound`: for any `PohligHellmanSafe` curve over prime `p ≥ 5`
satisfying `HasseBound`, any nonzero point `G` with `C.n • G = 0` forces `addOrderOf G = C.n`,
cofactor `(AddSubgroup.zmultiples G).index = 1`, `#E(𝔽_p) = C.n`, and `⟨G⟩ = ⊤` (even when
`C.n < C.p`). -/
theorem PohligHellmanSafe.hasse_forces_cofactor_one {C : ShortWeierstrassCurveSpec}
    (h : PohligHellmanSafe C) [Fact C.p.Prime] (hp5 : 5 ≤ C.p)
    [Fintype C.toWeierstrass.toAffine.Point]
    (hHasse : HasseBound C.toWeierstrass)
    (G : C.toWeierstrass.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : C.n • G = 0) :
    addOrderOf G = C.n ∧
    (AddSubgroup.zmultiples G).index = 1 ∧
    Fintype.card C.toWeierstrass.toAffine.Point = C.n ∧
    AddSubgroup.zmultiples G = ⊤ := by
  have hord_dvd : addOrderOf G ∣ C.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
  have hord : addOrderOf G = C.n := by
    rcases h.1.eq_one_or_self_of_dvd (addOrderOf G) hord_dvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hdvd_card : C.n ∣ Fintype.card C.toWeierstrass.toAffine.Point := by
    rw [← hord]
    exact addOrderOf_dvd_card
  have hcard : Fintype.card C.toWeierstrass.toAffine.Point = C.n :=
    hasse_forces_group_order_of_hasse_bound hp5 C.toWeierstrass hHasse hdvd_card h.2.2
  have hlag : (AddSubgroup.zmultiples G).index * Nat.card (AddSubgroup.zmultiples G) =
      Nat.card C.toWeierstrass.toAffine.Point := AddSubgroup.index_mul_card _
  have hcardH : Nat.card (AddSubgroup.zmultiples G) = C.n := by
    rw [Nat.card_zmultiples, hord]
  have hcardE : Nat.card C.toWeierstrass.toAffine.Point = C.n := by
    rw [Nat.card_eq_fintype_card, hcard]
  rw [hcardH, hcardE] at hlag
  have hidx : (AddSubgroup.zmultiples G).index = 1 := by
    have hn_pos : 0 < C.n := h.1.pos
    nlinarith
  exact ⟨hord, hidx, hcard, AddSubgroup.index_eq_one.mp hidx⟩

/-- Unconditional `j = 0` Hasse closure via `RhoFloor.HasseProof.hasse_bound_j0`: discharges
`HasseBound` completely whenever `C.a = 0`, `C.p % 3 = 1`, and `C.b % C.p ≠ 0`. -/
theorem PohligHellmanSafe.j0_hasse_forces_cofactor_one {C : ShortWeierstrassCurveSpec}
    (h : PohligHellmanSafe C) [Fact C.p.Prime] (hp3 : C.p % 3 = 1)
    (ha0 : C.a = 0) (hb0 : C.b % C.p ≠ 0)
    [Fintype C.toWeierstrass.toAffine.Point]
    (G : C.toWeierstrass.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : C.n • G = 0) :
    addOrderOf G = C.n ∧
    (AddSubgroup.zmultiples G).index = 1 ∧
    Fintype.card C.toWeierstrass.toAffine.Point = C.n ∧
    AddSubgroup.zmultiples G = ⊤ := by
  have hb_zmod : (C.b : ZMod C.p) ≠ 0 := by
    intro h0
    exact hb0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff C.b C.p).mp h0))
  have ha4 : C.toWeierstrass.a₄ = 0 := by
    simp [ShortWeierstrassCurveSpec.toWeierstrass, ha0]
  exact hasse_forces_cofactor_one_of_point hp3 hb_zmod C.toWeierstrass
    rfl rfl rfl ha4 rfl h.1 G hG_ne hG_ord h.2.2

/-- **Shield 3 — MOV / Frey–Rück Pairing Shield (`MOVSafe`):**
For every embedding degree `1 ≤ k ≤ B`, `p ^ k % n ≠ 1`. -/
def MOVSafe (p n B : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ B → p ^ k % n ≠ 1

/-- Kernel-soundness bridge from `movCheckUpTo p n B = true` to `MOVSafe p n B`. -/
theorem movSafe_of_movCheckUpTo {p n B : ℕ} (h : movCheckUpTo p n B = true) :
    MOVSafe p n B := by
  intro k hk1 hkB
  have h1 : movSweepLoop (p % n) n B (p ^ 1 % n) = true := by
    simpa [movCheckUpTo] using h
  have hres := movSweepLoop_sound p n B 1 h1 (k - 1) (by omega)
  have heq : 1 + (k - 1) = k := by omega
  rwa [heq] at hres

/-- Exact divisibility equivalence for MOV embedding degrees (`n > 1`, `p > 0`):
`n ∣ (p ^ k - 1) ↔ p ^ k % n = 1`. -/
theorem dvd_pow_sub_one_iff_pow_mod_eq_one {p n k : ℕ} (hn : 1 < n) (hp : 0 < p) :
    n ∣ (p ^ k - 1) ↔ p ^ k % n = 1 := by
  have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
  constructor
  · rintro ⟨q, hq⟩
    have hadd : p ^ k = 1 + n * q := by omega
    rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  · intro hmod
    have hdiv := Nat.div_add_mod (p ^ k) n
    rw [hmod] at hdiv
    exact ⟨p ^ k / n, by omega⟩

/-- `MOVSafe p n B` is equivalent to `¬ (n ∣ p ^ k - 1)` for every `1 ≤ k ≤ B`. -/
theorem movSafe_iff_not_dvd_pow_sub_one {p n B : ℕ} (hn : 1 < n) (hp : 0 < p) :
    MOVSafe p n B ↔ ∀ k : ℕ, 1 ≤ k → k ≤ B → ¬ (n ∣ (p ^ k - 1)) := by
  constructor
  · intro h k hk1 hkB hdvd
    exact h k hk1 hkB ((dvd_pow_sub_one_iff_pow_mod_eq_one hn hp).mp hdvd)
  · intro h k hk1 hkB hmod
    exact h k hk1 hkB ((dvd_pow_sub_one_iff_pow_mod_eq_one hn hp).mpr hmod)

/-- `MOVSafe p n B` is equivalent to `(p : ZMod n) ^ k ≠ 1` in `ZMod n` for every `1 ≤ k ≤ B`. -/
theorem movSafe_iff_zmod_pow_ne_one {p n B : ℕ} (hn : 1 < n) :
    MOVSafe p n B ↔ ∀ k : ℕ, 1 ≤ k → k ≤ B → (p : ZMod n) ^ k ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  constructor
  · intro h k hk1 hkB heq
    apply h k hk1 hkB
    have hval := congrArg ZMod.val heq
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  · intro h k hk1 hkB hmod
    apply h k hk1 hkB
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hmod, Nat.cast_one]

/-- `MOVSafe p n B` combined with `Nat.Coprime p n` forces the multiplicative embedding degree
`orderOf (p : ZMod n)` to strictly exceed `B`. -/
theorem movSafe_implies_orderOf_gt {p n B : ℕ} (hn : 1 < n)
    (hcop : Nat.Coprime p n) (hmov : MOVSafe p n B) :
    B < orderOf (p : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime p hcop
  have hfin_u : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hfin_p : IsOfFinOrder (p : ZMod n) := by
    rcases isOfFinOrder_iff_pow_eq_one.mp hfin_u with ⟨k, hk0, hku⟩
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk0, ?_⟩
    have hval := congrArg Units.val hku
    simpa [u, ZMod.coe_unitOfCoprime] using hval
  have hpos : 0 < orderOf (p : ZMod n) := hfin_p.orderOf_pos
  by_contra hle
  push Not at hle
  have hpow : (p : ZMod n) ^ orderOf (p : ZMod n) = 1 := pow_orderOf_eq_one (p : ZMod n)
  exact (movSafe_iff_zmod_pow_ne_one hn).mp hmov (orderOf (p : ZMod n)) hpos hle hpow

/-- **Group-Theoretic MOV / Frey–Rück Pairing Obstruction (`movSafe_blocks_pairing_hom`):**
For any prime `n`, `p > 0`, and `MOVSafe p n B`, for EVERY embedding degree `1 ≤ k ≤ B` and EVERY
finite multiplicative group `G` of order `p ^ k - 1` (modeling `𝔽_{p^k}^*`), EVERY group
homomorphism `φ : Multiplicative (ZMod n) →* G` is identically trivial (`∀ x, φ x = 1`) — ruling
out any injective Weil/Tate pairing embedding `E[n] ↪ 𝔽_{p^k}^*` of degree `k ≤ B`. -/
theorem movSafe_blocks_pairing_hom {p n B : ℕ} (hn : Nat.Prime n) (hp : 0 < p)
    (hmov : MOVSafe p n B) {k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B)
    {G : Type*} [Group G] [Fintype G] (hcardG : Fintype.card G = p ^ k - 1)
    (φ : Multiplicative (ZMod n) →* G) :
    ∀ x : Multiplicative (ZMod n), φ x = 1 := by
  have hndvd : ¬ (n ∣ (p ^ k - 1)) :=
    (movSafe_iff_not_dvd_pow_sub_one hn.one_lt hp).mp hmov k hk1 hkB
  have hcop : Nat.Coprime n (Fintype.card G) := by
    rw [hcardG]
    exact hn.coprime_iff_not_dvd.mpr hndvd
  intro x
  have h1 : (φ x) ^ n = 1 := by
    rw [← map_pow]
    have hxn : x ^ n = 1 := by
      change Multiplicative.ofAdd (n • Multiplicative.toAdd x) = Multiplicative.ofAdd 0
      rw [zmod_nsmul_self]
    rw [hxn, map_one]
  have h2 : (φ x) ^ Fintype.card G = 1 := pow_card_eq_one
  have hdvd1 : orderOf (φ x) ∣ n := orderOf_dvd_of_pow_eq_one h1
  have hdvd2 : orderOf (φ x) ∣ Fintype.card G := orderOf_dvd_of_pow_eq_one h2
  have hdvd_gcd : orderOf (φ x) ∣ Nat.gcd n (Fintype.card G) := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcop.gcd_eq_one] at hdvd_gcd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd_gcd)

/-- **Shield 4 — Cheon `n ± 1` Auxiliary-Input Witness, Cliff, and Safe-Floor Predicates:**
Reuses `Secp384k1CurveFloor.cheonCost` (`√(n / d) + √d`) and `cheonSDHCost` (`√(n / d) + d`). -/
def CheonDivisorWitness (target d q : ℕ) : Prop :=
  0 < d ∧ d * q = target

theorem CheonDivisorWitness.dvd {target d q : ℕ} (h : CheonDivisorWitness target d q) :
    d ∣ target :=
  ⟨q, h.2.symm⟩

/-- Positive Cheon 3-element cliff certificate: some divisor `d ∣ target` drops `cheonCost`
strictly below `2 ^ ceilBits`. -/
def CheonCliff (n target ceilBits : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ target ∧ cheonCost n d < 2 ^ ceilBits

/-- Positive Cheon `d`-SDH cliff certificate: some divisor `d ∣ target` drops `cheonSDHCost`
strictly below `2 ^ ceilBits`. -/
def CheonSDHCliff (n target ceilBits : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ target ∧ cheonSDHCost n d < 2 ^ ceilBits

/-- Universal Cheon safe-floor certificate: EVERY divisor `d ∣ target` obeys
`2 ^ floorBits < cheonCost n d` (and hence also `2 ^ floorBits < cheonSDHCost n d`). -/
def CheonSafe (target n floorBits : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ target → 2 ^ floorBits < cheonCost n d

theorem cheonCliff_of_witness {n target d q K1 K2 ceilBits : ℕ}
    (hw : CheonDivisorWitness target d q)
    (hq : n / d < K1 ^ 2) (hd : d < K2 ^ 2) (hsum : K1 + K2 ≤ 2 ^ ceilBits) :
    CheonCliff n target ceilBits :=
  ⟨d, hw.dvd, cheonCost_lt_of_bounds hq hd hsum⟩

theorem cheonSDHCliff_of_witness {n target d q K1 K2 ceilBits : ℕ}
    (hw : CheonDivisorWitness target d q)
    (hq : n / d < K1 ^ 2) (hd : d < K2) (hsum : K1 + K2 ≤ 2 ^ ceilBits) :
    CheonSDHCliff n target ceilBits :=
  ⟨d, hw.dvd, cheonSDHCost_lt_of_bounds hq hd hsum⟩

/-- **Universal AM-GM Cheon Safe-Floor Theorem (`cheonSafe_of_amgm`):**
Wired directly into `Secp384k1CurveFloor.cheonCost_universal_fourth_root_floor`: whenever
`target ≤ n` and `(2 ^ floorBits + 2) ^ 4 ≤ 16 * target`, EVERY divisor `d ∣ target` obeys
`2 ^ floorBits < cheonCost n d` (the universal `Ω(n^(1/4))` Cheon floor, independent of how
smooth `target` is!). -/
theorem cheonSafe_of_amgm {target n floorBits : ℕ}
    (htle : target ≤ n) (hamgm : (2 ^ floorBits + 2) ^ 4 ≤ 16 * target) :
    CheonSafe target n floorBits := by
  intro d hdvd
  have h1 := cheonCost_universal_fourth_root_floor hdvd
  have hmono : cheonCost target d ≤ cheonCost n d := by
    unfold cheonCost
    exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.div_le_div_right htle)) _
  by_contra hle
  push Not at hle
  have hpow : (cheonCost target d + 2) ^ 4 ≤ (2 ^ floorBits + 2) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  omega

/-- **General Prime-Cofactor Cheon Safe-Floor Theorem (`cheonSafe_of_cofactor_prime`):**
Whenever `target = c * P` with `0 < c`, `Nat.Prime P`, `target ≤ n`, and `(2 ^ floorBits) ^ 2 ≤ P`,
EVERY divisor `d ∣ target` satisfies BOTH `2 ^ floorBits < cheonCost n d` AND
`2 ^ floorBits < cheonSDHCost n d`! (Applies directly to both `target = n - 1` against `n`,
and `target = n + 1` against `n + 1`.) -/
theorem cheonSafe_of_cofactor_prime {target n c P floorBits : ℕ}
    (hfac : target = c * P) (hc : 0 < c) (hP : Nat.Prime P)
    (htle : target ≤ n) (hPsq : (2 ^ floorBits) ^ 2 ≤ P) :
    CheonSafe target n floorBits ∧
    (∀ d : ℕ, d ∣ target → 2 ^ floorBits < cheonSDHCost n d) := by
  have ht_pos : 0 < target := by rw [hfac]; exact Nat.mul_pos hc hP.pos
  have hsafe : CheonSafe target n floorBits := by
    intro d hdvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd ht_pos
    have hd_le_t : d ≤ target := Nat.le_of_dvd ht_pos hdvd
    have hdiv_ge_1 : 1 ≤ n / d := Nat.div_pos (le_trans hd_le_t htle) hd_pos
    have hsqrt_div_ge_1 : 1 ≤ Nat.sqrt (n / d) := le_sqrt_of_sq_le (by simpa using hdiv_ge_1)
    have hsqrt_d_ge_1 : 1 ≤ Nat.sqrt d := le_sqrt_of_sq_le (by omega)
    by_cases hPd : P ∣ d
    · have hP_le_d : P ≤ d := Nat.le_of_dvd hd_pos hPd
      have hsqrt_d : 2 ^ floorBits ≤ Nat.sqrt d := le_sqrt_of_sq_le (le_trans hPsq hP_le_d)
      unfold cheonCost
      omega
    · have hcop : Nat.Coprime d P := (hP.coprime_iff_not_dvd.mpr hPd).symm
      rw [hfac] at hdvd
      have hd_dvd_c : d ∣ c := hcop.dvd_of_dvd_mul_right hdvd
      have hd_le_c : d ≤ c := Nat.le_of_dvd hc hd_dvd_c
      have hmul_le : P * d ≤ n := by
        calc P * d ≤ P * c := Nat.mul_le_mul_left P hd_le_c
          _ = c * P := mul_comm _ _
          _ = target := hfac.symm
          _ ≤ n := htle
      have hP_le_div : P ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr hmul_le
      have hsqrt_div : 2 ^ floorBits ≤ Nat.sqrt (n / d) :=
        le_sqrt_of_sq_le (le_trans hPsq hP_le_div)
      unfold cheonCost
      omega
  exact ⟨hsafe, fun d hdvd => lt_of_lt_of_le (hsafe d hdvd) (cheonCost_le_cheonSDHCost n d)⟩

/-- **Shield 5 — Quadratic & Sextic Twist Shields:**
Certifies that the quadratic twist `E₃ = 2(p + 1) - n` factors as `cof * primeQ` with prime
`primeQ ≥ 2 ^ (2 * floorBits)`, guaranteeing Pollard-rho work `≥ 2 ^ floorBits` on `E₃`. -/
def QuadraticTwistSafe (C : ShortWeierstrassCurveSpec) (cof primeQ floorBits : ℕ) : Prop :=
  C.quadTwistOrder = cof * primeQ ∧ Nat.Prime primeQ ∧ (2 ^ floorBits) ^ 2 ≤ primeQ

theorem QuadraticTwistSafe.sqrt_ge {C : ShortWeierstrassCurveSpec} {cof primeQ floorBits : ℕ}
    (h : QuadraticTwistSafe C cof primeQ floorBits) :
    2 ^ floorBits ≤ Nat.sqrt primeQ :=
  le_sqrt_of_sq_le h.2.2

/-- Positive quadratic-twist weakness witness: `E₃ = cof * rem` with `rem < (2 ^ ceilBits)^2`,
hence `Nat.sqrt rem < 2 ^ ceilBits`. -/
def QuadraticTwistWeak (C : ShortWeierstrassCurveSpec) (cof rem ceilBits : ℕ) : Prop :=
  C.quadTwistOrder = cof * rem ∧ rem < (2 ^ ceilBits) ^ 2

theorem QuadraticTwistWeak.sqrt_lt {C : ShortWeierstrassCurveSpec} {cof rem ceilBits : ℕ}
    (h : QuadraticTwistWeak C cof rem ceilBits) :
    Nat.sqrt rem < 2 ^ ceilBits :=
  sqrt_lt_of_lt_sq h.2

/-- Full 6-twist CM bundle for `j = 0` curves (`p % 12 = 7`, `4p = cmT² + 3·cmS²`):
wires directly into `Secp384k1CurveFloor.j0_six_twist_orders_from_cm` and proves Hasse's bound on
all six twists plus the `h₃ ≥ 3` quadratic-twist cofactor floor (`3 ∣ E₃`, `3 ∣ E₁`, `3 ∣ E₅`). -/
theorem sexticTwistBundle_of_j0_cm (C : ShortWeierstrassCurveSpec)
    (hp12 : C.p % 12 = 7) (hn_prime : Nat.Prime C.n) (hn3 : 3 < C.n)
    (htrace : C.cmT = C.frobeniusTrace)
    (hcm : 4 * (C.p : ℤ) = C.cmT ^ 2 + 3 * C.cmS ^ 2) :
    let n₀ : ℤ := (C.p : ℤ) + 1 - C.cmT
    let n₃ : ℤ := (C.p : ℤ) + 1 + C.cmT
    let n₁ : ℤ := (C.p : ℤ) + 1 - (C.cmT + 3 * C.cmS) / 2
    let n₅ : ℤ := (C.p : ℤ) + 1 - (C.cmT - 3 * C.cmS) / 2
    let n₂ : ℤ := (C.p : ℤ) + 1 + (C.cmT + 3 * C.cmS) / 2
    let n₄ : ℤ := (C.p : ℤ) + 1 + (C.cmT - 3 * C.cmS) / 2
    n₀ = (C.n : ℤ) ∧
    n₀ + n₃ = 2 * ((C.p : ℤ) + 1) ∧
    n₀ + n₁ + n₂ + n₃ + n₄ + n₅ = 6 * ((C.p : ℤ) + 1) ∧
    (3 : ℤ) ∣ n₃ ∧ (3 : ℤ) ∣ n₁ ∧ (3 : ℤ) ∣ n₅ := by
  dsimp only
  have hn0 : (C.p : ℤ) + 1 - C.cmT = (C.n : ℤ) := by
    rw [htrace, ShortWeierstrassCurveSpec.frobeniusTrace]; ring
  have hndvd : ¬ (3 : ℤ) ∣ ((C.p : ℤ) + 1 - C.cmT) := by
    rw [hn0]
    intro h3
    have h3n : 3 ∣ C.n := Int.ofNat_dvd.mp h3
    rcases hn_prime.eq_one_or_self_of_dvd 3 h3n with h1 | h3eq
    · omega
    · omega
  have hauto := j0_quad_twist_dvd_three_of_not_dvd C.p C.cmT C.cmS hp12 hcm hndvd
  have hpkg := j0_six_twist_orders_from_cm C.p C.cmT C.cmS hcm
  have h3s := hpkg.2.2.2.2 hp12 hauto.1
  exact ⟨hn0, hpkg.2.1, hpkg.2.2.1, h3s.1, h3s.2.1, h3s.2.2⟩

/-- **Shield 6 — GLV Endomorphism & Symmetry Accounting (`GLVSpecValid` & `SymmetryAccounting`):**
Certifies `β³ ≡ 1 (mod p)` (`β ≢ 1`, `β² + β + 1 ≡ 0`) and `λ³ ≡ 1 (mod n)` (`λ ≢ 1`,
`λ² + λ + 1 ≡ 0`) for `j = 0` curves (`σ = 6`, `√6` discount), contrasted with negation-only
symmetry (`σ = 2`, `√2` discount) on non-special `j ≠ 0, 1728` curves such as NIST `P-256`. -/
def GLVSpecValid (C : ShortWeierstrassCurveSpec) (g : GLVParams) : Prop :=
  C.jZero = true ∧ C.a = 0 ∧ C.p % 3 = 1 ∧ C.n % 3 = 1 ∧
  (g.beta ^ 3 % C.p = 1 ∧ g.beta % C.p ≠ 1 ∧ (g.beta ^ 2 + g.beta + 1) % C.p = 0) ∧
  (g.lam ^ 3 % C.n = 1 ∧ g.lam % C.n ≠ 1 ∧ (g.lam ^ 2 + g.lam + 1) % C.n = 0) ∧
  ((g.beta : ZMod C.p) ^ 3 = 1 ∧ (g.beta : ZMod C.p) ≠ 1 ∧
    (g.beta : ZMod C.p) ^ 2 + (g.beta : ZMod C.p) + 1 = 0) ∧
  ((g.lam : ZMod C.n) ^ 3 = 1 ∧ (g.lam : ZMod C.n) ≠ 1 ∧
    (g.lam : ZMod C.n) ^ 2 + (g.lam : ZMod C.n) + 1 = 0)

theorem glvSpecValid_of_j0 {name : String} {c : J0CurveParams} {g : GLVParams}
    (hp3 : c.p % 3 = 1) (hn3 : c.n % 3 = 1) (hglv : GLVCubeRootValid c g) :
    GLVSpecValid (ShortWeierstrassCurveSpec.ofJ0 name c) g :=
  ⟨rfl, rfl, hp3, hn3, hglv.1, hglv.2.1, hglv.2.2.1, hglv.2.2.2⟩

/-- Symmetry-group classification for Pollard-rho orbit reduction:
either `σ = 6` (`±1, ±φ, ±φ²` on `j = 0` GLV curves) or `σ = 2` (`±1` negation-only on
non-special `j ≠ 0, 1728` curves). -/
def SymmetryAccounting (C : ShortWeierstrassCurveSpec) (symOrder : ℕ) : Prop :=
  (symOrder = 6 ∧ ∃ g : GLVParams, GLVSpecValid C g) ∨
  (symOrder = 2 ∧ C.jZero = false ∧ C.jInvariantNonSpecial)

/-! ### 1D. Parameterized `VCVio` Shoup–Maurer GGM & GLV-6-Fold GGM Floors (Any Bit Width) -/

/-- **General Parameterized Shoup–Maurer GGM Floor (`shoup_ggm_half_gt_of_bound`):**
Wired directly into `VCVio`'s `dlogExperiment_ofGeneric_le`: for ANY prime `N` and ANY bit
threshold `B` with `(2 ^ B + 3) * (2 ^ B + 2) + 2 < N`, every generic algorithm solving ECDLP
with probability `≥ 1/2` MUST perform strictly more than `2 ^ B` group operations!
(Instantiates uniformly at `B = 127` for 256-bit, `B = 191` for 384-bit, and `B = 255` for
512-bit curves.) -/
theorem shoup_ggm_half_gt_of_bound
    {N B : ℕ} [Fact N.Prime] [SampleableType (ZMod N)]
    (hN : (2 ^ B + 3) * (2 ^ B + 2) + 2 < N)
    {G : Type} [AddCommGroup G] [Module (ZMod N) G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec (ZMod N) groupSig) (ZMod N))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod N) (G := G) A)}[b = true]) :
    2 ^ B < q := by
  have hggm := dlogExperiment_ofGeneric_le (F := ZMod N) (G := G) g hg A q hq
  rw [ZMod.card] at hggm
  have hle : (1 : ℝ≥0∞) / 2 ≤ (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) :=
    hprob.trans hggm
  have hN_pos : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fact.out : N.Prime).pos)
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hnat : N ≤ 2 * ((q + 3).choose 2 + 1) := by
    have hmul : (N : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) := by
      have h1 : (1 : ℝ≥0∞) / 2 * (2 * (N : ℝ≥0∞)) ≤
          (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) * (2 * (N : ℝ≥0∞)) :=
        mul_le_mul_left hle (2 * (N : ℝ≥0∞))
      have hlhs : (1 : ℝ≥0∞) / 2 * (2 * (N : ℝ≥0∞)) = (N : ℝ≥0∞) := by
        rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
      have hrhs : (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) * (2 * (N : ℝ≥0∞)) =
          (2 : ℝ≥0∞) * (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) := by
        rw [mul_comm (2 : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel hN_pos hN_top, mul_comm]
      rw [hlhs, hrhs] at h1
      exact h1
    exact_mod_cast hmul
  have hchoose : 2 * (q + 3).choose 2 = (q + 3) * (q + 2) := by
    have h1 := Nat.choose_two_right (q + 3)
    have hmul2 : (q + 3) * (q + 2) / 2 * 2 = (q + 3) * (q + 2) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self (q + 3)).two_dvd
    calc 2 * (q + 3).choose 2
        = (q + 3) * (q + 3 - 1) / 2 * 2 := by rw [h1, mul_comm]
      _ = (q + 3) * (q + 2) := by simpa using hmul2
  have hquad : N ≤ (q + 3) * (q + 2) + 2 := by omega
  by_contra hlt
  push Not at hlt
  have hmono : (q + 3) * (q + 2) + 2 ≤ (2 ^ B + 3) * (2 ^ B + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
  omega

/-- **General Parameterized GLV-6-Fold Orbit-Equivariant GGM Floor (`glv6_ggm_half_gt_of_bound`):**
Wired directly into `RhoFloor.GLVGenericVise.orbit_ggm_winCount_le`: for ANY prime `N` and ANY
threshold `B` with `6 * ((2 ^ B + 2) * (2 ^ B + 1)) + 2 * 2 ^ B + 4 < N`, every `q`-query
`GLVGenericAdv N q` solving at least half the secrets MUST perform strictly more than `2 ^ B`
group operations (`B = 126` for 256-bit, `B = 190` for 384-bit, `B = 254` for 512-bit). -/
theorem glv6_ggm_half_gt_of_bound
    {N B q : ℕ} [Fact N.Prime]
    (hN : 6 * ((2 ^ B + 2) * (2 ^ B + 1)) + 2 * 2 ^ B + 4 < N)
    (ω : ZMod N) (A : GLVGenericAdv N q)
    (hprob : N ≤ 2 * glvWinCount ω A) :
    2 ^ B < q := by
  have hwin : glvWinCount ω A ≤ 6 * (q + 2).choose 2 + q + 2 :=
    orbit_ggm_winCount_le (glvElem ω) A
  have hchoose : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by
    have h1 := Nat.choose_two_right (q + 2)
    have hmul2 : (q + 2) * (q + 1) / 2 * 2 = (q + 2) * (q + 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self (q + 2)).two_dvd
    calc 2 * (q + 2).choose 2
        = (q + 2) * (q + 2 - 1) / 2 * 2 := by rw [h1, mul_comm]
      _ = (q + 2) * (q + 1) := by simpa using hmul2
  have hquad : N ≤ 6 * ((q + 2) * (q + 1)) + 2 * q + 4 := by
    have h2 : 2 * (6 * (q + 2).choose 2 + q + 2) = 6 * (2 * (q + 2).choose 2) + 2 * q + 4 := by
      ring
    rw [hchoose] at h2
    omega
  by_contra hlt
  push Not at hlt
  have hmono : 6 * ((q + 2) * (q + 1)) + 2 * q + 4 ≤
      6 * ((2 ^ B + 2) * (2 ^ B + 1)) + 2 * 2 ^ B + 4 := by
    have hm : (q + 2) * (q + 1) ≤ (2 ^ B + 2) * (2 ^ B + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-! ### 1E. The Unified Parameterized `NoAlgebraicShortcut` Master Bundle & Theorem -/

/-- **Unified `NoAlgebraicShortcut` Curve Audit Certificate:**
Packages all 6 concrete algebraic escape-hatch shields (Smart `p`-adic, Pohlig–Hellman
prime-order/cut, MOV/Frey–Rück embedding degree `≤ movBound`, Cheon `n - 1` universal floor
`> 2 ^ cheonFloorBits`, Quadratic Twist prime subgroup `≥ 2 ^ twistFloorBits`, and GLV/negation
symmetry accounting) together with the Shoup–Maurer GGM query floor `> 2 ^ ggmFloorBits`. -/
structure NoAlgebraicShortcut (C : ShortWeierstrassCurveSpec)
    (movBound cheonFloorBits twistFloorBits ggmFloorBits : ℕ) where
  p_prime : Nat.Prime C.p
  p_ge_5 : 5 ≤ C.p
  nonsingular : C.discPoly % C.p ≠ 0
  smart : SmartSafe C
  pohligHellman : PohligHellmanSafe C
  mov : MOVSafe C.p C.n movBound
  cheonNm1 : CheonSafe (C.n - 1) C.n cheonFloorBits
  quadTwistCof : ℕ
  quadTwistPrime : ℕ
  quadTwist : QuadraticTwistSafe C quadTwistCof quadTwistPrime twistFloorBits
  symOrder : ℕ
  symAccounting : SymmetryAccounting C symOrder
  ggm_threshold : (2 ^ ggmFloorBits + 3) * (2 ^ ggmFloorBits + 2) + 2 < C.n

/-- **The Unified Parameterized `NoAlgebraicShortcut` Master Theorem:**
For ANY short Weierstrass curve `C` (either `j = 0` Koblitz or NIST-style generic `a ≠ 0`)
equipped with `cert : NoAlgebraicShortcut C movBound cheonFloorBits twistFloorBits ggmFloorBits`,
simultaneously derives ALL 6 concrete algebraic and generic-group barriers:

1. **Nonsingularity:** `C.toWeierstrass.Δ ≠ 0` over `𝔽_p`.
2. **Smart `p`-adic Shield (`PadicTwoClockFloor`):** for every precision `r` and every `ℤ/p^rℤ`
   thickening `ext`, `ext.Splits`, `E ≃+ ZMod (p^r) × ZMod n`, every homomorphism `E →+ ZMod (p^r)`
   vanishes on the canonical order-`n` lift, and `p • e ∉ range ι` whenever `π e ≠ 0`.
3. **Pohlig–Hellman Subgroup-Cut Shield (`EquivariantCutFloor`):** every additive homomorphic cut
   `φ : ZMod n →+ H` of size `< n` vanishes identically with `0` bits of additive mutual information.
4. **MOV / Frey–Rück Pairing Shield:** `movBound < orderOf (p : ZMod n)`, `¬ (n ∣ p^k - 1)` for all
   `1 ≤ k ≤ movBound`, and EVERY group homomorphism `Multiplicative (ZMod n) →* G` into any finite
   group of order `p^k - 1` (`𝔽_{p^k}^*`) is identically `1`.
5. **Cheon & Twist Floors:** every divisor `d ∣ (n - 1)` satisfies `2 ^ cheonFloorBits < cheonCost n d`
   and `2 ^ cheonFloorBits < cheonSDHCost n d`; and the quadratic twist prime subgroup satisfies
   `2 ^ twistFloorBits ≤ Nat.sqrt cert.quadTwistPrime`.
6. **Generic Group Model Lower Bound (`VCVio` Shoup–Maurer):** every generic algorithm achieving
   success probability `≥ 1/2` requires strictly more than `2 ^ ggmFloorBits` group operations. -/
theorem noAlgebraicShortcut_master
    {C : ShortWeierstrassCurveSpec}
    {movBound cheonFloorBits twistFloorBits ggmFloorBits : ℕ}
    (cert : NoAlgebraicShortcut C movBound cheonFloorBits twistFloorBits ggmFloorBits)
    [Fact C.p.Prime] [Fact C.n.Prime] [SampleableType (ZMod C.n)] :
    haveI : NeZero C.n := ⟨cert.pohligHellman.1.ne_zero⟩
    -- 1. Nonsingular elliptic curve
    C.toWeierstrass.Δ ≠ 0 ∧
    -- 2. Smart p-adic Schur–Zassenhaus splitting at every precision r
    (∀ (r : ℕ) (E : Type) [AddCommGroup E] (ext : AbelianExt (ZMod (C.p ^ r)) E (ZMod C.n)),
      let σ := twoClockSection ext (zmod_nsmul_self (C.p ^ r)) (zmod_nsmul_self C.n)
        (cert.smart.2.pow_left r)
      ext.Splits ∧
      Nonempty (E ≃+ ZMod (C.p ^ r) × ZMod C.n) ∧
      (∀ φ : E →+ ZMod (C.p ^ r), ∀ q : ZMod C.n, φ (σ q) = 0) ∧
      (∀ e : E, ext.π e ≠ 0 → C.p • e ∉ Set.range ext.ι)) ∧
    -- 3. Pohlig–Hellman zero-information homomorphic cut barrier
    (∀ (H : Type) [AddGroup H] [Fintype H], Fintype.card H < C.n →
      ∀ φ : ZMod C.n →+ H,
        (∀ x : ZMod C.n, φ x = 0) ∧
        mutualInfo (uniform (ZMod C.n × ZMod C.n))
          (fun ab => φ (ab.1 + ab.2)) (fun ab => (φ ab.1, φ ab.2)) = 0) ∧
    -- 4. MOV / Frey–Rück embedding-degree & pairing-target obstruction
    (movBound < orderOf (C.p : ZMod C.n) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ movBound → ¬ (C.n ∣ (C.p ^ k - 1))) ∧
      (∀ (k : ℕ), 1 ≤ k → k ≤ movBound →
        ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = C.p ^ k - 1 →
          ∀ (φ : Multiplicative (ZMod C.n) →* G) (x : Multiplicative (ZMod C.n)), φ x = 1)) ∧
    -- 5. Cheon & Quadratic-Twist security floors
    ((∀ d : ℕ, d ∣ (C.n - 1) →
        2 ^ cheonFloorBits < cheonCost C.n d ∧ 2 ^ cheonFloorBits < cheonSDHCost C.n d) ∧
      2 ^ twistFloorBits ≤ Nat.sqrt cert.quadTwistPrime) ∧
    -- 6. VCVio Shoup–Maurer Generic Group Model query lower bound
    (∀ (G : Type) [AddCommGroup G] [Module (ZMod C.n) G] [DecidableEq G]
      (g : G), g ≠ 0 →
      ∀ (A : OracleComp (genSpec (ZMod C.n) groupSig) (ZMod C.n)) (q : ℕ),
        IsQueryBoundP A (fun i => isGroupOp i = true) q →
        (1 : ℝ≥0∞) / 2 ≤
          Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod C.n) (G := G) A)}[b = true] →
        2 ^ ggmFloorBits < q) := by
  have : NeZero C.n := ⟨cert.pohligHellman.1.ne_zero⟩
  refine ⟨shortWeierstrass_Δ_ne_zero_of_discPoly C cert.p_ge_5 cert.nonsingular, ?_, ?_, ?_, ?_, ?_⟩
  · intro r E _ ext
    have ht := cert.smart.padic_tower_splits r ext
    exact ⟨ht.1, ht.2.1, ht.2.2.2.1, ht.2.2.2.2.2⟩
  · intro H _ _ hcard φ
    exact cert.pohligHellman.no_small_homomorphic_cut hcard φ
  · refine ⟨movSafe_implies_orderOf_gt cert.pohligHellman.1.one_lt cert.smart.2 cert.mov,
      (movSafe_iff_not_dvd_pow_sub_one cert.pohligHellman.1.one_lt cert.p_prime.pos).mp cert.mov,
      fun k hk1 hkB G _ _ hcardG φ =>
        movSafe_blocks_pairing_hom cert.pohligHellman.1 cert.p_prime.pos cert.mov hk1 hkB hcardG φ⟩
  · refine ⟨fun d hdvd => ⟨cert.cheonNm1 d hdvd,
        lt_of_lt_of_le (cert.cheonNm1 d hdvd) (cheonCost_le_cheonSDHCost C.n d)⟩,
      cert.quadTwist.sqrt_ge⟩
  · intro G _ _ _ g hg A q hq hprob
    exact shoup_ggm_half_gt_of_bound cert.ggm_threshold g hg A q hq hprob

/-- Companion `j = 0` Hasse cofactor-`1` closure for any `j = 0` `NoAlgebraicShortcut` curve
(automatically discharging `HasseBound` via `RhoFloor.HasseProof.hasse_bound_j0`, even when
`C.n < C.p`). -/
theorem noAlgebraicShortcut_j0_hasse_cofactor_one
    {C : ShortWeierstrassCurveSpec}
    {movBound cheonFloorBits twistFloorBits ggmFloorBits : ℕ}
    (cert : NoAlgebraicShortcut C movBound cheonFloorBits twistFloorBits ggmFloorBits)
    [Fact C.p.Prime] (hp3 : C.p % 3 = 1) (ha0 : C.a = 0) (hb0 : C.b % C.p ≠ 0)
    [Fintype C.toWeierstrass.toAffine.Point]
    (G : C.toWeierstrass.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : C.n • G = 0) :
    addOrderOf G = C.n ∧
    (AddSubgroup.zmultiples G).index = 1 ∧
    Fintype.card C.toWeierstrass.toAffine.Point = C.n ∧
    AddSubgroup.zmultiples G = ⊤ :=
  cert.pohligHellman.j0_hasse_forces_cofactor_one hp3 ha0 hb0 G hG_ne hG_ord

/-! ## Section 2: Concrete Kernel-Certified Instantiation Across All 8 Real Curves -/

/-! ### 2A. Curve Specifications for All 8 Audited Curves -/

/-- 1. Bitcoin `secp256k1` (`256`-bit, `b = 7`, `j = 0`). -/
def specSecp256k1 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "secp256k1" secp256k1

/-- 2. NIST `P-256` (`secp256r1`, FIPS 186-4, `256`-bit, `a = p - 3`, generic `j ≠ 0, 1728`). -/
def specP256 : ShortWeierstrassCurveSpec where
  name := "NIST P-256"
  p := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
  a := 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc
  b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  n := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  h := 1
  jZero := false
  cmT := 0
  cmS := 0

/-- 3. `callebtc/secp384k1` (`384`-bit, `b = 10`, `j = 0`). -/
def specCallebtc384k1 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "callebtc/secp384k1" callebtc384k1

/-- 4. `Roasbeef/secp384k1` Main (`384`-bit, `b = 7`, `j = 0`). -/
def specRoasbeefMain384k1 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "Roasbeef/secp384k1 Main" roasbeefMain384k1

/-- 5. `Roasbeef/secp384k1` Lean-Certified (`384`-bit, `b = 7`, `j = 0`, `n > p`). -/
def specRoasbeefLeanCert384k1 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "Roasbeef/secp384k1 Lean-Certified" roasbeefLeanCert384k1

/-- 6. `Roasbeef/secp384k1` Smallest-`c` (`384`-bit, `b = 7`, `j = 0`). -/
def specRoasbeefSmallC384k1 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "Roasbeef/secp384k1 Smallest-c" roasbeefSmallC384k1

/-- 7. `Roasbeef/secp384k1` Twist-Optimal `b = 11` (`384`-bit, `b = 11`, `j = 0`). -/
def specRoasbeefTwistOptB11 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "Roasbeef/secp384k1 Twist-Opt b=11" roasbeefTwistOptB11

/-- 8. `Roasbeef/secp512k1` (`512`-bit, `p = 2^512 - 314,258,493`, `b = 7`, `j = 0`). -/
def roasbeefSecp512k1 : J0CurveParams where
  p := 2 ^ 512 - 314258493
  b := 7
  n := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffedd2794cdfcf7475fffe2f922d0c8587e7602d68aa9a8c11986d52c874fa9b077
  t := 0x122d86b320308b8a0001d06dd2f37a78189fd297556573ee6792ad3789d9b1b4d
  s := 0xf3473d3a0ac4b1137b327c17ce7f6805f0103fbde22f06ec1db02d851d85602f

/-- Unified specification record for `Roasbeef/secp512k1`. -/
def specRoasbeefSecp512k1 : ShortWeierstrassCurveSpec :=
  ShortWeierstrassCurveSpec.ofJ0 "Roasbeef/secp512k1" roasbeefSecp512k1

/-- All eight real curves audited and certified in this module. -/
def allEightAuditedCurves : List ShortWeierstrassCurveSpec :=
  [specSecp256k1, specP256, specCallebtc384k1, specRoasbeefMain384k1,
   specRoasbeefLeanCert384k1, specRoasbeefSmallC384k1, specRoasbeefTwistOptB11,
   specRoasbeefSecp512k1]

/-! ### 2B. NIST `P-256` (`secp256r1`): Unconditional Pocklington Primality, Cheon Cliff & Twist -/

theorem p256_closed_form_constants :
    specP256.p = 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1 ∧
    specP256.a = specP256.p - 3 ∧
    specP256.discPoly % specP256.p ≠ 0 ∧
    specP256.jInvariantNonSpecial := by
  refine ⟨by decide, by decide, by decide, ⟨by decide, by decide⟩⟩

/-! #### Unconditional Kernel-Verified Pocklington Primality for NIST `P-256` `p` and `n` -/

private theorem prime_66417393611 : Nat.Prime 66417393611 := by
  apply pocklington_prime 38 66417393611 2 [(197, 1), (3677, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_11290956913871 : Nat.Prime 11290956913871 := by
  apply pocklington_single 45 11290956913871 2 66417393611 1
    (by decide) (by decide) prime_66417393611
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_78283 : Nat.Prime 78283 := by
  apply pocklington_single 18 78283 2 4349 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_704251 : Nat.Prime 704251 := by
  apply pocklington_prime 21 704251 2 [(5, 3), (313, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_46076956964474543 : Nat.Prime 46076956964474543 := by
  apply pocklington_prime 56 46076956964474543 2 [(78283, 1), (704251, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact prime_78283
    · exact prime_704251
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_p256_p_q2 :
    Nat.Prime 774023187263532362759620327192479577272145303 := by
  apply pocklington_prime 152 774023187263532362759620327192479577272145303 2
    [(11290956913871, 1), (46076956964474543, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact prime_11290956913871
    · exact prime_46076956964474543
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_p256_p_q1 :
    Nat.Prime 835945042244614951780389953367877943453916927241 := by
  apply pocklington_single 160 835945042244614951780389953367877943453916927241 2
    774023187263532362759620327192479577272145303 1
    (by decide) (by decide) prime_p256_p_q2
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unconditional kernel-verified primality of NIST `P-256`'s field modulus `p`.** -/
theorem p256_p_prime : Nat.Prime specP256.p := by
  apply pocklington_single 256 specP256.p 2
    835945042244614951780389953367877943453916927241 1
    (by decide) (by decide) prime_p256_p_q1
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_104471 : Nat.Prime 104471 := by
  apply pocklington_single 18 104471 2 337 1
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_3969899 : Nat.Prime 3969899 := by
  apply pocklington_single 23 3969899 2 104471 1
    (by decide) (by decide) prime_104471
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_p256_n_q1 : Nat.Prime 1002328039319 := by
  apply pocklington_single 41 1002328039319 2 3969899 1
    (by decide) (by decide) prime_3969899
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_155317 : Nat.Prime 155317 := by
  apply pocklington_single 19 155317 2 43 2
    (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_191039911 : Nat.Prime 191039911 := by
  apply pocklington_single 29 191039911 2 155317 1
    (by decide) (by decide) prime_155317
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem prime_208150935158385979 : Nat.Prime 208150935158385979 := by
  apply pocklington_prime 59 208150935158385979 2 [(3023, 1), (191039911, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · norm_num
    · exact prime_191039911
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

private theorem prime_p256_n_q2 : Nat.Prime 2624747550333869278416773953 := by
  apply pocklington_single 92 2624747550333869278416773953 2 208150935158385979 1
    (by decide) (by decide) prime_208150935158385979
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unconditional kernel-verified primality of NIST `P-256`'s group order `n`.** -/
theorem p256_n_prime : Nat.Prime specP256.n := by
  apply pocklington_prime 256 specP256.n 2
    [(1002328039319, 1), (2624747550333869278416773953, 1)]
    (by decide) (by decide) (by decide) (by decide)
  · intro x hx; simp at hx
    rcases hx with rfl | rfl
    · exact prime_p256_n_q1
    · exact prime_p256_n_q2
  · decide
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> decide

instance instFactP256PPrime : Fact specP256.p.Prime := ⟨p256_p_prime⟩
instance instFactP256NPrime : Fact specP256.n.Prime := ⟨p256_n_prime⟩

/-- Unconditional `SmartSafe`, `PohligHellmanSafe`, `MOVSafe 100`, nonsingularity, and non-special
`j`-invariant (`j ≠ 0, 1728`, no GLV endomorphism) for NIST `P-256`. -/
theorem p256_core_shields :
    SmartSafe specP256 ∧
    PohligHellmanSafe specP256 ∧
    MOVSafe specP256.p specP256.n 100 ∧
    100 < orderOf (specP256.p : ZMod specP256.n) ∧
    specP256.toWeierstrass.Δ ≠ 0 ∧
    SymmetryAccounting specP256 2 := by
  have hsmart : SmartSafe specP256 := SmartSafe.of_primes_ne p256_p_prime p256_n_prime (by decide)
  have hph : PohligHellmanSafe specP256 :=
    ⟨p256_n_prime, rfl, hasse_window_of_sq_bound (S := 2 ^ 128) (by decide) (by decide)⟩
  have hmov : MOVSafe specP256.p specP256.n 100 := movSafe_of_movCheckUpTo (by decide)
  have hord : 100 < orderOf (specP256.p : ZMod specP256.n) :=
    movSafe_implies_orderOf_gt p256_n_prime.one_lt hsmart.2 hmov
  have hΔ : specP256.toWeierstrass.Δ ≠ 0 :=
    shortWeierstrass_Δ_ne_zero_of_discPoly specP256 (by decide) (by decide)
  exact ⟨hsmart, hph, hmov, hord, hΔ, Or.inr ⟨rfl, rfl, p256_closed_form_constants.2.2.2⟩⟩

/-- Unconditional `j ≠ 0` and `j ≠ 1728` on Mathlib's `WeierstrassCurve.j` for NIST `P-256`. -/
theorem p256_j_ne_zero_and_1728 :
    haveI : specP256.toWeierstrass.IsElliptic :=
      ⟨isUnit_iff_ne_zero.mpr p256_core_shields.2.2.2.2.1⟩
    specP256.toWeierstrass.j ≠ 0 ∧ specP256.toWeierstrass.j ≠ 1728 := by
  have : specP256.toWeierstrass.IsElliptic :=
    ⟨isUnit_iff_ne_zero.mpr p256_core_shields.2.2.2.2.1⟩
  exact shortWeierstrass_j_ne_zero_and_1728 specP256 (by decide)
    p256_closed_form_constants.2.2.2

/-- Exact `125.05`-bit `2^30`-smooth divisor of NIST `P-256`'s `n - 1`. -/
def d_p256_smooth30 : ℕ :=
  2 ^ 4 * 3 * 71 * 131 * 373 * 3407 * 17449 * 38189 * 187019741 * 622491383

/-- Exact cofactor of `d_p256_smooth30` inside `specP256.n - 1`. -/
def q_p256_smooth30 : ℕ :=
  1002328039319 * 2624747550333869278416773953

/-- Exact `84.66`-bit smooth `d`-SDH divisor of NIST `P-256`'s `n - 1`. -/
def d_p256_sdh : ℕ :=
  2 ^ 4 * 3 * 3407 * 187019741 * 1002328039319

/-- Exact cofactor of `d_p256_sdh` inside `specP256.n - 1`. -/
def q_p256_sdh : ℕ :=
  71 * 131 * 373 * 17449 * 38189 * 622491383 * 2624747550333869278416773953

/-- **Famous NIST `P-256` Cheon `n - 1` Cliff (`< 2^66` 3-element, `< 2^87` `d`-SDH):**
Machine-checks the `125.05`-bit `2^30`-smooth divisor `d_p256_smooth30 > 2^125` dividing
`specP256.n - 1`, dropping Cheon 3-element strictly below `2^66`, and the `84.66`-bit divisor
`d_p256_sdh` dropping `d`-SDH strictly below `2^87`. -/
theorem p256_cheon_nm1_cliff :
    2 ^ 125 < d_p256_smooth30 ∧
    CheonDivisorWitness (specP256.n - 1) d_p256_smooth30 q_p256_smooth30 ∧
    cheonCost specP256.n d_p256_smooth30 < 2 ^ 66 ∧
    CheonCliff specP256.n (specP256.n - 1) 66 ∧
    CheonDivisorWitness (specP256.n - 1) d_p256_sdh q_p256_sdh ∧
    cheonSDHCost specP256.n d_p256_sdh < 2 ^ 87 ∧
    CheonSDHCliff specP256.n (specP256.n - 1) 87 := by
  have hw30 : CheonDivisorWitness (specP256.n - 1) d_p256_smooth30 q_p256_smooth30 :=
    ⟨by decide, by decide⟩
  have hc30 : cheonCost specP256.n d_p256_smooth30 < 2 ^ 66 :=
    cheonCost_lt_of_bounds (K1 := 3 * 2 ^ 64) (K2 := 2 ^ 64) (by decide) (by decide) (by decide)
  have hwsdh : CheonDivisorWitness (specP256.n - 1) d_p256_sdh q_p256_sdh :=
    ⟨by decide, by decide⟩
  have hcsdh : cheonSDHCost specP256.n d_p256_sdh < 2 ^ 87 :=
    cheonSDHCost_lt_of_bounds (K1 := 3 * 2 ^ 85) (K2 := 2 ^ 85) (by decide) (by decide) (by decide)
  exact ⟨by decide, hw30, hc30, ⟨d_p256_smooth30, hw30.dvd, hc30⟩,
    hwsdh, hcsdh, ⟨d_p256_sdh, hwsdh.dvd, hcsdh⟩⟩

/-- Exact `240.91`-bit prime factor of NIST `P-256`'s quadratic twist `E₃ = 2(p + 1) - n`. -/
def qTwP256 : ℕ :=
  0x1e0a75640070a738557cc30f68bd56eaea65c94f98411d17ac4e16ece1a47

/-- **NIST `P-256` Quadratic Twist Factorization (`120.45`-bit Pollard-rho floor):**
`E₃(P-256) = 34905 * qTwP256` where `34905 = 3 * 5 * 13 * 179` and `2^240 < qTwP256`,
giving `2^120 ≤ Nat.sqrt qTwP256`. -/
theorem p256_quad_twist_exact :
    specP256.quadTwistOrder = 34905 * qTwP256 ∧
    34905 = 3 * 5 * 13 * 179 ∧
    2 ^ 240 < qTwP256 ∧
    2 ^ 120 ≤ Nat.sqrt qTwP256 :=
  ⟨by decide, by decide, by decide, le_sqrt_of_sq_le (by decide : (2 ^ 120) ^ 2 ≤ qTwP256)⟩

/-- Exact `41.59`-bit smooth divisor of NIST `P-256`'s `n + 1`. -/
def d_p256_np1 : ℕ := 2 * 5 * 1879 * 176337611

/-- Exact `214.41`-bit prime cofactor of `d_p256_np1` inside `specP256.n + 1`. -/
def q_p256_np1 : ℕ :=
  34946779280882916835155272231706129710560967816144871596921775673

/-- Exact `n + 1` Cheon safe-floor for NIST `P-256` (`> 2^107` assuming `Nat.Prime q_p256_np1`). -/
theorem p256_cheon_np1_safe (hq : Nat.Prime q_p256_np1) :
    CheonDivisorWitness (specP256.n + 1) d_p256_np1 q_p256_np1 ∧
    CheonSafe (specP256.n + 1) (specP256.n + 1) 107 :=
  ⟨⟨by decide, by decide⟩,
   (cheonSafe_of_cofactor_prime (by decide : specP256.n + 1 = d_p256_np1 * q_p256_np1)
     (by decide) hq (le_refl _) (by decide)).1⟩

/-- Direct `VCVio` Shoup–Maurer GGM `2^127` query floor for NIST `P-256`. -/
theorem p256_shoup_ggm_half_gt_2pow127
    {G : Type} [AddCommGroup G] [Module (ZMod specP256.n) G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec (ZMod specP256.n) groupSig) (ZMod specP256.n))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod specP256.n) (G := G) A)}[b = true]) :
    2 ^ 127 < q :=
  shoup_ggm_half_gt_of_bound (B := 127) (by decide) g hg A q hq hprob

/-- **Unified `NoAlgebraicShortcut` Instance for NIST `P-256` (Generic `a = -3` Curve!):**
Certifies all 6 shields on a non-`j = 0` NIST curve (`MOVSafe 100`, `CheonSafe` universal `2^64`
AM-GM floor, `≥ 120`-bit quadratic twist, `σ = 2` negation-only symmetry, and `2^127` GGM),
carrying only primality of the 241-bit quadratic twist factor `qTwP256`. -/
def p256_noAlgebraicShortcut (hqTw : Nat.Prime qTwP256) :
    NoAlgebraicShortcut specP256 100 64 120 127 where
  p_prime := p256_p_prime
  p_ge_5 := by decide
  nonsingular := p256_closed_form_constants.2.2.1
  smart := p256_core_shields.1
  pohligHellman := p256_core_shields.2.1
  mov := p256_core_shields.2.2.1
  cheonNm1 := cheonSafe_of_amgm (Nat.sub_le _ 1) (by decide)
  quadTwistCof := 34905
  quadTwistPrime := qTwP256
  quadTwist := ⟨p256_quad_twist_exact.1, hqTw, by decide⟩
  symOrder := 2
  symAccounting := p256_core_shields.2.2.2.2.2
  ggm_threshold := by decide

/-- End-to-end instantiation of `noAlgebraicShortcut_master` on NIST `P-256`. -/
theorem p256_master_verified (hqTw : Nat.Prime qTwP256) :
    specP256.toWeierstrass.Δ ≠ 0 ∧
    100 < orderOf (specP256.p : ZMod specP256.n) ∧
    (∀ d : ℕ, d ∣ (specP256.n - 1) → 2 ^ 64 < cheonCost specP256.n d) ∧
    2 ^ 120 ≤ Nat.sqrt qTwP256 ∧
    (∀ (r : ℕ) (E : Type) [AddCommGroup E]
      (ext : AbelianExt (ZMod (specP256.p ^ r)) E (ZMod specP256.n)),
      ext.Splits) := by
  have hm := noAlgebraicShortcut_master (p256_noAlgebraicShortcut hqTw)
  exact ⟨hm.1, hm.2.2.2.1.1, fun d hdvd => (hm.2.2.2.2.1.1 d hdvd).1,
    hm.2.2.2.2.1.2, fun r E _ ext => (hm.2.1 r E ext).1⟩

/-! ### 2C. Bitcoin `secp256k1` Complete Profile (Smooth vs. Unrestricted Cheon & Twist) -/

/-- Unconditional core shields for Bitcoin's `secp256k1`, reusing `Secp256k1` and
`Secp384k1CurveFloor`. -/
theorem secp256k1_core_shields :
    SmartSafe specSecp256k1 ∧
    PohligHellmanSafe specSecp256k1 ∧
    MOVSafe specSecp256k1.p specSecp256k1.n 100 ∧
    2 ^ 253 < orderOf (specSecp256k1.p : ZMod specSecp256k1.n) ∧
    SymmetryAccounting specSecp256k1 6 := by
  have hsmart : SmartSafe specSecp256k1 :=
    SmartSafe.of_primes_ne Secp256k1.p_prime Secp256k1.n_prime Secp256k1.n_ne_p
  have hph : PohligHellmanSafe specSecp256k1 :=
    ⟨Secp256k1.n_prime, rfl, secp256k1_algebraic_core.2.2.2.2.2⟩
  have hmov : MOVSafe specSecp256k1.p specSecp256k1.n 100 := movSafe_of_movCheckUpTo (by decide)
  have hglv : GLVSpecValid specSecp256k1 glvSecp256k1 :=
    glvSpecValid_of_j0 (by decide) (by decide) secp256k1_glv_valid
  exact ⟨hsmart, hph, hmov, Secp256k1.embedding_degree_gt, Or.inl ⟨rfl, glvSecp256k1, hglv⟩⟩

/-- Exact `24.11`-bit `2^30`-smooth part of `secp256k1.n - 1`. -/
def d_secp256k1_smooth30 : ℕ := 2 ^ 6 * 3 * 149 * 631

/-- Exact cofactor of `d_secp256k1_smooth30` in `secp256k1.n - 1` (product of the 57b, 68b, and
109b primes already certified in `RhoFloor.Secp256k1`). -/
def q_secp256k1_smooth30 : ℕ :=
  107361793816595537 * 174723607534414371449 * 341948486974166000522343609283189

/-- Exact `127.82`-bit unrestricted divisor of `secp256k1.n - 1` (using its 57b and 68b primes). -/
def d_secp256k1_full_nm1 : ℕ :=
  16 * 107361793816595537 * 174723607534414371449

/-- Exact cofactor of `d_secp256k1_full_nm1` inside `secp256k1.n - 1`. -/
def q_secp256k1_full_nm1 : ℕ :=
  4 * 3 * 149 * 631 * 341948486974166000522343609283189

/-- Exact `84.76`-bit unrestricted `d`-SDH divisor of `secp256k1.n - 1`. -/
def d_secp256k1_full_sdh : ℕ :=
  32854677713556209578527062

/-- Exact cofactor of `d_secp256k1_full_sdh` inside `secp256k1.n - 1`. -/
def q_secp256k1_full_sdh : ℕ :=
  (secp256k1.n - 1) / d_secp256k1_full_sdh

/-- Exact `45.52`-bit smooth divisor of `secp256k1.n + 1`. -/
def d_secp256k1_np1 : ℕ := 2 * 13 * 83 * 45751 * 509879

/-- Exact `211`-bit prime cofactor of `d_secp256k1_np1` in `secp256k1.n + 1`. -/
def q_secp256k1_np1 : ℕ := (secp256k1.n + 1) / d_secp256k1_np1

/-- **Complete Honest Cheon Profile for Bitcoin `secp256k1`:**
1. Against `2^30`-smooth divisors (`d_secp256k1_smooth30 = 18,051,648`, `24.11` bits),
   `secp256k1` stays strictly above `2^115` (`115.95` bits).
2. Against **unrestricted** divisors of `n - 1` (incorporating its 57-bit and 68-bit prime factors
   already certified in `RhoFloor.Secp256k1`), `secp256k1` ALSO drops below `2^66` (`65.00` bits)
   under Cheon 3-element and below `2^87` (`86.25` bits) under `d`-SDH!
3. Against `n + 1`, its `45.52`-bit smooth divisor drops Cheon below `2^106` (`105.24` bits). -/
theorem secp256k1_full_factorization_cheon_cliff :
    (CheonDivisorWitness (specSecp256k1.n - 1) d_secp256k1_smooth30 q_secp256k1_smooth30 ∧
      2 ^ 115 < cheonCost specSecp256k1.n d_secp256k1_smooth30) ∧
    (CheonDivisorWitness (specSecp256k1.n - 1) d_secp256k1_full_nm1 q_secp256k1_full_nm1 ∧
      cheonCost specSecp256k1.n d_secp256k1_full_nm1 < 2 ^ 66 ∧
      CheonCliff specSecp256k1.n (specSecp256k1.n - 1) 66) ∧
    (CheonDivisorWitness (specSecp256k1.n - 1) d_secp256k1_full_sdh q_secp256k1_full_sdh ∧
      cheonSDHCost specSecp256k1.n d_secp256k1_full_sdh < 2 ^ 87 ∧
      CheonSDHCliff specSecp256k1.n (specSecp256k1.n - 1) 87) ∧
    (CheonDivisorWitness (specSecp256k1.n + 1) d_secp256k1_np1 q_secp256k1_np1 ∧
      cheonCost (specSecp256k1.n + 1) d_secp256k1_np1 < 2 ^ 106) := by
  have hw_s30 : CheonDivisorWitness (specSecp256k1.n - 1) d_secp256k1_smooth30 q_secp256k1_smooth30 :=
    ⟨by decide, by decide⟩
  have h115 : 2 ^ 115 < cheonCost specSecp256k1.n d_secp256k1_smooth30 := by
    have hq : (2 ^ 115) ^ 2 ≤ specSecp256k1.n / d_secp256k1_smooth30 := by decide
    have hd : 1 ≤ d_secp256k1_smooth30 := by decide
    have hs1 : 2 ^ 115 ≤ Nat.sqrt (specSecp256k1.n / d_secp256k1_smooth30) := le_sqrt_of_sq_le hq
    have hs2 : 1 ≤ Nat.sqrt d_secp256k1_smooth30 := le_sqrt_of_sq_le (by simpa using hd)
    unfold cheonCost
    omega
  have hw_full : CheonDivisorWitness (specSecp256k1.n - 1) d_secp256k1_full_nm1 q_secp256k1_full_nm1 :=
    ⟨by decide, by decide⟩
  have hc_full : cheonCost specSecp256k1.n d_secp256k1_full_nm1 < 2 ^ 66 :=
    cheonCost_lt_of_bounds (K1 := 3 * 2 ^ 63) (K2 := 2 ^ 64) (by decide) (by decide) (by decide)
  have hw_sdh : CheonDivisorWitness (specSecp256k1.n - 1) d_secp256k1_full_sdh q_secp256k1_full_sdh :=
    ⟨by decide, by decide⟩
  have hc_sdh : cheonSDHCost specSecp256k1.n d_secp256k1_full_sdh < 2 ^ 87 :=
    cheonSDHCost_lt_of_bounds (K1 := 3 * 2 ^ 85) (K2 := 2 ^ 85) (by decide) (by decide) (by decide)
  have hw_np1 : CheonDivisorWitness (specSecp256k1.n + 1) d_secp256k1_np1 q_secp256k1_np1 :=
    ⟨by decide, by decide⟩
  have hc_np1 : cheonCost (specSecp256k1.n + 1) d_secp256k1_np1 < 2 ^ 106 :=
    cheonCost_lt_of_bounds (K1 := 3 * 2 ^ 104) (K2 := 2 ^ 24) (by decide) (by decide) (by decide)
  exact ⟨⟨hw_s30, h115⟩,
    ⟨hw_full, hc_full, ⟨d_secp256k1_full_nm1, hw_full.dvd, hc_full⟩⟩,
    ⟨hw_sdh, hc_sdh, ⟨d_secp256k1_full_sdh, hw_sdh.dvd, hc_sdh⟩⟩,
    ⟨hw_np1, hc_np1⟩⟩

/-- Exact `n + 1` Cheon safe-floor for Bitcoin `secp256k1` (`> 2^105` assuming `Nat.Prime q_secp256k1_np1`). -/
theorem secp256k1_cheon_np1_safe (hq : Nat.Prime q_secp256k1_np1) :
    CheonSafe (specSecp256k1.n + 1) (specSecp256k1.n + 1) 105 :=
  (cheonSafe_of_cofactor_prime (by decide : specSecp256k1.n + 1 = d_secp256k1_np1 * q_secp256k1_np1)
    (by decide) hq (le_refl _) (by decide)).1

/-- **Unified `NoAlgebraicShortcut` Instance for Bitcoin `secp256k1` (`j = 0`, `256`-bit):**
Certifies all 6 shields on `secp256k1` (`MOVSafe 100`, universal `2^64` AM-GM Cheon floor,
`≥ 109`-bit quadratic twist, `σ = 6` GLV symmetry, and `2^127` GGM), carrying only primality
of the 220-bit quadratic twist factor `qTwSecp256k1`. -/
def secp256k1_noAlgebraicShortcut (hqTw : Nat.Prime qTwSecp256k1) :
    NoAlgebraicShortcut specSecp256k1 100 64 109 127 where
  p_prime := Secp256k1.p_prime
  p_ge_5 := by decide
  nonsingular := by decide
  smart := secp256k1_core_shields.1
  pohligHellman := secp256k1_core_shields.2.1
  mov := secp256k1_core_shields.2.2.1
  cheonNm1 := cheonSafe_of_amgm (Nat.sub_le _ 1) (by decide)
  quadTwistCof := 114286177161
  quadTwistPrime := qTwSecp256k1
  quadTwist := ⟨all_six_quad_twist_cofactors.1.1, hqTw, by decide⟩
  symOrder := 6
  symAccounting := secp256k1_core_shields.2.2.2.2
  ggm_threshold := by decide

/-- End-to-end instantiation of `noAlgebraicShortcut_master` on Bitcoin `secp256k1`. -/
theorem secp256k1_master_verified (hqTw : Nat.Prime qTwSecp256k1) :
    specSecp256k1.toWeierstrass.Δ ≠ 0 ∧
    100 < orderOf (specSecp256k1.p : ZMod specSecp256k1.n) ∧
    (∀ d : ℕ, d ∣ (specSecp256k1.n - 1) → 2 ^ 64 < cheonCost specSecp256k1.n d) ∧
    2 ^ 109 ≤ Nat.sqrt qTwSecp256k1 ∧
    (∀ (r : ℕ) (E : Type) [AddCommGroup E]
      (ext : AbelianExt (ZMod (specSecp256k1.p ^ r)) E (ZMod specSecp256k1.n)),
      ext.Splits) := by
  have : Fact specSecp256k1.p.Prime := ⟨Secp256k1.p_prime⟩
  have : Fact specSecp256k1.n.Prime := ⟨Secp256k1.n_prime⟩
  have hm := noAlgebraicShortcut_master (secp256k1_noAlgebraicShortcut hqTw)
  exact ⟨hm.1, hm.2.2.2.1.1, fun d hdvd => (hm.2.2.2.2.1.1 d hdvd).1,
    hm.2.2.2.2.1.2, fun r E _ ext => (hm.2.1 r E ext).1⟩

/-! ### 2D. All 5 `secp384k1` Candidates & Full `NoAlgebraicShortcut` for `Roasbeef Twist-Opt b=11` -/

/-- Smooth Cheon `n - 1` divisor for `Roasbeef Main` (`48.25` bits → `167.88 b`). -/
def d_roasbeefMain_nm1 : ℕ := 2 ^ 4 * 3 * 167 * 41659816547

/-- Smooth Cheon `n - 1` divisor for `Roasbeef Smallest-c` (`34.43` bits → `174.79 b`). -/
def d_roasbeefSmallC_nm1 : ℕ := 2 * 3 ^ 2 * 7 * 107 * 1710953

/-- Smooth Cheon `n - 1` divisor for `Roasbeef Lean-Certified` (`51.86` bits → `166.07 b`). -/
def d_roasbeefLeanCert_nm1 : ℕ := 2 ^ 2 * 3 * 7 * 1571 * 15937 * 1948091

/-- Exact `333`-bit prime cofactor of `d_roasbeefLeanCert_nm1` inside `roasbeefLeanCert384k1.n - 1`. -/
def q_roasbeefLeanCert_nm1 : ℕ := (roasbeefLeanCert384k1.n - 1) / d_roasbeefLeanCert_nm1

/-- **Complete Cheon & Twist Profiles for the 4 Non-Twist-Opt `secp384k1` Candidates:**
Reuses `Secp384k1CurveFloor`'s `callebtc` Cheon cliffs (`< 2^130` / `< 2^140`) and `Roasbeef
Lean-Certified` sextic-twist `E₁` cliff (`cof > 2^123`, `√q < 2^131` / `< 2^121`), and adds
exact `SmartSafe`, `MOVSafe 100`, and Cheon `n - 1` witnesses for `Roasbeef Main`, `Smallest-c`,
and `Lean-Certified`. -/
theorem secp384k1_four_candidates_profiles :
    -- 3. callebtc/secp384k1
    (SmartSafe specCallebtc384k1 ∧ MOVSafe specCallebtc384k1.p specCallebtc384k1.n 100 ∧
      CheonCliff specCallebtc384k1.n (specCallebtc384k1.n - 1) 130 ∧
      CheonSDHCliff specCallebtc384k1.n (specCallebtc384k1.n - 1) 130) ∧
    -- 4. Roasbeef/secp384k1 Main
    (SmartSafe specRoasbeefMain384k1 ∧ MOVSafe specRoasbeefMain384k1.p specRoasbeefMain384k1.n 100 ∧
      d_roasbeefMain_nm1 ∣ (specRoasbeefMain384k1.n - 1) ∧
      cheonCost specRoasbeefMain384k1.n d_roasbeefMain_nm1 < 2 ^ 168 ∧
      specRoasbeefMain384k1.quadTwistOrder = 3 * qTwRoasbeefMain ∧
      2 ^ 191 ≤ Nat.sqrt qTwRoasbeefMain) ∧
    -- 5. Roasbeef/secp384k1 Lean-Certified
    (SmartSafe specRoasbeefLeanCert384k1 ∧
      MOVSafe specRoasbeefLeanCert384k1.p specRoasbeefLeanCert384k1.n 100 ∧
      CheonDivisorWitness (specRoasbeefLeanCert384k1.n - 1) d_roasbeefLeanCert_nm1 q_roasbeefLeanCert_nm1 ∧
      cheonCost specRoasbeefLeanCert384k1.n d_roasbeefLeanCert_nm1 < 2 ^ 167 ∧
      2 ^ 123 < cof_lean_E1 ∧ Nat.sqrt q_lean_E1 < 2 ^ 131 ∧
      Nat.sqrt (q_lean_E1 / 1000000) < 2 ^ 121) ∧
    -- 6. Roasbeef/secp384k1 Smallest-c
    (SmartSafe specRoasbeefSmallC384k1 ∧
      MOVSafe specRoasbeefSmallC384k1.p specRoasbeefSmallC384k1.n 100 ∧
      d_roasbeefSmallC_nm1 ∣ (specRoasbeefSmallC384k1.n - 1) ∧
      cheonCost specRoasbeefSmallC384k1.n d_roasbeefSmallC_nm1 < 2 ^ 175 ∧
      specRoasbeefSmallC384k1.quadTwistOrder = 9 * qTwRoasbeefSmallC ∧
      2 ^ 190 ≤ Nat.sqrt qTwRoasbeefSmallC) := by
  refine ⟨⟨⟨by decide, by decide⟩, movSafe_of_movCheckUpTo (by decide),
      ⟨d_calle_nm1, callebtc_cheon_nm1_cliff.2.1, callebtc_cheon_nm1_cliff.2.2.2.1⟩,
      ⟨d_calle_nm1, callebtc_cheon_nm1_cliff.2.1, callebtc_cheon_nm1_cliff.2.2.2.2⟩⟩,
    ⟨⟨by decide, by decide⟩, movSafe_of_movCheckUpTo (by decide),
      Nat.dvd_of_mod_eq_zero (by decide),
      cheonCost_lt_of_bounds (K1 := 2 ^ 168 - 2 ^ 25) (K2 := 2 ^ 25) (by decide) (by decide) (by decide),
      all_six_quad_twist_cofactors.2.2.1,
      le_sqrt_of_sq_le (by decide : (2 ^ 191) ^ 2 ≤ qTwRoasbeefMain)⟩,
    ⟨⟨by decide, by decide⟩, movSafe_of_movCheckUpTo (by decide),
      ⟨by decide, by decide⟩,
      cheonCost_lt_of_bounds (K1 := 2 ^ 167 - 2 ^ 27) (K2 := 2 ^ 27) (by decide) (by decide) (by decide),
      roasbeefLeanCert_sextic_twist_E1_cliff.1,
      roasbeefLeanCert_sextic_twist_E1_cliff.2.2.2.2.1,
      roasbeefLeanCert_sextic_twist_E1_cliff.2.2.2.2.2⟩,
    ⟨⟨by decide, by decide⟩, movSafe_of_movCheckUpTo (by decide),
      Nat.dvd_of_mod_eq_zero (by decide),
      cheonCost_lt_of_bounds (K1 := 2 ^ 175 - 2 ^ 18) (K2 := 2 ^ 18) (by decide) (by decide) (by decide),
      all_six_quad_twist_cofactors.2.2.2.1,
      le_sqrt_of_sq_le (by decide : (2 ^ 190) ^ 2 ≤ qTwRoasbeefSmallC)⟩⟩

/-- **7. `Roasbeef/secp384k1 Twist-Optimal b = 11`: FULL `NoAlgebraicShortcut` Master Instance!**
The ONLY 384-bit candidate simultaneously certifying ALL 6 shields at top thresholds:
- `SmartSafe` (non-anomalous, `gcd(p, n) = 1`),
- `PohligHellmanSafe` (`h = 1`, Hasse `n < p` closure),
- `MOVSafe 100` (`∀ 1 ≤ k ≤ 100, p^k % n ≠ 1`, exact MOV order `(n - 1) / 2`),
- `CheonSafe (n - 1) n 186` (`∀ d ∣ (n - 1), 2^186 < cheonCost n d`),
- `QuadraticTwistSafe` with theoretical-minimum `h₃ = 3` and `2^191 ≤ Nat.sqrt qTwRoasbeefTwistOpt`,
- Exact GLV `σ = 6` (`glvRoasbeefTwistOptB11`), and
- `VCVio` Shoup–Maurer GGM `2^191 < q`! -/
def roasbeefTwistOptB11_noAlgebraicShortcut
    (hp : Nat.Prime specRoasbeefTwistOptB11.p)
    (hn : Nat.Prime specRoasbeefTwistOptB11.n)
    (hq373 : Nat.Prime q373_twistOpt)
    (hqTw : Nat.Prime qTwRoasbeefTwistOpt) :
    NoAlgebraicShortcut specRoasbeefTwistOptB11 100 186 191 191 where
  p_prime := hp
  p_ge_5 := by decide
  nonsingular := by decide
  smart := ⟨by decide, by decide⟩
  pohligHellman := ⟨hn, rfl, roasbeefTwistOptB11_algebraic_core.2.2.2.2.2⟩
  mov := movSafe_of_movCheckUpTo (by decide)
  cheonNm1 := fun d hdvd => (roasbeefTwistOptB11_cheon_nm1_floor hq373 hdvd).1
  quadTwistCof := 3
  quadTwistPrime := qTwRoasbeefTwistOpt
  quadTwist := ⟨all_six_quad_twist_cofactors.2.2.2.2.1, hqTw, by decide⟩
  symOrder := 6
  symAccounting := Or.inl ⟨rfl, glvRoasbeefTwistOptB11,
    glvSpecValid_of_j0 (by decide) (by decide) roasbeefTwistOptB11_glv_valid⟩
  ggm_threshold := by decide

instance instNeZeroTwistOptN : NeZero specRoasbeefTwistOptB11.n := ⟨by decide⟩

/-- End-to-end instantiation of `noAlgebraicShortcut_master` on `Roasbeef Twist-Optimal b = 11`,
confirming all 6 algebraic shields + `VCVio` `2^191` GGM + `HasseProof` cofactor-`1` closure. -/
theorem roasbeefTwistOptB11_master_verified
    (hp : Nat.Prime specRoasbeefTwistOptB11.p)
    (hn : Nat.Prime specRoasbeefTwistOptB11.n)
    (hq373 : Nat.Prime q373_twistOpt)
    (hqTw : Nat.Prime qTwRoasbeefTwistOpt) :
    haveI : Fact specRoasbeefTwistOptB11.n.Prime := ⟨hn⟩
    specRoasbeefTwistOptB11.toWeierstrass.Δ ≠ 0 ∧
    100 < orderOf (specRoasbeefTwistOptB11.p : ZMod specRoasbeefTwistOptB11.n) ∧
    (∀ d : ℕ, d ∣ (specRoasbeefTwistOptB11.n - 1) →
      2 ^ 186 < cheonCost specRoasbeefTwistOptB11.n d ∧
      2 ^ 186 < cheonSDHCost specRoasbeefTwistOptB11.n d) ∧
    2 ^ 191 ≤ Nat.sqrt qTwRoasbeefTwistOpt ∧
    (∀ (r : ℕ) (E : Type) [AddCommGroup E]
      (ext : AbelianExt (ZMod (specRoasbeefTwistOptB11.p ^ r)) E (ZMod specRoasbeefTwistOptB11.n)),
      ext.Splits) ∧
    (∀ (G : Type) [AddCommGroup G] [Module (ZMod specRoasbeefTwistOptB11.n) G] [DecidableEq G]
      (g : G), g ≠ 0 →
      ∀ (A : OracleComp (genSpec (ZMod specRoasbeefTwistOptB11.n) groupSig) (ZMod specRoasbeefTwistOptB11.n))
        (q : ℕ), IsQueryBoundP A (fun i => isGroupOp i = true) q →
        (1 : ℝ≥0∞) / 2 ≤
          Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod specRoasbeefTwistOptB11.n) (G := G) A)}[b = true] →
        2 ^ 191 < q) := by
  have : Fact specRoasbeefTwistOptB11.p.Prime := ⟨hp⟩
  have : Fact specRoasbeefTwistOptB11.n.Prime := ⟨hn⟩
  let cert := roasbeefTwistOptB11_noAlgebraicShortcut hp hn hq373 hqTw
  have hm := noAlgebraicShortcut_master cert
  exact ⟨hm.1, hm.2.2.2.1.1, hm.2.2.2.2.1.1, hm.2.2.2.2.1.2,
    fun r E _ ext => (hm.2.1 r E ext).1, hm.2.2.2.2.2⟩

/-! ### 2E. `Roasbeef/secp512k1` (`c = 314,258,493`, `b = 7`): Core, GLV, Hasse `n < p` & Shocking `206.85`-Bit Cheon Cliff! -/

/-- Exact canonical GLV cube-root parameters `(β, λ)` for `Roasbeef/secp512k1`. -/
def glvRoasbeefSecp512k1 : GLVParams where
  beta := 0x6e2d97a3412465768bd58d01498bca70c46da16f0793456bfcb09cef8d6bd8b7d0a9b41c4bc17716868276084804a246f4d83ff18b017f66924fa0af5853a859
  lam  := 0x7cff05120594f77deddfd9793d9cd4a313b88e2a274a43da68aff4ffd25221d7d0221b22cac5d3bb2afa1d29adb57751b452b1955d9e7cf9aa021a57fcd312bf

/-- Kernel-verified algebraic core of `Roasbeef/secp512k1`:
`p % 12 = 7`, `b % p ≠ 0`, `n < p`, `n ≠ p`, exact `t = p + 1 - n`, exact `4p = t² + 3s²`, and
the Hasse window `p + 1 + 2√p < 2n`. -/
theorem roasbeefSecp512k1_algebraic_core :
    AlgebraicCoreValid roasbeefSecp512k1 ∧ roasbeefSecp512k1.n < roasbeefSecp512k1.p :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide,
    hasse_window_of_sq_bound (S := 2 ^ 256) (by decide) (by decide)⟩,
   by decide⟩

/-- Parametric `PrimeOrderJ0Curve` instance for `Roasbeef/secp512k1`. -/
def roasbeefSecp512k1PrimeCurve
    (hp : Nat.Prime roasbeefSecp512k1.p) (hn : Nat.Prime roasbeefSecp512k1.n) :
    PrimeOrderJ0Curve :=
  mkPrimeOrderJ0Curve roasbeefSecp512k1 roasbeefSecp512k1_algebraic_core.1 hp hn

/-- **Hasse `n < p` Cofactor-`1` Closure for `Roasbeef/secp512k1` (via `HasseProof.hasse_bound_j0`):**
Despite `n < p`, any nonzero point `G` on `y² = x³ + 7 (mod 2^512 - 314,258,493)` with `n • G = 0`
unconditionally forces `addOrderOf G = n`, cofactor `h = 1`, `#E(𝔽_p) = n`, and `⟨G⟩ = ⊤`. -/
theorem roasbeefSecp512k1_hasse_cofactor_one
    (hp : Nat.Prime roasbeefSecp512k1.p) (hn : Nat.Prime roasbeefSecp512k1.n) :
    haveI : Fact roasbeefSecp512k1.p.Prime := ⟨hp⟩
    haveI : Fintype roasbeefSecp512k1.curve.toAffine.Point :=
      weierstrassPointFintype roasbeefSecp512k1.curve
    ∀ (G : roasbeefSecp512k1.curve.toAffine.Point),
      G ≠ 0 → roasbeefSecp512k1.n • G = 0 →
      roasbeefSecp512k1.n < roasbeefSecp512k1.p ∧
      addOrderOf G = roasbeefSecp512k1.n ∧
      (AddSubgroup.zmultiples G).index = 1 ∧
      Fintype.card roasbeefSecp512k1.curve.toAffine.Point = roasbeefSecp512k1.n ∧
      AddSubgroup.zmultiples G = ⊤ := by
  have : Fact roasbeefSecp512k1.p.Prime := ⟨hp⟩
  let hfin : Fintype roasbeefSecp512k1.curve.toAffine.Point :=
    weierstrassPointFintype roasbeefSecp512k1.curve
  intro G hG_ne hG_ord
  exact ⟨roasbeefSecp512k1_algebraic_core.2,
    @PrimeOrderJ0Curve.cofactor_one_of_point (roasbeefSecp512k1PrimeCurve hp hn) ⟨hp⟩ hfin G hG_ne hG_ord⟩

/-- Exact GLV cube-root certification (`β³ ≡ 1 (mod p)`, `λ² + λ + 1 ≡ 0 (mod n)`) for
`Roasbeef/secp512k1` in both `ℕ` and `ZMod`. -/
theorem roasbeefSecp512k1_glv_valid :
    GLVCubeRootValid roasbeefSecp512k1 glvRoasbeefSecp512k1 ∧
    GLVSpecValid specRoasbeefSecp512k1 glvRoasbeefSecp512k1 := by
  have hp : 0 < roasbeefSecp512k1.p := by decide
  have hn : 0 < roasbeefSecp512k1.n := by decide
  have hp1 : 1 < roasbeefSecp512k1.p := by decide
  have hn1 : 1 < roasbeefSecp512k1.n := by decide
  have h1p : 1 % roasbeefSecp512k1.p = 1 := Nat.mod_eq_of_lt hp1
  have h1n : 1 % roasbeefSecp512k1.n = 1 := Nat.mod_eq_of_lt hn1
  have hb3 : glvRoasbeefSecp512k1.beta ^ 3 % roasbeefSecp512k1.p = 1 % roasbeefSecp512k1.p := by decide
  have hbne : glvRoasbeefSecp512k1.beta % roasbeefSecp512k1.p ≠ 1 % roasbeefSecp512k1.p := by decide
  have hb2 : (glvRoasbeefSecp512k1.beta ^ 2 + glvRoasbeefSecp512k1.beta + 1) % roasbeefSecp512k1.p =
      0 % roasbeefSecp512k1.p := by decide
  have hl3 : glvRoasbeefSecp512k1.lam ^ 3 % roasbeefSecp512k1.n = 1 % roasbeefSecp512k1.n := by decide
  have hlne : glvRoasbeefSecp512k1.lam % roasbeefSecp512k1.n ≠ 1 % roasbeefSecp512k1.n := by decide
  have hl2 : (glvRoasbeefSecp512k1.lam ^ 2 + glvRoasbeefSecp512k1.lam + 1) % roasbeefSecp512k1.n =
      0 % roasbeefSecp512k1.n := by decide
  have hcore : GLVCubeRootValid roasbeefSecp512k1 glvRoasbeefSecp512k1 := by
    refine ⟨⟨h1p ▸ hb3, h1p ▸ hbne, by simpa using hb2⟩,
            ⟨h1n ▸ hl3, h1n ▸ hlne, by simpa using hl2⟩,
            ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simpa only [Nat.cast_pow, Nat.cast_one] using zmod_natCast_eq_of_mod_eq hb3
    · simpa only [Nat.cast_one] using zmod_natCast_ne_of_mod_ne hp hbne
    · simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] using
        zmod_natCast_eq_of_mod_eq hb2
    · simpa only [Nat.cast_pow, Nat.cast_one] using zmod_natCast_eq_of_mod_eq hl3
    · simpa only [Nat.cast_one] using zmod_natCast_ne_of_mod_ne hn hlne
    · simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_zero] using
        zmod_natCast_eq_of_mod_eq hl2
  exact ⟨hcore, glvSpecValid_of_j0 (by decide) (by decide) hcore⟩

/-- Exact 511-bit prime cofactor quotient `P₅₁₁` of `Roasbeef/secp512k1`'s quadratic twist
`E₃ = 3 · P₅₁₁`. -/
def qTwRoasbeefSecp512k1 : ℕ :=
  4469269309980865699858008332735282042493121940197464459241187147907254676691226176635588204505019932816501318130454124267103073729874149981093754391143003

/-- `Roasbeef/secp512k1` core shields: `SmartSafe`, `MOVSafe 100`, optimal `E₃ = 3 · P₅₁₁`
(`255.21`-bit quadratic twist), and `VCVio` `2^255` / GLV-6 `2^254` generic thresholds. -/
theorem roasbeefSecp512k1_core_and_twist :
    SmartSafe specRoasbeefSecp512k1 ∧
    MOVSafe specRoasbeefSecp512k1.p specRoasbeefSecp512k1.n 100 ∧
    specRoasbeefSecp512k1.quadTwistOrder = 3 * qTwRoasbeefSecp512k1 ∧
    2 ^ 510 < qTwRoasbeefSecp512k1 ∧
    2 ^ 255 ≤ Nat.sqrt qTwRoasbeefSecp512k1 :=
  ⟨⟨by decide, by decide⟩, movSafe_of_movCheckUpTo (by decide), by decide, by decide,
   le_sqrt_of_sq_le (by decide : (2 ^ 255) ^ 2 ≤ qTwRoasbeefSecp512k1)⟩

/-- Full 6-twist CM closure (`E₀..E₅`, exact sum `6(p + 1)`, and `3 ∣ E₃, E₁, E₅`) for
`Roasbeef/secp512k1`, wired into `sexticTwistBundle_of_j0_cm`. -/
theorem roasbeefSecp512k1_six_twists (hn : Nat.Prime specRoasbeefSecp512k1.n) :
    let C := specRoasbeefSecp512k1
    let n₀ : ℤ := (C.p : ℤ) + 1 - C.cmT
    let n₃ : ℤ := (C.p : ℤ) + 1 + C.cmT
    let n₁ : ℤ := (C.p : ℤ) + 1 - (C.cmT + 3 * C.cmS) / 2
    let n₅ : ℤ := (C.p : ℤ) + 1 - (C.cmT - 3 * C.cmS) / 2
    let n₂ : ℤ := (C.p : ℤ) + 1 + (C.cmT + 3 * C.cmS) / 2
    let n₄ : ℤ := (C.p : ℤ) + 1 + (C.cmT - 3 * C.cmS) / 2
    n₀ = (C.n : ℤ) ∧
    n₀ + n₃ = 2 * ((C.p : ℤ) + 1) ∧
    n₀ + n₁ + n₂ + n₃ + n₄ + n₅ = 6 * ((C.p : ℤ) + 1) ∧
    (3 : ℤ) ∣ n₃ ∧ (3 : ℤ) ∣ n₁ ∧ (3 : ℤ) ∣ n₅ :=
  sexticTwistBundle_of_j0_cm specRoasbeefSecp512k1 (by decide) hn (by decide)
    (by decide) (by decide)

instance instNeZeroSecp512k1N : NeZero specRoasbeefSecp512k1.n := ⟨by decide⟩

/-- Direct `VCVio` Shoup–Maurer GGM `2^255` query floor and GLV-6-fold `2^254` query floor for
`Roasbeef/secp512k1`. -/
theorem roasbeefSecp512k1_ggm_and_glv6_floors (hn : Nat.Prime specRoasbeefSecp512k1.n) :
    haveI : Fact specRoasbeefSecp512k1.n.Prime := ⟨hn⟩
    (∀ (G : Type) [AddCommGroup G] [Module (ZMod specRoasbeefSecp512k1.n) G] [DecidableEq G]
      (g : G), g ≠ 0 →
      ∀ (A : OracleComp (genSpec (ZMod specRoasbeefSecp512k1.n) groupSig) (ZMod specRoasbeefSecp512k1.n))
        (q : ℕ), IsQueryBoundP A (fun i => isGroupOp i = true) q →
        (1 : ℝ≥0∞) / 2 ≤
          Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod specRoasbeefSecp512k1.n) (G := G) A)}[b = true] →
        2 ^ 255 < q) ∧
    (∀ (q : ℕ) (ω : ZMod specRoasbeefSecp512k1.n) (A : GLVGenericAdv specRoasbeefSecp512k1.n q),
      specRoasbeefSecp512k1.n ≤ 2 * glvWinCount ω A → 2 ^ 254 < q) := by
  have : Fact specRoasbeefSecp512k1.n.Prime := ⟨hn⟩
  exact ⟨fun _ _ _ _ g hg A q hq hprob =>
      shoup_ggm_half_gt_of_bound (B := 255) (by decide) g hg A q hq hprob,
   fun _ ω A hprob =>
      glv6_ggm_half_gt_of_bound (B := 254) (by decide) ω A hprob⟩

/-- Exact **`206.85`-bit smooth divisor** of `Roasbeef/secp512k1`'s `n - 1`
(`2 · 3^5 · 7 · 23 · 78250720033 · 5587858183433 · 10707210077374529 · 505473322509574649`). -/
def d_secp512k1_nm1 : ℕ :=
  2 * 3 ^ 5 * 7 * 23 * 78250720033 * 5587858183433 * 10707210077374529 * 505473322509574649

/-- Exact `305.15`-bit prime cofactor `P₃₀₆` of `d_secp512k1_nm1` inside `roasbeefSecp512k1.n - 1`. -/
def q_secp512k1_nm1 : ℕ :=
  72408133635466798205559876198928216986139913279684864301729664027577323719760735064228930777

/-- Exact `169.66`-bit `d`-SDH divisor of `Roasbeef/secp512k1`'s `n - 1`. -/
def d_secp512k1_sdh : ℕ :=
  3 ^ 5 * 7 * 23 * 5587858183433 * 10707210077374529 * 505473322509574649

/-- Exact cofactor of `d_secp512k1_sdh` inside `roasbeefSecp512k1.n - 1`. -/
def q_secp512k1_sdh : ℕ :=
  2 * 78250720033 * q_secp512k1_nm1

/-- **SHOCKING `Roasbeef/secp512k1` Cheon `n - 1` Cliff (`< 2^153` 3-element, `< 2^172` `d`-SDH!):**
Machine-checks the `206.85`-bit smooth divisor `d_secp512k1_nm1 > 2^206` dividing
`roasbeefSecp512k1.n - 1` (`d * q = n - 1`), collapsing Cheon 3-element from `256` bits all the
way down below `2^153` (`152.58` bits, a `-103.42`-bit cliff!), and `d_secp512k1_sdh` collapsing
`d`-SDH strictly below `2^172` (`171.60` bits) — strictly weaker under Cheon than 384-bit
`Roasbeef Twist-Optimal b = 11` (`> 2^186` bits)! -/
theorem roasbeefSecp512k1_cheon_nm1_cliff :
    2 ^ 206 < d_secp512k1_nm1 ∧
    CheonDivisorWitness (roasbeefSecp512k1.n - 1) d_secp512k1_nm1 q_secp512k1_nm1 ∧
    roasbeefSecp512k1.n / d_secp512k1_nm1 < 2 ^ 306 ∧
    cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 < 2 ^ 153 ∧
    CheonCliff roasbeefSecp512k1.n (roasbeefSecp512k1.n - 1) 153 ∧
    CheonDivisorWitness (roasbeefSecp512k1.n - 1) d_secp512k1_sdh q_secp512k1_sdh ∧
    cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh < 2 ^ 172 ∧
    CheonSDHCliff roasbeefSecp512k1.n (roasbeefSecp512k1.n - 1) 172 := by
  have hw3 : CheonDivisorWitness (roasbeefSecp512k1.n - 1) d_secp512k1_nm1 q_secp512k1_nm1 :=
    ⟨by decide, by decide⟩
  have hc3 : cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 < 2 ^ 153 :=
    cheonCost_lt_of_bounds (K1 := 2 ^ 153 - 2 ^ 104) (K2 := 2 ^ 104)
      (by decide) (by decide) (by decide)
  have hwsdh : CheonDivisorWitness (roasbeefSecp512k1.n - 1) d_secp512k1_sdh q_secp512k1_sdh :=
    ⟨by decide, by decide⟩
  have hcsdh : cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh < 2 ^ 172 :=
    cheonSDHCost_lt_of_bounds (K1 := 3 * 2 ^ 170) (K2 := 2 ^ 170)
      (by decide) (by decide) (by decide)
  exact ⟨by decide, hw3, by decide, hc3, ⟨d_secp512k1_nm1, hw3.dvd, hc3⟩,
    hwsdh, hcsdh, ⟨d_secp512k1_sdh, hwsdh.dvd, hcsdh⟩⟩

/-! ## Section 3: Explicit Cross-Curve Comparison Corollaries -/

/-- **Headline Corollary 1 — 384-Bit `Roasbeef Twist-Opt b = 11` Beats 512-Bit `Roasbeef/secp512k1`
Under Cheon by `> 2^33×` (`> 33` Bits)!**
Assuming `Nat.Prime q373_twistOpt`, for **EVERY** divisor `d ∣ (roasbeefTwistOptB11.n - 1)`:
1. `2 ^ 33 * cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 < cheonCost roasbeefTwistOptB11.n d`, AND
2. `2 ^ 14 * cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh < cheonSDHCost roasbeefTwistOptB11.n d`. -/
theorem roasbeef_twistOpt384_beats_secp512k1_cheon
    (hq373 : Nat.Prime q373_twistOpt)
    {d : ℕ} (hdvd : d ∣ (roasbeefTwistOptB11.n - 1)) :
    2 ^ 33 * cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 <
      cheonCost roasbeefTwistOptB11.n d ∧
    2 ^ 14 * cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh <
      cheonSDHCost roasbeefTwistOptB11.n d := by
  have h512_3 : cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 < 2 ^ 153 :=
    roasbeefSecp512k1_cheon_nm1_cliff.2.2.2.1
  have h512_s : cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh < 2 ^ 172 :=
    roasbeefSecp512k1_cheon_nm1_cliff.2.2.2.2.2.2.1
  have h384 := roasbeefTwistOptB11_cheon_nm1_floor hq373 hdvd
  constructor
  · have hmul : 2 ^ 33 * cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 < 2 ^ 33 * 2 ^ 153 :=
      Nat.mul_lt_mul_of_pos_left h512_3 (by positivity)
    have hpow : 2 ^ 33 * 2 ^ 153 = 2 ^ 186 := by decide
    have h384_1 := h384.1
    omega
  · have hmul : 2 ^ 14 * cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh < 2 ^ 14 * 2 ^ 172 :=
      Nat.mul_lt_mul_of_pos_left h512_s (by positivity)
    have hpow : 2 ^ 14 * 2 ^ 172 = 2 ^ 186 := by decide
    have h384_2 := h384.2
    omega

/-- **Headline Corollary 2A — NIST `P-256` vs. Bitcoin `secp256k1` Cheon Smoothness Contrast:**
1. Against `2^30`-smooth divisors of `n - 1`, `P-256` suffers a `125.05`-bit smooth cliff
   (`< 2^66` bits, `< 2^87` `d`-SDH) whereas `secp256k1`'s entire `2^30`-smooth part stays
   strictly above `2^115` (`> 2^49×` higher!).
2. Honest unrestricted note: once 57-bit and 68-bit prime factors of `secp256k1.n - 1` are also
   included, BOTH `P-256` and `secp256k1` drop below `2^66` (`cheonCost`) and `2^87` (`cheonSDHCost`). -/
theorem p256_cheon_cliff_vs_secp256k1 :
    (2 ^ 125 < d_p256_smooth30 ∧
      cheonCost specP256.n d_p256_smooth30 < 2 ^ 66 ∧
      cheonSDHCost specP256.n d_p256_sdh < 2 ^ 87 ∧
      2 ^ 49 * cheonCost specP256.n d_p256_smooth30 <
        cheonCost specSecp256k1.n d_secp256k1_smooth30) ∧
    (cheonCost specSecp256k1.n d_secp256k1_full_nm1 < 2 ^ 66 ∧
      cheonSDHCost specSecp256k1.n d_secp256k1_full_sdh < 2 ^ 87) := by
  have hp256 := p256_cheon_nm1_cliff
  have hs256 := secp256k1_full_factorization_cheon_cliff
  have hmul : 2 ^ 49 * cheonCost specP256.n d_p256_smooth30 < 2 ^ 49 * 2 ^ 66 :=
    Nat.mul_lt_mul_of_pos_left hp256.2.2.1 (by positivity)
  have hpow : 2 ^ 49 * 2 ^ 66 = 2 ^ 115 := by decide
  have h115 := hs256.1.2
  exact ⟨⟨hp256.1, hp256.2.2.1, hp256.2.2.2.2.2.1, by omega⟩,
    ⟨hs256.2.1.2.1, hs256.2.2.1.2.1⟩⟩

/-- **Headline Corollary 2B — NIST `P-256` Quadratic Twist Beats Bitcoin `secp256k1` by `> 10` Bits:**
`E₃(P-256) = 34905 · P₂₄₁` (`120.45` bits) beats `E₃(secp256k1) = 114286177161 · P₂₂₀`
(`109.63` bits) by strictly more than `2^21×` in prime subgroup order and strictly more than
`2^10×` (`> 10` bits) in Pollard-rho work! -/
theorem p256_quadratic_twist_beats_secp256k1 :
    specP256.quadTwistOrder = 34905 * qTwP256 ∧
    specSecp256k1.quadTwistOrder = 114286177161 * qTwSecp256k1 ∧
    2 ^ 21 * qTwSecp256k1 < qTwP256 ∧
    2 ^ 10 * Nat.sqrt qTwSecp256k1 < Nat.sqrt qTwP256 :=
  ⟨p256_quad_twist_exact.1,
   all_six_quad_twist_cofactors.1.1,
   by decide,
   pow_mul_sqrt_lt_sqrt_of_bounds (k := 10) (r := 110)
     (by decide : qTwSecp256k1 < (2 ^ 110) ^ 2)
     (by decide : (2 ^ (10 + 110)) ^ 2 ≤ qTwP256)⟩

/-- **Headline Corollary 2C — Symmetry-Group Accounting (`P-256` `σ = 2` vs. `secp256k1` `σ = 6`):**
NIST `P-256` has non-special `j`-invariant (`j ≠ 0, 1728`, negation-only `σ = 2` discount `√2`)
whereas Bitcoin `secp256k1` has `j = 0` GLV symmetry (`σ = 6` discount `√6`), separating their
symmetry-reduced Pollard-rho bounds cleanly across `2^127`:
`Nat.sqrt (specSecp256k1.n / 6) < 2^127 ≤ Nat.sqrt (specP256.n / 2)`. -/
theorem p256_vs_secp256k1_symmetry_accounting :
    SymmetryAccounting specP256 2 ∧
    SymmetryAccounting specSecp256k1 6 ∧
    6 * (Nat.sqrt (specSecp256k1.n / 6)) ^ 2 ≤ specSecp256k1.n ∧
    2 * (Nat.sqrt (specP256.n / 2)) ^ 2 ≤ specP256.n ∧
    Nat.sqrt (specSecp256k1.n / 6) < Nat.sqrt (specP256.n / 2) := by
  have h6 : 6 * (Nat.sqrt (specSecp256k1.n / 6)) ^ 2 ≤ specSecp256k1.n := by
    have hsq := Nat.sqrt_le (specSecp256k1.n / 6)
    have hdiv := Nat.mul_div_le specSecp256k1.n 6
    calc 6 * (Nat.sqrt (specSecp256k1.n / 6)) ^ 2
        = 6 * (Nat.sqrt (specSecp256k1.n / 6) * Nat.sqrt (specSecp256k1.n / 6)) := by rw [sq]
      _ ≤ 6 * (specSecp256k1.n / 6) := Nat.mul_le_mul_left 6 hsq
      _ ≤ specSecp256k1.n := hdiv
  have h2 : 2 * (Nat.sqrt (specP256.n / 2)) ^ 2 ≤ specP256.n := by
    have hsq := Nat.sqrt_le (specP256.n / 2)
    have hdiv := Nat.mul_div_le specP256.n 2
    calc 2 * (Nat.sqrt (specP256.n / 2)) ^ 2
        = 2 * (Nat.sqrt (specP256.n / 2) * Nat.sqrt (specP256.n / 2)) := by rw [sq]
      _ ≤ 2 * (specP256.n / 2) := Nat.mul_le_mul_left 2 hsq
      _ ≤ specP256.n := hdiv
  have hlt : Nat.sqrt (specSecp256k1.n / 6) < Nat.sqrt (specP256.n / 2) := by
    have h1 : Nat.sqrt (specSecp256k1.n / 6) < 2 ^ 127 :=
      sqrt_lt_of_lt_sq (by decide : specSecp256k1.n / 6 < (2 ^ 127) ^ 2)
    have h2' : 2 ^ 127 ≤ Nat.sqrt (specP256.n / 2) :=
      le_sqrt_of_sq_le (by decide : (2 ^ 127) ^ 2 ≤ specP256.n / 2)
    exact lt_of_lt_of_le h1 h2'
  exact ⟨p256_core_shields.2.2.2.2.2, secp256k1_core_shields.2.2.2.2, h6, h2, hlt⟩

/-- **Headline Corollary 3 — Unconditional `SmartSafe ∧ MOVSafe 100` Across ALL 8 Real Curves!**
Simultaneously certifies — with **zero** unproved primality assumptions — that EVERY ONE of the
8 curves in `allEightAuditedCurves` (`secp256k1`, NIST `P-256`, `callebtc/secp384k1`,
`Roasbeef Main`, `Roasbeef Lean-Certified`, `Roasbeef Smallest-c`, `Roasbeef Twist-Opt b=11`,
and `Roasbeef/secp512k1`):
1. Passes `SmartSafe C` (`n ≠ p ∧ Nat.Coprime p n`),
2. Passes `MOVSafe C.p C.n 100` (`∀ 1 ≤ k ≤ 100, p^k % n ≠ 1`),
3. Has multiplicative embedding degree strictly exceeding `100` (`100 < orderOf (p : ZMod n)`), AND
4. Splits every `ℤ/p^rℤ` Hensel-tower extension `0 → ZMod (p^r) → E → ZMod n → 0` via
   `RhoFloor.PadicTwoClockFloor` (`Ext¹ = 0`, zero Smart formal-group collapse)! -/
theorem all_eight_curves_smart_and_mov100_safe :
    ∀ C ∈ allEightAuditedCurves,
      SmartSafe C ∧
      MOVSafe C.p C.n 100 ∧
      100 < orderOf (C.p : ZMod C.n) ∧
      (∀ (r : ℕ) (E : Type) [AddCommGroup E] (ext : AbelianExt (ZMod (C.p ^ r)) E (ZMod C.n)),
        ext.Splits ∧ Nonempty (E ≃+ ZMod (C.p ^ r) × ZMod C.n)) := by
  intro C hC
  have helper : ∀ (C : ShortWeierstrassCurveSpec),
      1 < C.n → SmartSafe C → MOVSafe C.p C.n 100 →
      SmartSafe C ∧ MOVSafe C.p C.n 100 ∧ 100 < orderOf (C.p : ZMod C.n) ∧
      (∀ (r : ℕ) (E : Type) [AddCommGroup E] (ext : AbelianExt (ZMod (C.p ^ r)) E (ZMod C.n)),
        ext.Splits ∧ Nonempty (E ≃+ ZMod (C.p ^ r) × ZMod C.n)) := by
    intro C hn1 hsmart hmov
    refine ⟨hsmart, hmov, movSafe_implies_orderOf_gt hn1 hsmart.2 hmov, fun r E _ ext => ?_⟩
    have ht := hsmart.padic_tower_splits r ext
    exact ⟨ht.1, ht.2.1⟩
  simp only [allEightAuditedCurves, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))
  · exact helper _ (by decide) ⟨by decide, by decide⟩ (movSafe_of_movCheckUpTo (by decide))

/-- **Unified 8-Curve Master Scorecard Corollary:**
Bundles every flagship machine-checked result across all 8 audited curves into one theorem:
1. Unconditional `SmartSafe ∧ MOVSafe 100` (`100 < orderOf`) across all 8 curves,
2. Unconditional primality of both 256-bit curves (`secp256k1` and NIST `P-256`) and `j ≠ 0, 1728`
   on `P-256`,
3. `P-256` vs. `secp256k1` trade-off (`> 2^49×` smooth Cheon contrast vs. `> 2^10×` quadratic-twist
   advantage for `P-256`),
4. `callebtc/secp384k1` Cheon cliff (`< 2^130`) and `Roasbeef Lean-Certified` `E₁` cliff (`< 2^121`),
5. `Roasbeef/secp512k1` `206.85`-bit Cheon cliff (`< 2^153` 3-element, `< 2^172` `d`-SDH), AND
6. `Roasbeef Twist-Optimal b = 11` beating 512-bit `Roasbeef/secp512k1` under Cheon by `> 2^33×`! -/
theorem eight_curve_master_scorecard (hq373 : Nat.Prime q373_twistOpt) :
    (∀ C ∈ allEightAuditedCurves, SmartSafe C ∧ MOVSafe C.p C.n 100 ∧ 100 < orderOf (C.p : ZMod C.n)) ∧
    (Nat.Prime specSecp256k1.p ∧ Nat.Prime specSecp256k1.n ∧
      Nat.Prime specP256.p ∧ Nat.Prime specP256.n) ∧
    (2 ^ 49 * cheonCost specP256.n d_p256_smooth30 <
        cheonCost specSecp256k1.n d_secp256k1_smooth30 ∧
      2 ^ 10 * Nat.sqrt qTwSecp256k1 < Nat.sqrt qTwP256) ∧
    (cheonCost specCallebtc384k1.n d_calle_nm1 < 2 ^ 130 ∧
      Nat.sqrt (q_lean_E1 / 1000000) < 2 ^ 121) ∧
    (cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 < 2 ^ 153 ∧
      cheonSDHCost roasbeefSecp512k1.n d_secp512k1_sdh < 2 ^ 172) ∧
    (∀ d : ℕ, d ∣ (roasbeefTwistOptB11.n - 1) →
      2 ^ 33 * cheonCost roasbeefSecp512k1.n d_secp512k1_nm1 <
        cheonCost roasbeefTwistOptB11.n d) :=
  ⟨fun C hC =>
      let h := all_eight_curves_smart_and_mov100_safe C hC
      ⟨h.1, h.2.1, h.2.2.1⟩,
   ⟨Secp256k1.p_prime, Secp256k1.n_prime, p256_p_prime, p256_n_prime⟩,
   ⟨p256_cheon_cliff_vs_secp256k1.1.2.2.2, p256_quadratic_twist_beats_secp256k1.2.2.2⟩,
   ⟨callebtc_cheon_nm1_cliff.2.2.2.1, roasbeefLeanCert_sextic_twist_E1_cliff.2.2.2.2.2⟩,
   ⟨roasbeefSecp512k1_cheon_nm1_cliff.2.2.2.1,
    roasbeefSecp512k1_cheon_nm1_cliff.2.2.2.2.2.2.1⟩,
   fun _ hdvd => (roasbeef_twistOpt384_beats_secp512k1_cheon hq373 hdvd).1⟩

end RhoFloor.NoAlgebraicShortcutFloor
