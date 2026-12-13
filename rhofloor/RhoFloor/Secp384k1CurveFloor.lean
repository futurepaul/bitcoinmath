module

public import RhoFloor.HasseProof
public import RhoFloor.AIGenericFloor
public import RhoFloor.GLVGenericVise
public import Mathlib.Tactic.NormNum

/-!
# Generic `j = 0` Curve Floor, Hasse-Certified `n < p` Group Orders, and the `secp256k1 → secp384k1` Audit

This module formalizes four pillars comparing Bitcoin's 256-bit `secp256k1` against all five
384-bit `secp384k1` candidates (`callebtc/secp384k1`, `Roasbeef Main`, `Roasbeef Smallest-c`,
`Roasbeef Twist-Optimal b=11`, and `Roasbeef Lean-Certified`):

1. **Section 1 — Generic `J0CurveParams` / `PrimeOrderJ0Curve` Framework & Hasse `n < p` Closure:**
   * `hasse_forces_group_order_of_hasse_bound` and `hasse_forces_prime_group_order_even_when_n_lt_p`:
     wired directly into `RhoFloor.HasseProof.hasse_bound_j0`, proving that for every `j = 0` curve
     `y² = x³ + b` (`b ≠ 0`) over any prime field `𝔽_p` (`p ≡ 1 (mod 3)`), any divisor
     `n ∣ #E(𝔽_p)` satisfying `p + 1 + 2√p < 2n` forces `#E(𝔽_p) = n` — even when `n < p`!
   * `hasse_forces_cofactor_one_of_point`: given a concrete nonzero point `G ∈ E(𝔽_p)` with
     `n • G = 0` (`n` prime) and `p + 1 + 2√p < 2n`, proves unconditionally `addOrderOf G = n`,
     `(AddSubgroup.zmultiples G).index = 1` (cofactor `h = 1`), `#E(𝔽_p) = n`, and
     `AddSubgroup.zmultiples G = ⊤`. This closes the `n < p` Hasse bottleneck that forced
     `Roasbeef Lean-Certified` onto an `n > p` curve with large twist cofactors.
   * `j0_six_twist_orders_from_cm`: given `4p = t² + 3s²` (`t = p + 1 - n`), derives all six
     `j = 0` twist orders (`E₀, E₃, E₁, E₅, E₂, E₄`), proves `E₀ + E₃ = 2(p + 1)`, the exact
     6-twist sum `E₀ + E₁ + E₂ + E₃ + E₄ + E₅ = 6(p + 1)`, Hasse's bound on all six twists, and
     the formal twist-cofactor floor `3 ∣ E₃` whenever `p ≡ 7 (mod 12)` and `E₀ ≡ 1 (mod 3)` (or
     automatically whenever `3 ∤ E₀`), proving `h₃ = 3` is the theoretical quadratic-twist minimum.

2. **Section 2 — Kernel-Checked Parameters, CM Norms, Quadratic Twists & GLV Equations:**
   * Exact `(p, b, n, t, s)` parameters for all 6 audited curves (`secp256k1`, `callebtc384k1`,
     `roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefTwistOptB11`, `roasbeefLeanCert384k1`).
   * Kernel-verified `p % 12 = 7`, `n ≠ p` (non-anomalous), `p + 1 + 2√p < 2n`, exact CM norm
     `4p = t² + 3s²`, exact quadratic-twist cofactor identities (`114286177161`, `3`, `3`, `9`,
     `3`, `160329 = 3 * 13 * 4111`), and exact GLV cube-root equations (`β³ ≡ 1 (mod p)`, `β ≢ 1`,
     `λ² + λ + 1 ≡ 0 (mod n)`) in both `ℕ` and `ZMod`.
   * Unconditional `PrimeOrderJ0Curve` instance for `secp256k1`, and parametric constructors for
     all five 384-bit curves carrying only 384-bit primality of `p` and `n` as explicit inputs.

3. **Section 3 — Machine-Checked Cheon & Sextic-Twist Weakness Certificates:**
   * General Cheon complexity functions `cheonCost n d := √(n / d) + √d` and
     `cheonSDHCost n d := √(n / d) + d`, with universal AM-GM floors `16m < (cheonCost m d + 2)^4`
     (`Ω(m^(1/4))`) and `27m < 4(cheonSDHCost m d + 1)^3` (`Ω(m^(1/3))`), plus fast square-bound
     upper-certificate lemmas.
   * `callebtc_cheon_nm1_cliff`: machine-checks the `> 2^125` divisor of `n - 1` dropping
     `callebtc/secp384k1` strictly below `2^130` for both `cheonCost` and `cheonSDHCost`.
   * `callebtc_cheon_np1_cliff`: machine-checks the `> 2^104` divisor of `n + 1` dropping
     `callebtc/secp384k1` strictly below `2^140`.
   * `callebtc_sextic_twist_E1_smooth`: machine-checks the `> 2^105` smooth cofactor of `E₁`
     leaving quotient `< 2^279` (Pollard-rho `< 2^140`).
   * `roasbeefLeanCert_sextic_twist_E1_cliff`: machine-checks the `> 2^123` smooth cofactor of
     `E₁` leaving quotient `< 2^261` (Pollard-rho `< 2^131`, and `< 2^121` once any prime factor
     `> 10^6` divides the composite remainder).
   * `roasbeefTwistOptB11_nm1_exact` & `roasbeefTwistOptB11_cheon_nm1_floor`: machine-checks
     `n - 1 = 16 * 3 * 49 * q373` (`2^372 < q373`) and proves that assuming `Nat.Prime q373`,
     EVERY divisor `d ∣ (n - 1)` satisfies `2^186 < cheonCost n d` (at most a `-6`-bit drop).

4. **Section 4 — Quantitative `secp256k1 → secp384k1` Security Floor Separation & Generic Wiring:**
   * For every 384-bit candidate: `2^127 * secp256k1.n < c384.n`,
     `2^63 * √secp256k1.n < √c384.n`, and exact quadratic-twist upgrades over `secp256k1`
     (`2^81 * (E3_256 / 114286177161) < E3_384 / 3`, sharp `2^163 * ...` order jump, and
     `2^81 * √(E3_256 / 114286177161) < √(E3_384 / 3)` Pollard-rho jump for `h₃ = 3` curves).
   * Direct instantiation of `VCVio` Shoup–Maurer GGM (`2^191 < q`), `VCVio` Pointcheval–Stern
     Schnorr EUF-CMA, `RhoFloor.GLVGenericVise` (`2^190 < q`), and `RhoFloor.AIGenericFloor`
     (`S ≤ T ⇒ 2^126 < T`; `S ≤ 2^64 ⇒ 2^157 < T`) for every 384-bit `PrimeOrderJ0Curve`.
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.Secp384k1CurveFloor

open RhoFloor.Secp256k1
open RhoFloor.HasseEdge
open RhoFloor.HasseProof
open RhoFloor.AIGenericFloor
open RhoFloor.GLVGenericVise
open OracleComp OracleSpec GroupModel DiffieHellman
open scoped ENNReal

/-! ## Arithmetic Helpers (Zero Kernel Reduction of `Nat.sqrt`) -/

/-- Square-free upper bound on `Nat.sqrt`: `m < k² → Nat.sqrt m < k`. -/
theorem sqrt_lt_of_lt_sq {m k : ℕ} (h : m < k ^ 2) : Nat.sqrt m < k :=
  Nat.sqrt_lt'.mpr (by simpa [sq] using h)

/-- Square-free lower bound on `Nat.sqrt`: `k² ≤ m → k ≤ Nat.sqrt m`. -/
theorem le_sqrt_of_sq_le {m k : ℕ} (h : k ^ 2 ≤ m) : k ≤ Nat.sqrt m :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

/-- Helper proving `2^k * Nat.sqrt a < Nat.sqrt b` purely from power-of-two square bounds. -/
theorem pow_mul_sqrt_lt_sqrt_of_bounds {a b k r : ℕ}
    (ha : a < (2 ^ r) ^ 2) (hb : (2 ^ (k + r)) ^ 2 ≤ b) :
    2 ^ k * Nat.sqrt a < Nat.sqrt b := by
  have h1 : Nat.sqrt a < 2 ^ r := sqrt_lt_of_lt_sq ha
  have h2 : 2 ^ (k + r) ≤ Nat.sqrt b := le_sqrt_of_sq_le hb
  have h3 : 2 ^ k * Nat.sqrt a < 2 ^ k * 2 ^ r :=
    Nat.mul_lt_mul_of_pos_left h1 (by positivity)
  rw [← pow_add] at h3
  exact lt_of_lt_of_le h3 h2

/-- Helper proving `p + 1 + 2 * Nat.sqrt p < 2 * n` without evaluating `Nat.sqrt p`. -/
theorem hasse_window_of_sq_bound {p n S : ℕ}
    (hp : p < S ^ 2) (hlin : p + 1 + 2 * S ≤ 2 * n) :
    p + 1 + 2 * Nat.sqrt p < 2 * n := by
  have hsqrt : Nat.sqrt p < S := sqrt_lt_of_lt_sq hp
  omega

/-- Cast equality in `ZMod m` from natural remainder equality modulo `m`. -/
theorem zmod_natCast_eq_of_mod_eq {m a b : ℕ} (h : a % m = b % m) :
    (a : ZMod m) = (b : ZMod m) := by
  rw [← ZMod.natCast_mod a m, ← ZMod.natCast_mod b m, h]

/-- Cast disequality in `ZMod m` (`m > 0`) from distinct remainders modulo `m`. -/
theorem zmod_natCast_ne_of_mod_ne {m a b : ℕ} (hm : 0 < m) (h : a % m ≠ b % m) :
    (a : ZMod m) ≠ (b : ZMod m) := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro heq
  apply h
  have hval := congrArg ZMod.val heq
  simpa [ZMod.val_natCast] using hval

/-! ## Section 1: Generic `J0CurveParams` / `PrimeOrderJ0Curve` & Hasse `n < p` Group-Order Closure -/

/-- Algebraic specification of a `j = 0` Weierstrass curve `y² = x³ + b` over `𝔽_p`
with claimed group order `n`, signed Frobenius trace `t = p + 1 - n`, and CM norm witness `s`
satisfying `4p = t² + 3s²`. -/
structure J0CurveParams where
  p : ℕ
  b : ℕ
  n : ℕ
  t : ℤ
  s : ℤ
  deriving DecidableEq, Repr

namespace J0CurveParams

/-- The Mathlib short Weierstrass curve `y² = x³ + b` over `ZMod c.p`. -/
def curve (c : J0CurveParams) : WeierstrassCurve (ZMod c.p) :=
  ⟨0, 0, 0, 0, (c.b : ZMod c.p)⟩

/-- Signed order of twist `E₀` (the curve itself): `p + 1 - t`. -/
def twistE0 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 - c.t

/-- Signed order of the quadratic twist `E₃`: `p + 1 + t`. -/
def twistE3 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 + c.t

/-- Signed order of sextic twist `E₁`: `p + 1 - (t + 3s) / 2`. -/
def twistE1 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 - (c.t + 3 * c.s) / 2

/-- Signed order of sextic twist `E₅`: `p + 1 - (t - 3s) / 2`. -/
def twistE5 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 - (c.t - 3 * c.s) / 2

/-- Signed order of cubic twist `E₂`: `p + 1 + (t + 3s) / 2`. -/
def twistE2 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 + (c.t + 3 * c.s) / 2

/-- Signed order of cubic twist `E₄`: `p + 1 + (t - 3s) / 2`. -/
def twistE4 (c : J0CurveParams) : ℤ := (c.p : ℤ) + 1 + (c.t - 3 * c.s) / 2

/-- Natural-number quadratic twist order `E₃ = 2(p + 1) - n`. -/
def quadTwistOrder (c : J0CurveParams) : ℕ := 2 * (c.p + 1) - c.n

/-- Natural-number sextic twist `E₁` order `twistE1.toNat`. -/
def sexticTwistE1Nat (c : J0CurveParams) : ℕ := c.twistE1.toNat

end J0CurveParams

/-- **General Hasse group-order uniqueness (works even when `n < p`!):**
For ANY prime `p ≥ 5` (in fact any odd prime `p ≥ 3`), ANY elliptic curve `W` over `ZMod p`
satisfying `HasseBound W` (`(#E(𝔽_p) - (p + 1))² ≤ 4p`), and ANY divisor `n ∣ #E(𝔽_p)` inside
the Hasse window `p + 1 + 2 * Nat.sqrt p < 2 * n`, the full group order MUST equal `n`.

Notice why no `n > p` restriction is needed: because `p` is odd, both `p + 1 + 2√p` and `2n` are
even, so `p + 1 + 2√p < 2n` forces `2n ≥ p + 1 + 2(√p + 1)`, whose squared distance from `p + 1`
strictly exceeds `4p`, ruling out every cofactor `k ≥ 2`. -/
theorem hasse_forces_group_order_of_hasse_bound
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (W : WeierstrassCurve (ZMod p)) [Fintype W.toAffine.Point]
    (hHasse : HasseBound W)
    {n : ℕ} (hdvd : n ∣ Fintype.card W.toAffine.Point)
    (hwin : p + 1 + 2 * Nat.sqrt p < 2 * n) :
    Fintype.card W.toAffine.Point = n := by
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hcard_pos : 0 < Fintype.card W.toAffine.Point :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  rcases hdvd with ⟨k, hk⟩
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hk_lt2 : k < 2 := by
    by_contra hge
    have hk2 : 2 ≤ k := by omega
    -- Parity boost: both `p + 1 + 2 * Nat.sqrt p` and `2 * n` are even!
    have hstep : p + 1 + 2 * (Nat.sqrt p + 1) ≤ 2 * n := by omega
    have h2n_le : 2 * n ≤ Fintype.card W.toAffine.Point := by
      rw [hk, mul_comm 2 n]
      exact Nat.mul_le_mul_left n hk2
    have hcard_ge : p + 1 + 2 * (Nat.sqrt p + 1) ≤ Fintype.card W.toAffine.Point :=
      le_trans hstep h2n_le
    have hdiff_ge : (2 * (Nat.sqrt p + 1) : ℤ) ≤
        (Fintype.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1) := by
      omega
    have hsq_ge : (2 * (Nat.sqrt p + 1) : ℤ) ^ 2 ≤
        ((Fintype.card W.toAffine.Point : ℤ) - ((p : ℤ) + 1)) ^ 2 := by
      nlinarith
    have hlt_sqrt : (p : ℤ) < ((Nat.sqrt p + 1 : ℕ) : ℤ) ^ 2 := by
      have hnat : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
      have hnat' : p < (Nat.sqrt p + 1) ^ 2 := by simpa [sq] using hnat
      exact_mod_cast hnat'
    have h4p_lt : 4 * (p : ℤ) < (2 * (Nat.sqrt p + 1) : ℤ) ^ 2 := by
      have hcast : ((Nat.sqrt p + 1 : ℕ) : ℤ) = (Nat.sqrt p : ℤ) + 1 := by push_cast; ring
      rw [hcast] at hlt_sqrt
      nlinarith
    unfold HasseBound at hHasse
    linarith
  have hk1 : k = 1 := by omega
  rw [hk, hk1, mul_one]

/-- **Unconditional Hasse-certified `n < p` group-order theorem for every `j = 0` curve:**
Wired directly into `RhoFloor.HasseProof.hasse_bound_j0` (zero unproved Hasse assumptions!).
For ANY prime `p ≡ 1 (mod 3)`, ANY `j = 0` curve `y² = x³ + b` (`b ≠ 0`), and ANY divisor
`n ∣ #E(𝔽_p)` with `p + 1 + 2 * Nat.sqrt p < 2 * n` (which holds cleanly for all four `n < p`
384-bit curves!), the curve has exact group order `#E(𝔽_p) = n`. -/
theorem hasse_forces_prime_group_order_even_when_n_lt_p
    {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {b : ZMod p} (hb : b ≠ 0)
    (W : WeierstrassCurve (ZMod p))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = b)
    [Fintype W.toAffine.Point]
    {n : ℕ} (hdvd : n ∣ Fintype.card W.toAffine.Point)
    (hwin : p + 1 + 2 * Nat.sqrt p < 2 * n) :
    Fintype.card W.toAffine.Point = n := by
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    rcases (Fact.out : p.Prime).eq_two_or_odd with rfl | hodd
    · omega
    · omega
  have hHasse : HasseBound W :=
    hasse_bound_j0 hp3 W ha₁ ha₂ ha₃ ha₄ (ha₆ ▸ hb)
  exact hasse_forces_group_order_of_hasse_bound hp5 W hHasse hdvd hwin

/-- **Point-level cofactor `h = 1` closure for any `j = 0` curve (`n < p` permitted):**
Given a concrete nonzero point `G` on `y² = x³ + b` (`b ≠ 0`, `p ≡ 1 (mod 3)`) with `n • G = 0`
for prime `n` in the Hasse window `p + 1 + 2√p < 2n`, proves unconditionally:
1. `addOrderOf G = n`,
2. `(AddSubgroup.zmultiples G).index = 1` (cofactor `h = 1`),
3. `Fintype.card W.toAffine.Point = n`,
4. `AddSubgroup.zmultiples G = ⊤`. -/
theorem hasse_forces_cofactor_one_of_point
    {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {b : ZMod p} (hb : b ≠ 0)
    (W : WeierstrassCurve (ZMod p))
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = b)
    [Fintype W.toAffine.Point]
    {n : ℕ} (hn : Nat.Prime n)
    (G : W.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : n • G = 0)
    (hwin : p + 1 + 2 * Nat.sqrt p < 2 * n) :
    addOrderOf G = n ∧
    (AddSubgroup.zmultiples G).index = 1 ∧
    Fintype.card W.toAffine.Point = n ∧
    AddSubgroup.zmultiples G = ⊤ := by
  have hord_dvd : addOrderOf G ∣ n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
  have hord : addOrderOf G = n := by
    rcases hn.eq_one_or_self_of_dvd (addOrderOf G) hord_dvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hdvd_card : n ∣ Fintype.card W.toAffine.Point := by
    rw [← hord]
    exact addOrderOf_dvd_card
  have hcard : Fintype.card W.toAffine.Point = n :=
    hasse_forces_prime_group_order_even_when_n_lt_p hp3 hb W ha₁ ha₂ ha₃ ha₄ ha₆ hdvd_card hwin
  have hlag : (AddSubgroup.zmultiples G).index * Nat.card (AddSubgroup.zmultiples G) =
      Nat.card W.toAffine.Point := AddSubgroup.index_mul_card (AddSubgroup.zmultiples G)
  have hcardH : Nat.card (AddSubgroup.zmultiples G) = n := by
    rw [Nat.card_zmultiples, hord]
  have hcardE : Nat.card W.toAffine.Point = n := by
    rw [Nat.card_eq_fintype_card, hcard]
  rw [hcardH, hcardE] at hlag
  have hidx : (AddSubgroup.zmultiples G).index = 1 := by
    have hn_pos : 0 < n := hn.pos
    nlinarith
  exact ⟨hord, hidx, hcard, AddSubgroup.index_eq_one.mp hidx⟩

/-- **General `j = 0` Six-Twist Norm Package (`4p = t² + 3s²`):**
Given `4p = t² + 3s²` (`t = p + 1 - n`), defines all six `j = 0` twist orders
`(n₀, n₃, n₁, n₅, n₂, n₄)` and proves:
1. Exact divisibility `2 ∣ (t + 3s)` and `2 ∣ (t - 3s)` (integer twist traces),
2. Curve + quadratic twist sum `n₀ + n₃ = 2(p + 1)`,
3. Exact 6-twist average `n₀ + n₁ + n₂ + n₃ + n₄ + n₅ = 6(p + 1)`,
4. Hasse's bound `(n_d - (p + 1))² ≤ 4p` on every one of the 6 twists,
5. Whenever `p % 12 = 7` and `n₀ % 3 = 1`: `3 ∣ n₃` (proving `h₃ = 3` is the theoretical
   minimum quadratic-twist cofactor), and also `3 ∣ n₁` and `3 ∣ n₅` (sextic twists always
   divisible by `3`). -/
theorem j0_six_twist_orders_from_cm
    (p : ℕ) (t s : ℤ) (hcm : 4 * (p : ℤ) = t ^ 2 + 3 * s ^ 2) :
    let n₀ : ℤ := (p : ℤ) + 1 - t
    let n₃ : ℤ := (p : ℤ) + 1 + t
    let n₁ : ℤ := (p : ℤ) + 1 - (t + 3 * s) / 2
    let n₅ : ℤ := (p : ℤ) + 1 - (t - 3 * s) / 2
    let n₂ : ℤ := (p : ℤ) + 1 + (t + 3 * s) / 2
    let n₄ : ℤ := (p : ℤ) + 1 + (t - 3 * s) / 2
    (2 ∣ t + 3 * s ∧ 2 ∣ t - 3 * s) ∧
    (n₀ + n₃ = 2 * ((p : ℤ) + 1)) ∧
    (n₀ + n₁ + n₂ + n₃ + n₄ + n₅ = 6 * ((p : ℤ) + 1)) ∧
    ((n₀ - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) ∧
     (n₃ - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) ∧
     (n₁ - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) ∧
     (n₅ - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) ∧
     (n₂ - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ) ∧
     (n₄ - ((p : ℤ) + 1)) ^ 2 ≤ 4 * (p : ℤ)) ∧
    (p % 12 = 7 → n₀ % 3 = 1 → (3 : ℤ) ∣ n₃ ∧ (3 : ℤ) ∣ n₁ ∧ (3 : ℤ) ∣ n₅) := by
  dsimp only
  have hparity : (t + 3 * s) % 2 = 0 ∧ (t - 3 * s) % 2 = 0 := by
    have hmod2 : (t ^ 2 + 3 * s ^ 2) % 2 = 0 := by omega
    have ht2 : t ^ 2 % 2 = t % 2 := by
      have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
      rcases hcases with h | h <;> simp [sq, Int.mul_emod, h]
    have hs2 : s ^ 2 % 2 = s % 2 := by
      have hcases : s % 2 = 0 ∨ s % 2 = 1 := by omega
      rcases hcases with h | h <;> simp [sq, Int.mul_emod, h]
    have hsum : (t ^ 2 + 3 * s ^ 2) % 2 = (t % 2 + s % 2) % 2 := by
      rw [Int.add_emod, Int.mul_emod, ht2, hs2]
      omega
    have heq_par : t % 2 = s % 2 := by omega
    omega
  have hdvd_plus : (2 : ℤ) ∣ t + 3 * s := Int.dvd_of_emod_eq_zero hparity.1
  have hdvd_minus : (2 : ℤ) ∣ t - 3 * s := Int.dvd_of_emod_eq_zero hparity.2
  have hmul_plus : 2 * ((t + 3 * s) / 2) = t + 3 * s := Int.mul_ediv_cancel' hdvd_plus
  have hmul_minus : 2 * ((t - 3 * s) / 2) = t - 3 * s := Int.mul_ediv_cancel' hdvd_minus
  refine ⟨⟨hdvd_plus, hdvd_minus⟩, by ring, by ring, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : ((p : ℤ) + 1 - t - ((p : ℤ) + 1)) ^ 2 = t ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg s]
    · have : ((p : ℤ) + 1 + t - ((p : ℤ) + 1)) ^ 2 = t ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg s]
    · have hid : (t + 3 * s) ^ 2 + 3 * (t - s) ^ 2 = 4 * (t ^ 2 + 3 * s ^ 2) := by ring
      have h4 : 4 * (((p : ℤ) + 1 - (t + 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2 = (t + 3 * s) ^ 2 := by
        calc 4 * (((p : ℤ) + 1 - (t + 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2
            = (2 * ((t + 3 * s) / 2)) ^ 2 := by ring
          _ = (t + 3 * s) ^ 2 := by rw [hmul_plus]
      nlinarith [sq_nonneg (t - s)]
    · have hid : (t - 3 * s) ^ 2 + 3 * (t + s) ^ 2 = 4 * (t ^ 2 + 3 * s ^ 2) := by ring
      have h4 : 4 * (((p : ℤ) + 1 - (t - 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2 = (t - 3 * s) ^ 2 := by
        calc 4 * (((p : ℤ) + 1 - (t - 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2
            = (2 * ((t - 3 * s) / 2)) ^ 2 := by ring
          _ = (t - 3 * s) ^ 2 := by rw [hmul_minus]
      nlinarith [sq_nonneg (t + s)]
    · have hid : (t + 3 * s) ^ 2 + 3 * (t - s) ^ 2 = 4 * (t ^ 2 + 3 * s ^ 2) := by ring
      have h4 : 4 * (((p : ℤ) + 1 + (t + 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2 = (t + 3 * s) ^ 2 := by
        calc 4 * (((p : ℤ) + 1 + (t + 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2
            = (2 * ((t + 3 * s) / 2)) ^ 2 := by ring
          _ = (t + 3 * s) ^ 2 := by rw [hmul_plus]
      nlinarith [sq_nonneg (t - s)]
    · have hid : (t - 3 * s) ^ 2 + 3 * (t + s) ^ 2 = 4 * (t ^ 2 + 3 * s ^ 2) := by ring
      have h4 : 4 * (((p : ℤ) + 1 + (t - 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2 = (t - 3 * s) ^ 2 := by
        calc 4 * (((p : ℤ) + 1 + (t - 3 * s) / 2) - ((p : ℤ) + 1)) ^ 2
            = (2 * ((t - 3 * s) / 2)) ^ 2 := by ring
          _ = (t - 3 * s) ^ 2 := by rw [hmul_minus]
      nlinarith [sq_nonneg (t + s)]
  · intro hp12 hn0_mod3
    have hp3 : (p : ℤ) % 3 = 1 := by omega
    have hn3_dvd : (3 : ℤ) ∣ (p : ℤ) + 1 + t := by omega
    have hn1_dvd : (3 : ℤ) ∣ (p : ℤ) + 1 - (t + 3 * s) / 2 := by omega
    have hn5_dvd : (3 : ℤ) ∣ (p : ℤ) + 1 - (t - 3 * s) / 2 := by omega
    exact ⟨hn3_dvd, hn1_dvd, hn5_dvd⟩

/-- **Automatic quadratic-twist divisibility by `3` for every prime-order `j = 0` curve (`n > 3`):**
From `4p = t² + 3s²` and `p ≡ 7 (mod 12)` alone, `n₀ * n₃ = (p - 1)² + 3s² ≡ 0 (mod 3)`, so if
`3 ∤ n₀` (automatic whenever `n₀` is prime `> 3`), then BOTH `n₀ % 3 = 1` AND `3 ∣ n₃` hold! -/
theorem j0_quad_twist_dvd_three_of_not_dvd
    (p : ℕ) (t s : ℤ) (hp12 : p % 12 = 7)
    (hcm : 4 * (p : ℤ) = t ^ 2 + 3 * s ^ 2)
    (hndvd : ¬ (3 : ℤ) ∣ ((p : ℤ) + 1 - t)) :
    ((p : ℤ) + 1 - t) % 3 = 1 ∧ (3 : ℤ) ∣ ((p : ℤ) + 1 + t) := by
  have hp3 : (p : ℤ) % 3 = 1 := by omega
  have ht2 : t ^ 2 % 3 = 1 := by omega
  have ht_mod : t % 3 = 1 ∨ t % 3 = 2 := by
    have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exfalso
      have : t ^ 2 % 3 = 0 := by simp [sq, Int.mul_emod, h0]
      omega
    · exact Or.inl h1
    · exact Or.inr h2
  rcases ht_mod with h1 | h2
  · exact ⟨by omega, by omega⟩
  · exfalso
    apply hndvd
    omega

/-- **Certified prime-order `j = 0` elliptic curve bundle:**
Packages `J0CurveParams` with primality of `p` and `n`, `p ≡ 7 (mod 12)`, nonsingularity
`b % p ≠ 0`, non-anomalousness `n ≠ p`, exact Frobenius trace `t = p + 1 - n`, exact CM norm
`4p = t² + 3s²`, and the Hasse window `p + 1 + 2√p < 2n` (permitting `n < p`). -/
structure PrimeOrderJ0Curve where
  params : J0CurveParams
  p_prime : Nat.Prime params.p
  n_prime : Nat.Prime params.n
  p_mod_12 : params.p % 12 = 7
  b_mod_p_ne_zero : params.b % params.p ≠ 0
  n_ne_p : params.n ≠ params.p
  trace_eq : params.t = (params.p : ℤ) + 1 - (params.n : ℤ)
  cm_norm : 4 * (params.p : ℤ) = params.t ^ 2 + 3 * params.s ^ 2
  hasse_window : params.p + 1 + 2 * Nat.sqrt params.p < 2 * params.n

namespace PrimeOrderJ0Curve

theorem p_mod_3 (C : PrimeOrderJ0Curve) : C.params.p % 3 = 1 := by
  have := C.p_mod_12; omega

theorem p_ge_7 (C : PrimeOrderJ0Curve) : 7 ≤ C.params.p := by
  have := C.p_mod_12; omega

theorem n_gt_3 (C : PrimeOrderJ0Curve) : 3 < C.params.n := by
  have hp7 := C.p_ge_7
  have hwin := C.hasse_window
  omega

theorem b_zmod_ne_zero (C : PrimeOrderJ0Curve) : (C.params.b : ZMod C.params.p) ≠ 0 := by
  intro h0
  have hdvd : C.params.p ∣ C.params.b := (ZMod.natCast_eq_zero_iff C.params.b C.params.p).mp h0
  exact C.b_mod_p_ne_zero (Nat.mod_eq_zero_of_dvd hdvd)

/-- Every `PrimeOrderJ0Curve` unconditionally satisfies Hasse's bound via `HasseProof.hasse_bound_j0`. -/
theorem hasse_bound (C : PrimeOrderJ0Curve) [Fact C.params.p.Prime]
    [Fintype C.params.curve.toAffine.Point] :
    HasseBound C.params.curve :=
  hasse_bound_j0 C.p_mod_3 C.params.curve rfl rfl rfl rfl C.b_zmod_ne_zero

/-- Every `PrimeOrderJ0Curve` forces `#E(𝔽_p) = n` from `n ∣ #E(𝔽_p)`, even when `n < p`. -/
theorem card_eq_n_of_dvd (C : PrimeOrderJ0Curve) [Fact C.params.p.Prime]
    [Fintype C.params.curve.toAffine.Point]
    (hdvd : C.params.n ∣ Fintype.card C.params.curve.toAffine.Point) :
    Fintype.card C.params.curve.toAffine.Point = C.params.n :=
  hasse_forces_prime_group_order_even_when_n_lt_p C.p_mod_3 C.b_zmod_ne_zero
    C.params.curve rfl rfl rfl rfl rfl hdvd C.hasse_window

/-- Any nonzero point `G` of order dividing `n` on a `PrimeOrderJ0Curve` unconditionally generates
the entire curve group with cofactor `h = 1` (`#E(𝔽_p) = n`, `⟨G⟩ = ⊤`), even when `n < p`. -/
theorem cofactor_one_of_point (C : PrimeOrderJ0Curve) [Fact C.params.p.Prime]
    [Fintype C.params.curve.toAffine.Point]
    (G : C.params.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : C.params.n • G = 0) :
    addOrderOf G = C.params.n ∧
    (AddSubgroup.zmultiples G).index = 1 ∧
    Fintype.card C.params.curve.toAffine.Point = C.params.n ∧
    AddSubgroup.zmultiples G = ⊤ :=
  hasse_forces_cofactor_one_of_point C.p_mod_3 C.b_zmod_ne_zero
    C.params.curve rfl rfl rfl rfl rfl C.n_prime G hG_ne hG_ord C.hasse_window

/-- Every point on a `PrimeOrderJ0Curve` is uniquely `x.val • G` for `x : ZMod C.params.n`
(giving a direct bijection `ZMod n ≃ E(𝔽_p)`, even when `n < p`). -/
theorem curve_bijective_zmod (C : PrimeOrderJ0Curve) [Fact C.params.p.Prime]
    [Fintype C.params.curve.toAffine.Point]
    (G : C.params.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : C.params.n • G = 0) :
    Function.Bijective (fun x : ZMod C.params.n => x.val • G) := by
  have hcov := C.cofactor_one_of_point G hG_ne hG_ord
  have hord : addOrderOf G = C.params.n := hcov.1
  have htop : AddSubgroup.zmultiples G = ⊤ := hcov.2.2.2
  have hn_pos : 0 < C.params.n := C.n_prime.pos
  have : NeZero C.params.n := ⟨Nat.ne_of_gt hn_pos⟩
  constructor
  · intro a b hab
    dsimp only at hab
    have hlt_a : a.val < C.params.n := a.val_lt
    have hlt_b : b.val < C.params.n := b.val_lt
    have hval_eq : a.val = b.val := by
      rcases le_total a.val b.val with hle | hle
      · have hsub : (b.val - a.val) • G = 0 := by
          have hadd : (b.val - a.val) • G + a.val • G = b.val • G := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          rw [hab] at hadd
          exact add_right_cancel (hadd.trans (zero_add _).symm)
        have hdvd0 : addOrderOf G ∣ b.val - a.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
        have hdvd : C.params.n ∣ b.val - a.val := by rwa [hord] at hdvd0
        rcases Nat.eq_zero_or_pos (b.val - a.val) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
      · have hsub : (a.val - b.val) • G = 0 := by
          have hadd : (a.val - b.val) • G + b.val • G = a.val • G := by
            rw [← add_nsmul, Nat.sub_add_cancel hle]
          rw [← hab] at hadd
          exact add_right_cancel (hadd.trans (zero_add _).symm)
        have hdvd0 : addOrderOf G ∣ a.val - b.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
        have hdvd : C.params.n ∣ a.val - b.val := by rwa [hord] at hdvd0
        rcases Nat.eq_zero_or_pos (a.val - b.val) with h0 | hpos
        · omega
        · have := Nat.le_of_dvd hpos hdvd; omega
    exact (ZMod.val_injective C.params.n) hval_eq
  · intro P
    have hmem : P ∈ AddSubgroup.zmultiples G := by
      rw [htop]; exact AddSubgroup.mem_top P
    rcases AddSubgroup.mem_zmultiples_iff.mp hmem with ⟨k, rfl⟩
    refine ⟨(k : ZMod C.params.n), ?_⟩
    dsimp only
    have hmod : ((k : ZMod C.params.n).val : ℤ) ≡ k [ZMOD (C.params.n : ℤ)] := by
      have h := ZMod.intCast_zmod_eq_zero_iff_dvd (((k : ZMod C.params.n).val : ℤ) - k) C.params.n
      rw [Int.modEq_iff_dvd, dvd_sub_comm]
      exact h.mp (by simp)
    rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
    have hk : k = ((k : ZMod C.params.n).val : ℤ) + q * (C.params.n : ℤ) := by
      have : (C.params.n : ℤ) * q = q * (C.params.n : ℤ) := mul_comm _ _
      omega
    conv_rhs =>
      rw [hk, add_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hG_ord, zsmul_zero, add_zero]

/-- Every `PrimeOrderJ0Curve` automatically has `n ≡ 1 (mod 3)` and `3 ∣ E₃` (quadratic-twist
cofactor floor `h₃ ≥ 3`), plus `3 ∣ E₁` and `3 ∣ E₅`. -/
theorem twist_cofactor_floor (C : PrimeOrderJ0Curve) :
    C.params.n % 3 = 1 ∧
    (3 : ℤ) ∣ C.params.twistE3 ∧
    (3 : ℤ) ∣ C.params.twistE1 ∧
    (3 : ℤ) ∣ C.params.twistE5 := by
  have hn0_eq : (C.params.p : ℤ) + 1 - C.params.t = (C.params.n : ℤ) := by
    rw [C.trace_eq]; ring
  have hndvd : ¬ (3 : ℤ) ∣ ((C.params.p : ℤ) + 1 - C.params.t) := by
    rw [hn0_eq]
    intro h3
    have h3nat : 3 ∣ C.params.n := Int.ofNat_dvd.mp h3
    rcases C.n_prime.eq_one_or_self_of_dvd 3 h3nat with h1 | h3eq
    · omega
    · have := C.n_gt_3; omega
  have hauto := j0_quad_twist_dvd_three_of_not_dvd C.params.p C.params.t C.params.s
    C.p_mod_12 C.cm_norm hndvd
  have hpkg := j0_six_twist_orders_from_cm C.params.p C.params.t C.params.s C.cm_norm
  have h3s := hpkg.2.2.2.2 C.p_mod_12 hauto.1
  have hn_mod3 : C.params.n % 3 = 1 := by
    have h1 := hauto.1
    rw [hn0_eq] at h1
    omega
  exact ⟨hn_mod3, h3s.1, h3s.2.1, h3s.2.2⟩

end PrimeOrderJ0Curve

/-! ## Section 2: Exact Machine-Checked Parameters, CM Norms, Twists & GLV for All 6 Audited Curves -/

/-- 1. Bitcoin's 256-bit `secp256k1` (`p = 2^256 - 2^32 - 977`, `b = 7`). -/
def secp256k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
  t := 0x14551231950b75fc4402da1722fc9baef
  s := 0xe4437ed6010e88286f547fa90abfe4c3

/-- 2. `callebtc/secp384k1` (`p = 2^384 - 25454517`, `b = 10`). -/
def callebtc384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE7B984B
  b := 10
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE86E734718D057D608E6711619496B4993B7DDDC71B3D1467
  t := 0x17918cb8e72fa829f7198ee9e6b694b66c4822238e33e83e5
  s := 0xc7f39dec4ac71177d943d2b00d532c63d045304ad6b77699

/-- 3. `Roasbeef/secp384k1 (Main)` (`p = 2^384 - 225114369`, `b = 7`). -/
def roasbeefMain384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF29506FF
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE267AD6B9071C17330362EA374CBD1D5136432C91592E0C71
  t := 0x1d9852946f8e3e8ccfc9d15c8b342e2aec9bcd36e9966fa8f
  s := 0x706e83756048d046513ee92df4188392689ec0fea9efbffd

/-- 4. `Roasbeef Smallest-c` (`p = 2^384 - 464289`, `b = 7`). -/
def roasbeefSmallC384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF8EA5F
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFB9507B9C95E5C43BDCA695014908513BAC3F5F316D7B5103
  t := 0x46af84636a1a3bc423596afeb6f7aec453c0a0ce927d995d
  s := 0x124c5cf02b7a68b4e856df0c36785a7e11b5cf14f925b20d7

/-- 5. `Roasbeef Twist-Optimal b=11` (`p = 2^384 - 3474933`, `b = 11`). -/
def roasbeefTwistOptB11 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFCAFA0B
  b := 11
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF543C2D2AD7E2C5DBDE01406EB73896C9BE6B508B0374D0D1
  t := 0xabc3d2d5281d3a2421febf9148c769364194af74fc56293b
  s := 0x11678f60974f58eced6debf09a4f412b7514623f6d47f6df9

/-- 6. `Roasbeef Lean-Certified` (`p = 2^384 - 2^192 - 7036553`, `b = 7`, negative trace `t < 0`). -/
def roasbeefLeanCert384k1 : J0CurveParams where
  p := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF94A177
  b := 7
  n := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF1232A9EB53D369B8824641EC31FA9028AB47EA7B46F762DD
  t := -0x1232a9eb53d369b8824641ec31fa9028ab47ea7b4762c165
  s := 0x1276aa3d77a031d71d59eca08bc8fa8713e6496d3d2042e01

/-- All five 384-bit `secp384k1` candidates audited in this module. -/
def allSecp384k1Candidates : List J0CurveParams :=
  [callebtc384k1, roasbeefMain384k1, roasbeefSmallC384k1, roasbeefTwistOptB11, roasbeefLeanCert384k1]

/-! ### 2A. Closed-form prime expressions & exact bit-for-bit match with `RhoFloor.Secp256k1` -/

theorem secp256k1_matches_repo :
    secp256k1.p = Secp256k1.p ∧ secp256k1.n = Secp256k1.n ∧
    secp256k1.p = 2 ^ 256 - 2 ^ 32 - 977 := by decide

theorem secp384k1_closed_form_primes :
    callebtc384k1.p = 2 ^ 384 - 25454517 ∧
    roasbeefMain384k1.p = 2 ^ 384 - 225114369 ∧
    roasbeefSmallC384k1.p = 2 ^ 384 - 464289 ∧
    roasbeefTwistOptB11.p = 2 ^ 384 - 3474933 ∧
    roasbeefLeanCert384k1.p = 2 ^ 384 - 2 ^ 192 - 7036553 := by decide

/-- Four of the five 384-bit curves (and `secp256k1`) have `n < p`; only `roasbeefLeanCert384k1`
has `p + 1 < n` (negative Frobenius trace `t < 0`). -/
theorem n_vs_p_sign_classification :
    secp256k1.n < secp256k1.p ∧
    callebtc384k1.n < callebtc384k1.p ∧
    roasbeefMain384k1.n < roasbeefMain384k1.p ∧
    roasbeefSmallC384k1.n < roasbeefSmallC384k1.p ∧
    roasbeefTwistOptB11.n < roasbeefTwistOptB11.p ∧
    roasbeefLeanCert384k1.p + 1 < roasbeefLeanCert384k1.n := by decide

/-! ### 2B. Kernel-verified algebraic core (`p % 12 = 7`, `n ≠ p`, Hasse window, `4p = t² + 3s²`) -/

/-- Exact core algebraic certificate for a `J0CurveParams` record. -/
def AlgebraicCoreValid (c : J0CurveParams) : Prop :=
  c.p % 12 = 7 ∧
  c.b % c.p ≠ 0 ∧
  c.n ≠ c.p ∧
  c.t = (c.p : ℤ) + 1 - (c.n : ℤ) ∧
  4 * (c.p : ℤ) = c.t ^ 2 + 3 * c.s ^ 2 ∧
  c.p + 1 + 2 * Nat.sqrt c.p < 2 * c.n

theorem secp256k1_algebraic_core : AlgebraicCoreValid secp256k1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   hasse_window_of_sq_bound (S := 2 ^ 128) (by decide) (by decide)⟩

theorem callebtc384k1_algebraic_core : AlgebraicCoreValid callebtc384k1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   hasse_window_of_sq_bound (S := 2 ^ 192) (by decide) (by decide)⟩

theorem roasbeefMain384k1_algebraic_core : AlgebraicCoreValid roasbeefMain384k1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   hasse_window_of_sq_bound (S := 2 ^ 192) (by decide) (by decide)⟩

theorem roasbeefSmallC384k1_algebraic_core : AlgebraicCoreValid roasbeefSmallC384k1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   hasse_window_of_sq_bound (S := 2 ^ 192) (by decide) (by decide)⟩

theorem roasbeefTwistOptB11_algebraic_core : AlgebraicCoreValid roasbeefTwistOptB11 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   hasse_window_of_sq_bound (S := 2 ^ 192) (by decide) (by decide)⟩

theorem roasbeefLeanCert384k1_algebraic_core : AlgebraicCoreValid roasbeefLeanCert384k1 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   hasse_window_of_sq_bound (S := 2 ^ 192) (by decide) (by decide)⟩

/-- All 6 audited curves simultaneously pass `p % 12 = 7`, `b % p ≠ 0`, `n ≠ p`,
exact `t = p + 1 - n`, exact CM norm `4p = t² + 3s²`, and the Hasse window
`p + 1 + 2√p < 2n` (confirming `hasse_forces_prime_group_order_even_when_n_lt_p` applies
to all four `n < p` 384-bit curves!). -/
theorem all_six_curves_algebraic_core :
    AlgebraicCoreValid secp256k1 ∧
    AlgebraicCoreValid callebtc384k1 ∧
    AlgebraicCoreValid roasbeefMain384k1 ∧
    AlgebraicCoreValid roasbeefSmallC384k1 ∧
    AlgebraicCoreValid roasbeefTwistOptB11 ∧
    AlgebraicCoreValid roasbeefLeanCert384k1 :=
  ⟨secp256k1_algebraic_core, callebtc384k1_algebraic_core, roasbeefMain384k1_algebraic_core,
   roasbeefSmallC384k1_algebraic_core, roasbeefTwistOptB11_algebraic_core,
   roasbeefLeanCert384k1_algebraic_core⟩

/-- Unconditional `PrimeOrderJ0Curve` for Bitcoin's `secp256k1` (discharging both 256-bit
primality certificates from `RhoFloor.Secp256k1`). -/
def secp256k1PrimeCurve : PrimeOrderJ0Curve where
  params := secp256k1
  p_prime := Secp256k1.p_prime
  n_prime := Secp256k1.n_prime
  p_mod_12 := secp256k1_algebraic_core.1
  b_mod_p_ne_zero := secp256k1_algebraic_core.2.1
  n_ne_p := secp256k1_algebraic_core.2.2.1
  trace_eq := secp256k1_algebraic_core.2.2.2.1
  cm_norm := secp256k1_algebraic_core.2.2.2.2.1
  hasse_window := secp256k1_algebraic_core.2.2.2.2.2

/-- Parametric `PrimeOrderJ0Curve` builder from any `AlgebraicCoreValid` curve and primality of
its 384-bit `p` and `n`. -/
def mkPrimeOrderJ0Curve (c : J0CurveParams) (hc : AlgebraicCoreValid c)
    (hp : Nat.Prime c.p) (hn : Nat.Prime c.n) : PrimeOrderJ0Curve where
  params := c
  p_prime := hp
  n_prime := hn
  p_mod_12 := hc.1
  b_mod_p_ne_zero := hc.2.1
  n_ne_p := hc.2.2.1
  trace_eq := hc.2.2.2.1
  cm_norm := hc.2.2.2.2.1
  hasse_window := hc.2.2.2.2.2

def callebtc384k1PrimeCurve (hp : Nat.Prime callebtc384k1.p) (hn : Nat.Prime callebtc384k1.n) :
    PrimeOrderJ0Curve := mkPrimeOrderJ0Curve callebtc384k1 callebtc384k1_algebraic_core hp hn

def roasbeefMain384k1PrimeCurve (hp : Nat.Prime roasbeefMain384k1.p)
    (hn : Nat.Prime roasbeefMain384k1.n) : PrimeOrderJ0Curve :=
  mkPrimeOrderJ0Curve roasbeefMain384k1 roasbeefMain384k1_algebraic_core hp hn

def roasbeefSmallC384k1PrimeCurve (hp : Nat.Prime roasbeefSmallC384k1.p)
    (hn : Nat.Prime roasbeefSmallC384k1.n) : PrimeOrderJ0Curve :=
  mkPrimeOrderJ0Curve roasbeefSmallC384k1 roasbeefSmallC384k1_algebraic_core hp hn

def roasbeefTwistOptB11PrimeCurve (hp : Nat.Prime roasbeefTwistOptB11.p)
    (hn : Nat.Prime roasbeefTwistOptB11.n) : PrimeOrderJ0Curve :=
  mkPrimeOrderJ0Curve roasbeefTwistOptB11 roasbeefTwistOptB11_algebraic_core hp hn

def roasbeefLeanCert384k1PrimeCurve (hp : Nat.Prime roasbeefLeanCert384k1.p)
    (hn : Nat.Prime roasbeefLeanCert384k1.n) : PrimeOrderJ0Curve :=
  mkPrimeOrderJ0Curve roasbeefLeanCert384k1 roasbeefLeanCert384k1_algebraic_core hp hn

/-- **Unified Hasse Closure of the `n < p` Group-Order Bottleneck for All Four `n < p` 384-bit Curves:**
For EVERY `c ∈ [callebtc384k1, roasbeefMain384k1, roasbeefSmallC384k1, roasbeefTwistOptB11]`,
despite `c.n < c.p`, any nonzero point `G` on `y² = x³ + c.b (mod c.p)` with `c.n • G = 0`
unconditionally forces `addOrderOf G = c.n`, cofactor `(AddSubgroup.zmultiples G).index = 1`,
`Fintype.card c.curve.toAffine.Point = c.n`, and `AddSubgroup.zmultiples G = ⊤` via `HasseProof`. -/
theorem all_four_n_lt_p_384k1_hasse_closes
    (c : J0CurveParams)
    (hc : c ∈ ([callebtc384k1, roasbeefMain384k1, roasbeefSmallC384k1, roasbeefTwistOptB11] :
      List J0CurveParams))
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    [hfin : Fintype c.curve.toAffine.Point]
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    c.n < c.p ∧
    addOrderOf G = c.n ∧
    (AddSubgroup.zmultiples G).index = 1 ∧
    Fintype.card c.curve.toAffine.Point = c.n ∧
    AddSubgroup.zmultiples G = ⊤ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨by decide,
      @PrimeOrderJ0Curve.cofactor_one_of_point (callebtc384k1PrimeCurve hp.out hn) hp hfin G hG_ne hG_ord⟩
  · exact ⟨by decide,
      @PrimeOrderJ0Curve.cofactor_one_of_point (roasbeefMain384k1PrimeCurve hp.out hn) hp hfin G hG_ne hG_ord⟩
  · exact ⟨by decide,
      @PrimeOrderJ0Curve.cofactor_one_of_point (roasbeefSmallC384k1PrimeCurve hp.out hn) hp hfin G hG_ne hG_ord⟩
  · exact ⟨by decide,
      @PrimeOrderJ0Curve.cofactor_one_of_point (roasbeefTwistOptB11PrimeCurve hp.out hn) hp hfin G hG_ne hG_ord⟩

/-! ### 2C. Exact Quadratic Twist (`E₃`) Cofactor Identities for All 6 Curves -/

/-- Exact 220-bit prime cofactor quotient of `secp256k1`'s quadratic twist `E₃`. -/
def qTwSecp256k1 : ℕ := 0x99ee564ea5d84f508913936a761b0d5d792a426a7779817ae2f5b67

/-- Exact 383-bit prime cofactor quotient of `callebtc/secp384k1`'s quadratic twist `E₃`. -/
def qTwCallebtc : ℕ :=
  0x555555555555555555555555555555555555555555555555d30843da265380dfd0884f8a23cdc3ccec2b60bda0935ebb

/-- Exact 383-bit prime cofactor quotient of `Roasbeef Main`'s quadratic twist `E₃`. -/
def qTwRoasbeefMain : ℕ :=
  0x555555555555555555555555555555555555555555555555f32c6317a84bf84454345c983bc0f63a433ef124d9540085

/-- Exact 381-bit prime cofactor quotient of `Roasbeef Smallest-c`'s quadratic twist `E₃`. -/
def qTwRoasbeefSmallC : ℕ :=
  0x1c71c71c71c71c71c71c71c71c71c71c71c71c71c71c71c7244c640b0bca06a403ed7daa861b85324231d8fa820d2b15

/-- Exact 383-bit prime cofactor quotient of `Roasbeef Twist-Optimal b=11`'s quadratic twist `E₃`. -/
def qTwRoasbeefTwistOpt : ℕ :=
  0x5555555555555555555555555555555555555555555555558e969b9c62b468b6b5ff95306d97cdbcc086e526feb5b66d

/-- Exact 367-bit prime cofactor quotient of `Roasbeef Lean-Certified`'s quadratic twist `E₃`. -/
def qTwRoasbeefLeanCert : ℕ :=
  0x68a4763a300365d716c3af1c3e8bed3a9f9ac7eb23f74eb62dbdded99c444e070cf83f811a41d1d195a7d5bd3f7b

/-- Exact quadratic-twist (`E₃`) cofactor identities across all 6 audited curves:
* `secp256k1`: cofactor `114286177161 = 3² · 13² · 3319 · 22639 > 2^36`,
* `callebtc`, `roasbeefMain`, `roasbeefTwistOptB11`: optimal cofactor `3`,
* `roasbeefSmallC`: cofactor `9 = 3²`,
* `roasbeefLeanCert`: cofactor `160329 = 3 · 13 · 4111`. -/
theorem all_six_quad_twist_cofactors :
    (secp256k1.quadTwistOrder = 114286177161 * qTwSecp256k1 ∧
      114286177161 = 3 ^ 2 * 13 ^ 2 * 3319 * 22639 ∧ 2 ^ 36 < 114286177161) ∧
    (callebtc384k1.quadTwistOrder = 3 * qTwCallebtc) ∧
    (roasbeefMain384k1.quadTwistOrder = 3 * qTwRoasbeefMain) ∧
    (roasbeefSmallC384k1.quadTwistOrder = 9 * qTwRoasbeefSmallC) ∧
    (roasbeefTwistOptB11.quadTwistOrder = 3 * qTwRoasbeefTwistOpt) ∧
    (roasbeefLeanCert384k1.quadTwistOrder = 160329 * qTwRoasbeefLeanCert ∧
      160329 = 3 * 13 * 4111) := by decide

/-- Agreement between the integer formula `twistE3` and natural `quadTwistOrder` on all 6 curves. -/
theorem all_six_quadTwistOrder_cast :
    (secp256k1.quadTwistOrder : ℤ) = secp256k1.twistE3 ∧
    (callebtc384k1.quadTwistOrder : ℤ) = callebtc384k1.twistE3 ∧
    (roasbeefMain384k1.quadTwistOrder : ℤ) = roasbeefMain384k1.twistE3 ∧
    (roasbeefSmallC384k1.quadTwistOrder : ℤ) = roasbeefSmallC384k1.twistE3 ∧
    (roasbeefTwistOptB11.quadTwistOrder : ℤ) = roasbeefTwistOptB11.twistE3 ∧
    (roasbeefLeanCert384k1.quadTwistOrder : ℤ) = roasbeefLeanCert384k1.twistE3 := by decide

/-! ### 2D. Exact GLV Cube-Root Endomorphism Constants `(β, λ)` and Equations -/

/-- Canonical minimal GLV parameters `(β, λ)` for a `j = 0` curve. -/
structure GLVParams where
  beta : ℕ
  lam : ℕ
  deriving DecidableEq, Repr

/-- Verification predicate for GLV cube roots of unity `β ∈ 𝔽_p` and `λ ∈ 𝔽_n` in both `ℕ`
arithmetic and `ZMod` rings. -/
def GLVCubeRootValid (c : J0CurveParams) (g : GLVParams) : Prop :=
  (g.beta ^ 3 % c.p = 1 ∧ g.beta % c.p ≠ 1 ∧ (g.beta ^ 2 + g.beta + 1) % c.p = 0) ∧
  (g.lam ^ 3 % c.n = 1 ∧ g.lam % c.n ≠ 1 ∧ (g.lam ^ 2 + g.lam + 1) % c.n = 0) ∧
  ((g.beta : ZMod c.p) ^ 3 = 1 ∧ (g.beta : ZMod c.p) ≠ 1 ∧
    (g.beta : ZMod c.p) ^ 2 + (g.beta : ZMod c.p) + 1 = 0) ∧
  ((g.lam : ZMod c.n) ^ 3 = 1 ∧ (g.lam : ZMod c.n) ≠ 1 ∧
    (g.lam : ZMod c.n) ^ 2 + (g.lam : ZMod c.n) + 1 = 0)

private theorem glvCubeRootValid_of_nat (c : J0CurveParams) (g : GLVParams)
    (hp : 0 < c.p) (hn : 0 < c.n)
    (hb3 : g.beta ^ 3 % c.p = 1 % c.p) (hbne : g.beta % c.p ≠ 1 % c.p)
    (hb2 : (g.beta ^ 2 + g.beta + 1) % c.p = 0 % c.p)
    (hl3 : g.lam ^ 3 % c.n = 1 % c.n) (hlne : g.lam % c.n ≠ 1 % c.n)
    (hl2 : (g.lam ^ 2 + g.lam + 1) % c.n = 0 % c.n)
    (hp1 : 1 < c.p) (hn1 : 1 < c.n) :
    GLVCubeRootValid c g := by
  have h1p : 1 % c.p = 1 := Nat.mod_eq_of_lt hp1
  have h1n : 1 % c.n = 1 := Nat.mod_eq_of_lt hn1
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

def glvSecp256k1 : GLVParams where
  beta := 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
  lam  := 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72

def glvCallebtc384k1 : GLVParams where
  beta := 0x2aaa395b09700f3928aa57cab67be97120365c169d5ad0e8e409141ebe7417a3ae2e1ad5600a3b020d19ba6ddf2793d
  lam  := 0x9be8188dad3436d74956f329ad0c944f49b112c6432d62d77f98f61e215654ba19124379e9b489c46438bf2eb0950c9e

def glvRoasbeefMain384k1 : GLVParams where
  beta := 0x7096eccefa2057c85292100cf31e330d82ba2e5a7fa3ed0d44a178f27282f01b4b1ac1a17616e57647a1cf30efa78cfc
  lam  := 0x1ed8c9e3ee45b84875020eea10bab47a8688231ff136628392fcfbfe630b58519d3a4d5bd879c1d4c5c7f45bb95b0608

def glvRoasbeefSmallC384k1 : GLVParams where
  beta := 0x114bc6c1ab890315fab6e837fe1ec8a83f710d4d0a65dfb956f78f76e045481fc8fa88ce1d17ada6c968b2e31433f4e7
  lam  := 0x1b6be8e4d61f4a7aa9344b2feb94c649a703326b78a7d6a79548a9be408d99259c8ad2e47e3db7e2018eedfd8bb9ffc7

def glvRoasbeefTwistOptB11 : GLVParams where
  beta := 0x42345ce2f70902824bab8887bf21a7b56f2b89a3a7db994f769a8fbaea75977c9fcadac3ff86c484ead9d8027a35a0a9
  lam  := 0xa745e34131e1548dc2c3914390f447cb1d1f901587fdb91df95045018fe3193074f796f78e1563e183351a5edff16839

def glvRoasbeefLeanCert384k1 : GLVParams where
  beta := 0x57c807c264e696ee0087738ddc14f8253a4f22b24deb61eac1d86da59a0a6fc9da7ae13ab4c36eb57e5c059ba1c00ceb
  lam  := 0xa56a2897805f1c40bc25eda3035c178cf900b13ecdb3fbc84e2bf09b607256e205eba040c3edf9ad74b2a5ab3db5f3b5

theorem roasbeefMain384k1_glv_valid : GLVCubeRootValid roasbeefMain384k1 glvRoasbeefMain384k1 :=
  glvCubeRootValid_of_nat roasbeefMain384k1 glvRoasbeefMain384k1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem roasbeefSmallC384k1_glv_valid :
    GLVCubeRootValid roasbeefSmallC384k1 glvRoasbeefSmallC384k1 :=
  glvCubeRootValid_of_nat roasbeefSmallC384k1 glvRoasbeefSmallC384k1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem roasbeefTwistOptB11_glv_valid :
    GLVCubeRootValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 :=
  glvCubeRootValid_of_nat roasbeefTwistOptB11 glvRoasbeefTwistOptB11
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem secp256k1_glv_valid : GLVCubeRootValid secp256k1 glvSecp256k1 :=
  glvCubeRootValid_of_nat secp256k1 glvSecp256k1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem callebtc384k1_glv_valid : GLVCubeRootValid callebtc384k1 glvCallebtc384k1 :=
  glvCubeRootValid_of_nat callebtc384k1 glvCallebtc384k1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem roasbeefLeanCert384k1_glv_valid :
    GLVCubeRootValid roasbeefLeanCert384k1 glvRoasbeefLeanCert384k1 :=
  glvCubeRootValid_of_nat roasbeefLeanCert384k1 glvRoasbeefLeanCert384k1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Section 3: Machine-Checked Weakness Certificates (Cheon & Sextic Twists) -/

/-- Cheon auxiliary-input discrete-log complexity bound `⌊√(n / d)⌋ + ⌊√d⌋`. -/
def cheonCost (n d : ℕ) : ℕ := Nat.sqrt (n / d) + Nat.sqrt d

/-- Cheon `d`-SDH complexity bound `⌊√(n / d)⌋ + d` (counting `d` sequential queries). -/
def cheonSDHCost (n d : ℕ) : ℕ := Nat.sqrt (n / d) + d

theorem cheonCost_le_cheonSDHCost (n d : ℕ) : cheonCost n d ≤ cheonSDHCost n d :=
  Nat.add_le_add_left (Nat.sqrt_le_self d) _

/-- **Universal `Ω(m^(1/4))` Cheon auxiliary-input lower bound:**
For EVERY target `m` (such as `n - 1` or `n + 1`) and EVERY divisor `d ∣ m`,
`16 * m < (cheonCost m d + 2)^4` (by AM-GM on `√(m / d) + 1` and `√d + 1`). -/
theorem cheonCost_universal_fourth_root_floor {m d : ℕ} (hdvd : d ∣ m) :
    16 * m < (cheonCost m d + 2) ^ 4 := by
  set a : ℕ := Nat.sqrt (m / d) + 1
  set b : ℕ := Nat.sqrt d + 1
  have ha : m / d < a ^ 2 := by simpa [a, sq] using Nat.lt_succ_sqrt (m / d)
  have hb : d < b ^ 2 := by simpa [b, sq] using Nat.lt_succ_sqrt d
  have hm_eq : (m / d) * d = m := Nat.div_mul_cancel hdvd
  have hprod : m < (a * b) ^ 2 := by
    calc m = (m / d) * d := hm_eq.symm
      _ < a ^ 2 * b ^ 2 := Nat.mul_lt_mul'' ha hb
      _ = (a * b) ^ 2 := by ring
  have hamgm : 4 * (a * b) ≤ (a + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
  have hsq : 16 * (a * b) ^ 2 ≤ (a + b) ^ 4 := by
    calc 16 * (a * b) ^ 2 = (4 * (a * b)) ^ 2 := by ring
      _ ≤ ((a + b) ^ 2) ^ 2 := Nat.pow_le_pow_left hamgm 2
      _ = (a + b) ^ 4 := by ring
  have hsum : a + b = cheonCost m d + 2 := by
    dsimp only [a, b, cheonCost]; omega
  rw [← hsum]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hprod (by decide)) hsq

/-- **Universal `Ω(m^(1/3))` Cheon `d`-SDH lower bound:**
For EVERY target `m` and EVERY positive divisor `d ∣ m`,
`27 * m < 4 * (cheonSDHCost m d + 1)^3` — proving formally that `d ≈ n^(1/3)` is the exact
theoretical worst-case `d`-SDH sweet spot (`2^128` for 384-bit curves!). -/
theorem cheonSDHCost_universal_cube_root_floor {m d : ℕ} (hd : 0 < d) (hdvd : d ∣ m) :
    27 * m < 4 * (cheonSDHCost m d + 1) ^ 3 := by
  set x : ℕ := Nat.sqrt (m / d) + 1
  have hx : m / d < x ^ 2 := by simpa [x, sq] using Nat.lt_succ_sqrt (m / d)
  have hm_eq : (m / d) * d = m := Nat.div_mul_cancel hdvd
  have hprod : m < x ^ 2 * d := by
    calc m = (m / d) * d := hm_eq.symm
      _ < x ^ 2 * d := Nat.mul_lt_mul_of_pos_right hx hd
  have hamgm : 27 * (x ^ 2 * d) ≤ 4 * (x + d) ^ 3 := by
    zify
    have hid : 4 * ((x : ℤ) + (d : ℤ)) ^ 3 - 27 * ((x : ℤ) ^ 2 * (d : ℤ)) =
        (2 * (d : ℤ) - (x : ℤ)) ^ 2 * ((d : ℤ) + 4 * (x : ℤ)) := by ring
    have hnonneg : 0 ≤ (2 * (d : ℤ) - (x : ℤ)) ^ 2 * ((d : ℤ) + 4 * (x : ℤ)) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hsum : x + d = cheonSDHCost m d + 1 := by
    dsimp only [x, cheonSDHCost]; omega
  rw [← hsum]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hprod (by decide)) hamgm

/-- Fast certificate lemma for `cheonSDHCost` (and hence `cheonCost`) upper bounds. -/
theorem cheonSDHCost_lt_of_bounds {n d K1 K2 B : ℕ}
    (hq : n / d < K1 ^ 2) (hd : d < K2) (hsum : K1 + K2 ≤ B) :
    cheonSDHCost n d < B := by
  have h1 : Nat.sqrt (n / d) < K1 := sqrt_lt_of_lt_sq hq
  unfold cheonSDHCost
  omega

/-- Fast certificate lemma for `cheonCost` upper bounds. -/
theorem cheonCost_lt_of_bounds {n d K1 K2 B : ℕ}
    (hq : n / d < K1 ^ 2) (hd : d < K2 ^ 2) (hsum : K1 + K2 ≤ B) :
    cheonCost n d < B := by
  have h1 : Nat.sqrt (n / d) < K1 := sqrt_lt_of_lt_sq hq
  have h2 : Nat.sqrt d < K2 := sqrt_lt_of_lt_sq hd
  unfold cheonCost
  omega

/-- Composite-remainder prime-factor ceiling: if `C` is composite and has no prime divisor `≤ B`,
then every prime divisor `q ∣ C` satisfies `q ≤ C / B` (and hence `Nat.sqrt q ≤ Nat.sqrt (C / B)`). -/
theorem composite_prime_factor_le_div {C B q : ℕ}
    (hcomp : ¬ Nat.Prime C) (hC1 : 1 < C) (hB : 0 < B)
    (hnoSmall : ∀ r : ℕ, Nat.Prime r → r ∣ C → B < r)
    (hq : Nat.Prime q) (hqC : q ∣ C) :
    q ≤ C / B ∧ Nat.sqrt q ≤ Nat.sqrt (C / B) := by
  rcases hqC with ⟨m, hm⟩
  have hm1 : 1 < m := by
    by_contra hle
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · simp at hm; omega
    · rw [mul_one] at hm; exact hcomp (hm ▸ hq)
  obtain ⟨r, hr_prime, hr_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hr_dvd_C : r ∣ C := by
    rw [hm]
    exact dvd_mul_of_dvd_right hr_dvd_m q
  have hBr : B < r := hnoSmall r hr_prime hr_dvd_C
  have hrm : r ≤ m := Nat.le_of_dvd (by omega) hr_dvd_m
  have hBm : B ≤ m := le_trans (le_of_lt hBr) hrm
  have hqB : q * B ≤ C := by
    rw [hm]
    exact Nat.mul_le_mul_left q hBm
  have hle : q ≤ C / B := (Nat.le_div_iff_mul_le hB).mpr hqB
  exact ⟨hle, Nat.sqrt_le_sqrt hle⟩

/-! ### 3A. `callebtc/secp384k1` Cheon `n - 1`, `n + 1`, and Sextic Twist `E₁` Certificates -/

/-- Exact `125.72`-bit smooth divisor of `callebtc384k1.n - 1` (just `2.3` bits from `n^(1/3)`!). -/
def d_calle_nm1 : ℕ :=
  2 * 3 * 5 * 19 * 15013 * 22720843 * 13349669693 * 26979815348047

/-- **Machine-Checked `callebtc/secp384k1` Cheon `n - 1` Cliff (`< 2^130`!):**
Proves unconditionally in Lean's kernel that `d_calle_nm1` exceeds `2^125`, divides
`callebtc384k1.n - 1`, leaves quotient `< 2^259`, and drops BOTH `cheonCost` (`√(n/d) + √d`)
AND `cheonSDHCost` (`√(n/d) + d`) strictly below `2^130` (a `> 62`-bit cliff from `192` bits!). -/
theorem callebtc_cheon_nm1_cliff :
    2 ^ 125 < d_calle_nm1 ∧
    d_calle_nm1 ∣ (callebtc384k1.n - 1) ∧
    callebtc384k1.n / d_calle_nm1 < 2 ^ 259 ∧
    cheonCost callebtc384k1.n d_calle_nm1 < 2 ^ 130 ∧
    cheonSDHCost callebtc384k1.n d_calle_nm1 < 2 ^ 130 := by
  have hsdh : cheonSDHCost callebtc384k1.n d_calle_nm1 < 2 ^ 130 :=
    cheonSDHCost_lt_of_bounds (K1 := 3 * 2 ^ 128) (K2 := 2 ^ 126)
      (by decide) (by decide) (by decide)
  exact ⟨by decide,
         Nat.dvd_of_mod_eq_zero (by decide),
         by decide,
         lt_of_le_of_lt (cheonCost_le_cheonSDHCost _ _) hsdh,
         hsdh⟩

/-- Exact `104.98`-bit smooth divisor of `callebtc384k1.n + 1`. -/
def d_calle_np1 : ℕ :=
  8 * 37 * 59 * 8101 * 138932955727 * 2037571159807

/-- **Machine-Checked `callebtc/secp384k1` Cheon `n + 1` Cliff (`< 2^140`!):**
Proves unconditionally that `d_calle_np1 > 2^104` divides `callebtc384k1.n + 1` and drops BOTH
`cheonCost (n + 1) d_calle_np1` and `cheonSDHCost (n + 1) d_calle_np1` strictly below `2^140`! -/
theorem callebtc_cheon_np1_cliff :
    2 ^ 104 < d_calle_np1 ∧
    d_calle_np1 ∣ (callebtc384k1.n + 1) ∧
    cheonCost (callebtc384k1.n + 1) d_calle_np1 < 2 ^ 140 ∧
    cheonSDHCost (callebtc384k1.n + 1) d_calle_np1 < 2 ^ 140 := by
  have hsdh : cheonSDHCost (callebtc384k1.n + 1) d_calle_np1 < 2 ^ 140 :=
    cheonSDHCost_lt_of_bounds (K1 := 15 * 2 ^ 136) (K2 := 2 ^ 136)
      (by decide) (by decide) (by decide)
  exact ⟨by decide,
         Nat.dvd_of_mod_eq_zero (by decide),
         lt_of_le_of_lt (cheonCost_le_cheonSDHCost _ _) hsdh,
         hsdh⟩

/-- Exact `105.6`-bit smooth cofactor dividing `callebtc/secp384k1`'s sextic twist `E₁`. -/
def cof_calle_E1 : ℕ :=
  4 * 9 * 7 * 6451 * 28447 * 871027 * 5006527 * 308254333

/-- Exact 279-bit prime quotient of `callebtc/secp384k1`'s sextic twist `E₁`. -/
def q_calle_E1 : ℕ :=
  0x53867a9fb548524f78a7f0498ef38913598b6a2d9ecac9f471f8de36ed3debdca11e67

/-- **Machine-Checked `callebtc/secp384k1` Sextic Twist `E₁` Smoothness Certificate:**
Proves `cof_calle_E1 > 2^105` divides `E₁`, leaving exact quotient `q_calle_E1 < 2^279`, so
Pollard-rho on `E₁` is strictly `< 2^140`. -/
theorem callebtc_sextic_twist_E1_smooth :
    2 ^ 105 < cof_calle_E1 ∧
    callebtc384k1.sexticTwistE1Nat = cof_calle_E1 * q_calle_E1 ∧
    cof_calle_E1 ∣ callebtc384k1.sexticTwistE1Nat ∧
    q_calle_E1 < 2 ^ 279 ∧
    Nat.sqrt q_calle_E1 < 2 ^ 140 := by
  have heq : callebtc384k1.sexticTwistE1Nat = cof_calle_E1 * q_calle_E1 := by decide
  exact ⟨by decide, heq, ⟨q_calle_E1, heq⟩, by decide,
         sqrt_lt_of_lt_sq (k := 2 ^ 140) (by decide)⟩

/-! ### 3B. `Roasbeef Lean-Certified` Sextic Twist `E₁` Cliff Certificate -/

/-- Exact `123.4`-bit smooth cofactor dividing `Roasbeef Lean-Certified`'s sextic twist `E₁`. -/
def cof_lean_E1 : ℕ :=
  3 * 49 * 31 * 9949 * 729070087 * 3313092637 * 128027221573

/-- Exact 261-bit composite quotient `C261` of `Roasbeef Lean-Certified`'s sextic twist `E₁`. -/
def q_lean_E1 : ℕ :=
  0x184534cd53191eb53074d715697022370e51bfe824d7641bada488e72c701269d7

/-- **Machine-Checked `Roasbeef Lean-Certified` Sextic Twist `E₁` Weakness Certificate:**
Proves `cof_lean_E1 > 2^123` divides `E₁`, leaving quotient `q_lean_E1 < 2^261`, so even BEFORE
factoring the composite `C261` further, Pollard-rho on `E₁` is strictly `< 2^131` (and `< 2^121`
under `q_lean_E1 / 10^6`, dropping strictly below 256-bit `secp256k1`'s 128-bit curve floor!). -/
theorem roasbeefLeanCert_sextic_twist_E1_cliff :
    2 ^ 123 < cof_lean_E1 ∧
    roasbeefLeanCert384k1.sexticTwistE1Nat = cof_lean_E1 * q_lean_E1 ∧
    cof_lean_E1 ∣ roasbeefLeanCert384k1.sexticTwistE1Nat ∧
    q_lean_E1 < 2 ^ 261 ∧
    Nat.sqrt q_lean_E1 < 2 ^ 131 ∧
    Nat.sqrt (q_lean_E1 / 1000000) < 2 ^ 121 := by
  have heq : roasbeefLeanCert384k1.sexticTwistE1Nat = cof_lean_E1 * q_lean_E1 := by decide
  exact ⟨by decide, heq, ⟨q_lean_E1, heq⟩, by decide,
         sqrt_lt_of_lt_sq (k := 2 ^ 131) (by decide),
         sqrt_lt_of_lt_sq (k := 2 ^ 121) (by decide)⟩

/-! ### 3C. `Roasbeef Twist-Optimal b=11` Clean `n - 1` Factorization & Universal Cheon Floor -/

/-- Exact 373-bit large prime factor of `roasbeefTwistOptB11.n - 1`. -/
def q373_twistOpt : ℕ :=
  0x1bdd2b899406f74ae26501bdd2b899406f74ae26501bdd2b76e1fa779a1c2a6f01863b42097e5296d44a5fd7671fdf

/-- **Machine-Checked `Roasbeef Twist-Optimal b=11` Exact `n - 1` Factorization Identity:**
Proves `roasbeefTwistOptB11.n - 1 = 16 * 3 * 49 * q373_twistOpt`, with smooth cofactor
`16 * 3 * 49 = 2352 < 2^12` and `2^372 < q373_twistOpt`. -/
theorem roasbeefTwistOptB11_nm1_exact :
    roasbeefTwistOptB11.n - 1 = 16 * 3 * 49 * q373_twistOpt ∧
    16 * 3 * 49 = 2352 ∧
    2352 < 2 ^ 12 ∧
    2 ^ 372 < q373_twistOpt := by decide

/-- **Universal Cheon Immunity Floor for `Roasbeef Twist-Optimal b=11` on `n - 1`:**
Assuming `Nat.Prime q373_twistOpt`, EVERY divisor `d ∣ (roasbeefTwistOptB11.n - 1)` satisfies
`2^186 < cheonCost roasbeefTwistOptB11.n d` (and hence `2^186 < cheonSDHCost ...`), proving at
most a `-6`-bit Cheon drop across all divisors of `n - 1` (compared to `callebtc`'s `-62.86`-bit
cliff below `2^130`!). -/
theorem roasbeefTwistOptB11_cheon_nm1_floor
    (hq : Nat.Prime q373_twistOpt)
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
    2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d := by
  have hfac : roasbeefTwistOptB11.n - 1 = 2352 * q373_twistOpt := by decide
  have hn_pos : 0 < roasbeefTwistOptB11.n - 1 := by decide
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
  have hd_le_nm1 : d ≤ roasbeefTwistOptB11.n - 1 := Nat.le_of_dvd hn_pos hdvd
  have hdiv_ge_1 : 1 ≤ roasbeefTwistOptB11.n / d :=
    Nat.div_pos (by omega) hd_pos
  have hsqrt_div_ge_1 : 1 ≤ Nat.sqrt (roasbeefTwistOptB11.n / d) :=
    le_sqrt_of_sq_le (by simpa using hdiv_ge_1)
  have hsqrt_d_ge_1 : 1 ≤ Nat.sqrt d :=
    le_sqrt_of_sq_le (by omega)
  have hq372 : (2 ^ 186) ^ 2 ≤ q373_twistOpt := by decide
  have hcost : 2 ^ 186 < cheonCost roasbeefTwistOptB11.n d := by
    by_cases hqd : q373_twistOpt ∣ d
    · have hq_le_d : q373_twistOpt ≤ d := Nat.le_of_dvd hd_pos hqd
      have hsqrt_d : 2 ^ 186 ≤ Nat.sqrt d := le_sqrt_of_sq_le (le_trans hq372 hq_le_d)
      unfold cheonCost
      omega
    · have hcop : Nat.Coprime d q373_twistOpt := (hq.coprime_iff_not_dvd.mpr hqd).symm
      rw [hfac] at hdvd
      have hd_dvd_2352 : d ∣ 2352 := hcop.dvd_of_dvd_mul_right hdvd
      have hd_le_2352 : d ≤ 2352 := Nat.le_of_dvd (by decide) hd_dvd_2352
      have hmul_le : q373_twistOpt * d ≤ roasbeefTwistOptB11.n := by
        calc q373_twistOpt * d
            ≤ q373_twistOpt * 2352 := Nat.mul_le_mul_left q373_twistOpt hd_le_2352
          _ = 2352 * q373_twistOpt := mul_comm _ _
          _ = roasbeefTwistOptB11.n - 1 := hfac.symm
          _ ≤ roasbeefTwistOptB11.n := Nat.sub_le _ 1
      have hq_le_div : q373_twistOpt ≤ roasbeefTwistOptB11.n / d :=
        (Nat.le_div_iff_mul_le hd_pos).mpr hmul_le
      have hsqrt_div : 2 ^ 186 ≤ Nat.sqrt (roasbeefTwistOptB11.n / d) :=
        le_sqrt_of_sq_le (le_trans hq372 hq_le_div)
      unfold cheonCost
      omega
  exact ⟨hcost, lt_of_lt_of_le hcost (cheonCost_le_cheonSDHCost _ _)⟩

/-- **Machine-Checked `> 2^56×` Cheon Separation (`Roasbeef Twist-Optimal b=11` vs `callebtc`):**
Assuming `Nat.Prime q373_twistOpt`, EVERY divisor `d ∣ (roasbeefTwistOptB11.n - 1)` has strictly
more than `2^56×` higher Cheon cost than `callebtc/secp384k1`'s witnessed divisor `d_calle_nm1`! -/
theorem callebtc_vs_roasbeefTwistOptB11_cheon_separation
    (hq : Nat.Prime q373_twistOpt)
    {d : ℕ} (hdvd : d ∣ roasbeefTwistOptB11.n - 1) :
    2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d := by
  have hcalle : cheonCost callebtc384k1.n d_calle_nm1 < 2 ^ 130 := callebtc_cheon_nm1_cliff.2.2.2.1
  have htwist : 2 ^ 186 < cheonCost roasbeefTwistOptB11.n d :=
    (roasbeefTwistOptB11_cheon_nm1_floor hq hdvd).1
  have hmul : 2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < 2 ^ 56 * 2 ^ 130 :=
    Nat.mul_lt_mul_of_pos_left hcalle (by positivity)
  have hpow : 2 ^ 56 * 2 ^ 130 = 2 ^ 186 := by decide
  omega

/-! ## Section 4: `secp256k1 → secp384k1` Floor Separation Scorecard & Generic Security Wiring -/

/-- Every 384-bit candidate has group order `> 2^383`. -/
theorem all_secp384k1_n_gt_2pow383 :
    ∀ c384 ∈ allSecp384k1Candidates, 2 ^ 383 < c384.n := by
  intro c384 hc
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Group-Order Soundness Jump (`+128`-bit Fiat–Shamir / Schnorr / DLEQ / Pedersen / `ST²`):**
For every 384-bit candidate `c384 ∈ allSecp384k1Candidates`, `2^127 * secp256k1.n < c384.n`. -/
theorem secp384k1_group_order_gain_ge_2_pow_127 :
    ∀ c384 ∈ allSecp384k1Candidates, 2 ^ 127 * secp256k1.n < c384.n := by
  intro c384 hc
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Pollard-Rho / Generic-Group Security Jump (`+64`-bit square-root barrier):**
For every 384-bit candidate `c384 ∈ allSecp384k1Candidates`,
`2^63 * Nat.sqrt secp256k1.n < Nat.sqrt c384.n`. -/
theorem secp384k1_pollard_rho_gain_ge_2_pow_63 :
    ∀ c384 ∈ allSecp384k1Candidates, 2 ^ 63 * Nat.sqrt secp256k1.n < Nat.sqrt c384.n := by
  have h256 : secp256k1.n < (2 ^ 128) ^ 2 := by decide
  intro c384 hc
  have h384 : (2 ^ (63 + 128)) ^ 2 ≤ c384.n := by
    have hgt := all_secp384k1_n_gt_2pow383 c384 hc
    have hpow : (2 ^ (63 + 128)) ^ 2 ≤ 2 ^ 383 := by decide
    exact le_trans hpow (le_of_lt hgt)
  exact pow_mul_sqrt_lt_sqrt_of_bounds h256 h384

/-- **Quadratic-Twist Upgrade over `secp256k1` (`h₃ = 3` curves):**
For `roasbeefMain384k1`, `roasbeefTwistOptB11`, and `callebtc384k1`:
1. `2^81 * (E3_256 / 114286177161) < E3_384 / 3`,
2. Sharp group-order jump `2^163 * (E3_256 / 114286177161) < E3_384 / 3` (`+163` bits!),
3. Exact Pollard-rho jump `2^81 * Nat.sqrt (E3_256 / 114286177161) < Nat.sqrt (E3_384 / 3)`
   (`+81.58`-bit quadratic-twist upgrade over `secp256k1`'s `114,286,177,161`-cofactor twist!). -/
theorem secp384k1_quad_twist_upgrade_over_secp256k1 :
    ∀ c384 ∈ ([roasbeefMain384k1, roasbeefTwistOptB11, callebtc384k1] : List J0CurveParams),
      2 ^ 81 * (secp256k1.quadTwistOrder / 114286177161) < c384.quadTwistOrder / 3 ∧
      2 ^ 163 * (secp256k1.quadTwistOrder / 114286177161) < c384.quadTwistOrder / 3 ∧
      2 ^ 81 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
        Nat.sqrt (c384.quadTwistOrder / 3) := by
  have h256 : secp256k1.quadTwistOrder / 114286177161 < (2 ^ 110) ^ 2 := by decide
  intro c384 hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨by decide, by decide,
      pow_mul_sqrt_lt_sqrt_of_bounds h256 (by decide : (2 ^ (81 + 110)) ^ 2 ≤ _)⟩
  · exact ⟨by decide, by decide,
      pow_mul_sqrt_lt_sqrt_of_bounds h256 (by decide : (2 ^ (81 + 110)) ^ 2 ≤ _)⟩
  · exact ⟨by decide, by decide,
      pow_mul_sqrt_lt_sqrt_of_bounds h256 (by decide : (2 ^ (81 + 110)) ^ 2 ≤ _)⟩

/-- Companion quadratic-twist comparison for `roasbeefSmallC384k1` (`h₃ = 9`, `+80` bits Pollard-rho)
and `roasbeefLeanCert384k1` (`h₃ = 160329`, `+73` bits Pollard-rho — `8` bits behind `h₃ = 3`!). -/
theorem secp384k1_quad_twist_upgrade_smallC_and_leanCert :
    (2 ^ 161 * (secp256k1.quadTwistOrder / 114286177161) <
        roasbeefSmallC384k1.quadTwistOrder / 9 ∧
     2 ^ 80 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
        Nat.sqrt (roasbeefSmallC384k1.quadTwistOrder / 9)) ∧
    (2 ^ 147 * (secp256k1.quadTwistOrder / 114286177161) <
        roasbeefLeanCert384k1.quadTwistOrder / 160329 ∧
     2 ^ 73 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
        Nat.sqrt (roasbeefLeanCert384k1.quadTwistOrder / 160329)) := by
  have h256 : secp256k1.quadTwistOrder / 114286177161 < (2 ^ 110) ^ 2 := by decide
  exact ⟨⟨by decide, pow_mul_sqrt_lt_sqrt_of_bounds h256 (by decide : (2 ^ (80 + 110)) ^ 2 ≤ _)⟩,
         ⟨by decide, pow_mul_sqrt_lt_sqrt_of_bounds h256 (by decide : (2 ^ (73 + 110)) ^ 2 ≤ _)⟩⟩

/-! ### 4A. Direct Wiring into `VCVio` Shoup GGM, Schnorr EUF-CMA, `GLVGenericVise` & `AIGenericFloor` -/

/-- **Shoup–Maurer Generic Group Model `2^191` Query Floor for any 384-bit Prime-Order Group:**
Wired directly into `VCVio`'s `dlogExperiment_ofGeneric_le`: for ANY prime `N > 2^383` and ANY
1-dimensional `ZMod N`-group `G` with generator `g ≠ 0`, every generic algorithm solving ECDLP
with probability `≥ 1/2` requires strictly more than `2^191` group operations (`+64` bits over
`secp256k1`'s `2^127` floor in `RhoFloor.GenericFloor.secp256k1_generic_half_requires_2pow127`!). -/
theorem secp384k1_shoup_ggm_half_gt_2pow191
    {N : ℕ} [Fact N.Prime] [SampleableType (ZMod N)] (hN : 2 ^ 383 < N)
    {G : Type} [AddCommGroup G] [Module (ZMod N) G] [DecidableEq G]
    (g : G) (hg : g ≠ 0)
    (A : OracleComp (genSpec (ZMod N) groupSig) (ZMod N))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment g (DLogAdversary.ofGeneric (F := ZMod N) (G := G) A)}[b = true]) :
    2 ^ 191 < q := by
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
    have hmul2 : (q + 3) * (q + 2) / 2 * 2 = (q + 3) * (q + 2) := by
      apply Nat.div_mul_cancel
      exact (Nat.even_mul_pred_self (q + 3)).two_dvd
    calc 2 * (q + 3).choose 2
        = (q + 3) * (q + 3 - 1) / 2 * 2 := by rw [h1, mul_comm]
      _ = (q + 3) * (q + 2) := by simpa using hmul2
  have hquad : N ≤ (q + 3) * (q + 2) + 2 := by omega
  by_contra hlt
  push Not at hlt
  have hmono : (q + 3) * (q + 2) + 2 ≤ (2 ^ 191 + 3) * (2 ^ 191 + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
  have htoo_small : (2 ^ 191 + 3) * (2 ^ 191 + 2) + 2 < 2 ^ 383 := by decide
  omega

/-- **GLV-6-Fold Orbit-Equivariant Generic Group Model `2^190` Query Floor (384-bit):**
Wired directly into `RhoFloor.GLVGenericVise.orbit_ggm_winCount_le`: for ANY prime `N > 2^383`
and ANY GLV cube root `ω : ZMod N`, every `q`-query `GLVGenericAdv N q` solving at least half
the secrets (`N ≤ 2 * glvWinCount ω A`) MUST perform strictly more than `2^190` group operations
(`+64` bits over `secp256k1`'s `2^126` GLV-GGM floor!). -/
theorem secp384k1_glv6_ggm_half_gt_2pow190
    {N q : ℕ} [Fact N.Prime] (hN : 2 ^ 383 < N)
    (ω : ZMod N) (A : GLVGenericAdv N q)
    (hprob : N ≤ 2 * glvWinCount ω A) :
    2 ^ 190 < q := by
  have hwin : glvWinCount ω A ≤ 6 * (q + 2).choose 2 + q + 2 :=
    orbit_ggm_winCount_le (glvElem ω) A
  have hchoose : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by
    have h1 := Nat.choose_two_right (q + 2)
    have hmul2 : (q + 2) * (q + 1) / 2 * 2 = (q + 2) * (q + 1) := by
      apply Nat.div_mul_cancel
      exact (Nat.even_mul_pred_self (q + 2)).two_dvd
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
      6 * ((2 ^ 190 + 2) * (2 ^ 190 + 1)) + 2 * 2 ^ 190 + 4 := by
    have hm : (q + 2) * (q + 1) ≤ (2 ^ 190 + 2) * (2 ^ 190 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have htoo_small : 6 * ((2 ^ 190 + 2) * (2 ^ 190 + 1)) + 2 * 2 ^ 190 + 4 < 2 ^ 383 := by decide
  omega

/-- **Auxiliary-Input Generic Group Model (`S · T²`) Precomputation Floors (384-bit):**
Wired directly into `RhoFloor.AIGenericFloor.ai_ggm_half_tradeoff`: for ANY prime `N > 2^383`,
every `AIGenericAdversary N L S T` achieving `Pr ≥ 1/2` satisfies `N ≤ 24 * (S + 1) * (T + 1)²`,
yielding:
1. Balanced dictionary (`S ≤ T`): `2^126 < T` (`+43` bits over `secp256k1`'s `2^83` floor!),
2. Fixed `2^64`-bit table (`S ≤ 2^64`): `2^157 < T` (`+64`-bit online precomputation barrier!),
3. Zero-advice (`S = 0`): `2^189 < T`. -/
theorem secp384k1_ai_ggm_floors
    {N : ℕ} [Fact N.Prime] (hN : 2 ^ 383 < N)
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = N)
    {S T : ℕ} (A : AIGenericAdversary N L S T)
    (hprob : N.factorial * N ≤ 2 * aiTotalWinCount A) :
    (N ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 126 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧
    (S = 0 → 2 ^ 189 < T) := by
  have htr : N ≤ 24 * (S + 1) * (T + 1) ^ 2 := ai_ggm_half_tradeoff hcardL A hprob
  refine ⟨htr, ?_, ?_, ?_⟩
  · intro hST
    by_contra hlt
    push Not at hlt
    have hcube : N ≤ 24 * (T + 1) ^ 3 := by
      calc N ≤ 24 * (S + 1) * (T + 1) ^ 2 := htr
        _ ≤ 24 * (T + 1) * (T + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (by omega))
        _ = 24 * (T + 1) ^ 3 := by ring
    have hmono : 24 * (T + 1) ^ 3 ≤ 24 * (2 ^ 126 + 1) ^ 3 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by omega) 3)
    have hsmall : 24 * (2 ^ 126 + 1) ^ 3 < 2 ^ 383 := by decide
    omega
  · intro hS64
    by_contra hlt
    push Not at hlt
    have hmono : 24 * (S + 1) * (T + 1) ^ 2 ≤ 24 * (2 ^ 64 + 1) * (2 ^ 157 + 1) ^ 2 := by
      have h1 : 24 * (S + 1) ≤ 24 * (2 ^ 64 + 1) := Nat.mul_le_mul_left 24 (by omega)
      have h2 : (T + 1) ^ 2 ≤ (2 ^ 157 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact Nat.mul_le_mul h1 h2
    have hsmall : 24 * (2 ^ 64 + 1) * (2 ^ 157 + 1) ^ 2 < 2 ^ 383 := by decide
    omega
  · intro hS0
    subst hS0
    by_contra hlt
    push Not at hlt
    have hmono : 24 * (0 + 1) * (T + 1) ^ 2 ≤ 24 * 1 * (2 ^ 189 + 1) ^ 2 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by omega) 2)
    have hsmall : 24 * 1 * (2 ^ 189 + 1) ^ 2 < 2 ^ 383 := by decide
    omega

/-- **Pointcheval–Stern Schnorr EUF-CMA & `+127`-bit Fiat–Shamir Soundness Separation:**
For any `PrimeOrderJ0Curve` with `2^383 < C.params.n` (true for all 5 audited `secp384k1` curves)
and any cyclic group `G` realizing `ZMod C.params.n` via `x ↦ x • g`, `VCVio`'s Schnorr EUF-CMA
reduction holds verbatim AND the challenge-space soundness error `1 / C.params.n` improves over
`secp256k1`'s `1 / Secp256k1.n` by strictly more than `2^127×`! -/
theorem secp384k1_schnorr_euf_cma_and_soundness_jump
    (C : PrimeOrderJ0Curve) [Fact C.params.n.Prime] [SampleableType (ZMod C.params.n)]
    (h384 : 2 ^ 383 < C.params.n)
    {G : Type} [AddCommGroup G] [Module (ZMod C.params.n) G]
    [Fintype G] [DecidableEq G] [SampleableType G]
    (g : G) (hg : Function.Bijective (fun x : ZMod C.params.n => x • g))
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature (ZMod C.params.n) G g M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := G) (Chal := ZMod C.params.n)
      (S' := G × ZMod C.params.n) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := G) (Chal := ZMod C.params.n) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((C.params.n : ℝ≥0∞)⁻¹))
    (eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod C.params.n)) ≤
      Pr{let x ← dlogExperiment g (Schnorr.dlogReduction (ZMod C.params.n) G g M adv qH)}[x = true]) ∧
    (2 ^ 127 * Secp256k1.n < C.params.n) := by
  constructor
  · have h := Schnorr.signature_euf_cma (F := ZMod C.params.n) (G := G) g hg M adv qS qH hQ
    simpa [ZMod.card] using h
  · have h256 : 2 ^ 127 * Secp256k1.n < 2 ^ 383 := by decide
    exact lt_trans h256 h384

/-- **Headline `secp256k1 → secp384k1` Quantitative Separation Scorecard:**
Bundles the kernel-verified `+128`-bit group-order jump, `+64`-bit Pollard-rho jump,
`+81`-bit quadratic-twist upgrade (`h₃ = 3`), `callebtc` Cheon cliff (`< 2^130`), and
`Roasbeef Lean-Certified` sextic-twist `E₁` cliff (`< 2^131` / `< 2^121`). -/
theorem secp256k1_to_secp384k1_master_scorecard :
    (∀ c384 ∈ allSecp384k1Candidates, 2 ^ 127 * secp256k1.n < c384.n) ∧
    (∀ c384 ∈ allSecp384k1Candidates, 2 ^ 63 * Nat.sqrt secp256k1.n < Nat.sqrt c384.n) ∧
    (∀ c384 ∈ ([roasbeefMain384k1, roasbeefTwistOptB11, callebtc384k1] : List J0CurveParams),
      2 ^ 81 * (secp256k1.quadTwistOrder / 114286177161) < c384.quadTwistOrder / 3 ∧
      2 ^ 81 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
        Nat.sqrt (c384.quadTwistOrder / 3)) ∧
    (cheonCost callebtc384k1.n d_calle_nm1 < 2 ^ 130 ∧
      cheonSDHCost callebtc384k1.n d_calle_nm1 < 2 ^ 130) ∧
    (Nat.sqrt q_lean_E1 < 2 ^ 131 ∧ Nat.sqrt (q_lean_E1 / 1000000) < 2 ^ 121) := by
  refine ⟨secp384k1_group_order_gain_ge_2_pow_127,
          secp384k1_pollard_rho_gain_ge_2_pow_63, ?_,
          ⟨callebtc_cheon_nm1_cliff.2.2.2.1, callebtc_cheon_nm1_cliff.2.2.2.2⟩,
          ⟨roasbeefLeanCert_sextic_twist_E1_cliff.2.2.2.2.1,
           roasbeefLeanCert_sextic_twist_E1_cliff.2.2.2.2.2⟩⟩
  intro c384 hc
  have h := secp384k1_quad_twist_upgrade_over_secp256k1 c384 hc
  exact ⟨h.1, h.2.2⟩

end RhoFloor.Secp384k1CurveFloor
