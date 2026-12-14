module

public import Secp384k1Fortress.Model
public import Secp384k1Fortress.Secp256k1Base
public import Secp384k1Fortress.Secp384k1Base
public import Secp384k1Fortress.Secp384k1ECPP
public import Secp384k1Fortress.Secp384k1CofactorWeil
public import Secp384k1Fortress.AIGenericFloor
public import Secp384k1Fortress.GLVGenericVise
public import Secp384k1Fortress.P521Base
public import Secp384k1Fortress.P521Unconditional
public import Secp384k1Fortress.SemaevIdentities
public import Secp384k1Fortress.SemaevPCBounds

/-!
# Upgrade B8: Radix-2 Semaev `S₃`/`S₄` Direct Dynamic PC Lockout, Dual Seven-Shield Fortresses, & Cross-Curve Ladder

Proves unconditional radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) direct dynamic Polynomial
Calculus lockout on all five 384-bit `secp384k1` curves, assembles the dual zero-hypothesis
Seven-Shield Fortresses (`roasbeefTwistOptB11` and `NIST P-521`) with pure-Mathlib4 plain/GLV-6/
AI-GGM companion theorems, and certifies the grand cross-curve numeric ladder.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace Secp384k1Fortress.Proofs

open scoped BigOperators Classical
open Secp384k1Fortress.Secp384k1Base
open Secp384k1Fortress.AIGenericFloor
open Secp384k1Fortress.GLVGenericVise
open Secp384k1Fortress.P521Base
open Secp384k1Fortress.P521Unconditional
open Secp384k1Fortress.SemaevIdentities
open Secp384k1Fortress.SemaevPCBounds

/-! ## Section 4: Upgrade B8 — Unconditional Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Dynamic PC / Gröbner-Basis Floors on ALL FIVE `secp384k1` Curves -/

private lemma lt_choose_of_mul_lt_descFactorial {n r M : ℕ}
    (h : M * r.factorial < n.descFactorial r) : M < Nat.choose n r := by
  have hmul : M * r.factorial < Nat.choose n r * r.factorial := by
    rwa [Nat.mul_comm (Nat.choose n r), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_eq_of_descFactorial {n r v : ℕ}
    (h : n.descFactorial r = v * r.factorial) : Nat.choose n r = v := by
  have h1 : r.factorial * Nat.choose n r = r.factorial * v := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, h, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos r) h1

private lemma zmod_natCast_ne_zero_of_lt {p m : ℕ} (hp : 1 ≤ m) (hlt : m < p) :
    (m : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h
  have hle : p ≤ m := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Kernel-Verified 384-Bit `secp384k1` Macaulay Matrix Widths & Sparse PC Size Arithmetic:**
* `S₃` (`k = 128`, locked at `D = 66`, required `≥ 67`): `2^208 < C(256, 67)` (`log₂ ≈ 208.17 > 207 > 192`).
* `S₄` (`k = 96`, locked at `D = 57`, required `≥ 58`): `2^204 < C(288, 58)` (`log₂ ≈ 204.62 > 192`).
* Exact sparse PC monomial-size thresholds:
  - `S₃` (`T = 79, D = 25`): `17,046,077,302,411 > 2^43` (`log₂ ≈ 43.95`),
  - `S₄` (`T = 91, D = 12`): `26,981,184,434,653,034,496 > 2^64` (`log₂ ≈ 64.55`). -/
theorem secp384k1_macaulay_and_sparse_arithmetic :
    2 ^ 208 < Nat.choose 256 67 ∧
    2 ^ 204 < Nat.choose 288 58 ∧
    2 ^ 43 < (17046077302411 : ℕ) ∧
    2 ^ 64 < (26981184434653034496 : ℕ) := by
  refine ⟨lt_choose_of_mul_lt_descFactorial (by decide),
          lt_choose_of_mul_lt_descFactorial (by decide),
          by decide, by decide⟩

/-- Reusable 384-bit prime-field Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) dynamic PC lockout helper
for any prime `p > 200` and any `j = 0` parameter `b : ZMod p`. -/
private theorem j0_384_semaev_pc_core {p : ℕ} [Fact p.Prime] (hp200 : 200 < p) (b : ZMod p) :
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod p) (w : ∀ _ : Fin 2, Fin 128 → ZMod p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem b)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
      ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
      ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
        17046077302411 ≤ proofMonomialSize L) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod p) (w : ∀ _ : Fin 3, Fin 96 → ZMod p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem b)
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
      ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
      ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
        26981184434653034496 ≤ proofMonomialSize L) := by
  constructor
  · -- S₃ (k = 128): locked at total degree D = 66 and multidegree (64, 64);
    -- sparse PC size via multideg at T = 79, D = 25 (`C(128, 26) / C(49, 26) ≥ 17,046,077,302,411`)
    intro rem hrem0 xR c₀ c₁ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 128 → (m : ZMod p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS3 := semaevS3_pc_degree_and_size_unconditional hB2 hchar rem hrem0 0 b xR c₀ c₁ w hw
    refine ⟨hS3.1 66 (by omega) (by omega),
            hS3.2.1 ![64, 64] (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide),
            fun L hL h1 => ?_⟩
    have hsz := hS3.2.2.1 79 25 L (by omega) (by omega) (by omega) hL h1
    have hmul_f : 17046077302411 * Nat.choose 49 26 ≤ Nat.choose 128 26 := by
      have hpos := Nat.factorial_pos 26
      apply Nat.le_of_mul_le_mul_left _ hpos
      have hL_id : (26 : ℕ).factorial * (17046077302411 * Nat.choose 49 26) =
          17046077302411 * (49 : ℕ).descFactorial 26 := by
        rw [← Nat.mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      have hR_id : (26 : ℕ).factorial * Nat.choose 128 26 = (128 : ℕ).descFactorial 26 :=
        (Nat.descFactorial_eq_factorial_mul_choose 128 26).symm
      rw [hL_id, hR_id]
      decide
    rw [show 128 - 79 = 49 by omega, show 25 + 1 = 26 by omega] at hsz
    exact Nat.le_of_mul_le_mul_right (le_trans hmul_f hsz) (Nat.choose_pos (by omega))
  · -- S₄ (k = 96): locked at total degree D = 57 and multidegree (49, 49, 49);
    -- sparse PC size via totalDeg at T = 91, D = 12 (`C(96, 91)^3 / (C(91, 91) * C(92, 91)^2)`)
    intro rem hrem0 xR c₀ c₁ c₂ w hw hB2 P
    have hchar : ∀ m : ℕ, 1 ≤ m → m ≤ 96 → (m : ZMod p) ≠ 0 :=
      fun m h1 h2 => zmod_natCast_ne_zero_of_lt h1 (by omega)
    have hS4 := semaevS4_pc_degree_and_size_unconditional hB2 hchar rem hrem0 0 b xR c₀ c₁ c₂ w hw
    refine ⟨hS4.1 57 (by omega) (by omega),
            hS4.2.1 ![49, 49, 49] (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide),
            fun L hL h1 => ?_⟩
    have hsz := hS4.2.2.2 91 12 L (by omega) (by omega) hL h1
    have hC96 : Nat.choose 96 91 = 61124064 := by
      rw [← Nat.choose_symm (by omega : 91 ≤ 96)]
      exact choose_eq_of_descFactorial (by decide)
    have hC92 : Nat.choose 92 91 = 92 := by
      rw [← Nat.choose_symm (by omega : 91 ≤ 92)]; decide
    have hC91 : Nat.choose 91 91 = 1 := Nat.choose_self 91
    have hred : (12 + 1) / 3 = 4 ∧ (12 + 1) % 3 = 1 := by decide
    rw [hred.1, hred.2, pow_one, show 3 - 1 = 2 by omega, show 96 - (4 + 1) = 91 by omega,
        show 96 - 4 = 92 by omega, hC96, hC92, hC91, one_mul] at hsz
    have hdiv : 26981184434653034496 * 92 ^ 2 ≤ 61124064 ^ 3 := by decide
    exact Nat.le_of_mul_le_mul_right (le_trans hdiv hsz) (by decide : 0 < 92 ^ 2)

/-- **HEADLINE B8A — Literal `Roasbeef Twist-Optimal b=11` (`y² = x³ + 11` over `𝔽_{2^384 - 3474933}`)
Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct Dynamic PC Lockout:**
Zero primality hypotheses, zero Fröberg / semi-regularity conjectures! Applies to direct dynamic
PC refutations deriving `1` over radix-2 (`B = 2`) affine factor-base encodings with `rem a j 0 = 0`
and nonzero weights `w i j ≠ 0`:
* `S₃` (`k = 128`): locked at total degree `D = 66` (`D_PC ≥ 67`) & multidegree `(64, 64)`,
  dense Macaulay layer count `C(256, 67) > 2^208 > 2^192`, unbounded-degree sparse PC monomial size
  `≥ 17,046,077,302,411` (`> 2^43`).
* `S₄` (`k = 96`): locked at total degree `D = 57` (`D_PC ≥ 58`) & multidegree `(49, 49, 49)`,
  dense Macaulay layer count `C(288, 58) > 2^204 > 2^192`, unbounded-degree sparse PC monomial size
  `≥ 26,981,184,434,653,034,496` (`> 2^64`).
* Plus exact `S₄` perfect-square leading coefficient (`semaevS3^2`) & quartic discriminant identity! -/
theorem roasbeefTwistOptB11_semaev_pc_floor :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
      ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
      ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
        17046077302411 ≤ proofMonomialSize L) ∧
    (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
       (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
       (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
       (_hw : ∀ i j, w i j ≠ 0),
      let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
      let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
        (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
        (boxConst hB2 rem xR)).val
      ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
      ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
      ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
        26981184434653034496 ≤ proofMonomialSize L) ∧
    (∀ x₁ x₂ x₄ : ZMod roasbeefTwistOptB11.p,
      (semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄).1 =
        semaevS3 (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄ ^ 2 ∧
      let (c₄, c₃, c₂, c₁, c₀) :=
        semaevS4Coeffs (0 : ZMod roasbeefTwistOptB11.p) (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₁ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₂ x₄
      let θ₂ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₁ x₄ x₂
      let θ₃ := semaevS4ResolventRoot 0 (11 : ZMod roasbeefTwistOptB11.p) x₂ x₄ x₁
      quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2) := by
  have hcore := j0_384_semaev_pc_core (p := roasbeefTwistOptB11.p) (by decide) (11 : ZMod roasbeefTwistOptB11.p)
  exact ⟨⟨secp384k1_macaulay_and_sparse_arithmetic.1, secp384k1_macaulay_and_sparse_arithmetic.2.1⟩,
         hcore.1, hcore.2,
         fun x₁ x₂ x₄ => ⟨semaevS4_lc_eq_sq 0 11 x₁ x₂ x₄, semaevS4_disc_is_perfect_square 0 11 x₁ x₂ x₄⟩⟩

/-- **HEADLINE B8B — Simultaneous Unconditional Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Dynamic PC /
Gröbner-Basis Lockout Across ALL FIVE 384-Bit `secp384k1` Curves (Zero Primality Hypotheses!):**
Instantiates Ben Carman's `SemaevPCGroebnerFloor` simultaneously on `callebtc384k1`,
`roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefTwistOptB11`, and `roasbeefLeanCert384k1`,
with EVERY curve's `[Fact c.p.Prime]` discharged unconditionally via Section 2's ECPP proofs! -/
theorem all_secp384k1_semaev_pc_and_macaulay_floors :
    (2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
    (∀ c ∈ allSecp384k1Candidates,
      ∃ _ : Fact c.p.Prime,
        (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ : ZMod c.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
          ¬ MultidegPC (k := fun _ => 128) hB2 rem ![64, 64] P (mBoxOne (k := fun _ => 128) hB2) ∧
          ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
            17046077302411 ≤ proofMonomialSize L) ∧
        (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod c.p)
           (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
           (xR c₀ c₁ c₂ : ZMod c.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod c.p)
           (_hw : ∀ i j, w i j ≠ 0),
          let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
          let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (c.b : ZMod c.p))
            (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
            (boxConst hB2 rem xR)).val
          ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
          ¬ MultidegPC (k := fun _ => 96) hB2 rem ![49, 49, 49] P (mBoxOne (k := fun _ => 96) hB2) ∧
          ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
            26981184434653034496 ≤ proofMonomialSize L)) := by
  refine ⟨⟨secp384k1_macaulay_and_sparse_arithmetic.1, secp384k1_macaulay_and_sparse_arithmetic.2.1⟩, ?_⟩
  intro c hc
  simp only [allSecp384k1Candidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := callebtc384k1.p) (by decide) (callebtc384k1.b : ZMod callebtc384k1.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefMain384k1.p) (by decide) (roasbeefMain384k1.b : ZMod roasbeefMain384k1.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefSmallC384k1.p) (by decide) (roasbeefSmallC384k1.b : ZMod roasbeefSmallC384k1.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefTwistOptB11.p) (by decide) (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)⟩
  · exact ⟨inferInstance, j0_384_semaev_pc_core (p := roasbeefLeanCert384k1.p) (by decide) (roasbeefLeanCert384k1.b : ZMod roasbeefLeanCert384k1.p)⟩


/-! ## Section 5: Zero-Hypothesis `roasbeefTwistOptB11` (`secp384k1`) Seven-Shield Semaev PC Fortress -/

/-- Unconditional pure-Mathlib4 Plain (`m = 1`) affine-query GGM `> 2^191` query floor on
`roasbeefTwistOptB11` (zero primality hypotheses). -/
theorem roasbeefTwistOptB11_plain_ggm_unconditional
    {q : ℕ} (A : PlainGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * plainWinCount A) :
    2 ^ 191 < q :=
  secp384k1_plain_ggm_half_gt_2pow191 (by decide) A hprob

/-- Unconditional GLV-6 orbit-equivariant GGM `> 2^190` query floor on `roasbeefTwistOptB11`
(zero primality hypotheses). -/
theorem roasbeefTwistOptB11_glv6_ggm_unconditional
    {q : ℕ} (A : GLVGenericAdv roasbeefTwistOptB11.n q)
    (hprob : roasbeefTwistOptB11.n ≤ 2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A) :
    2 ^ 190 < q :=
  secp384k1_glv6_ggm_half_gt_2pow190 (by decide) (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A hprob

/-- Unconditional Auxiliary-Input GGM `S · T²` precomputation vise on `roasbeefTwistOptB11`
(zero primality hypotheses). -/
theorem roasbeefTwistOptB11_ai_ggm_unconditional
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = roasbeefTwistOptB11.n)
    {S T : ℕ} (A : AIGenericAdversary roasbeefTwistOptB11.n L S T)
    (hprob : roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A) :
    (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 126 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧
    (S = 0 → 2 ^ 189 < T) :=
  secp384k1_ai_ggm_floors (by decide) hcardL A hprob

/-- **CAPSTONE 1 — 100% Unconditional Zero-Hypothesis `roasbeefTwistOptB11` (`secp384k1`)
Seven-Shield Semaev PC Fortress:**
Unifies seven shields directly in its signature (accompanied by companion theorems
`roasbeefTwistOptB11_plain_ggm_unconditional`, `roasbeefTwistOptB11_glv6_ggm_unconditional`, and
`roasbeefTwistOptB11_ai_ggm_unconditional`). -/
theorem roasbeefTwistOptB11_seven_shield_semaev_pc_fortress :
    ((Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧
      Nat.Prime q373_twistOpt ∧ Nat.Prime qTwRoasbeefTwistOpt) ∧
     AlgebraicCoreValid roasbeefTwistOptB11 ∧
     GLVCubeRootValid roasbeefTwistOptB11 glvRoasbeefTwistOptB11 ∧
     (roasbeefTwistOptB11.n < roasbeefTwistOptB11.p ∧
      HasCofactorOneGenerator roasbeefTwistOptB11 G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y) ∧
     SatisfiesSharpWeil roasbeefTwistOptB11.p roasbeefTwistOptB11.n 0
       (roasbeefTwistOptB11.b : ZMod roasbeefTwistOptB11.p)
       G_roasbeefTwistOptB11_x G_roasbeefTwistOptB11_y) ∧
    ((∀ (q : ℕ) (A : GLVGenericAdv roasbeefTwistOptB11.n q),
        roasbeefTwistOptB11.n ≤
          2 * glvWinCount (glvRoasbeefTwistOptB11.lam : ZMod roasbeefTwistOptB11.n) A →
        2 ^ 190 < q) ∧
     2 ^ 63 * Nat.sqrt secp256k1.n < Nat.sqrt roasbeefTwistOptB11.n) ∧
    (∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = roasbeefTwistOptB11.n →
      ∀ (S T : ℕ) (A : AIGenericAdversary roasbeefTwistOptB11.n L S T),
        roasbeefTwistOptB11.n.factorial * roasbeefTwistOptB11.n ≤ 2 * aiTotalWinCount A →
        (roasbeefTwistOptB11.n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
        (S ≤ T → 2 ^ 126 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 157 < T) ∧ (S = 0 → 2 ^ 189 < T)) ∧
    (2 ^ 127 * secp256k1.n < roasbeefTwistOptB11.n) ∧
    ((∀ d : ℕ, d ∣ roasbeefTwistOptB11.n - 1 →
        2 ^ 186 < cheonCost roasbeefTwistOptB11.n d ∧
        2 ^ 186 < cheonSDHCost roasbeefTwistOptB11.n d ∧
        2 ^ 56 * cheonCost callebtc384k1.n d_calle_nm1 < cheonCost roasbeefTwistOptB11.n d) ∧
     orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 2 ∧
     2 ^ 382 < orderOf (roasbeefTwistOptB11.p : ZMod roasbeefTwistOptB11.n) ∧
     orderOf (2 : ZMod roasbeefTwistOptB11.n) = (roasbeefTwistOptB11.n - 1) / 4 ∧
     2 ^ 381 < orderOf (2 : ZMod roasbeefTwistOptB11.n)) ∧
    ((3 : ℤ) ∣ roasbeefTwistOptB11.twistE3 ∧
     roasbeefTwistOptB11.quadTwistOrder = 3 * qTwRoasbeefTwistOpt ∧
     2 ^ 382 < qTwRoasbeefTwistOpt ∧
     2 ^ 191 < Nat.sqrt qTwRoasbeefTwistOpt ∧
     2 ^ 81 * Nat.sqrt (secp256k1.quadTwistOrder / 114286177161) <
       Nat.sqrt (roasbeefTwistOptB11.quadTwistOrder / 3)) ∧
    ((2 ^ 208 < Nat.choose 256 67 ∧ 2 ^ 204 < Nat.choose 288 58) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 128), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 2, Fin 128 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 128), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 128) hB2 rem 66 P (mBoxOne (k := fun _ => 128) hB2) ∧
       ∀ L, PCStep (k := fun _ => 128) hB2 rem P L → mBoxOne (k := fun _ => 128) hB2 ∈ L →
         17046077302411 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 96), Fin 2 → ZMod roasbeefTwistOptB11.p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod roasbeefTwistOptB11.p) (w : ∀ _ : Fin 3, Fin 96 → ZMod roasbeefTwistOptB11.p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 96), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem 0) (boxConst hB2 rem (11 : ZMod roasbeefTwistOptB11.p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 96) hB2 rem 57 P (mBoxOne (k := fun _ => 96) hB2) ∧
       ∀ L, PCStep (k := fun _ => 96) hB2 rem P L → mBoxOne (k := fun _ => 96) hB2 ∈ L →
         26981184434653034496 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * roasbeefTwistOptB11.n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * roasbeefTwistOptB11.n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * roasbeefTwistOptB11.n ^ 2 ≤ W₂ ^ 3 ∧ 24 * roasbeefTwistOptB11.n ≤ W₃ ^ 2)) := by
  have hcof := all_five_secp384k1_cofactor_one_and_bijective_export.1
  have hsem := roasbeefTwistOptB11_semaev_pc_floor
  refine ⟨⟨⟨roasbeefTwistOptB11_p_prime, roasbeefTwistOptB11_n_prime,
            q373_twistOpt_prime, qTwRoasbeefTwistOpt_prime⟩,
           roasbeefTwistOptB11_algebraic_core,
           roasbeefTwistOptB11_glv_valid,
           ⟨by decide, hcof⟩,
           roasbeefTwistOptB11_expSum_sharp_weil_export⟩,
          ⟨fun _ A hprob => roasbeefTwistOptB11_glv6_ggm_unconditional A hprob,
           secp384k1_pollard_rho_gain_ge_2_pow_63 roasbeefTwistOptB11 (by simp [allSecp384k1Candidates])⟩,
          fun _ _ _ hcard _ _ A hprob => roasbeefTwistOptB11_ai_ggm_unconditional hcard A hprob,
          by decide,
          ⟨fun d hdvd =>
            ⟨(roasbeefTwistOptB11_cheon_nm1_floor_unconditional hdvd).1,
             (roasbeefTwistOptB11_cheon_nm1_floor_unconditional hdvd).2,
             callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional hdvd⟩,
           roasbeefTwistOptB11_embedding_degree_exact.1,
           roasbeefTwistOptB11_embedding_degree_exact.2,
           roasbeefTwistOptB11_doubling_order_exact.1,
           roasbeefTwistOptB11_doubling_order_exact.2⟩,
          ⟨roasbeefTwistOptB11Unconditional.twist_cofactor_floor.2.1,
           all_six_quad_twist_cofactors.2.2.2.2.1,
           by decide,
           le_sqrt_of_sq_le (by decide : (2 ^ 191 + 1) ^ 2 ≤ qTwRoasbeefTwistOpt),
           (secp384k1_quad_twist_upgrade_over_secp256k1 roasbeefTwistOptB11 (by simp)).2.2⟩,
          ⟨hsem.1,
           fun rem hrem0 xR c₀ c₁ w hw =>
             ⟨(hsem.2.1 rem hrem0 xR c₀ c₁ w hw).1, (hsem.2.1 rem hrem0 xR c₀ c₁ w hw).2.2⟩,
           fun rem hrem0 xR c₀ c₁ c₂ w hw =>
             ⟨(hsem.2.2.1 rem hrem0 xR c₀ c₁ c₂ w hw).1, (hsem.2.2.1 rem hrem0 xR c₀ c₁ c₂ w hw).2.2⟩,
           fun F W₂ W₃ hF hW2 hW2ge hW3 hW3ge =>
             indexCalculus_freeOracle_m2_m3_floor roasbeefTwistOptB11.n F W₂ W₃ hF hW2 hW2ge hW3 hW3ge⟩⟩

/-! ## Section 6: Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress -/

/-- Unconditional discharge of `p521_embedding_degree_ge_2_128`. -/
theorem p521_embedding_degree_ge_2_128_unconditional :
    474718379618795181125750633442638777134 ∣ orderOf (p521_p : ZMod p521_n) ∧
    2 ^ 128 < orderOf (p521_p : ZMod p521_n) :=
  p521_embedding_degree_ge_2_128 p521_n_prime

/-- Unconditional discharge of `p521_twist_embedding_degree_ge_2_93`. -/
theorem p521_twist_embedding_degree_ge_2_93_unconditional :
    p521_q_twist - 1 =
      2 * 3 * 2389 * 377593 * p521_qtw_m1_q64 * p521_qtw_m1_q365 ∧
    15457637284392651583967641739 ∣ orderOf (p521_p : ZMod p521_q_twist) ∧
    2 ^ 93 < orderOf (p521_p : ZMod p521_q_twist) :=
  p521_twist_embedding_degree_ge_2_93 p521_q_twist_prime

/-- Unconditional pure-Mathlib4 Plain (`m = 1`) affine-query GGM `> 2^260` query floor on `NIST P-521`. -/
theorem p521_plain_ggm_half_gt_2pow260
    {q : ℕ} (A : PlainGenericAdv p521_n q)
    (hprob : p521_n ≤ 2 * plainWinCount A) :
    2 ^ 260 < q := by
  have hwin : plainWinCount A ≤ 1 * (q + 2).choose 2 + q + 2 :=
    orbit_ggm_winCount_le ![1] A
  have hchoose : 2 * (q + 2).choose 2 = (q + 2) * (q + 1) := by
    have h1 := Nat.choose_two_right (q + 2)
    have hmul2 : (q + 2) * (q + 1) / 2 * 2 = (q + 2) * (q + 1) := by
      apply Nat.div_mul_cancel
      exact (Nat.even_mul_pred_self (q + 2)).two_dvd
    calc 2 * (q + 2).choose 2
        = (q + 2) * (q + 2 - 1) / 2 * 2 := by rw [h1, mul_comm]
      _ = (q + 2) * (q + 1) := by simpa using hmul2
  have hquad : p521_n ≤ (q + 2) * (q + 3) := by
    have h2 : 2 * (1 * (q + 2).choose 2 + q + 2) = (q + 2) * (q + 3) := by linarith
    omega
  by_contra hlt
  push Not at hlt
  have hmono : (q + 2) * (q + 3) ≤ (2 ^ 260 + 2) * (2 ^ 260 + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have htoo_small : (2 ^ 260 + 2) * (2 ^ 260 + 3) < p521_n := by decide
  omega

/-- Unconditional Auxiliary-Input GGM `S · T²` precomputation vise on `NIST P-521`. -/
theorem p521_ai_ggm_floors
    {L : Type} [Fintype L] [DecidableEq L] (hcardL : Fintype.card L = p521_n)
    {S T : ℕ} (A : AIGenericAdversary p521_n L S T)
    (hprob : p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A) :
    (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
    (S ≤ T → 2 ^ 172 < T) ∧
    (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧
    (S = 0 → 2 ^ 258 < T) := by
  have htr : p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2 := ai_ggm_half_tradeoff hcardL A hprob
  refine ⟨htr, ?_, ?_, ?_⟩
  · intro hST
    by_contra hlt; push Not at hlt
    have hcube : p521_n ≤ 24 * (T + 1) ^ 3 := by
      calc p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2 := htr
        _ ≤ 24 * (T + 1) * (T + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 (by omega))
        _ = 24 * (T + 1) ^ 3 := by ring
    have hmono : 24 * (T + 1) ^ 3 ≤ 24 * (2 ^ 172 + 1) ^ 3 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by omega) 3)
    have hsmall : 24 * (2 ^ 172 + 1) ^ 3 < p521_n := by decide
    omega
  · intro hS64
    by_contra hlt; push Not at hlt
    have hmono : 24 * (S + 1) * (T + 1) ^ 2 ≤ 24 * (2 ^ 64 + 1) * (2 ^ 226 + 1) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 24 (by omega)) (Nat.pow_le_pow_left (by omega) 2)
    have hsmall : 24 * (2 ^ 64 + 1) * (2 ^ 226 + 1) ^ 2 < p521_n := by decide
    omega
  · intro hS0; subst hS0
    by_contra hlt; push Not at hlt
    have hmono : 24 * (0 + 1) * (T + 1) ^ 2 ≤ 24 * 1 * (2 ^ 258 + 1) ^ 2 :=
      Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by omega) 2)
    have hsmall : 24 * 1 * (2 ^ 258 + 1) ^ 2 < p521_n := by decide
    omega

/-- **CAPSTONE 2 — Unified Zero-Hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress:**
Unifies core results from Ben Carman's `P521Base`, `P521Unconditional`, `SemaevIdentities`, and
`SemaevPCBounds` with unconditional AI-GGM and ideal 2D coset-QFT Shor scaling comparisons. -/
theorem nist_p521_seven_shield_semaev_pc_fortress :
    ((Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist ∧
      Nat.Prime p521_nm1_p391 ∧ Nat.Prime p521_qtw_m1_q365 ∧ Nat.Prime p521_cm_q277) ∧
     HasShortWeierstrassCofactorOne p521_p p521_n (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_Gx p521_Gy ∧
     (p521_n ≠ p521_p ∧ p521_trace ≠ 0 ∧ p521_trace ≠ 1 ∧ p521_trace ^ 2 < 4 * (p521_p : ℤ)) ∧
     (drand48BytesNat 20 (drand48Step^[20 * 1135] (871002724 * 2 ^ 16 + 0x330E)) 0 = p521_seed_bytes_nat) ∧
     Squarefree (4 * p521_p - (p521_p + 1 - p521_n) ^ 2)) ∧
    ((orderOf (p521_p : ZMod p521_n) = (p521_n - 1) / 4 ∧ 2 ^ 518 < orderOf (p521_p : ZMod p521_n)) ∧
     (orderOf (2 : ZMod p521_n) = (p521_n - 1) / 2 ∧ 2 ^ 519 < orderOf (2 : ZMod p521_n)) ∧
     (orderOf (p521_p : ZMod p521_q_twist) = (p521_q_twist - 1) / 6 ∧
      2 ^ 457 < orderOf (p521_p : ZMod p521_q_twist)) ∧
     orderOf (2 : ZMod p521_q_twist) = p521_q_twist - 1 ∧
     2 ^ 460 < p521_q_twist) ∧
    SatisfiesSharpWeil p521_p p521_n (-3 : ZMod p521_p) (p521_b : ZMod p521_p) p521_Gx p521_Gy ∧
    ((∀ (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = p521_n →
        ∀ (S T : ℕ) (A : AIGenericAdversary p521_n L S T),
          p521_n.factorial * p521_n ≤ 2 * aiTotalWinCount A →
          (p521_n ≤ 24 * (S + 1) * (T + 1) ^ 2) ∧
          (S ≤ T → 2 ^ 172 < T) ∧ (S ≤ 2 ^ 64 → 2 ^ 226 < T) ∧ (S = 0 → 2 ^ 258 < T)) ∧
     2 ^ 265 * secp256k1.n < p521_n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n) ∧
    ((∀ x₁ x₂ x₃ : ZMod p521_p,
        semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₃ =
          ∑ m : Fin 5,
            (p521S3Weight m : ZMod p521_p) *
              ((x₁ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₂ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3)) *
              ((x₃ - (p521S3Node m : ZMod p521_p)) ^ 2 - (3 * (p521S3Node m : ZMod p521_p) ^ 2 - 3))) ∧
     (∀ x₁ x₂ x₄ : ZMod p521_p,
        (semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄).1 =
          semaevS3 (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄ ^ 2 ∧
        let (c₄, c₃, c₂, c₁, c₀) :=
          semaevS4Coeffs (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₁ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄
        let θ₂ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₄ x₂
        let θ₃ := semaevS4ResolventRoot (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₂ x₄ x₁
        quarticDisc c₄ c₃ c₂ c₁ c₀ = ((θ₁ - θ₂) * (θ₂ - θ₃) * (θ₃ - θ₁)) ^ 2)) ∧
    ((2 ^ 282 < Nat.choose 348 90 ∧ 2 ^ 271 < Nat.choose 390 75) ∧
     (∀ (rem : ∀ (_ : Fin 2) (_ : Fin 174), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ : ZMod p521_p) (w : ∀ _ : Fin 2, Fin 174 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 2) (_ : Fin 174), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS3 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 174) hB2 rem 89 P (mBoxOne (k := fun _ => 174) hB2) ∧
       ∀ L, PCStep (k := fun _ => 174) hB2 rem P L → mBoxOne (k := fun _ => 174) hB2 ∈ L →
         482106187488880783 ≤ proofMonomialSize L) ∧
     (∀ (rem : ∀ (_ : Fin 3) (_ : Fin 130), Fin 2 → ZMod p521_p)
        (_hrem0 : ∀ a j, rem a j ⟨0, by omega⟩ = 0)
        (xR c₀ c₁ c₂ : ZMod p521_p) (w : ∀ _ : Fin 3, Fin 130 → ZMod p521_p)
        (_hw : ∀ i j, w i j ≠ 0),
       let hB2 : ∀ (_ : Fin 3) (_ : Fin 130), 1 ≤ (2 : ℕ) := fun _ _ => by omega
       let P := (semaevS4 (boxConst hB2 rem (-3 : ZMod p521_p)) (boxConst hB2 rem (p521_b : ZMod p521_p))
         (boxAffine hB2 rem c₀ w 0) (boxAffine hB2 rem c₁ w 1) (boxAffine hB2 rem c₂ w 2)
         (boxConst hB2 rem xR)).val
       ¬ TotalDegPC (k := fun _ => 130) hB2 rem 74 P (mBoxOne (k := fun _ => 130) hB2) ∧
       ∀ L, PCStep (k := fun _ => 130) hB2 rem P L → mBoxOne (k := fun _ => 130) hB2 ∈ L →
         1477294451229287448576 ≤ proofMonomialSize L) ∧
     (∀ (F W₂ W₃ : ℕ), 0 < F →
       2 * p521_n ≤ F * (W₂ - F ^ 2) → F ^ 2 ≤ W₂ →
       6 * p521_n ≤ F ^ 2 * (W₃ - F ^ 2) → F ^ 2 ≤ W₃ →
       27 * p521_n ^ 2 ≤ W₂ ^ 3 ∧ 24 * p521_n ≤ W₃ ^ 2)) ∧
    ((∀ k r : ZMod p521_n,
        ∑ c ∈ Finset.univ.filter (fun c : ZMod p521_n => c ≠ 0),
          ‖shorCosetQft2D p521_n k r c (c * k)‖ ^ 2 = ((p521_n : ℝ) - 1) / (p521_n : ℝ)) ∧
     1 - (1 : ℝ) / (2 ^ 520 : ℝ) < ((p521_n : ℝ) - 1) / (p521_n : ℝ) ∧
     rnslLogicalQubits 521 10 = 4719 ∧
     500 * 521 ^ 3 < 2 ^ 37 ∧
     2 ^ 26 * (500 * 521 ^ 3) < 2 ^ 63 ∧
     2 ^ 90 * (500 * 521 ^ 3) < 2 ^ 127) := by
  have hpc := secp256k1_and_p521_semaev_pc_and_macaulay_floors
  have hshor := shor_p521_vs_secp256k1_scaling
  refine ⟨⟨⟨p521_p_prime, p521_n_prime, p521_q_twist_prime,
            p521_nm1_p391_prime, p521_qtw_m1_q365_prime, p521_cm_q277_prime⟩,
           ⟨inferInstance, p521_G_nonsingular, p521_addOrderOf_G,
             (congrArg (@Fintype.card _) (Subsingleton.elim _ _)).trans p521_fintype_card_eq_n⟩,
           p521_non_anomalous_and_hasse,
           p521_drand48_seed_provenance,
           p521_cm_disc_squarefree⟩,
          ⟨p521_embedding_degree_exact,
           p521_doubling_order_exact,
           p521_twist_embedding_degree_exact,
           p521_twist_two_primitive_root,
           p521_twist_audit.2.2.2.2.2.1⟩,
          ⟨inferInstance, p521_G_nonsingular, fun _ _ hξη => p521_expSum_sharp_weil hξη⟩,
          ⟨fun _ _ _ hcard _ _ A hprob => p521_ai_ggm_floors hcard A hprob,
           by decide, by decide⟩,
          ⟨p521_semaevS3_waring_rank_le_5,
           fun x₁ x₂ x₄ =>
             ⟨semaevS4_lc_eq_sq (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄,
              semaevS4_disc_is_perfect_square (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x₁ x₂ x₄⟩⟩,
          ⟨⟨hpc.1.2.2.1, hpc.1.2.2.2⟩,
           hpc.2.2.2.1,
           hpc.2.2.2.2,
           fun F W₂ W₃ hF hW2 hW2ge hW3 hW3ge =>
             indexCalculus_freeOracle_m2_m3_floor p521_n F W₂ W₃ hF hW2 hW2ge hW3 hW3ge⟩,
          ⟨fun k r => shor_single_shot_success_prob p521_n k r,
           shor_secp256k1_and_p521_single_shot_prob.2,
           hshor.2.2.2.2.2.1,
           hshor.2.2.2.2.2.2.1,
           hshor.2.2.2.2.2.2.2.1,
           hshor.2.2.2.2.2.2.2.2⟩⟩

/-! ## Section 7: Cross-Curve Unconditional Security Ladder (`secp256k1 → secp384k1 → NIST P-521`) -/

/-- **CAPSTONE 3 — Grand Unconditional Classical-Security Numeric Ladder (`secp256k1 → roasbeefTwistOptB11 → NIST P-521`):**
Side-by-side zero-hypothesis summary of all 9 certified core primes, strict group-order &
quadratic-twist jumps, individual dense Macaulay binomial lower bounds, and strict ordering of
the certified numerical sparse PC monomial-size thresholds. -/
theorem secp256k1_secp384k1_p521_unconditional_ladder :
    (Nat.Prime secp256k1.p ∧ Nat.Prime secp256k1.n ∧ Nat.Prime secp256k1_q_twist ∧
     Nat.Prime roasbeefTwistOptB11.p ∧ Nat.Prime roasbeefTwistOptB11.n ∧ Nat.Prime qTwRoasbeefTwistOpt ∧
     Nat.Prime p521_p ∧ Nat.Prime p521_n ∧ Nat.Prime p521_q_twist) ∧
    (2 ^ 127 * secp256k1.n < roasbeefTwistOptB11.n ∧
     2 ^ 137 * roasbeefTwistOptB11.n < p521_n ∧
     2 ^ 163 * secp256k1_q_twist < qTwRoasbeefTwistOpt ∧
     2 ^ 77 * qTwRoasbeefTwistOpt < p521_q_twist) ∧
    (2 ^ 139 < Nat.choose 170 46 ∧
     2 ^ 208 < Nat.choose 256 67 ∧
     2 ^ 282 < Nat.choose 348 90 ∧
     2 ^ 141 < Nat.choose 192 42 ∧
     2 ^ 204 < Nat.choose 288 58 ∧
     2 ^ 271 < Nat.choose 390 75) ∧
    ((1979791181 : ℕ) < 17046077302411 ∧
     (17046077302411 : ℕ) < 482106187488880783 ∧
     (123121431443729940 : ℕ) < 26981184434653034496 ∧
     (26981184434653034496 : ℕ) < 1477294451229287448576) := by
  have hpc := secp256k1_and_p521_semaev_pc_and_macaulay_floors.1
  have h384 := secp384k1_macaulay_and_sparse_arithmetic
  exact ⟨⟨Secp256k1.p_prime, Secp256k1.n_prime, secp256k1_q_twist_prime,
          roasbeefTwistOptB11_p_prime, roasbeefTwistOptB11_n_prime, qTwRoasbeefTwistOpt_prime,
          p521_p_prime, p521_n_prime, p521_q_twist_prime⟩,
         ⟨by decide, by decide, by decide, by decide⟩,
         ⟨hpc.1, h384.1, hpc.2.2.1, hpc.2.1, h384.2.1, hpc.2.2.2⟩,
         ⟨by decide, by decide, by decide, by decide⟩⟩

end Secp384k1Fortress.Proofs
