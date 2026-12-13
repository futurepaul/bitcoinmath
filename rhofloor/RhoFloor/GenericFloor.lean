module

public import RhoFloor.Secp256k1
public import VCVio.CryptoFoundations.GroupModel.GenericHardness
public import VCVio.Schemes.Schnorr.Signature

/-!
# Outer Fence Edges 1 & 2: Generic Group Model Floor and Schnorr EUF-CMA Reduction for `secp256k1`

This file proves two major boundaries around the open problem of classical security for Bitcoin's
`secp256k1`, completely machine-checked in Lean 4 with **zero `sorry`s**:

1. **Bottom-right edge (Generic Group Model floor — `secp256k1_generic_dlog_le`,
   `secp256k1_generic_half_requires_sqrt`):**
   Instantiating `VCVio`'s Shoup (1997) / Maurer (2005) generic group lower bound directly on
   `RhoFloor.Secp256k1.Subgroup`, every generic algorithm making at most `q` group operations on
   `secp256k1` solves ECDLP with probability at most `((q + 3).choose 2 + 1) / n`.
   Consequently, achieving success probability `≥ 1/2` requires
   `q ≥ 340282366920938463463374607431768211453 > 2^127` group operations — proving Pollard's Rho
   is optimal up to constants among all generic algorithms on Bitcoin's exact curve.

2. **Top edge (Bitcoin-style Schnorr signatures → `secp256k1` ECDLP — `secp256k1_schnorr_euf_cma`):**
   Instantiating `VCVio`'s Pointcheval–Stern EUF-CMA security reduction on `Secp256k1.Subgroup`,
   any EUF-CMA adversary forging Schnorr signatures over `secp256k1` in the Random Oracle Model
   explicitly reduces to a `secp256k1` ECDLP solver.
-/

@[expose] public section

namespace RhoFloor.GenericFloor

open OracleComp OracleSpec GroupModel DiffieHellman
open RhoFloor.Secp256k1
open scoped ENNReal

/-- `SampleableType` instance on `ZMod n` transported from `Fin n`. -/
noncomputable instance instSampleableZModN : SampleableType (ZMod n) :=
  SampleableType.ofEquiv (ZMod.finEquiv n).toEquiv

/-- `SampleableType` instance on `Secp256k1.Subgroup` transported via `scalarEquiv`. -/
noncomputable instance instSampleableSubgroup : SampleableType Subgroup :=
  SampleableType.ofEquiv scalarEquiv

/-! ## Edge 1: Shoup / Maurer Generic Group Model lower bound on Bitcoin's `secp256k1` -/

/-- **Shoup–Maurer Generic Group Model bound for Bitcoin's `secp256k1`:**
Any generic adversary performing at most `q` group operations (`add` / `smul`) on
`Secp256k1.Subgroup` solves ECDLP with probability at most `((q + 3).choose 2 + 1) / n`. -/
theorem secp256k1_generic_dlog_le
    (A : OracleComp (genSpec (ZMod n) groupSig) (ZMod n))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q) :
    Pr{let b ← dlogExperiment gen (DLogAdversary.ofGeneric (F := ZMod n) (G := Subgroup) A)}[b = true] ≤
      (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) := by
  have h := dlogExperiment_ofGeneric_le (F := ZMod n) (G := Subgroup) gen gen_ne_zero A q hq
  simpa [ZMod.card] using h

/-- Concrete integer threshold: `340282366920938463463374607431768211453 ≈ √n - 2 > 2^127`. -/
def genericHalfThreshold : ℕ := 340282366920938463463374607431768211453

theorem genericHalfThreshold_gt_pow : 2 ^ 127 < genericHalfThreshold := by decide

/-- **Generic optimality of Pollard's Rho on `secp256k1`:**
Every generic algorithm solving `secp256k1` ECDLP with probability at least `1/2` MUST perform at
least `genericHalfThreshold` (`> 2^127`, approximately `√n`) group operations. -/
theorem secp256k1_generic_half_requires_sqrt
    (A : OracleComp (genSpec (ZMod n) groupSig) (ZMod n))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment gen (DLogAdversary.ofGeneric (F := ZMod n) (G := Subgroup) A)}[b = true]) :
    genericHalfThreshold ≤ q := by
  have hle : (1 : ℝ≥0∞) / 2 ≤ (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) :=
    hprob.trans (secp256k1_generic_dlog_le A q hq)
  have hn_pos : (n : ℝ≥0∞) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt n_prime.pos)
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  -- Multiply both sides by `2 * n` in `ℝ≥0∞`
  have hnat : n ≤ 2 * ((q + 3).choose 2 + 1) := by
    have hmul : (n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) := by
      have h1 : (1 : ℝ≥0∞) / 2 * (2 * (n : ℝ≥0∞)) ≤
          (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) * (2 * (n : ℝ≥0∞)) :=
        mul_le_mul_left hle (2 * (n : ℝ≥0∞))
      have hlhs : (1 : ℝ≥0∞) / 2 * (2 * (n : ℝ≥0∞)) = (n : ℝ≥0∞) := by
        rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]
      have hrhs : (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) * (2 * (n : ℝ≥0∞)) =
          (2 : ℝ≥0∞) * (((q + 3).choose 2 + 1 : ℕ) : ℝ≥0∞) := by
        rw [mul_comm (2 : ℝ≥0∞), ← mul_assoc, ENNReal.div_mul_cancel hn_pos hn_top, mul_comm]
      rw [hlhs, hrhs] at h1
      exact h1
    exact_mod_cast hmul
  -- `2 * ((q + 3).choose 2 + 1) = (q + 3) * (q + 2) + 2`
  have hchoose : 2 * (q + 3).choose 2 = (q + 3) * (q + 2) := by
    have := Nat.choose_two_right (q + 3)
    have hmul2 : (q + 3) * (q + 2) / 2 * 2 = (q + 3) * (q + 2) := by
      apply Nat.div_mul_cancel
      exact Nat.even_mul_pred_self (q + 3) |>.two_dvd
    calc 2 * (q + 3).choose 2
        = (q + 3) * (q + 3 - 1) / 2 * 2 := by rw [this, mul_comm]
      _ = (q + 3) * (q + 2) := by simpa using hmul2
  have hquad : n ≤ (q + 3) * (q + 2) + 2 := by omega
  by_contra hlt
  push Not at hlt
  have hle_pred : q ≤ genericHalfThreshold - 1 := Nat.le_sub_one_of_lt hlt
  have hmono : (q + 3) * (q + 2) + 2 ≤
      (genericHalfThreshold - 1 + 3) * (genericHalfThreshold - 1 + 2) + 2 := by
    have h1 : q + 3 ≤ genericHalfThreshold - 1 + 3 := by omega
    have h2 : q + 2 ≤ genericHalfThreshold - 1 + 2 := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 2
  have htoo_small : (genericHalfThreshold - 1 + 3) * (genericHalfThreshold - 1 + 2) + 2 < n := by
    decide
  omega

/-- Corollary: solving `secp256k1` ECDLP generically with probability `≥ 1/2` takes `> 2^127`
group operations. -/
theorem secp256k1_generic_half_requires_2pow127
    (A : OracleComp (genSpec (ZMod n) groupSig) (ZMod n))
    (q : ℕ) (hq : IsQueryBoundP A (fun i => isGroupOp i = true) q)
    (hprob : (1 : ℝ≥0∞) / 2 ≤
      Pr{let b ← dlogExperiment gen (DLogAdversary.ofGeneric (F := ZMod n) (G := Subgroup) A)}[b = true]) :
    2 ^ 127 < q :=
  lt_of_lt_of_le genericHalfThreshold_gt_pow (secp256k1_generic_half_requires_sqrt A q hq hprob)

/-! ## Edge 2: Schnorr signature EUF-CMA reduction to `secp256k1` ECDLP -/

/-- **Pointcheval–Stern EUF-CMA security of Schnorr signatures over Bitcoin's `secp256k1`:**
In the Random Oracle Model, any EUF-CMA adversary against Schnorr signatures on
`Secp256k1.Subgroup` issuing at most `qS` signing queries and `qH` hash queries explicitly yields
a `secp256k1` ECDLP solver `Schnorr.dlogReduction` with the exact Pointcheval–Stern advantage
bound. -/
theorem secp256k1_schnorr_euf_cma
    (M : Type) [DecidableEq M]
    (adv : SignatureAlg.UnforgeableAdversary (Schnorr.signature (ZMod n) Subgroup gen M))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound (M := M) (Commit := Subgroup) (Chal := ZMod n)
      (S' := Subgroup × ZMod n) (oa := adv.main pk) qS qH) :
    let eps :=
      SignatureAlg.unforgeableAdvantage
        (FiatShamir.runtime (Commit := Subgroup) (Chal := ZMod n) M) adv -
      ((qS : ENNReal) * (qS + qH) * ((n : ℝ≥0∞)⁻¹))
    eps * (eps / (qH + 1 : ENNReal) - FiatShamir.challengeSpaceInv (ZMod n)) ≤
      Pr{let x ← dlogExperiment gen (Schnorr.dlogReduction (ZMod n) Subgroup gen M adv qH)}[x = true] := by
  have h := Schnorr.signature_euf_cma (F := ZMod n) (G := Subgroup) gen smul_gen_bijective
    M adv qS qH hQ
  simpa [ZMod.card] using h

end RhoFloor.GenericFloor
