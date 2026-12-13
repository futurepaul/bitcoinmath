module

public import RhoFloor.P521UnconditionalECPP
public import RhoFloor.P521UnconditionalWeil
public import RhoFloor.Frontier.Track16

/-!
# 100% Unconditional All-`m` Lang–Frobenius–Trace Exact Sequence on Literal NIST `P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (axioms strictly within
`[propext, Classical.choice, Quot.sound]`) combines our kernel-verified ECPP primality
(`RhoFloor.P521UnconditionalECPP.p521_n_prime`) and unconditional cofactor-1 cardinality
(`RhoFloor.P521UnconditionalWeil.p521_cofactor_one_card_and_sum`) with Track 16's all-`m` Lang
exact sequence (`RhoFloor.Frontier.Track16.lang_exact_sequence_all_m`), establishing the exact
NIST `P-521` (`secp521r1`, `y² = x³ - 3x + b` over `𝔽_{2^521 - 1}`) peer to
`Track16.secp256k1_lang_exact_sequence_all_m`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536

namespace RhoFloor.P521UnconditionalLang

open scoped BigOperators Classical
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.Frontier.Track16

private lemma fintype_card_of_nat_card {α : Type*} {inst : Fintype α} {n : ℕ}
    (h : Nat.card α = n) : @Fintype.card α inst = n :=
  (@Nat.card_eq_fintype_card α inst).symm.trans h

/-- **100% Unconditional Concrete NIST `P-521` All-`m` Exact Lang–Frobenius–Trace Sequence
(Resolving `p521_n ∣ m` and `p521_p ∣ m` Completely):**
Exact `P-521` peer to `Track16.secp256k1_lang_exact_sequence_all_m`. For EVERY `m ≥ 1` and EVERY
finite extension `K / ZMod p521_p` of cardinality `p521_p ^ m`, `tracePt K m` is surjective onto
`P-521(𝔽_p)` and `im(langPt K) = ker(tracePt K m)` with section `R`, exact `p521_n`-vs-`0` coset
fibers, and exact all-`m` Lang-character Fourier identity. -/
theorem p521_lang_exact_sequence_all_m
    {m : ℕ} (hm : 1 ≤ m)
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p521_p) K]
    (hcardK : Fintype.card K = p521_p ^ m) :
    (tracePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K m).range =
      (baseChangePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K).range ∧
    (langPt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K).range =
      (tracePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K m).ker ∧
    ∃ R : ((shortWeierstrass (-3 : ZMod p521_p)
            (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p)).Point →
        ((shortWeierstrass (-3 : ZMod p521_p)
            (p521_b : ZMod p521_p)).toAffine.baseChange K).Point,
      (∀ P₀, tracePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K m (R P₀) =
        baseChangePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K P₀) ∧
      (∀ (P : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange K).Point)
          (P₀ : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p)).Point),
        (Finset.univ.filter fun Q =>
            langPt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K Q = P - R P₀).card =
          if tracePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K m P =
            baseChangePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K P₀
          then p521_n else 0) ∧
      (∀ (f : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange K).Point → ℂ)
          (χ : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p)).Point → ℂ),
        (∑ P : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange K).Point,
          ∑ P₀ : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p)).Point,
            if tracePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K m P =
              baseChangePt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K P₀
            then f P * χ P₀ else 0) =
        ((p521_n : ℝ) : ℂ)⁻¹ *
          ∑ P₀ : ((shortWeierstrass (-3 : ZMod p521_p)
              (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p)).Point,
            χ P₀ * ∑ Q : ((shortWeierstrass (-3 : ZMod p521_p)
                (p521_b : ZMod p521_p)).toAffine.baseChange K).Point,
              f (langPt (a := (-3 : ZMod p521_p)) (b := (p521_b : ZMod p521_p)) K Q + R P₀)) := by
  have hp5 : 5 ≤ p521_p := by decide
  have hn3 : 3 ≤ p521_n := by decide
  have hbase_eq :
      (shortWeierstrass (-3 : ZMod p521_p)
        (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p) =
      p521_affCurve := by
    have h1 :
        (shortWeierstrass (-3 : ZMod p521_p)
          (p521_b : ZMod p521_p)).baseChange (ZMod p521_p) = p521_curve := by
      unfold shortWeierstrass p521_curve WeierstrassCurve.baseChange WeierstrassCurve.map
      simp
    exact congrArg WeierstrassCurve.toAffine h1
  have hcard : Nat.card ((shortWeierstrass (-3 : ZMod p521_p)
      (p521_b : ZMod p521_p)).toAffine.baseChange (ZMod p521_p)).Point = p521_n := by
    rw [hbase_eq]
    exact RhoFloor.P521UnconditionalWeil.p521_cofactor_one_card_and_sum.1
  obtain ⟨h1, h2, R, hR1, hR2, hR3⟩ :=
    lang_exact_sequence_all_m hp5 hn3 hm p521_curve_Δ_ne_zero
      (fintype_card_of_nat_card hcard) K hcardK
  refine ⟨h1, h2, R, hR1, ?_, ?_⟩
  · intro P P₀; convert hR2 P P₀
  · intro f χ; convert hR3 f χ

end RhoFloor.P521UnconditionalLang
