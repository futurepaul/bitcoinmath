module

public import RhoFloor.Secp256k1
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Formalizing Classical Boolean Circuit ECDLP Hardness on `Cslib`

This module states the concrete (`secp256k1`) and asymptotic (good prime-order elliptic curves)
Boolean-circuit ECDLP hardness conjectures on top of `Cslib.Circuits.Circuit Boolean.signature`
(De Morgan fan-in-2 multi-output Boolean circuits) and Mathlib's `WeierstrassCurve`.

## Design choices (avoiding known traps)

1. **Non-uniform per-curve preprocessing vs. curve-as-input:**
   * In RAM / AI-GGM / multi-target batch models, a *fixed-curve* non-uniform attacker on
     `secp256k1` can hardcode `S = n^(1/3)` distinguished-point endpoints and run `T = O(n^(1/3))`
     online walk steps with random-access table lookups (Bernstein–Lange 2013 / Corrigan-Gibbs–Kogan
     2018), achieving `S = T = Õ(2^(ℓ/3)) ≈ Õ(2^85.3)` — **beating** online Pollard's Rho (`2^128`)!
     *(Note: for a single-instance combinational DAG `BoolCircuit 513 256` without RAM, duplicating
     an `Ω(S)` multiplexer on each of `T` sequential steps would cost `Ω(S · T)` gates, though
     `2^85.3` remains the conservative non-uniform preprocessing target.)*
   * Therefore, Pollard's Rho optimality (`c = 1/2`) is stated for **curve-as-input** circuits
     `C : BoolCircuit (curveInputBits ℓ) ℓ` that must work across all good `ℓ`-bit curves
     (defeating per-curve preprocessing), while the fixed-curve conjecture allows any `c > 0`.
2. **Good-curve validity (`GoodCurve`):**
   Excludes smooth orders (Pohlig–Hellman), anomalous curves `r = p` (Smart / Semaev /
   Satoh–Araki), small embedding degrees (MOV / Frey–Rück), and non-prime extension fields
   (GHS Weil descent). We formally prove that Bitcoin's `secp256k1` satisfies `GoodCurve`
   with `ℓ = 256` and embedding degree threshold `2^128` (`secp256k1GoodCurve`).
-/

@[expose] public section

namespace RhoFloor.CircuitDefs

open Cslib.Circuits
open RhoFloor.Secp256k1

/-! ## 1. Fixed-width binary encodings -/

/-- Little-endian `w`-bit encoding of a natural number. -/
def encodeNat (w : ℕ) (x : ℕ) : Fin w → Bool :=
  fun i => x.testBit i.val

/-- Little-endian decoding of a `w`-bit vector to a natural number. -/
def decodeNat {w : ℕ} (bits : Fin w → Bool) : ℕ :=
  ∑ i : Fin w, if bits i then 2 ^ i.val else 0

theorem decodeNat_encodeNat (w x : ℕ) (hx : x < 2 ^ w) :
    decodeNat (encodeNat w x) = x := by
  induction w generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [decodeNat]
  | succ w ih =>
    unfold decodeNat encodeNat
    rw [Fin.sum_univ_succ]
    have hlt : x / 2 < 2 ^ w := by rw [pow_succ'] at hx; omega
    have hrec := ih (x / 2) hlt
    unfold decodeNat encodeNat at hrec
    have hshift :
        (∑ i : Fin w, if x.testBit i.succ.val then 2 ^ i.succ.val else 0) =
          2 * (∑ i : Fin w, if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htb : x.testBit (i.val + 1) = (x / 2).testBit i.val := by
        rw [Nat.testBit_div_two]
      simp only [Fin.val_succ, htb, pow_succ']
      split_ifs <;> ring
    rw [hshift, hrec]
    have h0 : x.testBit 0 = (x % 2 == 1) := by
      rw [Nat.testBit_zero]; cases h : x % 2 with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk; simp
    simp only [Fin.val_zero, pow_zero, h0]
    cases h : x % 2 with
    | zero => simp; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp; omega

theorem encodeNat_injective_on {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w)
    (h : encodeNat w x = encodeNat w y) : x = y := by
  have := congrArg decodeNat h
  rwa [decodeNat_encodeNat w x hx, decodeNat_encodeNat w y hy] at this

/-- Encode an affine point on a curve over `ZMod q` (with `q < 2^w`) into `2*w + 1` bits:
bit `0` is `false` for `0` (infinity) and `true` for affine `(x, y)`, followed by `x.val`
and `y.val` in little-endian `w`-bit representation. -/
def encodeAffinePoint {q : ℕ} [Fact q.Prime] {W : WeierstrassCurve.Affine (ZMod q)}
    (w : ℕ) (P : W.Point) : Fin (2 * w + 1) → Bool :=
  fun i =>
    match P with
    | 0 => false
    | .some x y _ =>
      if i.val = 0 then true
      else if i.val ≤ w then x.val.testBit (i.val - 1)
      else y.val.testBit (i.val - 1 - w)

theorem encodeAffinePoint_injective {q : ℕ} [Fact q.Prime] {W : WeierstrassCurve.Affine (ZMod q)}
    (w : ℕ) (hq : q < 2 ^ w) :
    Function.Injective (encodeAffinePoint (W := W) w) := by
  intro P Q hPQ
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hns =>
      have h0 := congrFun hPQ ⟨0, by omega⟩
      simp [encodeAffinePoint] at h0
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      have h0 := congrFun hPQ ⟨0, by omega⟩
      simp [encodeAffinePoint] at h0
    | some x₂ y₂ h₂ =>
      have hx : x₁.val = x₂.val := by
        apply encodeNat_injective_on (w := w)
          (lt_trans (ZMod.val_lt x₁) hq) (lt_trans (ZMod.val_lt x₂) hq)
        funext j
        have hj := congrFun hPQ ⟨j.val + 1, by omega⟩
        have hne : j.val + 1 ≠ 0 := by omega
        have hle : j.val + 1 ≤ w := by omega
        simpa [encodeAffinePoint, encodeNat, hne, hle] using hj
      have hy : y₁.val = y₂.val := by
        apply encodeNat_injective_on (w := w)
          (lt_trans (ZMod.val_lt y₁) hq) (lt_trans (ZMod.val_lt y₂) hq)
        funext j
        have hj := congrFun hPQ ⟨j.val + 1 + w, by omega⟩
        have hne : j.val + 1 + w ≠ 0 := by omega
        have hgt : ¬(j.val + 1 + w ≤ w) := by omega
        have hsub : j.val + 1 + w - 1 - w = j.val := by omega
        simpa [encodeAffinePoint, encodeNat, hne, hgt, hsub] using hj
      have hx' : x₁ = x₂ := ZMod.val_injective q hx
      have hy' : y₁ = y₂ := ZMod.val_injective q hy
      subst hx'; subst hy'; rfl

/-! ## 2. Boolean circuits (`Cslib` De Morgan fan-in-2 basis) -/

/-- A multi-output De Morgan fan-in-2 Boolean circuit with `m` input bits and `k` output bits. -/
abbrev BoolCircuit (m k : ℕ) : Type :=
  Circuit Boolean.signature m k

/-- Evaluate a `BoolCircuit` under the standard Boolean interpretation. -/
def evalBool {m k : ℕ} (C : BoolCircuit m k) (x : Fin m → Bool) : Fin k → Bool :=
  C.eval Boolean.interpretation x

/-! ## 3. Concrete Bitcoin `secp256k1` Boolean-circuit ECDLP definitions & targets -/

/-- Canonical 513-bit encoding of an element of `Secp256k1.Subgroup`. -/
def encodeSecpPoint (P : Secp256k1.Subgroup) : Fin 513 → Bool :=
  encodeAffinePoint 256 P.1

theorem encodeSecpPoint_injective : Function.Injective encodeSecpPoint := by
  intro P Q h
  exact Subtype.ext (encodeAffinePoint_injective 256 Secp256k1.p_bit_bounds.2 h)

/-- Circuit `C` solves `secp256k1` ECDLP on scalar `x : ZMod n`. -/
def solvesSecpAt (C : BoolCircuit 513 256) (x : ZMod n) : Prop :=
  (decodeNat (evalBool C (encodeSecpPoint (x • Secp256k1.gen))) : ZMod n) = x

/-- Set of scalars `x : ZMod n` on which `C` recovers `x` from `x • G`. -/
noncomputable def secpSuccessSet (C : BoolCircuit 513 256) : Finset (ZMod n) :=
  open Classical in
  Finset.univ.filter (solvesSecpAt C)

/-- Number of scalars `x : ZMod n` on which `C` recovers `x` from `x • G`. -/
noncomputable def secpSuccessCount (C : BoolCircuit 513 256) : ℕ :=
  (secpSuccessSet C).card

/-- `C` solves `secp256k1` ECDLP with probability at least `pNum / pDen` over uniform `x : ZMod n`
(written without division as `pNum * n ≤ pDen * secpSuccessCount C`). -/
def SolvesSecpWithProb (C : BoolCircuit 513 256) (pNum pDen : ℕ) : Prop :=
  pNum * n ≤ pDen * secpSuccessCount C

/-- `C` solves `secp256k1` ECDLP on every scalar `x : ZMod n`. -/
def SolvesSecpExact (C : BoolCircuit 513 256) : Prop :=
  ∀ x : ZMod n, solvesSecpAt C x

theorem SolvesSecpExact.withHalfProb {C : BoolCircuit 513 256} (h : SolvesSecpExact C) :
    SolvesSecpWithProb C 1 2 := by
  unfold SolvesSecpWithProb secpSuccessCount secpSuccessSet
  classical
  have hcard : (Finset.univ.filter (solvesSecpAt C)).card = n := by
    rw [Finset.filter_true_of_mem (fun x _ => h x), Finset.card_univ, ZMod.card]
  rw [hcard]
  omega

/-- **Concrete `secp256k1` non-uniform circuit floor (parameterized by gate bound `B`):**
Every De Morgan fan-in-2 Boolean circuit solving `secp256k1` ECDLP with probability `≥ 1/2`
has at least `B` gates.

* For `B = 2^85`: plausible fixed-curve non-uniform target (just below the Bernstein–Lange
  distinguished-point ceiling `Õ(n^(1/3)) ≈ Õ(2^85.3)`).
* For `B = 2^126`: **too strong** for fixed-curve non-uniform circuits due to `Õ(n^(1/3))`
  preprocessing; Pollard's Rho optimality (`2^128`) belongs in the curve-as-input / uniform
  model below. -/
def ConcreteSecp256k1CircuitFloor (B : ℕ) : Prop :=
  ∀ C : BoolCircuit 513 256, SolvesSecpWithProb C 1 2 → B ≤ C.size

/-! ## 4. Asymptotic good-curve family and Pollard's Rho optimality targets -/

/-- A cryptographically sound `ℓ`-bit prime-field elliptic curve instance `(p, W, G)` excluding
all known classical weak-curve classes:
* prime field `𝔽_p` with `2^(ℓ-1) ≤ p < 2^ℓ` (rules out small-char / Weil descent);
* nonsingular Weierstrass curve `W / 𝔽_p` (`W.Δ ≠ 0`);
* base point `G ≠ 0` of `ℓ`-bit prime order `r = addOrderOf G` (rules out Pohlig–Hellman);
* non-anomalous `r ≠ p` (rules out Smart / Semaev / Satoh–Araki);
* large embedding degree `kMin ℓ ≤ orderOf (p : ZMod r)` (rules out MOV / Frey–Rück). -/
structure GoodCurve (kMin : ℕ → ℕ) (ℓ : ℕ) where
  p : ℕ
  [p_prime : Fact p.Prime]
  p_bounds : 2 ^ (ℓ - 1) ≤ p ∧ p < 2 ^ ℓ
  W : WeierstrassCurve (ZMod p)
  W_elliptic : W.Δ ≠ 0
  G : W.toAffine.Point
  G_ne_zero : G ≠ 0
  r : ℕ
  [r_prime : Fact r.Prime]
  r_bounds : 2 ^ (ℓ - 1) ≤ r ∧ r < 2 ^ ℓ
  r_nsmul_G : r • G = 0
  non_anomalous : r ≠ p
  large_embedding_degree : kMin ℓ ≤ orderOf (p : ZMod r)

attribute [instance] GoodCurve.p_prime GoodCurve.r_prime

/-- Bitcoin's `secp256k1` is a verified member of `GoodCurve (fun ℓ => 2 ^ (ℓ / 2)) 256`. -/
def secp256k1GoodCurve : GoodCurve (fun ℓ => 2 ^ (ℓ / 2)) 256 where
  p := Secp256k1.p
  p_prime := ⟨Secp256k1.p_prime⟩
  p_bounds := Secp256k1.p_bit_bounds
  W := Secp256k1.curve
  W_elliptic := Secp256k1.curve_Δ_ne_zero
  G := Secp256k1.G
  G_ne_zero := Secp256k1.G_ne_zero
  r := Secp256k1.n
  r_prime := ⟨Secp256k1.n_prime⟩
  r_bounds := Secp256k1.n_bit_bounds
  r_nsmul_G := Secp256k1.n_nsmul_G
  non_anomalous := Secp256k1.n_ne_p
  large_embedding_degree := by
    have h1 : (2 : ℕ) ^ (256 / 2) ≤ 2 ^ 253 := by decide
    exact le_trans h1 (le_of_lt Secp256k1.embedding_degree_gt)

/-- Total input bits for a curve-as-input `ℓ`-bit ECDLP instance:
`p` (`ℓ` bits) + 5 Weierstrass coefficients (`5ℓ` bits) + `G` (`2ℓ + 1` bits)
+ challenge `Q` (`2ℓ + 1` bits) = `10ℓ + 2` bits. -/
def curveInputBits (ℓ : ℕ) : ℕ := 10 * ℓ + 2

/-- Pack an `ℓ`-bit curve instance `(p, W, G, Q)` into `10ℓ + 2` bits. -/
def encodeCurveInstance {kMin : ℕ → ℕ} {ℓ : ℕ} (E : GoodCurve kMin ℓ)
    (Q : E.W.toAffine.Point) :
    Fin (curveInputBits ℓ) → Bool :=
  fun i =>
    if i.val < ℓ then E.p.testBit i.val
    else if i.val < 2 * ℓ then E.W.a₁.val.testBit (i.val - ℓ)
    else if i.val < 3 * ℓ then E.W.a₂.val.testBit (i.val - 2 * ℓ)
    else if i.val < 4 * ℓ then E.W.a₃.val.testBit (i.val - 3 * ℓ)
    else if i.val < 5 * ℓ then E.W.a₄.val.testBit (i.val - 4 * ℓ)
    else if h6 : i.val < 6 * ℓ then E.W.a₆.val.testBit (i.val - 5 * ℓ)
    else if hG : i.val < 8 * ℓ + 1 then
      encodeAffinePoint (W := E.W.toAffine) ℓ E.G ⟨i.val - 6 * ℓ, by omega⟩
    else
      encodeAffinePoint (W := E.W.toAffine) ℓ Q ⟨i.val - (8 * ℓ + 1), by
        have hi : i.val < 10 * ℓ + 2 := i.isLt
        omega⟩

/-- Number of scalars `x : Fin E.r` on which a curve-as-input circuit `C` solves ECDLP for `E`. -/
noncomputable def curveSuccessCount {kMin : ℕ → ℕ} {ℓ : ℕ} (E : GoodCurve kMin ℓ)
    (C : BoolCircuit (curveInputBits ℓ) ℓ) : ℕ :=
  open Classical in
  (Finset.univ.filter fun x : Fin E.r =>
    (decodeNat (evalBool C (encodeCurveInstance E (x.val • E.G))) % E.r) = x.val).card

/-- A curve-as-input circuit `C` solves ECDLP with probability `≥ pNum / pDen` on EVERY good
`ℓ`-bit curve `E`. -/
def SolvesAllGoodCurves {kMin : ℕ → ℕ} {ℓ : ℕ}
    (C : BoolCircuit (curveInputBits ℓ) ℓ) (pNum pDen : ℕ) : Prop :=
  ∀ E : GoodCurve kMin ℓ, pNum * E.r ≤ pDen * curveSuccessCount E C

/-- **Asymptotic Exponential ECDLP Conjecture (curve-as-input, implies `NP ⊄ P/poly` and `P ≠ NP`):**
There exists a constant `c > 0` such that for all sufficiently large `ℓ`, every Boolean circuit
solving ECDLP on all good `ℓ`-bit curves with probability `≥ 1/2` has size at least `2^(cℓ)`. -/
def AsymptoticExpECDLP (kMin : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ ℓ ≥ L₀,
    ∀ C : BoolCircuit (curveInputBits ℓ) ℓ,
      SolvesAllGoodCurves (kMin := kMin) C 1 2 →
      (2 : ℝ) ^ (c * (ℓ : ℝ)) ≤ (C.size : ℝ)

/-- **Asymptotic Pollard's Rho Optimality Conjecture (curve-as-input, tight exponent `c = 1/2`):**
For every `ε > 0`, for all sufficiently large `ℓ`, every Boolean circuit solving ECDLP on all
good `ℓ`-bit curves with probability `≥ 1/2` has size at least `2^((1/2 - ε)ℓ)`.
Up to subexponential / polynomial factors (and curve-specific constant symmetries such as
negation `√2` or `secp256k1`'s GLV `√6`), Pollard's Rho is optimal. -/
def AsymptoticRhoFloor (kMin : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ ℓ ≥ L₀,
    ∀ C : BoolCircuit (curveInputBits ℓ) ℓ,
      SolvesAllGoodCurves (kMin := kMin) C 1 2 →
      (2 : ℝ) ^ (((1 : ℝ) / 2 - ε) * (ℓ : ℝ)) ≤ (C.size : ℝ)

/-- Sanity check: tight Rho optimality (`c = 1/2`) implies exponential hardness (`∃ c > 0`). -/
theorem asymptoticRhoFloor_implies_exp (kMin : ℕ → ℕ) (h : AsymptoticRhoFloor kMin) :
    AsymptoticExpECDLP kMin := by
  obtain ⟨L₀, hL⟩ := h ((1 : ℝ) / 4) (by norm_num)
  refine ⟨(1 : ℝ) / 4, by norm_num, L₀, fun ℓ hℓ C hC => ?_⟩
  have hbound := hL ℓ hℓ C hC
  have hcoeff : ((1 : ℝ) / 2 - (1 : ℝ) / 4) = (1 : ℝ) / 4 := by norm_num
  rwa [hcoeff] at hbound

end RhoFloor.CircuitDefs
