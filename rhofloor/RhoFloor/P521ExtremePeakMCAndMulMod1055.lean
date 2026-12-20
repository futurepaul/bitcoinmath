module
public import RhoFloor.P521NovelRecordPush
public import RhoFloor.P521MulMod1055Cert
/-!
# Shield 52 — `P521ExtremePeakMCAndMulMod1055`:
Canonical NIST `P-521` `MulMod` Past `1,054` → **`1,055 ≤ MC`, `1,055 ≤ B₂ NL`, `1,055 ≤ binaryGateCount`,
`1,066 ≤ C.size`** (`k = 16`, `D = 519 + 16 = 535`, Plücker `D + r − 1 = 535 + 521 − 1`), and an Honest
Target A Margin Audit of Shield 48's Curve/Protocol Records

## Target B — new repository records (all on the canonical valid domain `0 ≤ x, y < 2^521 − 1`)

| record (NIST `P-521` `(x, y) ↦ (x·y) mod (2^521 − 1)`) | Shield 41 (old) | **Shield 52 (new)** |
|---|---|---|
| `MC` (`Track38.MCCircuit`, AND/XOR/1, arbitrary depth) | `1,054` | **`1,055`** |
| `B₂` nonlinear gate count (`Track38.B2Circuit`) | `1,054` | **`1,055`** |
| `binaryGateCount` (`Cslib` De Morgan `BoolCircuit`) | `1,054` | **`1,055`** |
| `C.size` (binary gates + `11` Markov NOT gates) | `1,065` | **`1,066`** |

### Mechanism (`k = 15 → k = 16`)
* **`535`-dim quarter face** `x < 2^519, y < 2^16`. Its `521`-bit `faceRow` on `p521MulBits` is the
  certified constant `p521QuarterVal16` (odd Hamming weight `249`). The row is computed by the
  **even/odd `y` split**: `y = 2 y'` (`y' < 2^15`) contributes Track 38's certified `k = 15` row rotated
  by one bit (`bitZ2_mul_two_pow_mod_p521`), and the `32,768` odd `y = u` contribute
  `⊕_{odd u < 2^16} p521OddU16 u` (`p521_k16_odd_xor_cert`, leaf module `P521MulMod1055Cert`).
* **Exact soundness of `p521OddU16`** for every odd `u < 2^16` (`p521OddU16_sound`): Track 38's
  strict-forced single-`D`-loop strip algorithm (`P521Cert15.p521OddU15`) with the suffix-XOR widened
  to `16` doubling steps, re-proved here against `StripEngine.suffXorNo0_buildA_spec (steps := 16)`.
* **Full span** of the `521` cyclic rotations (`p521RotFace16 s`, all `535`-dim faces inside
  `ValidP521Pair`) from the kernel-certified `F₂[X]/(X^521 − 1)` inverse `p521RotInvMask16`
  (weight `273`): `combineRot521Tree p521QuarterVal16 p521RotInvMask16 10 0 = 1`.
* **`536`-dim Gauss half-face** `x < 2^520, y < 2^16` with `faceRow ≡ 1`: `65535!` is a quadratic
  non-residue mod `p` (`p521_fact16_cert`: `prodTreeMod521 16 0 = 65535! mod p` together with the
  witness `w16² ≡ −65535! (mod p)`), so every nonzero `c ⊥ (D+1)`-faces has `Σ c = 0`.
* **Plücker 6-tuple** on `a_s = {x_{s+1..s+518}} ∪ {y_1..y_15}` (`533` common coordinates) with vertices
  `x_s, x_{s+519}, y_0, y_16`: the five rotated faces `F₀₂, F₁₂, F₀₃, F₁₃` evaluate to `u_s, u_{s+1},
  u_{s+1}, u_{s+2}` and `F₀₁` (rotated `2^15`-half face) to `0`, exactly as in Shield 41 with `k = 15`.
  `mc_ge_add_sub_one_of_plucker_obstruction (D := 535)` then yields `1,055`.

### Kernel certificate cost (measured, guardrail `CPUQuota=150%`, `LEAN_NUM_THREADS=1`, `MemoryMax=6G`)
* `RhoFloor.P521MulMod1055Cert` (`32,768` leaves `p521OddU16 u`, `32`-leaf chunks for `u < 2^15`,
  `16`-leaf chunks for `2^15 < u < 2^16`: `1,536` `decide +kernel` chunk theorems (`512 × 32` + `1,024 × 16`
  leaves) lifted by `512` XOR-tree combination theorems to `d = 15`): **`303 s` wall, `776 MiB` peak RSS**,
  `0` errors, `0` warnings.
* This module: kernel work limited to `p521_fact16_cert`, the odd-weight/`< 2^521` facts and the rotation
  inverse (already certified in the leaf); everything else is ordinary elaboration.

## Target A — honest margin audit (no new curve/protocol records in this module)
Shield 48 (`P521AndSecp256k1ExtremeMCRecords`) holds the repository records `isValidP521X ≥ 118`,
`isValidSecpX ≥ 53`, `P-521` Taproot `≥ 47`, BIP-340 `≥ 45`, `x₀/x₅₂₀ ≥ 47`, any-bit `≥ 39`,
`p521SmulLow ≥ 98`, secp Taproot `≥ 21`, BIP-340 `≥ 19`, `x₀/x₅₂₀ ≥ 21`, any-bit `≥ 14`, `secpSmulLow ≥ 37`.
An exact re-optimisation of Shield 48's ingredients (`tools/peak.py`-style rational LP / power iteration)
shows that every one of them sits at the boundary of the method:
* the degree-`3` Lyapunov weight `lyapunovW3` is already within `5.5·10⁻⁵` of the optimal Perron eigenvalue
  `λ* ≈ 1.3226452` (Shield 48 uses `13227/10000`); the total slack over `520` steps is `0.031` bit
  (`0.015` bit over `255` steps for secp256k1), while each protocol record needs a full bit (e.g.
  `P-521` Taproot: `(4893/625)·p521C3 + 2/1000 = 63.862 < 64 = 2^6`, margin `0.003` bit; `48` gates
  would need `< 32`, i.e. `≈ 1` bit, but `λ ≤ λ₃·2^(−1/520) = 1.32094 < λ*` is impossible);
* the Riesz-product minorant `M₅ = 1006/625 ≈ 1.6096` is within `0.035` bit of its analytic limit
  `π/2 ≈ 1.5708`;
* for `isValidP521X ≥ 119` the `(2k)`-moment subspace–rectangle inequality
  (`smooth_cubic_2k_moment_subspace_rect_ineq`, `a + b = 520`) is infeasible for EVERY split
  `(k, a, b)`: at `MC ≤ 118` the best triple `(39, 394, 126)` still leaves `log₂(LHS/RHS) = +0.905`,
  whereas the proven `MC ≤ 117` contradiction has margin `0.669` bit at Shield 48's `(26, 394, 126)`
  (best possible `1.07` bit at `(40, 395, 125)`).
No record of Shield 48 is weakened or restated here; the records remain exactly those certified in
`P521AndSecp256k1ExtremeMCRecords` (which this module does not import, so this build is independent of
its ongoing edits).

## Hygiene
`0 sorry`, `0 admit`, `0 native_decide`, `0 custom axioms`, `0 extern/implemented_by/unsafe/partial/opaque`;
`#print axioms` of `p521_shield52_suite` and every headline theorem is exactly
`[propext, Classical.choice, Quot.sound]`. "New repository record" is the strongest claim made.
-/
@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.P521ExtremePeakMCAndMulMod1055

open scoped BigOperators
open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimFloor
open RhoFloor.GateElimSharp
open RhoFloor.ConcreteCircuitDepthPush
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.P521UnconditionalECPP
open RhoFloor.P521UnconditionalWeil
open RhoFloor.P521Beyond521MCFloor
open RhoFloor.P521SharpMCAndB2GateElimFloor
open RhoFloor.Frontier
open RhoFloor.Frontier.Track21 (affPointX affPointY)
open RhoFloor.Frontier.Track38
open RhoFloor.Frontier.Track33
open RhoFloor.P521NovelRecordPush
open RhoFloor.P521MulMod1055Cert

section Section1OddU16Soundness

/-! ## Section 1: Exact Soundness of the `k = 16` Strip Algorithm `p521OddU16` (odd `u < 2^16`)

Verbatim port of Track 38's `P521Record1053` Section 3.3 (`P521Cert15.p521OddU15`, odd `u < 2^15`)
with the suffix-XOR widened to `16` doubling steps (`suffXor16No0`), `u < 65536`, `k = u / 4 < 16384`
and `StripEngine.suffXorNo0_buildA_spec (steps := 16) (fuel := 14)`. -/

private lemma two_pow_pos' (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n

private lemma lt_two_pow_of_lt_two {a k : ℕ} (ha : a < 2) (hk : 1 ≤ k) : a < 2 ^ k :=
  lt_of_lt_of_le ha (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk)

private lemma two_pow_521_eq_4_mul : (2 : ℕ) ^ 521 = 4 * 2 ^ 519 := by
  rw [show (521 : ℕ) = 519 + 2 by rfl, pow_add, show (2 : ℕ) ^ 2 = 4 by rfl, mul_comm]

private lemma two_pow_521_eq_2_mul : (2 : ℕ) ^ 521 = 2 * 2 ^ 520 := by
  rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ, mul_comm]

private lemma two_pow_520_eq_2_mul : (2 : ℕ) ^ 520 = 2 * 2 ^ 519 := by
  rw [show (520 : ℕ) = 519 + 1 by rfl, pow_succ, mul_comm]

private lemma two_pow_519_gt_65536 : 65536 < (2 : ℕ) ^ 519 :=
  lt_of_eq_of_lt (by norm_num : (65536 : ℕ) = 2 ^ 16)
    (pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : 16 < 519))

private lemma two_pow_521_gt_two_pow_15 : (2 : ℕ) ^ 15 < 2 ^ 521 :=
  pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : 15 < 521)

private lemma two_pow_521_gt_two_pow_16 : (2 : ℕ) ^ 16 < 2 ^ 521 :=
  pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : 16 < 521)

private lemma p521_rotMod_eq (y mask X s : ℕ) :
    P521Cert15.rotMod y mask X s = SecpCert12.rotMod y mask X s := rfl

private lemma p521_oddMaskRev_eq (u : ℕ) :
    P521Cert15.oddMaskRev u = SecpCert12.oddMaskRev u := rfl

private lemma p521_buildA_eq : ∀ (fuel y mask c k : ℕ),
    P521Cert15.buildA fuel y mask c k = SecpCert12.buildA fuel y mask c k
  | 0, _, _, _, _ => rfl
  | fuel + 1, y, mask, c, k => by
      simp only [P521Cert15.buildA, SecpCert12.buildA, p521_rotMod_eq, p521_buildA_eq fuel]

private lemma p521_suffXorLoop_eq : ∀ (k sh p : ℕ),
    P521Cert15.suffXorLoop k sh p = SecpCert12.suffXorLoop k sh p
  | 0, _, _ => rfl
  | k + 1, sh, p => by
      simp only [P521Cert15.suffXorLoop, SecpCert12.suffXorLoop, p521_suffXorLoop_eq k]

private lemma p521_loopD1_spec {u : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u)
    {Pc Pl : ℕ} (_hPc_lt : Pc < 2 ^ u) (_hPl_lt : Pl < 2 ^ u)
    (hPc_0 : bitZ2 Pc 0 = 0) (hPl_0 : bitZ2 Pl 0 = 0) (r : ℕ) :
    let mask := 2 ^ u - 1
    let inv2 := (u + 1) / 2
    ∀ (steps i hm D ans : ℕ),
      steps ≤ i → i ≤ 519 →
      hm = 2 ^ i % u →
      D < 2 ^ u →
      (∀ m < u, bitZ2 D m =
        (∑ t ∈ Finset.range (2 ^ (521 - i)), bitZ2 Pc ((m + u - (t * 2 ^ i) % u) % u)) +
        (∑ t ∈ Finset.range (r * 2 ^ (519 - i)), bitZ2 Pl ((m + u - (t * 2 ^ i) % u) % u))) →
      let res := P521Cert15.loopD1 u mask inv2 steps hm D ans
      res.1 < 2 ^ u ∧
      (∀ m < u, bitZ2 res.1 m =
        (∑ t ∈ Finset.range (2 ^ (521 - (i - steps))), bitZ2 Pc ((m + u - (t * 2 ^ (i - steps)) % u) % u)) +
        (∑ t ∈ Finset.range (r * 2 ^ (519 - (i - steps))), bitZ2 Pl ((m + u - (t * 2 ^ (i - steps)) % u) % u))) ∧
      (∀ b, bitZ2 res.2 b =
        if b < steps then
          (∑ t ∈ Finset.Icc 1 (2 ^ (521 - (i - steps + b)) - 1), bitZ2 Pc ((u - (t * 2 ^ (i - steps + b)) % u) % u)) +
          (∑ t ∈ Finset.Icc 1 (r * 2 ^ (519 - (i - steps + b)) - 1), bitZ2 Pl ((u - (t * 2 ^ (i - steps + b)) % u) % u))
        else bitZ2 ans (b - steps)) := by
  intro mask inv2 steps
  have hu : 0 < u := by omega
  have hinv2 : (2 * inv2) % u = 1 := by
    have : 2 * inv2 = u + 1 := by dsimp [inv2]; omega
    rw [this, show u + 1 = 1 + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  induction steps with
  | zero =>
      intro i hm D ans _ _ _ hD_lt hD_spec
      simp only [P521Cert15.loopD1, Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨hD_lt, hD_spec, fun _ => trivial⟩
  | succ steps ih =>
      intro i hm D ans hst hi hhm hD_lt hD_spec
      unfold P521Cert15.loopD1
      set hm1 := Nat.mod (Nat.mul hm inv2) u
      have hhm1 : hm1 = 2 ^ (i - 1) % u := by
        have hi1 : i = (i - 1) + 1 := by omega
        have h1 : (hm * inv2) % u = (2 ^ i * inv2) % u := by
          rw [hhm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : 2 ^ i * inv2 = 2 ^ (i - 1) * (2 * inv2) := by
          conv_lhs => rw [hi1, pow_succ]
          ring
        change (hm * inv2) % u = 2 ^ (i - 1) % u
        rw [h1, h2, Nat.mul_mod, hinv2, mul_one, Nat.mod_mod]
      set D1 := Nat.xor D (Nat.xor (Nat.land (Nat.shiftLeft D hm1) mask) (Nat.shiftRight (Nat.shiftLeft D hm1) u))
      have hD1_eq : D1 = Nat.xor D (SecpCert12.rotMod u mask D (2 ^ (i - 1) % u)) := by
        rw [← hhm1]; rfl
      have hD1_lt : D1 < 2 ^ u := by
        rw [hD1_eq]
        refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
        rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hD_lt (Nat.pow_le_pow_right (by omega) hk)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu hD_lt (Nat.mod_lt _ hu))
              (Nat.pow_le_pow_right (by omega) hk)), add_zero]
      have hD1_spec : ∀ m < u, bitZ2 D1 m =
          (∑ t ∈ Finset.range (2 ^ (521 - (i - 1))), bitZ2 Pc ((m + u - (t * 2 ^ (i - 1)) % u) % u)) +
          (∑ t ∈ Finset.range (r * 2 ^ (519 - (i - 1))), bitZ2 Pl ((m + u - (t * 2 ^ (i - 1)) % u) % u)) := by
        intro m hm_u
        rw [hD1_eq]
        have hi1 : (i - 1) + 1 = i := by omega
        have he_lt : 2 ^ (i - 1) % u < u := Nat.mod_lt _ hu
        rw [bitZ2_xor, hD_spec m hm_u, bitZ2_rotMod hD_lt he_lt hm_u, hD_spec _ (Nat.mod_lt _ hu)]
        have hstep_sum : ∀ (A : ℕ) (f : ℕ → ZMod 2),
            (∑ t ∈ Finset.range A, f ((m + u - (t * 2 ^ i) % u) % u)) +
            (∑ t ∈ Finset.range A, f ((((m + u - 2 ^ (i - 1) % u) % u) + u - (t * 2 ^ i) % u) % u)) =
            ∑ t ∈ Finset.range (2 * A), f ((m + u - (t * 2 ^ (i - 1)) % u) % u) := by
          intro A f
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * A)) (fun t => t % 2 = 0)]
          congr 1
          · refine Finset.sum_bij (fun t _ => 2 * t) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
            · intro t₁ _ t₂ _ h; omega
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
              exact ⟨t / 2, by omega, by omega⟩
            · intro t _; have : t * 2 ^ i = (2 * t) * 2 ^ (i - 1) := by
                conv_lhs => rw [← hi1, pow_succ]
                ring
              rw [this]
          · refine Finset.sum_bij (fun t _ => 2 * t + 1) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
            · intro t₁ _ t₂ _ h; omega
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
              exact ⟨t / 2, by omega, by omega⟩
            · intro t _
              congr 1
              have hmul : (2 * t + 1) * 2 ^ (i - 1) = t * 2 ^ i + 2 ^ (i - 1) := by
                have h2i : 2 ^ i = 2 * 2 ^ (i - 1) := by
                  conv_lhs => rw [← hi1, pow_succ]
                  ring
                rw [h2i]; ring
              rw [hmul, Nat.add_mod]
              set B := 2 ^ (i - 1) % u
              set C := (t * 2 ^ i) % u
              have hB : B < u := Nat.mod_lt _ hu
              have hC : C < u := Nat.mod_lt _ hu
              by_cases hmB : B ≤ m
              · have h1 : (m + u - B) % u = m - B := by
                  rw [show m + u - B = (m - B) + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                by_cases hBC : C + B < u
                · rw [Nat.mod_eq_of_lt hBC]
                  by_cases hmBC : C + B ≤ m
                  · rw [show m - B + u - C = (m - (C + B)) + u by omega,
                        show m + u - (C + B) = (m - (C + B)) + u by omega]
                  · rw [show m - B + u - C = m + u - (C + B) by omega]
                · have hBCm : (C + B) % u = C + B - u := by
                    have hrew : C + B = (C + B - u) + u := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hBCm, show m + u - (C + B - u) = (m - B + u - C) + u by omega, Nat.add_mod_right]
              · have h1 : (m + u - B) % u = m + u - B := Nat.mod_eq_of_lt (by omega)
                rw [h1]
                by_cases hBC : C + B < u
                · rw [Nat.mod_eq_of_lt hBC,
                      show m + u - B + u - C = (m + u - (C + B)) + u by omega, Nat.add_mod_right]
                · have hBCm : (C + B) % u = C + B - u := by
                    have hrew : C + B = (C + B - u) + u := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hBCm]
                  by_cases hle2 : C + B - u ≤ m
                  · rw [show m + u - B + u - C = (m - (C + B - u)) + u by omega,
                        show m + u - (C + B - u) = (m - (C + B - u)) + u by omega]
                  · rw [show m + u - B + u - C = m + u - (C + B - u) by omega]
        have hP1 : 2 * 2 ^ (521 - i) = 2 ^ (521 - (i - 1)) := by
          have : 521 - (i - 1) = (521 - i) + 1 := by omega
          rw [this, pow_succ]; ring
        have hP2 : 2 * (r * 2 ^ (519 - i)) = r * 2 ^ (519 - (i - 1)) := by
          have : 519 - (i - 1) = (519 - i) + 1 := by omega
          rw [this, pow_succ]; ring
        calc (∑ t ∈ Finset.range (2 ^ (521 - i)), bitZ2 Pc ((m + u - (t * 2 ^ i) % u) % u)) +
             (∑ t ∈ Finset.range (r * 2 ^ (519 - i)), bitZ2 Pl ((m + u - (t * 2 ^ i) % u) % u)) +
             ((∑ t ∈ Finset.range (2 ^ (521 - i)), bitZ2 Pc (((m + u - 2 ^ (i - 1) % u) % u + u - (t * 2 ^ i) % u) % u)) +
              (∑ t ∈ Finset.range (r * 2 ^ (519 - i)), bitZ2 Pl (((m + u - 2 ^ (i - 1) % u) % u + u - (t * 2 ^ i) % u) % u)))
            = ((∑ t ∈ Finset.range (2 ^ (521 - i)), bitZ2 Pc ((m + u - (t * 2 ^ i) % u) % u)) +
               (∑ t ∈ Finset.range (2 ^ (521 - i)), bitZ2 Pc (((m + u - 2 ^ (i - 1) % u) % u + u - (t * 2 ^ i) % u) % u))) +
              ((∑ t ∈ Finset.range (r * 2 ^ (519 - i)), bitZ2 Pl ((m + u - (t * 2 ^ i) % u) % u)) +
               (∑ t ∈ Finset.range (r * 2 ^ (519 - i)), bitZ2 Pl (((m + u - 2 ^ (i - 1) % u) % u + u - (t * 2 ^ i) % u) % u))) := by ring
          _ = (∑ t ∈ Finset.range (2 * 2 ^ (521 - i)), bitZ2 Pc ((m + u - (t * 2 ^ (i - 1)) % u) % u)) +
              (∑ t ∈ Finset.range (2 * (r * 2 ^ (519 - i))), bitZ2 Pl ((m + u - (t * 2 ^ (i - 1)) % u) % u)) := by
                rw [hstep_sum, hstep_sum]
          _ = _ := by rw [hP1, hP2]
      set a1 := Nat.lor (Nat.shiftLeft ans 1) (Nat.land D1 1)
      have ha1_bit : ∀ b, bitZ2 a1 b = if b = 0 then bitZ2 D1 0 else bitZ2 ans (b - 1) := by
        intro b
        have hdisj : (Nat.shiftLeft ans 1).testBit b = false ∨ (Nat.land D1 1).testBit b = false := by
          cases b with
          | zero => left; simp
          | succ b' =>
              right
              have hlt : Nat.land D1 1 < 2 ^ (b' + 1) := by
                rw [land_one_is_mod]
                have h1 : D1 % 2 < 2 := Nat.mod_lt _ (by omega)
                have h2 : 2 ^ 1 ≤ 2 ^ (b' + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                omega
              exact Nat.testBit_lt_two_pow hlt
        rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft, bitZ2_land]
        cases b with
        | zero =>
            have h1 : bitZ2 1 0 = 1 := by decide
            simp [h1]
        | succ b' =>
            have h1 : bitZ2 1 (b' + 1) = 0 :=
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h1]
      obtain ⟨hres_lt, hres_D, hres_ans⟩ := ih (i - 1) hm1 D1 a1 (by omega) (by omega) hhm1 hD1_lt hD1_spec
      have hisub : i - 1 - steps = i - (steps + 1) := by omega
      rw [hisub] at hres_D hres_ans
      refine ⟨hres_lt, hres_D, fun b => ?_⟩
      rw [hres_ans b]
      by_cases hb : b < steps
      · have hb1 : b < steps + 1 := by omega
        simp [hb, hb1]
      · by_cases hbe : b = steps
        · subst hbe
          simp only [lt_self_iff_false, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, Nat.sub_self, ha1_bit 0]
          have heq_idx : i - (b + 1) + b = i - 1 := by omega
          rw [heq_idx, hD1_spec 0 hu]
          congr 1
          · have hpos : 1 ≤ 2 ^ (521 - (i - 1)) := Nat.two_pow_pos _
            have hsp : Finset.range (2 ^ (521 - (i - 1))) =
                insert 0 (Finset.Icc 1 (2 ^ (521 - (i - 1)) - 1)) := by
              ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsp, Finset.sum_insert (by simp)]
            simp [hPc_0]
          · cases hr0 : r with
            | zero => simp
            | succ r' =>
                have hpos : 1 ≤ (r' + 1) * 2 ^ (519 - (i - 1)) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
                have hsp : Finset.range ((r' + 1) * 2 ^ (519 - (i - 1))) =
                    insert 0 (Finset.Icc 1 ((r' + 1) * 2 ^ (519 - (i - 1)) - 1)) := by
                  ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
                rw [hsp, Finset.sum_insert (by simp)]
                simp [hPl_0]
        · have hb1 : ¬ b < steps + 1 := by omega
          have hne0 : b - steps ≠ 0 := by omega
          simp only [hb, hb1, ↓reduceIte, ha1_bit (b - steps), hne0]
          congr 1

private lemma p521_h2split {u : ℕ} (hu_pos : 0 < u) (h1_lt : 1 < u) (A : ℕ) (f : ℕ → ZMod 2) :
    (∑ t ∈ Finset.range A, f ((u - (t * 2) % u) % u)) +
    (∑ t ∈ Finset.range A, f (((u - 1) % u + u - (t * 2) % u) % u)) =
    ∑ t ∈ Finset.range (2 * A), f ((u - t % u) % u) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * A)) (fun t => t % 2 = 0)]
  congr 1
  · refine Finset.sum_bij (fun t _ => 2 * t) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
    · intro t₁ _ t₂ _ h; omega
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      exact ⟨t / 2, by omega, by omega⟩
    · intro t _; rw [mul_comm t 2]
  · refine Finset.sum_bij (fun t _ => 2 * t + 1) ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
    · intro t₁ _ t₂ _ h; omega
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      exact ⟨t / 2, by omega, by omega⟩
    · intro t _
      congr 1
      rw [Nat.mod_eq_of_lt (by omega : u - 1 < u), mul_comm 2 t, Nat.add_mod]
      set C := (t * 2) % u
      have hC : C < u := Nat.mod_lt _ hu_pos
      by_cases hC1 : C + 1 < u
      · rw [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt hC1,
            show u - 1 + u - C = (u - (C + 1)) + u by omega, Nat.add_mod_right]
      · have hCu : C = u - 1 := by omega
        rw [hCu, Nat.mod_eq_of_lt h1_lt, show u - 1 + 1 = u by omega, Nat.mod_self]
        simp

private lemma p521_hq0 {u v0 t : ℕ} (hu_pos : 0 < u) (hu_odd : u % 2 = 1) (hv0 : v0 < u) :
    (((t * 2 ^ 0 + u - 1 - v0) / u : ℕ) : ZMod 2) =
      ((t : ℕ) : ZMod 2) + ((t % u : ℕ) : ZMod 2) + if v0 < t % u then 1 else 0 := by
  rw [pow_zero, mul_one, quot_split hu_pos hv0]
  have hdm := Nat.div_add_mod t u
  have hu1_z2 : ((u : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hu_odd]; rfl
  have hz := congrArg (fun n : ℕ => (n : ZMod 2)) hdm
  simp only [Nat.cast_add, Nat.cast_mul, hu1_z2, one_mul] at hz
  have hdiv_z2 : ((t / u : ℕ) : ZMod 2) = ((t : ℕ) : ZMod 2) + ((t % u : ℕ) : ZMod 2) := by
    have h := congrArg (fun x => x + ((t % u : ℕ) : ZMod 2)) hz
    rw [add_assoc, z2_add_self, add_zero] at h
    exact h
  push_cast; rw [hdiv_z2]

private lemma p521_sum_Icc_521 :
    (∑ t ∈ Finset.Icc 1 (2 ^ 521 - 2), ((t : ℕ) : ZMod 2)) = 1 := by
  have h2le : 2 ≤ (2 : ℕ) ^ 521 := by
    have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by norm_num : 1 ≤ 521)
    rwa [pow_one] at h
  have hsp : Finset.range (2 ^ 521 - 1) = insert 0 (Finset.Icc 1 (2 ^ 521 - 2)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : ∑ t ∈ Finset.range (2 ^ 521 - 1), ((t : ℕ) : ZMod 2) =
      ∑ t ∈ Finset.Icc 1 (2 ^ 521 - 2), ((t : ℕ) : ZMod 2) := by
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.cast_zero, zero_add]
  rw [← h0, ← Nat.cast_sum, sum_range_eq_mul_pred_div_two]
  have hval : ((2 ^ 521 - 1) * (2 ^ 521 - 1 - 1) / 2) % 2 = 1 := by
    have hA : 2 ^ 521 - 1 - 1 = 2 * (2 ^ 520 - 1) := by
      have := two_pow_521_eq_2_mul
      have : 1 ≤ (2 : ℕ) ^ 520 := two_pow_pos' 520
      omega
    rw [hA, ← mul_assoc, mul_comm (2 ^ 521 - 1) 2, mul_assoc, Nat.mul_div_right _ (by omega)]
    have hodd1 : (2 ^ 521 - 1) % 2 = 1 := by
      have := two_pow_521_eq_2_mul
      have : 1 ≤ (2 : ℕ) ^ 520 := two_pow_pos' 520
      omega
    have hodd2 : (2 ^ 520 - 1) % 2 = 1 := by
      have := two_pow_520_eq_2_mul
      have : 1 ≤ (2 : ℕ) ^ 519 := two_pow_pos' 519
      omega
    rw [Nat.mul_mod, hodd1, hodd2]
  rw [← ZMod.natCast_mod, hval]; rfl

private lemma p521_sum_Icc_519_mul (r : ℕ) (hr_pos : 0 < r) :
    (∑ t ∈ Finset.Icc 1 (r * 2 ^ 519 - 1), ((t : ℕ) : ZMod 2)) = 0 := by
  have hpos : 1 ≤ r * 2 ^ 519 := Nat.mul_pos hr_pos (two_pow_pos' 519)
  have hsp : Finset.range (r * 2 ^ 519) = insert 0 (Finset.Icc 1 (r * 2 ^ 519 - 1)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : ∑ t ∈ Finset.range (r * 2 ^ 519), ((t : ℕ) : ZMod 2) =
      ∑ t ∈ Finset.Icc 1 (r * 2 ^ 519 - 1), ((t : ℕ) : ZMod 2) := by
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.cast_zero, zero_add]
  rw [← h0, ← Nat.cast_sum, sum_range_eq_mul_pred_div_two, ZMod.natCast_eq_zero_iff]
  have h4 : r * 2 ^ 519 = 4 * (r * 2 ^ 517) := by
    have h519 : (2 : ℕ) ^ 519 = 4 * 2 ^ 517 := by
      rw [show (519 : ℕ) = 517 + 2 by rfl, pow_add, show (2 : ℕ) ^ 2 = 4 by rfl, mul_comm]
    rw [h519, mul_left_comm]
  have hring : ∀ a : ℕ, 4 * a * (4 * a - 1) = 2 * (2 * (a * (4 * a - 1))) := fun a => by ring
  rw [h4, hring, Nat.mul_div_right _ (by omega)]
  exact dvd_mul_right 2 _

private lemma p521OddU16_sound_one :
    p521OddU16 1 < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (p521OddU16 1) b =
      ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * 1) % p521Mod) b := by
  have hval : p521OddU16 1 = 0 := rfl
  rw [hval]
  refine ⟨two_pow_pos' 521, fun b _ => ?_⟩
  simp only [bitZ2_zero]
  symm
  have hmod : ∀ x ∈ Finset.range (2 ^ 519), (x * 1) % p521Mod = x := by
    intro x hx
    simp only [Finset.mem_range, mul_one] at hx ⊢
    have hlt : x < p521Mod := by
      rw [p521Mod_eq]
      have h1 := two_pow_521_eq_4_mul
      have h2 := two_pow_519_gt_65536
      omega
    exact Nat.mod_eq_of_lt hlt
  rw [Finset.sum_congr rfl fun x hx => congrArg (fun t => bitZ2 t b) (hmod x hx)]
  by_cases hb519 : b < 519
  · set c := if b = 0 then 1 else 0
    have hc_lt : c < 519 := by dsimp [c]; split_ifs <;> omega
    have hcb : c ≠ b := by dsimp [c]; split_ifs <;> omega
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 ^ 519)) (fun x => x.testBit c = false)]
    have hpair : ∑ x ∈ (Finset.range (2 ^ 519)).filter (fun x => x.testBit c = false), bitZ2 x b =
        ∑ x ∈ (Finset.range (2 ^ 519)).filter (fun x => ¬ x.testBit c = false), bitZ2 x b := by
      refine Finset.sum_bij (fun x _ => Nat.xor x (2 ^ c)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
        refine ⟨?_, ?_⟩
        · refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hx.1 (pow_le_pow_right₀ (by norm_num) hk)),
              bitZ2_eq_zero_of_lt (pow_lt_pow_right₀ (by norm_num) (by omega)), add_zero]
        · rw [testBit_xor', hx.2, Nat.testBit_two_pow_self]; simp
      · intro x₁ _ x₂ _ h
        have := congrArg (fun t => Nat.xor t (2 ^ c)) h
        simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using this
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_range] at hy
        have hyt : y.testBit c = true := by
          cases h : y.testBit c
          · exact absurd h hy.2
          · rfl
        refine ⟨Nat.xor y (2 ^ c), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hy.1 (pow_le_pow_right₀ (by norm_num) hk)),
              bitZ2_eq_zero_of_lt (pow_lt_pow_right₀ (by norm_num) (by omega)), add_zero]
        · rw [testBit_xor', hyt, Nat.testBit_two_pow_self]; rfl
      · intro x _
        rw [bitZ2_xor, bitZ2_eq_boolToZ2_testBit (2 ^ c) b, Nat.testBit_two_pow]
        simp [hcb]
    rw [hpair, z2_add_self]
  · refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_range] at hx
    exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le hx (pow_le_pow_right₀ (by norm_num) (by omega)))

private lemma p521OddU16_strip_formula {u : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u) (hu_lt : u < 65536) :
    let p := p521Mod
    let k := u / 4
    let r := u % 4
    let lo : ℕ → ℕ := fun j => (j * p + u - 1) / u
    let v : ℕ → ℕ := fun j => u * lo j - j * p
    (∀ j, v j < u) ∧
    (∀ j, v j = (j * ((u - p % u) % u)) % u) ∧
    ∀ b, (∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p) b) =
        ((lo k : ℕ) : ZMod 2) * (((p - 1) / 2 ^ b : ℕ) : ZMod 2) +
        (∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ b),
          ∑ j ∈ Finset.range k, (((t * 2 ^ b + u - 1 - v j) / u : ℕ) : ZMod 2)) +
        (((lo k : ℕ) : ZMod 2) * (((r * 2 ^ 519 - 1) / 2 ^ b : ℕ) : ZMod 2) +
         ∑ t ∈ Finset.Icc 1 ((r * 2 ^ 519 - 1) / 2 ^ b),
          (((t * 2 ^ b + u - 1 - v k) / u : ℕ) : ZMod 2)) := by
  intro p k r lo v
  have hu_pos : 0 < u := by omega
  have hp_eq : p = 2 ^ 521 - 1 := p521Mod_eq
  have hp_pos : 0 < p := p521Mod_pos
  have hu_kr : u = 4 * k + r := by omega
  have hr_cases : r = 1 ∨ r = 3 := by omega
  have hk_lt : k < 16384 := by omega
  have hpow521 : 2 ^ 521 = 4 * 2 ^ 519 := two_pow_521_eq_4_mul
  have hpow519_big : 65536 < 2 ^ 519 := two_pow_519_gt_65536
  have huL_eq : u * (2 ^ 519 - 1) = k * p + (r * 2 ^ 519 - 3 * k - r) := by
    have h1 : 3 * k + r ≤ r * 2 ^ 519 := by rcases hr_cases with hr | hr <;> omega
    have h2 : u * 2 ^ 519 = k * (4 * 2 ^ 519) + r * 2 ^ 519 := by
      rw [hu_kr]; generalize (2 : ℕ) ^ 519 = P; ring
    have h3 : k * (4 * 2 ^ 519) = k * p + k := by
      have : 4 * 2 ^ 519 = p + 1 := by omega
      rw [this]; ring
    have h4 : u * (2 ^ 519 - 1) + u = u * 2 ^ 519 := by
      cases h : 2 ^ 519 with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
    omega
  have hrem_lt_p : r * 2 ^ 519 - 3 * k - r < p := by
    rcases hr_cases with hr | hr <;> omega
  have hJ : (u * (2 ^ 519 - 1)) / p = k := by
    rw [huL_eq, add_comm, mul_comm k p,
        Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hrem_lt_p, zero_add]
  have hlo_ge : ∀ j, j * p ≤ u * lo j := by
    intro j
    dsimp only [lo]
    have hdm := Nat.div_add_mod (j * p + u - 1) u
    have hmod := Nat.mod_lt (j * p + u - 1) hu_pos
    omega
  have hv_lt : ∀ j, v j < u := by
    intro j
    dsimp only [v, lo]
    have hdm := Nat.div_add_mod (j * p + u - 1) u
    omega
  have hv_mod : ∀ j, v j = (j * ((u - p % u) % u)) % u := by
    intro j
    have hge := hlo_ge j
    have hlt := hv_lt j
    have h0 : (v j + j * p) % u = 0 := by
      have : v j + j * p = u * lo j := by dsimp [v]; omega
      rw [this, Nat.mul_mod_right]
    have h1 : (j * ((u - p % u) % u) + j * p) % u = 0 := by
      rw [← mul_add]
      have hc : (u - p % u) % u + p % u = u ∨ (u - p % u) % u + p % u = 0 := by
        by_cases hpu : p % u = 0
        · right; simp [hpu]
        · left
          have hpu_lt : p % u < u := Nat.mod_lt p hu_pos
          rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hsum_mod : ((u - p % u) % u + p) % u = 0 := by
        rw [Nat.add_mod, Nat.mod_mod]
        rcases hc with hc | hc <;> simp [hc]
      rw [Nat.mul_mod, hsum_mod]; simp
    set a := v j
    set b := (j * ((u - p % u) % u)) % u
    have ha : a < u := hlt
    have hb : b < u := Nat.mod_lt _ hu_pos
    have hab : (a + (j * p) % u) % u = (b + (j * p) % u) % u := by
      have hA : (a + (j * p) % u) % u = 0 := by rw [Nat.add_mod_mod]; exact h0
      have hB : (b + (j * p) % u) % u = 0 := by
        have : (b + j * p) % u = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
        rw [Nat.add_mod_mod]; exact this
      rw [hA, hB]
    set c := (j * p) % u
    have hc : c < u := Nat.mod_lt _ hu_pos
    by_cases h1c : a + c < u <;> by_cases h2c : b + c < u
    · rw [Nat.mod_eq_of_lt h1c, Nat.mod_eq_of_lt h2c] at hab; omega
    · rw [Nat.mod_eq_of_lt h1c, show b + c = (b + c - u) + u by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt h2c, show a + c = (a + c - u) + u by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [show a + c = (a + c - u) + u by omega, show b + c = (b + c - u) + u by omega,
          Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
      omega
  have hlo_mono : ∀ j, lo j ≤ lo (j + 1) := fun j =>
    Nat.div_le_div_right (by
      have : (j + 1) * p = j * p + p := by ring
      omega)
  have hlo_k_lt : lo k < 2 ^ 519 := by
    dsimp only [lo]
    have h1 : k * p + u - 1 < 2 ^ 519 * u := by
      have : k * p ≤ u * (2 ^ 519 - 1) := by omega
      have : u * (2 ^ 519 - 1) + u = 2 ^ 519 * u := by
        cases h : 2 ^ 519 with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
      omega
    exact (Nat.div_lt_iff_lt_mul hu_pos).mpr h1
  have hlo_k1_gt : 2 ^ 519 ≤ lo (k + 1) := by
    dsimp only [lo]
    refine (Nat.le_div_iff_mul_le hu_pos).mpr ?_
    have h1 : 2 ^ 519 * u = k * p + k + r * 2 ^ 519 := by
      have h4 : 4 * 2 ^ 519 = p + 1 := by omega
      rw [hu_kr]; generalize (2 : ℕ) ^ 519 = P at h4 ⊢; nlinarith
    have h2 : (k + 1) * p = k * p + p := by ring
    rcases hr_cases with hr | hr <;> omega
  have hhi_lt : ∀ j < k, min (2 ^ 519) (lo (j + 1)) = lo (j + 1) := by
    intro j hj
    have hle : lo (j + 1) ≤ lo k :=
      Nat.div_le_div_right (by have : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p (by omega); omega)
    exact min_eq_right (by omega)
  refine ⟨hv_lt, hv_mod, fun b => ?_⟩
  rw [strip_partition_sum hp_pos hu_pos (two_pow_pos' 519)]
  dsimp only
  rw [hJ, Finset.sum_range_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hcomp : ∀ j ∈ Finset.range k,
        (∑ i ∈ Finset.range (min (2 ^ 519) (lo (j + 1)) - lo j), bitZ2 (v j + u * i) b) =
          ((lo (j + 1) - lo j : ℕ) : ZMod 2) * (((p - 1) / 2 ^ b : ℕ) : ZMod 2) +
            ∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ b), (((t * 2 ^ b + u - 1 - v j) / u : ℕ) : ZMod 2) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [hhi_lt j hj]
      refine threshold_reciprocity hu_pos (hv_lt j) ?_ ?_
      · intro hpos
        have hlt1 : u * (lo (j + 1) - 1) < (j + 1) * p := by
          have hdm := Nat.div_add_mod ((j + 1) * p + u - 1) u
          have h1 : lo (j + 1) ≥ 1 := by omega
          have h2 : u * (lo (j + 1) - 1) + u = u * lo (j + 1) := by
            cases h : lo (j + 1) with | zero => omega | succ m => simp only [Nat.add_sub_cancel]; ring
          dsimp only [lo] at h2 ⊢
          omega
        have hge := hlo_ge j
        have heq : v j + u * (lo (j + 1) - lo j - 1) = u * (lo (j + 1) - 1) - j * p := by
          have : lo j + (lo (j + 1) - lo j - 1) = lo (j + 1) - 1 := by omega
          have hmul : u * lo j + u * (lo (j + 1) - lo j - 1) = u * (lo (j + 1) - 1) := by
            rw [← mul_add, this]
          dsimp only [v]; omega
        rw [heq]
        have : (j + 1) * p = j * p + p := by ring
        omega
      · have hge_j := hlo_ge j
        have hge_j1 := hlo_ge (j + 1)
        have hle_j := hlo_mono j
        have heq : v j + u * (lo (j + 1) - lo j) = u * lo (j + 1) - j * p := by
          have : lo j + (lo (j + 1) - lo j) = lo (j + 1) := by omega
          have hmul : u * lo j + u * (lo (j + 1) - lo j) = u * lo (j + 1) := by
            rw [← mul_add, this]
          dsimp only [v]; omega
        rw [heq]
        have : (j + 1) * p = j * p + p := by ring
        omega
    rw [Finset.sum_congr rfl hcomp, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
    have htele : ∑ j ∈ Finset.range k, (lo (j + 1) - lo j) = lo k := by
      have hlo0 : lo 0 = 0 := by dsimp [lo]; exact Nat.div_eq_of_lt (by omega)
      have : ∀ m, ∑ j ∈ Finset.range m, (lo (j + 1) - lo j) = lo m := by
        intro m
        induction m with
        | zero => simp [hlo0]
        | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]
            have := hlo_mono m
            omega
      exact this k
    rw [← Nat.cast_sum, htele]
  · rw [min_eq_left hlo_k1_gt]
    have htr := threshold_reciprocity (M := r * 2 ^ 519 - 1) (b := b) hu_pos (hv_lt k)
      (fun hpos => by
        have hge := hlo_ge k
        have heq : v k + u * (2 ^ 519 - lo k - 1) = u * (2 ^ 519 - 1) - k * p := by
          have : lo k + (2 ^ 519 - lo k - 1) = 2 ^ 519 - 1 := by omega
          have hmul : u * lo k + u * (2 ^ 519 - lo k - 1) = u * (2 ^ 519 - 1) := by
            rw [← mul_add, this]
          dsimp only [v]; omega
        rw [heq, huL_eq]
        rcases hr_cases with hr | hr <;> omega)
      (by
        have hge := hlo_ge k
        have heq : v k + u * (2 ^ 519 - lo k) = u * 2 ^ 519 - k * p := by
          have : lo k + (2 ^ 519 - lo k) = 2 ^ 519 := by omega
          have hmul : u * lo k + u * (2 ^ 519 - lo k) = u * 2 ^ 519 := by
            rw [← mul_add, this]
          dsimp only [v]; omega
        have hu2 : u * 2 ^ 519 = k * p + k + r * 2 ^ 519 := by
          have h4 : 4 * 2 ^ 519 = p + 1 := by omega
          rw [hu_kr]; generalize (2 : ℕ) ^ 519 = P at h4 ⊢; nlinarith
        rw [heq]; rcases hr_cases with hr | hr <;> omega)
    rw [htr]
    have hpar : ((2 ^ 519 - lo k : ℕ) : ZMod 2) = ((lo k : ℕ) : ZMod 2) := by
      have hev : ((2 ^ 519 : ℕ) : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact dvd_pow_self 2 (by omega)
      have hadd : (2 ^ 519 - lo k) + lo k = 2 ^ 519 := by omega
      have hz := congrArg (fun n : ℕ => (n : ZMod 2)) hadd
      simp only [Nat.cast_add, hev] at hz
      have := congrArg (fun x => x + ((lo k : ℕ) : ZMod 2)) hz
      rw [add_assoc, z2_add_self, add_zero, zero_add] at this
      exact this
    rw [hpar]

private lemma p521OddU16_elim {u : ℕ} (hu : u ≠ 1) (P : ℕ → Prop)
    (h : ∀ (p mask omRev k Arev Pc0 Pc loLast vLast Pl0 Pl inv2 hm520 hm519
        Dc520 loOdd bit520c Dc519 bit519c r : ℕ)
      (top res512 resFin : ℕ × ℕ)
      (D0 exIdx exBit bit0 : ℕ),
      p = p521Mod →
      mask = 2 ^ u - 1 →
      omRev = SecpCert12.oddMaskRev u →
      k = u / 4 →
      Arev = SecpCert12.buildA 14 u mask (p % u) k →
      Pc0 = suffXor16No0 mask Arev →
      Pc = cond (Nat.beq (Nat.land k 1) 1) (Nat.xor Pc0 omRev) Pc0 →
      loLast = (k * p + u - 1) / u →
      vLast = u * loLast - k * p →
      Pl0 = cond (Nat.ble u (Nat.add vLast 1)) 0
        (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub u 1) vLast)) 1) 1) →
      Pl = Nat.xor Pl0 omRev →
      inv2 = (u + 1) / 2 →
      hm520 = Nat.mod (Nat.shiftLeft 1 520) u →
      hm519 = Nat.mod (Nat.mul hm520 inv2) u →
      Dc520 = Nat.xor Pc (SecpCert12.rotMod u mask Pc hm520) →
      loOdd = Nat.land loLast 1 →
      bit520c = Nat.xor (Nat.land Dc520 1) loOdd →
      Dc519 = Nat.xor Dc520 (SecpCert12.rotMod u mask Dc520 hm519) →
      bit519c = Nat.xor (Nat.land Dc519 1) loOdd →
      r = u % 4 →
      top = cond (Nat.beq r 1)
        (Nat.lor (Nat.shiftLeft bit520c 1) bit519c, Nat.xor Dc519 Pl)
        (let Dl520 := Nat.xor Pl (SecpCert12.rotMod u mask Pl hm520)
         let bit520l := Nat.xor (Nat.land Dl520 1) loOdd
         let Dl519 := Nat.xor (Nat.xor Pl (SecpCert12.rotMod u mask Pl hm519)) (SecpCert12.rotMod u mask Pl hm520)
         let bit519l := Nat.land Dl519 1
         (Nat.lor (Nat.shiftLeft (Nat.xor bit520c bit520l) 1) (Nat.xor bit519c bit519l), Nat.xor Dc519 Dl519)) →
      res512 = P521Cert15.loopD1 u mask inv2 512 hm519 top.2 top.1 →
      resFin = P521Cert15.loopD1 u mask inv2 6 (Nat.mod (Nat.shiftLeft 1 7) u) res512.1 res512.2 →
      D0 = Nat.xor resFin.1 (SecpCert12.rotMod u mask resFin.1 1) →
      exIdx = Nat.mod (Nat.sub u (Nat.mod p u)) u →
      exBit = Nat.land (Nat.shiftRight Pc exIdx) 1 →
      bit0 = Nat.xor (Nat.xor (Nat.xor (Nat.land D0 1) exBit) loOdd) (Nat.land k 1) →
      P (Nat.lor (Nat.shiftLeft resFin.2 1) bit0)) :
    P (p521OddU16 u) := by
  unfold p521OddU16
  rw [nat_beq_false hu, Bool.cond_false]
  have hk_eq : Nat.shiftRight u 2 = u / 4 := by rw [shiftRight_eq']; rfl
  have hr_eq : Nat.land u 3 = u % 4 := by
    have : (3 : ℕ) = 2 ^ 2 - 1 := by norm_num
    rw [this, land_two_pow_sub_one_eq_mod]; rfl
  have hmask_eq : Nat.sub (Nat.shiftLeft 1 u) 1 = 2 ^ u - 1 := by rw [shiftLeft_eq', one_mul]; rfl
  have hinv2_eq : Nat.shiftRight (Nat.add u 1) 1 = (u + 1) / 2 := by rw [shiftRight_eq']; rfl
  have hL8 : ∀ a b c d e f g, P521Cert15.loopD8 a b c d e f g = P521Cert15.loopD1 a b c (Nat.mul 8 d) e f g :=
    P521Cert15.loopD8_eq_loopD1
  simp -zeta -zetaDelta only [hk_eq, hr_eq, hmask_eq, hinv2_eq, p521_rotMod_eq,
    p521_oddMaskRev_eq, p521_buildA_eq, hL8]
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma p521OddU16_bit0_match {u k r p mask Pc Pl resFin1 loLast loOdd vLast D0 exIdx exBit bit0 : ℕ}
    {v : ℕ → ℕ}
    (hu_pos : 0 < u) (hu3 : 3 ≤ u) (hu_odd : u % 2 = 1) (hr_cases : r = 1 ∨ r = 3)
    (hp_eq : p = 2 ^ 521 - 1) (hmask_def : mask = 2 ^ u - 1)
    (hv_lt : ∀ j, v j < u) (hv_k : v k = vLast)
    (hPc_0 : bitZ2 Pc 0 = 0) (hPl_0 : bitZ2 Pl 0 = 0)
    (hPc_bit : ∀ m < u, bitZ2 Pc ((u - m) % u) =
      ((k : ℕ) : ZMod 2) * ((m : ℕ) : ZMod 2) + ∑ j ∈ Finset.range k, if v j < m then (1 : ZMod 2) else 0)
    (hPl_bit : ∀ m < u, bitZ2 Pl ((u - m) % u) = ((m : ℕ) : ZMod 2) + if vLast < m then 1 else 0)
    (hfin_lt : resFin1 < 2 ^ u)
    (hfin_D : ∀ m < u, bitZ2 resFin1 m =
      (∑ t ∈ Finset.range (2 ^ (521 - (7 - 6))), bitZ2 Pc ((m + u - (t * 2 ^ (7 - 6)) % u) % u)) +
      (∑ t ∈ Finset.range (r * 2 ^ (519 - (7 - 6))), bitZ2 Pl ((m + u - (t * 2 ^ (7 - 6)) % u) % u)))
    (hloOdd_def : loOdd = Nat.land loLast 1)
    (hD0_def : D0 = Nat.xor resFin1 (SecpCert12.rotMod u mask resFin1 1))
    (hexIdx_def : exIdx = Nat.mod (Nat.sub u (Nat.mod p u)) u)
    (hexBit_def : exBit = Nat.land (Nat.shiftRight Pc exIdx) 1)
    (hbit0_def : bit0 = Nat.xor (Nat.xor (Nat.xor (Nat.land D0 1) exBit) loOdd) (Nat.land k 1)) :
    bitZ2 bit0 0 =
      ((loLast : ℕ) : ZMod 2) * (((p - 1) / 2 ^ 0 : ℕ) : ZMod 2) +
      (∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ 0),
        ∑ j ∈ Finset.range k, (((t * 2 ^ 0 + u - 1 - v j) / u : ℕ) : ZMod 2)) +
      (((loLast : ℕ) : ZMod 2) * (((r * 2 ^ 519 - 1) / 2 ^ 0 : ℕ) : ZMod 2) +
       ∑ t ∈ Finset.Icc 1 ((r * 2 ^ 519 - 1) / 2 ^ 0),
        (((t * 2 ^ 0 + u - 1 - vLast) / u : ℕ) : ZMod 2)) := by
  have hMc0 : (p - 1) / 2 ^ 0 = 2 ^ 521 - 2 := by rw [hp_eq, pow_zero, Nat.div_one]; omega
  have hMl0 : (r * 2 ^ 519 - 1) / 2 ^ 0 = r * 2 ^ 519 - 1 := by rw [pow_zero, Nat.div_one]
  rw [hMc0, hMl0]
  have hMc_ev : ((2 ^ 521 - 2 : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    have : 2 ^ 521 - 2 = 2 * (2 ^ 520 - 1) := by
      have := two_pow_521_eq_2_mul
      have : 1 ≤ (2 : ℕ) ^ 520 := two_pow_pos' 520
      omega
    rw [this]; exact dvd_mul_right 2 _
  have hMl_odd : ((r * 2 ^ 519 - 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : r * 2 ^ 519 = 2 * (r * 2 ^ 518) := by
      have h519 : (2 : ℕ) ^ 519 = 2 * 2 ^ 518 := by
        rw [show (519 : ℕ) = 518 + 1 by rfl, pow_succ, mul_comm]
      rw [h519, mul_left_comm]
    have hpos : 1 ≤ r * 2 ^ 518 :=
      Nat.mul_pos (by rcases hr_cases with hr | hr <;> omega) (two_pow_pos' 518)
    have hmod : (r * 2 ^ 519 - 1) % 2 = 1 := by omega
    rw [← ZMod.natCast_mod, hmod]; rfl
  rw [hMc_ev, mul_zero, zero_add, hMl_odd, mul_one]
  have hD0_0 : bitZ2 D0 0 =
      (∑ t ∈ Finset.range (2 ^ 521), bitZ2 Pc ((u - t % u) % u)) +
      (∑ t ∈ Finset.range (r * 2 ^ 519), bitZ2 Pl ((u - t % u) % u)) := by
    have h1_lt : 1 < u := by omega
    rw [hD0_def, hmask_def, bitZ2_xor, hfin_D 0 hu_pos, bitZ2_rotMod hfin_lt h1_lt hu_pos,
        hfin_D _ (Nat.mod_lt _ hu_pos)]
    simp only [show (7 - 6 : ℕ) = 1 by rfl, show (521 - 1 : ℕ) = 520 by rfl,
      show (519 - 1 : ℕ) = 518 by rfl, pow_one, zero_add]
    have h521 : 2 * 2 ^ 520 = 2 ^ 521 := two_pow_521_eq_2_mul.symm
    have h519 : 2 * (r * 2 ^ 518) = r * 2 ^ 519 := by
      have h1 : (2 : ℕ) ^ 519 = 2 * 2 ^ 518 := by rw [show (519 : ℕ) = 518 + 1 by rfl, pow_succ, mul_comm]
      rw [h1, mul_left_comm]
    calc (∑ t ∈ Finset.range (2 ^ 520), bitZ2 Pc ((u - (t * 2) % u) % u)) +
         (∑ t ∈ Finset.range (r * 2 ^ 518), bitZ2 Pl ((u - (t * 2) % u) % u)) +
         ((∑ t ∈ Finset.range (2 ^ 520), bitZ2 Pc (((u - 1) % u + u - (t * 2) % u) % u)) +
          (∑ t ∈ Finset.range (r * 2 ^ 518), bitZ2 Pl (((u - 1) % u + u - (t * 2) % u) % u)))
        = ((∑ t ∈ Finset.range (2 ^ 520), bitZ2 Pc ((u - (t * 2) % u) % u)) +
           (∑ t ∈ Finset.range (2 ^ 520), bitZ2 Pc (((u - 1) % u + u - (t * 2) % u) % u))) +
          ((∑ t ∈ Finset.range (r * 2 ^ 518), bitZ2 Pl ((u - (t * 2) % u) % u)) +
           (∑ t ∈ Finset.range (r * 2 ^ 518), bitZ2 Pl (((u - 1) % u + u - (t * 2) % u) % u))) := by ring
      _ = _ := by rw [p521_h2split hu_pos h1_lt, p521_h2split hu_pos h1_lt, h521, h519]
  have hcomp0 : (∑ t ∈ Finset.Icc 1 (2 ^ 521 - 2),
      ∑ j ∈ Finset.range k, (((t * 2 ^ 0 + u - 1 - v j) / u : ℕ) : ZMod 2)) =
      ((k : ℕ) : ZMod 2) + (∑ t ∈ Finset.range (2 ^ 521), bitZ2 Pc ((u - t % u) % u)) +
      bitZ2 Pc exIdx := by
    have hterm : ∀ t ∈ Finset.Icc 1 (2 ^ 521 - 2),
        (∑ j ∈ Finset.range k, (((t * 2 ^ 0 + u - 1 - v j) / u : ℕ) : ZMod 2)) =
          ((k : ℕ) : ZMod 2) * ((t : ℕ) : ZMod 2) + bitZ2 Pc ((u - t % u) % u) := by
      intro t _
      have h1 : ∀ j ∈ Finset.range k, (((t * 2 ^ 0 + u - 1 - v j) / u : ℕ) : ZMod 2) =
          (((t : ℕ) : ZMod 2) + ((t % u : ℕ) : ZMod 2)) + if v j < t % u then 1 else 0 :=
        fun j _ => p521_hq0 hu_pos hu_odd (hv_lt j)
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_add, hPc_bit _ (Nat.mod_lt _ hu_pos), add_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, p521_sum_Icc_521, mul_one]
    have hrange : (∑ t ∈ Finset.range (2 ^ 521), bitZ2 Pc ((u - t % u) % u)) =
        (∑ t ∈ Finset.Icc 1 (2 ^ 521 - 2), bitZ2 Pc ((u - t % u) % u)) + bitZ2 Pc exIdx := by
      have h2le : 2 ≤ (2 : ℕ) ^ 521 := by
        have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by norm_num : 1 ≤ 521)
        rwa [pow_one] at h
      have h1 : 2 ^ 521 = (2 ^ 521 - 1) + 1 := by omega
      conv_lhs => rw [h1, Finset.sum_range_succ]
      have hsp : Finset.range (2 ^ 521 - 1) = insert 0 (Finset.Icc 1 (2 ^ 521 - 2)) := by
        ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      simp only [Nat.zero_mod, Nat.sub_zero, Nat.mod_self, hPc_0, zero_add]
      have hex : (u - (2 ^ 521 - 1) % u) % u = exIdx := by rw [hexIdx_def, hp_eq]; rfl
      rw [hex]
    rw [hrange, add_assoc, add_assoc, z2_add_self, add_zero]
  have hlast0 : (∑ t ∈ Finset.Icc 1 (r * 2 ^ 519 - 1),
      (((t * 2 ^ 0 + u - 1 - vLast) / u : ℕ) : ZMod 2)) =
      ∑ t ∈ Finset.range (r * 2 ^ 519), bitZ2 Pl ((u - t % u) % u) := by
    have hterm : ∀ t ∈ Finset.Icc 1 (r * 2 ^ 519 - 1),
        (((t * 2 ^ 0 + u - 1 - vLast) / u : ℕ) : ZMod 2) =
          ((t : ℕ) : ZMod 2) + bitZ2 Pl ((u - t % u) % u) := by
      intro t _
      rw [p521_hq0 hu_pos hu_odd (hv_k ▸ hv_lt k), hPl_bit _ (Nat.mod_lt _ hu_pos), add_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        p521_sum_Icc_519_mul r (by rcases hr_cases with hr | hr <;> omega), zero_add]
    have hpos : 1 ≤ r * 2 ^ 519 :=
      Nat.mul_pos (by rcases hr_cases with hr | hr <;> omega) (two_pow_pos' 519)
    have hsp : Finset.range (r * 2 ^ 519) = insert 0 (Finset.Icc 1 (r * 2 ^ 519 - 1)) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Nat.zero_mod, Nat.sub_zero, Nat.mod_self, hPl_0, zero_add]
  rw [hcomp0, hlast0]
  have h1_0 : bitZ2 1 0 = 1 := by decide
  rw [hbit0_def, hexBit_def, hloOdd_def,
      bitZ2_xor, bitZ2_xor, bitZ2_xor, bitZ2_land, bitZ2_land, bitZ2_land, bitZ2_land,
      h1_0, mul_one, mul_one, mul_one, mul_one, bitZ2_shiftRight, zero_add,
      hD0_0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0]
  ring

private lemma p521OddU16_mid_bits_match {u k r p Pc Pl loLast vLast resFin2 res5122 top1 b' : ℕ}
    {v : ℕ → ℕ}
    (hr_cases : r = 1 ∨ r = 3) (hp_eq : p = 2 ^ 521 - 1) (hb519 : b' < 518)
    (hPc_quot : ∀ b t, 1 ≤ b →
      (∑ j ∈ Finset.range k, (((t * 2 ^ b + u - 1 - v j) / u : ℕ) : ZMod 2)) =
        bitZ2 Pc ((u - (t * 2 ^ b) % u) % u))
    (hPl_quot : ∀ b t, 1 ≤ b →
      (((t * 2 ^ b + u - 1 - vLast) / u : ℕ) : ZMod 2) =
        bitZ2 Pl ((u - (t * 2 ^ b) % u) % u))
    (h512_ans : ∀ b, bitZ2 res5122 b =
      if b < 512 then
        (∑ t ∈ Finset.Icc 1 (2 ^ (521 - (519 - 512 + b)) - 1), bitZ2 Pc ((u - (t * 2 ^ (519 - 512 + b)) % u) % u)) +
        (∑ t ∈ Finset.Icc 1 (r * 2 ^ (519 - (519 - 512 + b)) - 1), bitZ2 Pl ((u - (t * 2 ^ (519 - 512 + b)) % u) % u))
      else bitZ2 top1 (b - 512))
    (hfin_ans : ∀ b, bitZ2 resFin2 b =
      if b < 6 then
        (∑ t ∈ Finset.Icc 1 (2 ^ (521 - (7 - 6 + b)) - 1), bitZ2 Pc ((u - (t * 2 ^ (7 - 6 + b)) % u) % u)) +
        (∑ t ∈ Finset.Icc 1 (r * 2 ^ (519 - (7 - 6 + b)) - 1), bitZ2 Pl ((u - (t * 2 ^ (7 - 6 + b)) % u) % u))
      else bitZ2 res5122 (b - 6)) :
    bitZ2 resFin2 b' =
      ((loLast : ℕ) : ZMod 2) * (((p - 1) / 2 ^ (b' + 1) : ℕ) : ZMod 2) +
      (∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ (b' + 1)),
        ∑ j ∈ Finset.range k, (((t * 2 ^ (b' + 1) + u - 1 - v j) / u : ℕ) : ZMod 2)) +
      (((loLast : ℕ) : ZMod 2) * (((r * 2 ^ 519 - 1) / 2 ^ (b' + 1) : ℕ) : ZMod 2) +
       ∑ t ∈ Finset.Icc 1 ((r * 2 ^ 519 - 1) / 2 ^ (b' + 1)),
        (((t * 2 ^ (b' + 1) + u - 1 - vLast) / u : ℕ) : ZMod 2)) := by
  have hMc_b : (p - 1) / 2 ^ (b' + 1) = 2 ^ (521 - (b' + 1)) - 1 := by
    rw [hp_eq]
    have hsplit : 2 ^ 521 = 2 ^ (521 - (b' + 1)) * 2 ^ (b' + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (521 - (b' + 1)) := Nat.two_pow_pos _
    have hpow2 : 2 ≤ 2 ^ (b' + 1) := by
      have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by omega : 1 ≤ b' + 1)
      rwa [pow_one] at h
    have hnum : 2 ^ 521 - 1 - 1 = (2 ^ (b' + 1) - 2) + 2 ^ (b' + 1) * (2 ^ (521 - (b' + 1)) - 1) := by
      have h1 : 2 ^ (b' + 1) * (2 ^ (521 - (b' + 1)) - 1) + 2 ^ (b' + 1) = 2 ^ 521 := by
        rw [hsplit, mul_comm]; cases h : 2 ^ (521 - (b' + 1)) with | zero => omega | succ m => simp; ring
      omega
    rw [hnum, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), zero_add]
  have hMl_b : (r * 2 ^ 519 - 1) / 2 ^ (b' + 1) = r * 2 ^ (519 - (b' + 1)) - 1 := by
    have hsplit : 2 ^ 519 = 2 ^ (519 - (b' + 1)) * 2 ^ (b' + 1) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 1 ≤ r * 2 ^ (519 - (b' + 1)) :=
      Nat.mul_pos (by rcases hr_cases with hr | hr <;> omega) (two_pow_pos' _)
    have hpow2 : 1 ≤ 2 ^ (b' + 1) := Nat.two_pow_pos _
    have hnum : r * 2 ^ 519 - 1 = (2 ^ (b' + 1) - 1) + 2 ^ (b' + 1) * (r * 2 ^ (519 - (b' + 1)) - 1) := by
      have h1 : 2 ^ (b' + 1) * (r * 2 ^ (519 - (b' + 1)) - 1) + 2 ^ (b' + 1) = r * 2 ^ 519 := by
        have : r * 2 ^ 519 = (r * 2 ^ (519 - (b' + 1))) * 2 ^ (b' + 1) := by rw [hsplit, mul_assoc]
        rw [this, mul_comm]
        cases h : r * 2 ^ (519 - (b' + 1)) with | zero => omega | succ m => simp; ring
      omega
    rw [hnum, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), zero_add]
  have hMc_odd : ((2 ^ (521 - (b' + 1)) - 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : 2 ^ (521 - (b' + 1)) = 2 * 2 ^ (520 - (b' + 1)) := by
      have : 521 - (b' + 1) = (520 - (b' + 1)) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    have hpos := Nat.two_pow_pos (520 - (b' + 1))
    have hmod : (2 ^ (521 - (b' + 1)) - 1) % 2 = 1 := by omega
    rw [← ZMod.natCast_mod, hmod]; rfl
  have hMl_odd : ((r * 2 ^ (519 - (b' + 1)) - 1 : ℕ) : ZMod 2) = 1 := by
    have h2 : r * 2 ^ (519 - (b' + 1)) = 2 * (r * 2 ^ (518 - (b' + 1))) := by
      have : 519 - (b' + 1) = (518 - (b' + 1)) + 1 := by omega
      rw [this, pow_succ, mul_comm _ 2, mul_left_comm]
    have hpos : 1 ≤ r * 2 ^ (518 - (b' + 1)) :=
      Nat.mul_pos (by rcases hr_cases with hr | hr <;> omega) (two_pow_pos' _)
    have hmod : (r * 2 ^ (519 - (b' + 1)) - 1) % 2 = 1 := by omega
    rw [← ZMod.natCast_mod, hmod]; rfl
  rw [hMc_b, hMl_b, hMc_odd, hMl_odd, mul_one]
  have hcancel : ∀ A B C : ZMod 2, A + B + (A + C) = B + C := fun A B C => by
    calc A + B + (A + C) = (A + A) + (B + C) := by ring
      _ = B + C := by rw [z2_add_self, zero_add]
  rw [hcancel]
  have hrew : (∑ t ∈ Finset.Icc 1 (2 ^ (521 - (b' + 1)) - 1),
        ∑ j ∈ Finset.range k, (((t * 2 ^ (b' + 1) + u - 1 - v j) / u : ℕ) : ZMod 2)) +
      (∑ t ∈ Finset.Icc 1 (r * 2 ^ (519 - (b' + 1)) - 1),
        (((t * 2 ^ (b' + 1) + u - 1 - vLast) / u : ℕ) : ZMod 2)) =
      (∑ t ∈ Finset.Icc 1 (2 ^ (521 - (b' + 1)) - 1), bitZ2 Pc ((u - (t * 2 ^ (b' + 1)) % u) % u)) +
      (∑ t ∈ Finset.Icc 1 (r * 2 ^ (519 - (b' + 1)) - 1), bitZ2 Pl ((u - (t * 2 ^ (b' + 1)) % u) % u)) := by
    congr 1
    · refine Finset.sum_congr rfl fun t _ => hPc_quot (b' + 1) t (by omega)
    · refine Finset.sum_congr rfl fun t _ => hPl_quot (b' + 1) t (by omega)
  rw [hrew, hfin_ans b']
  by_cases hb6 : b' < 6
  · simp only [hb6, ↓reduceIte, show 7 - 6 + b' = b' + 1 by omega]
  · simp only [hb6, ↓reduceIte, h512_ans (b' - 6), show b' - 6 < 512 by omega, ↓reduceIte,
      show 519 - 512 + (b' - 6) = b' + 1 by omega]

/-- **Exact soundness of the `k = 16` strip algorithm** for every odd `u < 2^16`: `p521OddU16 u` is a
`521`-bit value whose bit `b` is `⊕_{x < 2^519} bit_b((x·u) mod (2^521 − 1))`. -/
theorem p521OddU16_sound {u : ℕ} (hu_odd : u % 2 = 1) (hu_lt : u < 65536) :
    p521OddU16 u < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (p521OddU16 u) b =
      ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p521Mod) b := by
  by_cases hu1 : u = 1
  · subst hu1; exact p521OddU16_sound_one
  · have hu3 : 3 ≤ u := by omega
    have hu_pos : 0 < u := by omega
    refine p521OddU16_elim hu1
      (fun val => val < 2 ^ 521 ∧
        ∀ b < 521, bitZ2 val b = ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p521Mod) b) ?_
    intro p mask omRev k Arev Pc0 Pc loLast vLast Pl0 Pl inv2 hm520 hm519
      Dc520 loOdd bit520c Dc519 bit519c r top res512 resFin D0 exIdx exBit bit0
      hp_def hmask_def homRev_def hk_def hArev_def hPc0_def hPc_def hloLast_def hvLast_def
      hPl0_def hPl_def hinv2_def hhm520_def hhm519_def hDc520_def hloOdd_def hbit520c_def
      hDc519_def hbit519c_def hr_def htop_def hres512_def hresFin_def hD0_def hexIdx_def hexBit_def hbit0_def
    rw [← hp_def]
    have hp_eq : p = 2 ^ 521 - 1 := hp_def ▸ p521Mod_eq
    have hr_cases : r = 1 ∨ r = 3 := by rw [hr_def]; omega
    have hk_lt : k < 16384 := by rw [hk_def]; omega
    have hpow521 : 2 ^ 521 = 4 * 2 ^ 519 := two_pow_521_eq_4_mul
    have hpow519_big : 65536 < 2 ^ 519 := two_pow_519_gt_65536
    let lo : ℕ → ℕ := fun j => (j * p + u - 1) / u
    let v : ℕ → ℕ := fun j => u * lo j - j * p
    have hlo_k : lo k = loLast := hloLast_def.symm
    have hv_k : v k = vLast := by dsimp only [v]; rw [hlo_k, hvLast_def]
    obtain ⟨hv_lt, hv_mod, hstrip_formula⟩ := p521OddU16_strip_formula hu_odd hu3 hu_lt
    dsimp only at hv_lt hv_mod hstrip_formula
    rw [← hp_def] at hv_lt hv_mod hstrip_formula
    change ∀ j, v j < u at hv_lt
    change ∀ j, v j = (j * ((u - p % u) % u)) % u at hv_mod
    rw [← hk_def, ← hr_def] at hstrip_formula
    have hstrip_formula' : ∀ b,
        (∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p) b) =
          ((loLast : ℕ) : ZMod 2) * (((p - 1) / 2 ^ b : ℕ) : ZMod 2) +
          (∑ t ∈ Finset.Icc 1 ((p - 1) / 2 ^ b),
            ∑ j ∈ Finset.range k, (((t * 2 ^ b + u - 1 - v j) / u : ℕ) : ZMod 2)) +
          (((loLast : ℕ) : ZMod 2) * (((r * 2 ^ 519 - 1) / 2 ^ b : ℕ) : ZMod 2) +
           ∑ t ∈ Finset.Icc 1 ((r * 2 ^ 519 - 1) / 2 ^ b),
            (((t * 2 ^ b + u - 1 - vLast) / u : ℕ) : ZMod 2)) := fun b => by
      simpa only [← hloLast_def, ← hvLast_def] using hstrip_formula b
    obtain ⟨hPc0_lt, hPc0_0, hPc0_bit⟩ := suffXorNo0_buildA_spec (steps := 16) (fuel := 14)
      (y := u) (p := p) (k := k) hu_pos (by norm_num; omega) (by norm_num; omega)
    have hPc0_eq : Pc0 = Nat.land (cond (Nat.beq (Nat.land (SecpCert12.buildA 14 u (2 ^ u - 1) (p % u) k) 1) 1)
        (Nat.xor (SecpCert12.suffXorLoop 16 1 (Nat.shiftRight (SecpCert12.buildA 14 u (2 ^ u - 1) (p % u) k) 1)) (2 ^ u - 1))
        (SecpCert12.suffXorLoop 16 1 (Nat.shiftRight (SecpCert12.buildA 14 u (2 ^ u - 1) (p % u) k) 1))) (Nat.xor (2 ^ u - 1) 1) := by
      rw [hPc0_def, hArev_def, hmask_def]
      unfold suffXor16No0
      rw [p521_suffXorLoop_eq]
    rw [← hPc0_eq] at hPc0_lt hPc0_0 hPc0_bit
    obtain ⟨hom_lt, hom_0, hom_bit⟩ := oddMaskRev_spec hu_odd hu3
    rw [← homRev_def] at hom_lt hom_0 hom_bit
    have hPc_lt : Pc < 2 ^ u := by
      rw [hPc_def]
      cases Nat.beq (Nat.land k 1) 1
      · exact hPc0_lt
      · simp only [Bool.cond_true]
        refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
        rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPc0_lt (Nat.pow_le_pow_right (by norm_num) hb)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le hom_lt (Nat.pow_le_pow_right (by norm_num) hb)), add_zero]
    have hPc_0 : bitZ2 Pc 0 = 0 := by
      rw [hPc_def]
      cases Nat.beq (Nat.land k 1) 1
      · exact hPc0_0
      · simp only [Bool.cond_true]; rw [bitZ2_xor, hPc0_0, hom_0, add_zero]
    have hPc_bit : ∀ m < u, bitZ2 Pc ((u - m) % u) =
        ((k : ℕ) : ZMod 2) * ((m : ℕ) : ZMod 2) + ∑ j ∈ Finset.range k, if v j < m then (1 : ZMod 2) else 0 := by
      intro m hm
      have hland_k : Nat.land k 1 = k % 2 := land_one_is_mod k
      have hsum_v : (∑ j ∈ Finset.range k, if (j * ((u - p % u) % u)) % u < m then (1 : ZMod 2) else 0) =
          ∑ j ∈ Finset.range k, if v j < m then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun j _ => by rw [hv_mod j]
      rw [hPc_def]
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hbe : Nat.beq (Nat.land k 1) 1 = false := by rw [hland_k, hk0]; rfl
        have hk_z2 : ((k : ℕ) : ZMod 2) = 0 := by rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hk0
        simp only [hbe, Bool.cond_false, hk_z2, zero_mul, zero_add]
        rw [hPc0_bit m hm, hsum_v]
      · have hbe : Nat.beq (Nat.land k 1) 1 = true := by rw [hland_k, hk1]; rfl
        have hk_z2 : ((k : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hk1]; rfl
        simp only [hbe, Bool.cond_true, hk_z2, one_mul, bitZ2_xor, hPc0_bit m hm, hom_bit m hm, hsum_v, add_comm]
    have hPl0_lt : Pl0 < 2 ^ u := by
      rw [hPl0_def]
      by_cases hv1 : u ≤ vLast + 1
      · have hble : Nat.ble u (Nat.add vLast 1) = true := Nat.ble_eq.mpr hv1
        simp only [hble, Bool.cond_true]; exact Nat.two_pow_pos u
      · have hble : Nat.ble u (Nat.add vLast 1) = false := by
          cases h : Nat.ble u (Nat.add vLast 1)
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hv1
        simp only [hble, Bool.cond_false]
        rw [shiftLeft_eq', nat_sub_eq, shiftLeft_eq', one_mul, nat_sub_eq, nat_sub_eq]
        have hsub_le : u - 1 - vLast + 1 ≤ u := by omega
        have hpow_le : 2 ^ (u - 1 - vLast) * 2 ≤ 2 ^ u := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hsub_le
        have hpos : 1 ≤ 2 ^ (u - 1 - vLast) := Nat.two_pow_pos _
        have hmul_lt : (2 ^ (u - 1 - vLast) - 1) * 2 ^ 1 < 2 ^ (u - 1 - vLast) * 2 := by
          rw [pow_one, Nat.sub_mul, one_mul]; omega
        omega
    have hPl0_bit : ∀ m < u, bitZ2 Pl0 ((u - m) % u) = if vLast < m then 1 else 0 := by
      intro m hm
      rw [hPl0_def]
      by_cases hv1 : u ≤ vLast + 1
      · have hble : Nat.ble u (Nat.add vLast 1) = true := Nat.ble_eq.mpr hv1
        have hnot : ¬ vLast < m := by omega
        simp [hble, hnot, bitZ2_zero]
      · have hble : Nat.ble u (Nat.add vLast 1) = false := by
          cases h : Nat.ble u (Nat.add vLast 1)
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hv1
        simp only [hble, Bool.cond_false]
        rw [bitZ2_shiftLeft]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hmod : (u - m) % u = u - m := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          have h1le : 1 ≤ u - m := by omega
          simp only [h1le, ↓reduceIte]
          rw [nat_sub_eq, shiftLeft_eq', one_mul, nat_sub_eq, nat_sub_eq, bitZ2_two_pow_sub_one]
          have hiff : u - m - 1 < u - 1 - vLast ↔ vLast < m := by omega
          simp [hiff]
    have hPl_lt : Pl < 2 ^ u := by
      rw [hPl_def]
      refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
      rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPl0_lt (Nat.pow_le_pow_right (by omega) hb)),
          bitZ2_eq_zero_of_lt (lt_of_lt_of_le hom_lt (Nat.pow_le_pow_right (by omega) hb)), add_zero]
    have hPl_0 : bitZ2 Pl 0 = 0 := by
      rw [hPl_def, bitZ2_xor, hom_0, add_zero]
      have := hPl0_bit 0 hu_pos
      simpa using this
    have hPl_bit : ∀ m < u, bitZ2 Pl ((u - m) % u) = ((m : ℕ) : ZMod 2) + if vLast < m then 1 else 0 := by
      intro m hm
      rw [hPl_def, bitZ2_xor, hPl0_bit m hm, hom_bit m hm, add_comm]
    have hPc_quot : ∀ b t, 1 ≤ b →
        (∑ j ∈ Finset.range k, (((t * 2 ^ b + u - 1 - v j) / u : ℕ) : ZMod 2)) =
          bitZ2 Pc ((u - (t * 2 ^ b) % u) % u) := by
      intro b t hb
      rw [hPc_bit _ (Nat.mod_lt _ hu_pos)]
      have hterm : ∀ j ∈ Finset.range k,
          (((t * 2 ^ b + u - 1 - v j) / u : ℕ) : ZMod 2) =
            (((t * 2 ^ b) % u : ℕ) : ZMod 2) + if v j < (t * 2 ^ b) % u then 1 else 0 :=
        fun j _ => quot_split_odd_mod2 hu_odd (hv_lt j) hb
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hPl_quot : ∀ b t, 1 ≤ b →
        (((t * 2 ^ b + u - 1 - vLast) / u : ℕ) : ZMod 2) =
          bitZ2 Pl ((u - (t * 2 ^ b) % u) % u) := by
      intro b t hb
      rw [hPl_bit _ (Nat.mod_lt _ hu_pos)]
      exact quot_split_odd_mod2 hu_odd (hv_k ▸ hv_lt k) hb
    have hhm520 : hm520 = 2 ^ 520 % u := by rw [hhm520_def, nat_mod_eq, shiftLeft_eq', one_mul]
    have hinv2_mod : (2 * inv2) % u = 1 := by
      have : 2 * inv2 = u + 1 := by rw [hinv2_def]; omega
      rw [this, show u + 1 = 1 + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hhm519 : hm519 = 2 ^ 519 % u := by
      rw [hhm519_def]
      have h1 : (hm520 * inv2) % u = (2 ^ 520 * inv2) % u := by
        rw [hhm520, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : 2 ^ 520 * inv2 = 2 ^ 519 * (2 * inv2) := by
        rw [two_pow_520_eq_2_mul, mul_comm 2 (2 ^ 519), mul_assoc]
      change (hm520 * inv2) % u = 2 ^ 519 % u
      rw [h1, h2, Nat.mul_mod, hinv2_mod, mul_one, Nat.mod_mod]
    have hDc520_lt : Dc520 < 2 ^ u := by
      rw [hDc520_def, hmask_def]
      refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
      rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPc_lt (Nat.pow_le_pow_right (by omega) hb)),
          bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu_pos hPc_lt (by rw [hhm520]; exact Nat.mod_lt _ hu_pos))
            (Nat.pow_le_pow_right (by omega) hb)), add_zero]
    have hDc520_bit : ∀ m < u, bitZ2 Dc520 m =
        ∑ t ∈ Finset.range 2, bitZ2 Pc ((m + u - (t * 2 ^ 520) % u) % u) := by
      intro m hm
      rw [hDc520_def, hmask_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm, one_mul]
      rw [bitZ2_xor, bitZ2_rotMod hPc_lt (by rw [hhm520]; exact Nat.mod_lt _ hu_pos) hm, hhm520]
    have hDc519_lt : Dc519 < 2 ^ u := by
      rw [hDc519_def, hmask_def]
      refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
      rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hDc520_lt (Nat.pow_le_pow_right (by omega) hb)),
          bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu_pos hDc520_lt (by rw [hhm519]; exact Nat.mod_lt _ hu_pos))
            (Nat.pow_le_pow_right (by omega) hb)), add_zero]
    have hDc519_bit : ∀ m < u, bitZ2 Dc519 m =
        ∑ t ∈ Finset.range 4, bitZ2 Pc ((m + u - (t * 2 ^ 519) % u) % u) := by
      intro m hm
      have hrot := bitZ2_rotMod hDc520_lt (show hm519 < u by rw [hhm519]; exact Nat.mod_lt _ hu_pos) hm
      rw [hDc519_def, hmask_def, bitZ2_xor, hDc520_bit m hm, hrot, hDc520_bit _ (Nat.mod_lt _ hu_pos)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, Nat.zero_mod,
        Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm, one_mul, Nat.mod_eq_of_lt (Nat.mod_lt _ hu_pos)]
      have h2eq : 2 * 2 ^ 519 = 2 ^ 520 := two_pow_520_eq_2_mul.symm
      have h3eq : 3 * 2 ^ 519 = 2 ^ 520 + 2 ^ 519 := by rw [two_pow_520_eq_2_mul]; omega
      rw [h2eq, h3eq, hhm519]
      have hsub3 : ((m + u - 2 ^ 519 % u) % u + u - 2 ^ 520 % u) % u =
          (m + u - (2 ^ 520 + 2 ^ 519) % u) % u := by
        rw [Nat.add_mod]
        set B := 2 ^ 519 % u
        set C := 2 ^ 520 % u
        have hB : B < u := Nat.mod_lt _ hu_pos
        have hC : C < u := Nat.mod_lt _ hu_pos
        by_cases hmB : B ≤ m
        · have h1 : (m + u - B) % u = m - B := by
            rw [show m + u - B = (m - B) + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          by_cases hBC : C + B < u
          · rw [Nat.mod_eq_of_lt hBC]
            by_cases hmBC : C + B ≤ m
            · rw [show m - B + u - C = (m - (C + B)) + u by omega,
                  show m + u - (C + B) = (m - (C + B)) + u by omega]
            · rw [show m - B + u - C = m + u - (C + B) by omega]
          · have hBCm : (C + B) % u = C + B - u := by
              have hrew : C + B = (C + B - u) + u := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hBCm, show m + u - (C + B - u) = (m - B + u - C) + u by omega, Nat.add_mod_right]
        · have h1 : (m + u - B) % u = m + u - B := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          by_cases hBC : C + B < u
          · rw [Nat.mod_eq_of_lt hBC,
                show m + u - B + u - C = (m + u - (C + B)) + u by omega, Nat.add_mod_right]
          · have hBCm : (C + B) % u = C + B - u := by
              have hrew : C + B = (C + B - u) + u := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hBCm]
            by_cases hle2 : C + B - u ≤ m
            · rw [show m + u - B + u - C = (m - (C + B - u)) + u by omega,
                  show m + u - (C + B - u) = (m - (C + B - u)) + u by omega]
            · rw [show m + u - B + u - C = m + u - (C + B - u) by omega]
      rw [hsub3]; ring
    have hbit520c_lt2 : bit520c < 2 := by
      rw [hbit520c_def]
      refine nat_lt_two_pow_of_bitZ2 (n := 1) fun b hb => ?_
      rw [bitZ2_xor, bitZ2_land, hloOdd_def, bitZ2_land]
      have h1 : bitZ2 1 b = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hb)
      simp [h1]
    have hbit519c_lt2 : bit519c < 2 := by
      rw [hbit519c_def]
      refine nat_lt_two_pow_of_bitZ2 (n := 1) fun b hb => ?_
      rw [bitZ2_xor, bitZ2_land, hloOdd_def, bitZ2_land]
      have h1 : bitZ2 1 b = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hb)
      simp [h1]
    have htop_D_lt : top.2 < 2 ^ u := by
      rw [htop_def, hmask_def]
      rcases hr_cases with hr1 | hr3
      · have hbr : Nat.beq r 1 = true := by rw [hr1]; rfl
        simp only [hbr, Bool.cond_true]
        refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
        rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hDc519_lt (Nat.pow_le_pow_right (by norm_num) hb)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPl_lt (Nat.pow_le_pow_right (by norm_num) hb)), add_zero]
      · have hbr : Nat.beq r 1 = false := by rw [hr3]; rfl
        simp only [hbr, Bool.cond_false]
        refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
        rw [bitZ2_xor Dc519,
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le hDc519_lt (Nat.pow_le_pow_right (by norm_num) hb)), zero_add,
            bitZ2_xor, bitZ2_xor Pl,
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le hPl_lt (Nat.pow_le_pow_right (by norm_num) hb)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu_pos hPl_lt (show hm519 < u by rw [hhm519]; exact Nat.mod_lt _ hu_pos))
              (Nat.pow_le_pow_right (by norm_num) hb)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu_pos hPl_lt (show hm520 < u by rw [hhm520]; exact Nat.mod_lt _ hu_pos))
              (Nat.pow_le_pow_right (by norm_num) hb))]
        simp
    have htop_D_spec : ∀ m < u, bitZ2 top.2 m =
        (∑ t ∈ Finset.range (2 ^ (521 - 519)), bitZ2 Pc ((m + u - (t * 2 ^ 519) % u) % u)) +
        (∑ t ∈ Finset.range (r * 2 ^ (519 - 519)), bitZ2 Pl ((m + u - (t * 2 ^ 519) % u) % u)) := by
      intro m hm
      rw [htop_def, hmask_def]
      rcases hr_cases with hr1 | hr3
      · have hbr : Nat.beq r 1 = true := by rw [hr1]; rfl
        rw [hbr, Bool.cond_true]
        simp only [hr1, Nat.sub_self, pow_zero, mul_one,
          show (521 - 519 : ℕ) = 2 by rfl, show (2 ^ 2 : ℕ) = 4 by norm_num]
        rw [bitZ2_xor Dc519, hDc519_bit m hm, Finset.sum_range_one]
        simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      · have hbr : Nat.beq r 1 = false := by rw [hr3]; rfl
        rw [hbr, Bool.cond_false]
        simp only [hr3, Nat.sub_self, pow_zero, mul_one,
          show (521 - 519 : ℕ) = 2 by rfl, show (2 ^ 2 : ℕ) = 4 by norm_num]
        rw [bitZ2_xor Dc519, hDc519_bit m hm]
        refine congrArg (_ + ·) ?_
        rw [bitZ2_xor (Nat.xor Pl _), bitZ2_xor Pl,
            bitZ2_rotMod hPl_lt (show hm519 < u by rw [hhm519]; exact Nat.mod_lt _ hu_pos) hm,
            bitZ2_rotMod hPl_lt (show hm520 < u by rw [hhm520]; exact Nat.mod_lt _ hu_pos) hm,
            hhm519, hhm520]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, Nat.zero_mod,
          Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hm, one_mul]
        rw [two_pow_520_eq_2_mul]
    have htop_ans_lt : top.1 < 4 := by
      have hlor_lt : ∀ a b, a < 2 → b < 2 → Nat.lor (Nat.shiftLeft a 1) b < 4 := by
        intro a b ha hb
        refine nat_lt_two_pow_of_bitZ2 (n := 2) fun j hj => ?_
        have hdisj : (Nat.shiftLeft a 1).testBit j = false ∨ b.testBit j = false := by
          right
          have hbj : b < 2 ^ j := calc b < 2 ^ 1 := hb
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact Nat.testBit_lt_two_pow hbj
        rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
        have h1 : 1 ≤ j := by omega
        simp only [h1, ↓reduceIte]
        have ha_j : a < 2 ^ (j - 1) := calc a < 2 ^ 1 := ha
          _ ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hb_j : b < 2 ^ j := calc b < 2 ^ 1 := hb
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [bitZ2_eq_zero_of_lt ha_j, bitZ2_eq_zero_of_lt hb_j, add_zero]
      rw [htop_def]
      rcases hr_cases with hr1 | hr3
      · have hbr : Nat.beq r 1 = true := by rw [hr1]; rfl
        simp only [hbr, Bool.cond_true]
        exact hlor_lt bit520c bit519c hbit520c_lt2 hbit519c_lt2
      · have hbr : Nat.beq r 1 = false := by rw [hr3]; rfl
        simp only [hbr, Bool.cond_false]
        refine hlor_lt _ _ ?_ ?_
        · refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
          rw [bitZ2_xor bit520c,
              bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit520c_lt2 hj),
              bitZ2_xor, bitZ2_land, hloOdd_def, bitZ2_land]
          have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
          simp [h1]
        · refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
          rw [bitZ2_xor bit519c,
              bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit519c_lt2 hj),
              bitZ2_land]
          have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
          simp [h1]
    have h1_0 : bitZ2 1 0 = 1 := by decide
    have hlo_0 : bitZ2 loOdd 0 = ((loLast : ℕ) : ZMod 2) := by
      rw [hloOdd_def, bitZ2_land, h1_0, mul_one, ← natCast_z2_eq_bit0]
    have htop_bit0 : bitZ2 top.1 0 = ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p) 519 := by
      rw [hstrip_formula' 519]
      have hMc : (p - 1) / 2 ^ 519 = 3 := by
        have h1 : p - 1 = (2 ^ 519 - 2) + 2 ^ 519 * 3 := by omega
        rw [h1, Nat.add_mul_div_left _ _ (two_pow_pos' 519), Nat.div_eq_of_lt (by omega), zero_add]
      have hbit519c_0 : bitZ2 bit519c 0 = ((loLast : ℕ) : ZMod 2) * ((3 : ℕ) : ZMod 2) +
          ∑ t ∈ Finset.Icc 1 3, ∑ j ∈ Finset.range k, (((t * 2 ^ 519 + u - 1 - v j) / u : ℕ) : ZMod 2) := by
        rw [hbit519c_def, bitZ2_xor, hlo_0, bitZ2_land, h1_0, mul_one, hDc519_bit 0 hu_pos]
        have hsp : Finset.range 4 = insert 0 (Finset.Icc 1 3) := by decide
        rw [hsp, Finset.sum_insert (by simp)]
        simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, zero_add, Nat.mod_self, hPc_0]
        have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
        rw [h3, mul_one, add_comm]
        refine congrArg (_ + ·) ?_
        refine Finset.sum_congr rfl fun t _ => (hPc_quot 519 t (by omega)).symm
      rw [hMc, htop_def, hmask_def]
      rcases hr_cases with hr1 | hr3
      · have hbr : Nat.beq r 1 = true := by rw [hr1]; rfl
        have hMl : (r * 2 ^ 519 - 1) / 2 ^ 519 = 0 := by
          rw [hr1, one_mul]; exact Nat.div_eq_of_lt (by omega)
        rw [hMl]
        simp only [hbr, Bool.cond_true, Nat.cast_zero, mul_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
          Finset.sum_empty, add_zero]
        have hdisj : (Nat.shiftLeft bit520c 1).testBit 0 = false ∨ bit519c.testBit 0 = false := by
          left; simp
        rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hbit519c_0]
      · have hbr : Nat.beq r 1 = false := by rw [hr3]; rfl
        have hMl : (r * 2 ^ 519 - 1) / 2 ^ 519 = 2 := by
          rw [hr3]
          have h1 : 3 * 2 ^ 519 - 1 = (2 ^ 519 - 1) + 2 ^ 519 * 2 := by omega
          rw [h1, Nat.add_mul_div_left _ _ (two_pow_pos' 519), Nat.div_eq_of_lt (by omega), zero_add]
        rw [hMl]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        simp only [hbr, Bool.cond_false, h2z, mul_zero, zero_add]
        have hdisj : (Nat.shiftLeft (Nat.xor bit520c (Nat.xor (Nat.land (Nat.xor Pl (SecpCert12.rotMod u (2 ^ u - 1) Pl hm520)) 1) loOdd)) 1).testBit 0 = false ∨
            (Nat.xor bit519c (Nat.land (Nat.xor (Nat.xor Pl (SecpCert12.rotMod u (2 ^ u - 1) Pl hm519)) (SecpCert12.rotMod u (2 ^ u - 1) Pl hm520)) 1)).testBit 0 = false := by
          left; simp
        rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, bitZ2_xor bit519c, bitZ2_land, h1_0, mul_one,
          hbit519c_0]
        have hlast : bitZ2 (Nat.xor (Nat.xor Pl (SecpCert12.rotMod u (2 ^ u - 1) Pl hm519))
            (SecpCert12.rotMod u (2 ^ u - 1) Pl hm520)) 0 =
            ∑ t ∈ Finset.Icc 1 2, (((t * 2 ^ 519 + u - 1 - vLast) / u : ℕ) : ZMod 2) := by
          rw [bitZ2_xor (Nat.xor Pl _), bitZ2_xor Pl, hPl_0, zero_add,
              bitZ2_rotMod hPl_lt (show hm519 < u by rw [hhm519]; exact Nat.mod_lt _ hu_pos) hu_pos,
              bitZ2_rotMod hPl_lt (show hm520 < u by rw [hhm520]; exact Nat.mod_lt _ hu_pos) hu_pos,
              hhm519, hhm520]
          have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
          rw [hIcc2, Finset.sum_pair (by omega)]
          rw [hPl_quot 519 1 (by omega), hPl_quot 519 2 (by omega)]
          simp only [zero_add, one_mul, two_pow_520_eq_2_mul]
        rw [hlast]
    have htop_bit1 : bitZ2 top.1 1 = ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p) 520 := by
      rw [hstrip_formula' 520]
      have hMc : (p - 1) / 2 ^ 520 = 1 := by
        have h2_521 := two_pow_521_eq_2_mul
        have h2_520 := two_pow_520_eq_2_mul
        have h1 : p - 1 = (2 ^ 520 - 2) + 2 ^ 520 * 1 := by omega
        rw [h1, Nat.add_mul_div_left _ _ (two_pow_pos' 520), Nat.div_eq_of_lt (by omega), zero_add]
      have hbit520c_0 : bitZ2 bit520c 0 = ((loLast : ℕ) : ZMod 2) * ((1 : ℕ) : ZMod 2) +
          ∑ t ∈ Finset.Icc 1 1, ∑ j ∈ Finset.range k, (((t * 2 ^ 520 + u - 1 - v j) / u : ℕ) : ZMod 2) := by
        rw [hbit520c_def, bitZ2_xor, hlo_0, bitZ2_land, h1_0, mul_one, hDc520_bit 0 hu_pos]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, zero_add, Nat.mod_self, hPc_0,
          Nat.cast_one, mul_one, Finset.Icc_self, Finset.sum_singleton, one_mul]
        rw [add_comm]
        refine congrArg (_ + ·) ?_
        have hq := (hPc_quot 520 1 (by omega)).symm
        simp only [one_mul] at hq
        exact hq
      rw [hMc, htop_def, hmask_def]
      rcases hr_cases with hr1 | hr3
      · have hbr : Nat.beq r 1 = true := by rw [hr1]; rfl
        have hMl : (r * 2 ^ 519 - 1) / 2 ^ 520 = 0 := by
          rw [hr1, one_mul]; have := two_pow_520_eq_2_mul; exact Nat.div_eq_of_lt (by omega)
        rw [hMl]
        simp only [hbr, Bool.cond_true, Nat.cast_zero, mul_zero, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
          Finset.sum_empty, add_zero]
        have hdisj : (Nat.shiftLeft bit520c 1).testBit 1 = false ∨ bit519c.testBit 1 = false := by
          right; exact Nat.testBit_lt_two_pow (by omega : bit519c < 2 ^ 1)
        rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
        simp only [le_refl, ↓reduceIte, Nat.sub_self, bitZ2_eq_zero_of_lt (by omega : bit519c < 2 ^ 1),
          add_zero, hbit520c_0]
      · have hbr : Nat.beq r 1 = false := by rw [hr3]; rfl
        have hMl : (r * 2 ^ 519 - 1) / 2 ^ 520 = 1 := by
          rw [hr3]
          have h2_520 := two_pow_520_eq_2_mul
          have h1 : 3 * 2 ^ 519 - 1 = (2 ^ 519 - 1) + 2 ^ 520 * 1 := by omega
          rw [h1, Nat.add_mul_div_left _ _ (two_pow_pos' 520), Nat.div_eq_of_lt (by omega), zero_add]
        rw [hMl]
        simp only [hbr, Bool.cond_false, Nat.cast_one, mul_one, Finset.Icc_self, Finset.sum_singleton, one_mul]
        set bit519_tot := Nat.xor bit519c (Nat.land (Nat.xor (Nat.xor Pl (SecpCert12.rotMod u (2 ^ u - 1) Pl hm519)) (SecpCert12.rotMod u (2 ^ u - 1) Pl hm520)) 1)
        have hlt_519 : bit519_tot < 2 := by
          refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
          rw [bitZ2_xor bit519c,
              bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit519c_lt2 hj),
              bitZ2_land]
          have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
          simp [h1]
        have hdisj : (Nat.shiftLeft (Nat.xor bit520c (Nat.xor (Nat.land (Nat.xor Pl (SecpCert12.rotMod u (2 ^ u - 1) Pl hm520)) 1) loOdd)) 1).testBit 1 = false ∨
            bit519_tot.testBit 1 = false := by
          right; exact Nat.testBit_lt_two_pow (by omega : bit519_tot < 2 ^ 1)
        rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
        simp only [le_refl, ↓reduceIte, Nat.sub_self, bitZ2_eq_zero_of_lt (by omega : bit519_tot < 2 ^ 1),
          add_zero, bitZ2_xor bit520c, hbit520c_0]
        rw [bitZ2_xor _ loOdd, hlo_0, bitZ2_land, h1_0, mul_one,
            bitZ2_xor Pl, hPl_0, zero_add,
            bitZ2_rotMod hPl_lt (show hm520 < u by rw [hhm520]; exact Nat.mod_lt _ hu_pos) hu_pos, hhm520]
        have hq := (hPl_quot 520 1 (by omega)).symm
        simp only [one_mul] at hq
        rw [zero_add, hq]
        simp only [Nat.cast_one, mul_one, Finset.Icc_self, Finset.sum_singleton, one_mul]
        ring
    obtain ⟨h512_lt, h512_D, h512_ans⟩ :=
      p521_loopD1_spec hu_odd hu3 hPc_lt hPl_lt hPc_0 hPl_0 r 512 519 hm519 top.2 top.1
        (by omega) (le_refl 519) hhm519 htop_D_lt htop_D_spec
    have h512_eq : P521Cert15.loopD1 u (2 ^ u - 1) ((u + 1) / 2) 512 hm519 top.2 top.1 = res512 := by
      rw [← hmask_def, ← hinv2_def, ← hres512_def]
    rw [h512_eq] at h512_lt h512_D h512_ans
    have hhm7 : Nat.mod (Nat.shiftLeft 1 7) u = 2 ^ 7 % u := by rw [nat_mod_eq, shiftLeft_eq', one_mul]
    obtain ⟨hfin_lt, hfin_D, hfin_ans⟩ :=
      p521_loopD1_spec hu_odd hu3 hPc_lt hPl_lt hPc_0 hPl_0 r 6 7 (Nat.mod (Nat.shiftLeft 1 7) u) res512.1 res512.2
        (by omega) (by omega) hhm7 h512_lt (by simpa only [show (519 - 512 : ℕ) = 7 by rfl] using h512_D)
    have hfin_eq : P521Cert15.loopD1 u (2 ^ u - 1) ((u + 1) / 2) 6 (Nat.mod (Nat.shiftLeft 1 7) u) res512.1 res512.2 = resFin := by
      rw [← hmask_def, ← hinv2_def, ← hresFin_def]
    rw [hfin_eq] at hfin_lt hfin_D hfin_ans
    have hbit0_lt2 : bit0 < 2 := by
      rw [hbit0_def, hexBit_def, hloOdd_def]
      refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
      rw [bitZ2_xor, bitZ2_xor, bitZ2_xor, bitZ2_land, bitZ2_land, bitZ2_land, bitZ2_land]
      have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
      simp [h1]
    have hresFin_ans_lt : resFin.2 < 2 ^ 520 := by
      refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
      rw [hfin_ans b]
      have hnb6 : ¬ b < 6 := by omega
      simp only [hnb6, ↓reduceIte, h512_ans (b - 6)]
      have hnb512 : ¬ b - 6 < 512 := by omega
      simp only [hnb512, ↓reduceIte]
      have h4_le : 4 ≤ 2 ^ (b - 6 - 512) :=
        le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by omega))
      exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le htop_ans_lt h4_le)
    refine ⟨?_, fun b hb => ?_⟩
    · refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
      have hdisj : (Nat.shiftLeft resFin.2 1).testBit b = false ∨ bit0.testBit b = false := by
        right; exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt_two hbit0_lt2 (by omega))
      rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
      have h1 : 1 ≤ b := by omega
      simp only [h1, ↓reduceIte]
      rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le hresFin_ans_lt (pow_le_pow_right₀ (by norm_num) (by omega))),
          bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit0_lt2 (by omega)), add_zero]
    · have hdisj : (Nat.shiftLeft resFin.2 1).testBit b = false ∨ bit0.testBit b = false := by
        cases b with
        | zero => left; simp
        | succ b' => right; exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt_two hbit0_lt2 (by omega))
      rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
      cases b with
      | zero =>
          simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add]
          rw [hstrip_formula' 0]
          exact p521OddU16_bit0_match hu_pos hu3 hu_odd hr_cases hp_eq hmask_def hv_lt hv_k hPc_0 hPl_0
            hPc_bit hPl_bit hfin_lt hfin_D hloOdd_def hD0_def hexIdx_def hexBit_def hbit0_def
      | succ b' =>
          have h1le : 1 ≤ b' + 1 := by omega
          simp only [h1le, ↓reduceIte, Nat.add_sub_cancel]
          rw [bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit0_lt2 h1le), add_zero]
          by_cases hb519 : b' < 518
          · rw [hstrip_formula' (b' + 1)]
            exact p521OddU16_mid_bits_match hr_cases hp_eq hb519 hPc_quot hPl_quot h512_ans hfin_ans
          · rw [hfin_ans b']
            have hnb6 : ¬ b' < 6 := by omega
            simp only [hnb6, ↓reduceIte, h512_ans (b' - 6)]
            have hnb512 : ¬ b' - 6 < 512 := by omega
            simp only [hnb512, ↓reduceIte]
            by_cases h518 : b' = 518
            · subst h518
              rw [show (518 - 6 - 512 : ℕ) = 0 by rfl, show (518 + 1 : ℕ) = 519 by rfl]
              exact htop_bit0
            · have h519 : b' = 519 := by omega
              subst h519
              rw [show (519 - 6 - 512 : ℕ) = 1 by rfl, show (519 + 1 : ℕ) = 520 by rfl]
              exact htop_bit1

end Section1OddU16Soundness

set_option exponentiation.threshold 522
set_option maxRecDepth 2000

section Section2QuarterRow16

/-! ## Section 2: The `535`-Dim Quarter Face `x < 2^519, y < 2^16` — Even/Odd Split & Certified Row -/

/-- Exact meaning of the leaf XOR tree, stated for an ABSTRACT row function `R` (so that no explicit
`range (2^519)` sum is ever unified by `rw`/`congr`): if `bitZ2 (p521OddU16 u) b = R b u` for all odd
`u < 2^16`, then `p521Tree16 d idx` is the XOR of `p521OddU16 (2 (idx + j) + 1)`, `j < 2^d`. -/
private lemma p521Tree16_spec_gen (R : ℕ → ℕ → ZMod 2)
    (hR : ∀ u : ℕ, u % 2 = 1 → u < 65536 →
      p521OddU16 u < 2 ^ 521 ∧ ∀ b < 521, bitZ2 (p521OddU16 u) b = R b u) :
    ∀ (d idx : ℕ), idx + 2 ^ d ≤ 32768 →
    p521Tree16 d idx < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (p521Tree16 d idx) b = ∑ j ∈ Finset.range (2 ^ d), R b (2 * (idx + j) + 1)
  | 0, idx, hle => by
      have hlt : 2 * idx + 1 < 65536 := by omega
      obtain ⟨hU_lt, hU_bit⟩ := hR (2 * idx + 1) (by omega) hlt
      unfold p521Tree16
      rw [nat_add_eq, nat_mul_eq]
      refine ⟨hU_lt, fun b hb => ?_⟩
      rw [pow_zero, Finset.sum_range_one, add_zero]
      exact hU_bit b hb
  | d + 1, idx, hle => by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow] at hle
      have hle1 : idx + 2 ^ d ≤ 32768 := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hle
      have hle2 : idx + 2 ^ d + 2 ^ d ≤ 32768 := by rwa [Nat.add_assoc]
      obtain ⟨hlt1, hbit1⟩ := p521Tree16_spec_gen R hR d idx hle1
      have hsh : Nat.shiftLeft 1 d = 2 ^ d := by rw [shiftLeft_eq', one_mul]
      obtain ⟨hlt2, hbit2⟩ := p521Tree16_spec_gen R hR d (idx + 2 ^ d) hle2
      unfold p521Tree16
      rw [nat_add_eq, hsh]
      refine ⟨?_, fun b hb => ?_⟩
      · refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
        rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hlt1 (pow_le_pow_right₀ (by norm_num) hk)),
            bitZ2_eq_zero_of_lt (lt_of_lt_of_le hlt2 (pow_le_pow_right₀ (by norm_num) hk)), add_zero]
      · rw [bitZ2_xor, hbit1 b hb, hbit2 b hb, hpow, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by congr 3; omega

/-- `∑_{y < 2n} f y = ∑_{j < n} f (2j) + ∑_{j < n} f (2j + 1)` over `ZMod 2`. -/
private lemma sum_range_two_mul_split (f : ℕ → ZMod 2) : ∀ n : ℕ,
    (∑ y ∈ Finset.range (2 * n), f y) =
      (∑ j ∈ Finset.range n, f (2 * j)) + ∑ j ∈ Finset.range n, f (2 * j + 1)
  | 0 => by simp
  | n + 1 => by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul_split f n, Finset.sum_range_succ (fun j => f (2 * j)),
        Finset.sum_range_succ (fun j => f (2 * j + 1))]
      ring

private lemma range_filter_land_eq (n : ℕ) (hn : n < 521) :
    (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ n - 1) = y') = Finset.range (2 ^ n) := by
  ext y'
  simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
  have hlt : (2 : ℕ) ^ n < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) hn
  constructor
  · rintro ⟨_, hmod⟩; rw [← hmod]; exact Nat.mod_lt _ (two_pow_pos' n)
  · intro hy; exact ⟨lt_trans hy hlt, Nat.mod_eq_of_lt hy⟩

private lemma p521QuarterVal15_lt' : P521Cert15.p521QuarterVal15 < 2 ^ 521 := by
  unfold P521Cert15.p521QuarterVal15; decide +kernel

private lemma p521QuarterVal16_lt' : p521QuarterVal16 < 2 ^ 521 := by
  unfold p521QuarterVal16; decide +kernel

/-- Even/odd `y` split of the `535`-dim quarter row, for an ABSTRACT row function `R`:
`y = 2 y'` contributes the rotated `k = 15` face row, odd `y` the certified tree XOR. -/
private lemma quarter_row_gen (R : ℕ → ℕ → ZMod 2) (b b' : Fin 521) (hb' : b'.1 = (b.1 + 521 - 1) % 521)
    (hT : bitZ2 (p521Tree16 15 0) b.1 = ∑ j ∈ Finset.range (2 ^ 15), R b.1 (2 * (0 + j) + 1))
    (hRot : ∀ y : ℕ, R b.1 (2 * y) = R b'.1 y)
    (hF16 : faceRow (rectFace 521 519 0 (2 ^ 16 - 1)) p521MulBits b =
      ∑ y ∈ Finset.range (2 ^ 16), R b.1 (0 + y))
    (hF15 : faceRow (rectFace 521 519 0 (2 ^ 15 - 1)) p521MulBits b' =
      ∑ y ∈ Finset.range (2 ^ 15), R b'.1 (0 + y)) :
    faceRow (rectFace 521 519 0 (2 ^ 16 - 1)) p521MulBits b = bitZ2 p521QuarterVal16 b.1 := by
  rw [← p521_k16_quarter_eq, bitZ2_xor, ← p521_k16_odd_xor_cert, hT,
      bitZ2_rotL521 p521QuarterVal15_lt' (by norm_num) b.isLt, ← hb',
      ← p521_k15_quarter_faceRow_eq b', hF16, hF15,
      show (2 : ℕ) ^ 16 = 2 * 2 ^ 15 by norm_num, sum_range_two_mul_split]
  -- `congr 1` would try `rfl` on sums over the literal `range 32768` (deep `List.range` unfolding);
  -- `congrArg₂` produces the two goals without any closing attempt.
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [zero_add]
    exact hRot y
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zero_add]

/-- **Exact `535`-dim quarter-face parity row** for NIST `P-521` (`x < 2^519, y < 2^16`): the even `y`
contribute Track 38's certified `k = 15` row rotated by one bit, the odd `y` contribute the certified
XOR `p521OddXor16` of all `32,768` sound strip values `p521OddU16 u`. -/
theorem p521_k16_quarter_faceRow_eq (b : Fin 521) :
    faceRow (rectFace 521 519 0 (2 ^ 16 - 1)) p521MulBits b = bitZ2 p521QuarterVal16 b.1 := by
  have hb := b.isLt
  obtain ⟨b', hb'⟩ : ∃ b' : Fin 521, b'.1 = (b.1 + 521 - 1) % 521 :=
    ⟨⟨(b.1 + 521 - 1) % 521, Nat.mod_lt _ (by omega)⟩, rfl⟩
  have hT : bitZ2 (p521Tree16 15 0) b.1 = ∑ j ∈ Finset.range (2 ^ 15),
      ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * (2 * (0 + j) + 1)) % p521Mod) b.1 :=
    (p521Tree16_spec_gen (fun c u => ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p521Mod) c)
      (fun _ h1 h2 => p521OddU16_sound h1 h2) 15 0 (by norm_num)).2 b.1 hb
  have hRot : ∀ y : ℕ, (∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * (2 * y)) % p521Mod) b.1) =
      ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * y) % p521Mod) b'.1 := fun y =>
    Finset.sum_congr rfl fun x _ => by
      rw [hb', show x * (2 * y) = x * y * 2 ^ 1 by ring]
      exact bitZ2_mul_two_pow_mod_p521 (by norm_num) hb
  have hF16 : faceRow (rectFace 521 519 0 (2 ^ 16 - 1)) p521MulBits b =
      ∑ y ∈ Finset.range (2 ^ 16), ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * (0 + y)) % p521Mod) b.1 := by
    unfold p521MulBits
    rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos' 521)
          (lt_trans (by norm_num : 2 ^ 16 - 1 < 2 ^ 16) two_pow_521_gt_two_pow_16) (by simp),
        range_filter_land_eq 16 (by norm_num)]
  have hF15 : faceRow (rectFace 521 519 0 (2 ^ 15 - 1)) p521MulBits b' =
      ∑ y ∈ Finset.range (2 ^ 15), ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * (0 + y)) % p521Mod) b'.1 := by
    unfold p521MulBits
    rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos' 521)
          (lt_trans (by norm_num : 2 ^ 15 - 1 < 2 ^ 15) two_pow_521_gt_two_pow_15) (by simp),
        range_filter_land_eq 15 (by norm_num)]
  exact quarter_row_gen (fun c u => ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p521Mod) c)
    b b' hb' hT hRot hF16 hF15

private lemma combineRot521Tree_spec (row mask : ℕ) :
    ∀ (d lo b : ℕ),
      bitZ2 (P521Cert15.combineRot521Tree row mask d lo) b =
        ∑ t ∈ Finset.range (2 ^ d),
          if lo + t < 521 then bitZ2 mask (lo + t) * bitZ2 (P521Cert15.rotL521 row (lo + t)) b else 0
  | 0, lo, b => by
      simp only [P521Cert15.combineRot521Tree, pow_zero, Finset.sum_range_one, add_zero]
      by_cases hlt : lo < 521
      · have hblt : Nat.blt lo 521 = true := Nat.blt_eq.mpr hlt
        simp only [hblt, Bool.cond_true, hlt, ↓reduceIte]
        have hland : Nat.land (Nat.shiftRight mask lo) 1 = (mask / 2 ^ lo) % 2 := by
          rw [land_one_is_mod, shiftRight_eq']
        have hbit : bitZ2 mask lo = (((mask / 2 ^ lo) % 2 : ℕ) : ZMod 2) := by
          rw [bitZ2_eq_div, ZMod.natCast_mod]
        rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ lo) with h0 | h1
        · have hbe : Nat.beq (Nat.land (Nat.shiftRight mask lo) 1) 1 = false := by rw [hland, h0]; rfl
          rw [hbe, Bool.cond_false, bitZ2_zero, hbit, h0]; simp
        · have hbe : Nat.beq (Nat.land (Nat.shiftRight mask lo) 1) 1 = true := by rw [hland, h1]; rfl
          rw [hbe, Bool.cond_true, hbit, h1]; simp
      · have hblt : Nat.blt lo 521 = false := by
          cases h : Nat.blt lo 521
          · rfl
          · exact absurd (Nat.blt_eq.mp h) hlt
        simp [hblt, hlt, bitZ2_zero]
  | d + 1, lo, b => by
      unfold P521Cert15.combineRot521Tree
      rw [bitZ2_xor, combineRot521Tree_spec row mask d lo b,
          combineRot521Tree_spec row mask d (Nat.add lo (Nat.shiftLeft 1 d)) b,
          nat_add_eq, shiftLeft_one_eq]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by rw [add_assoc]

end Section2QuarterRow16

section Section3RotatedFaces16

/-! ## Section 3: Rotated `535`-Dim Faces, Full Span, Gauss Half-Face & Plücker Lift (`1,054 → 1,055`)

Shield 41's (`P521NovelRecordPush`) private bi-rotation machinery re-proved here (it is `private`
there), then instantiated at `k = 16`. -/

private lemma two_pow_pos_521 (n : ℕ) : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) n

private lemma p521Mod_eq_p521_p' : p521Mod = p521_p := by
  rw [p521Mod_eq]; unfold p521_p; rfl

private lemma p521_p_mod_4 : p521_p % 4 = 3 := by unfold p521_p; decide +kernel

private lemma two_lt_p521_p : 2 < p521_p := by unfold p521_p; decide +kernel

private lemma two_ne_zero_p521 : (2 : ZMod p521_p) ≠ 0 := by
  intro h0
  have h1 : ((2 : ℕ) : ZMod p521_p) = 0 := by simpa using h0
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_natCast_of_lt two_lt_p521_p, ZMod.val_zero] at hv; omega

private lemma p521_neg_one_not_isSquare' : ¬ IsSquare (-1 : ZMod p521_p) := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  exact ZMod.exists_sq_eq_neg_one_iff.not.mpr (by rw [p521_p_mod_4]; omega)

private lemma two_isSquare_p521 : IsSquare (2 : ZMod p521_p) := by
  refine ⟨((2 : ZMod p521_p) ^ 261), ?_⟩
  have h521 : (2 : ZMod p521_p) ^ 521 = 1 := by
    have h0 : ((2 ^ 521 - 1 : ℕ) : ZMod p521_p) = 0 := by
      change (p521_p : ZMod p521_p) = 0; exact ZMod.natCast_self p521_p
    have h1 : 1 ≤ (2 : ℕ) ^ 521 := two_pow_pos_521 521
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    linear_combination h0
  calc (2 : ZMod p521_p) = 2 * (2 : ZMod p521_p) ^ 521 := by rw [h521, mul_one]
    _ = (2 : ZMod p521_p) ^ (521 + 1) := (pow_succ' _ 521).symm
    _ = (2 : ZMod p521_p) ^ (261 + 261) := rfl
    _ = (2 : ZMod p521_p) ^ 261 * (2 : ZMod p521_p) ^ 261 := pow_add _ 261 261

private lemma isSquare_mul_two_pow_iff (a : ZMod p521_p) (e : ℕ) :
    IsSquare (a * (2 : ZMod p521_p) ^ e) ↔ IsSquare a := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have h2e : IsSquare ((2 : ZMod p521_p) ^ e) := two_isSquare_p521.pow e
  have h2e_ne : (2 : ZMod p521_p) ^ e ≠ 0 := pow_ne_zero e two_ne_zero_p521
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := h2e
    have hu_ne : u ≠ 0 := fun h => h2e_ne (by rw [hu, h, mul_zero])
    refine ⟨w / u, ?_⟩
    field_simp [hu_ne]
    rw [sq, sq, ← hu, hw]
  · exact fun ha => ha.mul h2e

private lemma isSquare_iff_pow_half_p521 {a : ZMod p521_p} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ (2 ^ 520 - 1) = 1 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hhalf : p521_p / 2 = 2 ^ 520 - 1 := by unfold p521_p; decide +kernel
  rw [← hhalf]
  exact ZMod.euler_criterion (p := p521_p) ha

private lemma pow_half_eq_one_or_neg_one {a : ZMod p521_p} (ha : a ≠ 0) :
    a ^ (2 ^ 520 - 1) = 1 ∨ a ^ (2 ^ 520 - 1) = -1 := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hsq : (a ^ (2 ^ 520 - 1)) ^ 2 = 1 := by
    rw [← pow_mul, show (2 ^ 520 - 1) * 2 = p521_p - 1 by unfold p521_p; decide +kernel]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hfac : (a ^ (2 ^ 520 - 1) - 1) * (a ^ (2 ^ 520 - 1) + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linear_combination h1
  · right; linear_combination h2

private lemma neg_one_ne_one_p521 : (-1 : ZMod p521_p) ≠ 1 := by
  intro h; apply two_ne_zero_p521; linear_combination -h

private lemma two_pow_521_eq_2_mul' : (2 : ℕ) ^ 521 = 2 * 2 ^ 520 := by
  rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ, mul_comm]

private lemma two_pow_520_lt_p521Mod : (2 : ℕ) ^ 520 < p521Mod := by
  rw [p521Mod_eq]
  have h1 := two_pow_521_eq_2_mul'
  have h2 : 2 ≤ (2 : ℕ) ^ 520 := by
    have := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (by norm_num : 1 ≤ 520)
    rwa [pow_one] at this
  omega

private lemma rotMod521_lr {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + s) % 521 + 521 - s) % 521 = a := by
  by_cases h : a + s < 521
  · rw [Nat.mod_eq_of_lt h, show a + s + 521 - s = a + 521 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (a + s) % 521 = a + s - 521 := by
      have hrew : a + s = (a + s - 521) + 521 := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + s - 521 + 521 - s = a by omega, Nat.mod_eq_of_lt ha]

private lemma rotMod521_ir {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + 521 - (521 - s) % 521) % 521 + 521 - s) % 521 = a := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (by omega : 521 - s < 521), show a + 521 - (521 - s) = a + s by omega]
    exact rotMod521_lr ha hs

private lemma rotMod521_il {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + 521 - s) % 521 + 521 - (521 - s) % 521) % 521 = a := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (by omega : 521 - s < 521)]
    by_cases hsi : s ≤ a
    · have h1 : (a + 521 - s) % 521 = a - s := by
        have hrew : a + 521 - s = (a - s) + 521 := by omega
        conv_lhs => rw [hrew]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, show a - s + 521 - (521 - s) = a by omega, Nat.mod_eq_of_lt ha]
    · rw [Nat.mod_eq_of_lt (by omega : a + 521 - s < 521),
          show a + 521 - s + 521 - (521 - s) = a + 521 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma bitsVal_rotBits521' (s : Fin 521) (v : Fin 521 → Bool) :
    bitsVal 521 (rotBits521 s v) = P521Cert15.rotL521 (bitsVal 521 v) s.1 := by
  apply nat_eq_of_bitZ2_eq
  intro k
  by_cases hk : k < 521
  · rw [bitZ2_rotL521 (bitsVal_lt 521 v) s.isLt hk,
        bitZ2_eq_boolToZ2_testBit, bitZ2_eq_boolToZ2_testBit,
        testBit_bitsVal, testBit_bitsVal]
    simp only [hk, ↓reduceDIte, Nat.mod_lt _ (by omega : 0 < 521), rotBits521]
  · rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le (bitsVal_lt 521 _) (pow_le_pow_right₀ (by norm_num) (by omega))),
        bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotL521_lt (bitsVal_lt 521 v) s.isLt) (pow_le_pow_right₀ (by norm_num) (by omega)))]

/-- Shifting any coordinate face by `(sx, sy)` cyclic bit-rotations inside `ValidP521Pair`
rotates its `p521MulBits` parity row left by `(sx + sy) % 521`! -/
private def rotCoordFace521 (sx sy : Fin 521) (F : CoordFace (521 + 521)) : CoordFace (521 + 521) where
  base := fun _ => false
  free :=
    (Finset.univ.filter fun i : Fin 521 =>
      Fin.castAdd 521 ⟨(i.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ ∈ F.free).image (Fin.castAdd 521) ∪
    (Finset.univ.filter fun j : Fin 521 =>
      Fin.natAdd 521 ⟨(j.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ ∈ F.free).image (Fin.natAdd 521)

private lemma faceRow_rotCoordFace521 (sx sy : Fin 521) (F : CoordFace (521 + 521))
    (hFbase : F.base = fun _ => false)
    (hFvalid : ∀ z ∈ facePoints F, ValidP521Pair z)
    (b : Fin 521) :
    faceRow (rotCoordFace521 sx sy F) p521MulBits b =
      faceRow F p521MulBits ⟨(b.1 + 521 - (sx.1 + sy.1) % 521) % 521, Nat.mod_lt _ (by omega)⟩ := by
  set sxInv : Fin 521 := ⟨(521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩
  set syInv : Fin 521 := ⟨(521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩
  unfold faceRow faceSum
  refine Finset.sum_bij
    (fun z _ => pairBits (rotBits521 sxInv (fstBits z)) (rotBits521 syInv (sndBits z)))
    ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_facePoints_iff, rotCoordFace521, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hz ⊢
    intro k hk
    rw [hFbase]
    revert hk
    refine Fin.addCases ?_ ?_ k
    · intro i hi
      simp only [pairBits, Fin.append_left, rotBits521, fstBits]
      set idx : Fin 521 := ⟨(i.1 + 521 - sxInv.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hidx_inv : (idx.1 + 521 - sx.1) % 521 = i.1 := rotMod521_ir i.isLt sx.isLt
      apply hz (Fin.castAdd 521 idx)
      refine ⟨fun i' hi' heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      have : i' = idx := Fin.castAdd_injective 521 521 heq
      subst this
      have hfin : (⟨(idx.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i := Fin.ext hidx_inv
      rw [hfin] at hi'; exact hi hi'
    · intro j hj
      simp only [pairBits, Fin.append_right, rotBits521, sndBits]
      set idx : Fin 521 := ⟨(j.1 + 521 - syInv.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hidx_inv : (idx.1 + 521 - sy.1) % 521 = j.1 := rotMod521_ir j.isLt sy.isLt
      apply hz (Fin.natAdd 521 idx)
      refine ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega, fun j' hj' heq => ?_⟩
      have : j' = idx := Fin.natAdd_injective 521 521 heq
      subst this
      have hfin : (⟨(idx.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = j := Fin.ext hidx_inv
      rw [hfin] at hj'; exact hj hj'
  · intro z₁ _ z₂ _ heq
    have hL : rotBits521 sxInv (fstBits z₁) = rotBits521 sxInv (fstBits z₂) := by
      simpa using congrArg fstBits heq
    have hR : rotBits521 syInv (sndBits z₁) = rotBits521 syInv (sndBits z₂) := by
      simpa using congrArg sndBits heq
    have hL' : fstBits z₁ = fstBits z₂ := by
      funext i
      set j : Fin 521 := ⟨(i.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨(j.1 + 521 - sxInv.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i :=
        Fin.ext (rotMod521_il i.isLt sx.isLt)
      have := congrFun hL j; simp only [rotBits521] at this; rwa [hfin] at this
    have hR' : sndBits z₁ = sndBits z₂ := by
      funext i
      set j : Fin 521 := ⟨(i.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨(j.1 + 521 - syInv.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i :=
        Fin.ext (rotMod521_il i.isLt sy.isLt)
      have := congrFun hR j; simp only [rotBits521] at this; rwa [hfin] at this
    rw [← pairBits_fstBits_sndBits z₁, ← pairBits_fstBits_sndBits z₂, hL', hR']
  · intro z hz
    refine ⟨pairBits (rotBits521 sx (fstBits z)) (rotBits521 sy (sndBits z)), ?_, ?_⟩
    · simp only [mem_facePoints_iff, rotCoordFace521, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hz ⊢
      intro k ⟨hk1, hk2⟩
      revert hk1 hk2
      refine Fin.addCases ?_ ?_ k
      · intro i hk1 _
        have hi_not : Fin.castAdd 521 ⟨(i.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ ∉ F.free :=
          fun h => hk1 i h rfl
        have h := hz _ hi_not
        rw [hFbase] at h
        simpa [pairBits, Fin.append_left, rotBits521, fstBits] using h
      · intro j _ hk2
        have hj_not : Fin.natAdd 521 ⟨(j.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ ∉ F.free :=
          fun h => hk2 j h rfl
        have h := hz _ hj_not
        rw [hFbase] at h
        simp only [pairBits, Fin.append_right, rotBits521, sndBits] at h ⊢
        exact h
    · rw [← pairBits_fstBits_sndBits z]
      refine congrArg₂ pairBits ?_ ?_
      · funext i; simp only [fstBits_pairBits, rotBits521]
        exact congrArg (fstBits z) (Fin.ext (rotMod521_ir i.isLt sx.isLt))
      · funext j; simp only [sndBits_pairBits, rotBits521]
        exact congrArg (sndBits z) (Fin.ext (rotMod521_ir j.isLt sy.isLt))
  · intro z hz
    set wx := rotBits521 sxInv (fstBits z)
    set wy := rotBits521 syInv (sndBits z)
    have hmemF : pairBits wx wy ∈ facePoints F := by
      simp only [mem_facePoints_iff, rotCoordFace521, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists, not_and] at hz ⊢
      intro k hk; rw [hFbase]; revert hk
      refine Fin.addCases ?_ ?_ k
      · intro i hi
        simp only [pairBits, Fin.append_left, wx, rotBits521, fstBits]
        set idx : Fin 521 := ⟨(i.1 + 521 - sxInv.1) % 521, Nat.mod_lt _ (by omega)⟩
        have hidx_inv : (idx.1 + 521 - sx.1) % 521 = i.1 := rotMod521_ir i.isLt sx.isLt
        apply hz (Fin.castAdd 521 idx)
        refine ⟨fun i' hi' heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
        have : i' = idx := Fin.castAdd_injective 521 521 heq
        subst this
        have hfin : (⟨(idx.1 + 521 - sx.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i := Fin.ext hidx_inv
        rw [hfin] at hi'; exact hi hi'
      · intro j hj
        simp only [pairBits, Fin.append_right, wy, rotBits521, sndBits]
        set idx : Fin 521 := ⟨(j.1 + 521 - syInv.1) % 521, Nat.mod_lt _ (by omega)⟩
        have hidx_inv : (idx.1 + 521 - sy.1) % 521 = j.1 := rotMod521_ir j.isLt sy.isLt
        apply hz (Fin.natAdd 521 idx)
        refine ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega, fun j' hj' heq => ?_⟩
        have : j' = idx := Fin.natAdd_injective 521 521 heq
        subst this
        have hfin : (⟨(idx.1 + 521 - sy.1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = j := Fin.ext hidx_inv
        rw [hfin] at hj'; exact hj hj'
    have hval := hFvalid (pairBits wx wy) hmemF
    have hwx_lt : bitsVal 521 wx < p521Mod := by simpa [ValidP521Pair, ValidModMulPair] using hval.1
    have hwy_lt : bitsVal 521 wy < p521Mod := by simpa [ValidP521Pair, ValidModMulPair] using hval.2
    have hrot_x : rotBits521 sx wx = fstBits z := by
      funext i; simp only [rotBits521, wx]; exact congrArg (fstBits z) (Fin.ext (rotMod521_il i.isLt sx.isLt))
    have hrot_y : rotBits521 sy wy = sndBits z := by
      funext j; simp only [rotBits521, wy]; exact congrArg (sndBits z) (Fin.ext (rotMod521_il j.isLt sy.isLt))
    have hx_eq : bitsVal 521 (fstBits z) = (bitsVal 521 wx * 2 ^ sx.1) % p521Mod := by
      rw [rotL521_eq_mul_two_pow_mod hwx_lt sx.isLt, ← bitsVal_rotBits521', hrot_x]
    have hy_eq : bitsVal 521 (sndBits z) = (bitsVal 521 wy * 2 ^ sy.1) % p521Mod := by
      rw [rotL521_eq_mul_two_pow_mod hwy_lt sy.isLt, ← bitsVal_rotBits521', hrot_y]
    have h2_521_mod : 2 ^ 521 % p521Mod = 1 := by
      rw [p521Mod_eq]
      have h1 : 2 ^ 521 = 1 + (2 ^ 521 - 1) := by have := two_pow_pos_521 521; omega
      have h1lt : 1 < 2 ^ 521 - 1 := by
        have := two_lt_p521_p; unfold p521_p at this; omega
      conv_lhs => arg 1; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1lt]
    have hpow_mod : 2 ^ (sx.1 + sy.1) % p521Mod = 2 ^ ((sx.1 + sy.1) % 521) % p521Mod := by
      by_cases hlt : sx.1 + sy.1 < 521
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : sx.1 + sy.1 = (sx.1 + sy.1 - 521) + 521 := by omega
        have hmod : (sx.1 + sy.1) % 521 = sx.1 + sy.1 - 521 := by
          conv_lhs => rw [heq]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        conv_lhs => rw [heq, pow_add]
        rw [Nat.mul_mod, h2_521_mod, mul_one, Nat.mod_mod]
    have hprod : (bitsVal 521 (fstBits z) * bitsVal 521 (sndBits z)) % p521Mod =
        ((bitsVal 521 wx * bitsVal 521 wy) * 2 ^ ((sx.1 + sy.1) % 521)) % p521Mod := by
      rw [hx_eq, hy_eq, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
        show bitsVal 521 wx * 2 ^ sx.1 * (bitsVal 521 wy * 2 ^ sy.1) =
          (bitsVal 521 wx * bitsVal 521 wy) * 2 ^ (sx.1 + sy.1) by rw [pow_add]; ring,
        Nat.mul_mod, hpow_mod, ← Nat.mul_mod]
    simp only [p521MulBits, modMulBits, boolToZ2_natToBits, fstBits_pairBits, sndBits_pairBits]
    rw [hprod]
    exact bitZ2_mul_two_pow_mod_p521 (Nat.mod_lt _ (by omega)) b.isLt

private lemma p521QuarterVal16_odd_weight :
    (∑ j : Fin 521, bitZ2 p521QuarterVal16 j.1) = 1 := by
  have hpop : ((List.range 521).filter (fun k => p521QuarterVal16.testBit k)).length % 2 = 1 :=
    p521QuarterVal16_odd_weight_cert
  have hsum_eq : (∑ j : Fin 521, bitZ2 p521QuarterVal16 j.1) =
      (((List.range 521).filter (fun k => p521QuarterVal16.testBit k)).length : ZMod 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => bitZ2 p521QuarterVal16 k) 521]
    have h1 : ∀ k, bitZ2 p521QuarterVal16 k =
        if p521QuarterVal16.testBit k = true then 1 else 0 := fun k => by
      rw [bitZ2_eq_boolToZ2_testBit]; cases p521QuarterVal16.testBit k <;> rfl
    simp_rw [h1]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
  rw [hsum_eq, ← ZMod.natCast_mod, hpop]; rfl

/-- The `s`-th rotated `535`-dim coordinate face for NIST `P-521` (`s ∈ Fin 521`):
`x`-bits `i` with `(i − s) mod 521 < 519` and `y`-bits `j < 16`. -/
def p521RotFace16 (s : Fin 521) : CoordFace (521 + 521) where
  base := fun _ => false
  free :=
    (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).image (Fin.castAdd 521) ∪
    (Finset.univ.filter fun j : Fin 521 => j.1 < 16).image (Fin.natAdd 521)

private lemma rectFace_base_zero (w maskY : ℕ) : (rectFace 521 w 0 maskY).base = fun _ => false := by
  unfold rectFace pairBits
  funext k
  dsimp only
  refine Fin.addCases (fun _ => by simp [Fin.append_left]) (fun j => ?_) k
  rw [Fin.append_right, natToBits_eq_testBit, Nat.zero_testBit]

private lemma p521RotFace16_eq_rotCoordFace (s : Fin 521) :
    p521RotFace16 s = rotCoordFace521 s ⟨0, by omega⟩ (rectFace 521 519 0 (2 ^ 16 - 1)) := by
  unfold p521RotFace16 rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Nat.sub_zero]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · left; exact ⟨i, Or.inl ⟨⟨(i.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩, hi, rfl⟩, rfl⟩
    · right; refine ⟨j, Or.inr ⟨j, ?_, ?_⟩, rfl⟩
      · rw [Nat.testBit_two_pow_sub_one]; simp [hj]
      · exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]))
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv := congrArg Fin.val heq; simp at hv; left; exact ⟨i, by omega, rfl⟩
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at hv
      rw [Nat.testBit_two_pow_sub_one] at hj'; simp only [decide_eq_true_eq] at hj'
      right; exact ⟨j, by omega, rfl⟩

private lemma p521_rect16_valid :
    ∀ z ∈ facePoints (rectFace 521 519 0 (2 ^ 16 - 1)), ValidP521Pair z := by
  intro z hz
  have h15_lt : (2 : ℕ) ^ 16 - 1 < 2 ^ 521 := by
    have : (2 : ℕ) ^ 16 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num); omega
  rw [rectFace_mem_iff (by omega) (two_pow_pos_521 521) h15_lt (by simp)] at hz
  rcases hz with ⟨hx_lt, y', _, hy'_sub, hy_eq⟩
  rw [zero_add] at hy_eq
  have hy_lt15 : y' < 2 ^ 16 := by
    rw [land_two_pow_sub_one_eq_mod] at hy'_sub; rw [← hy'_sub]; exact Nat.mod_lt _ (two_pow_pos_521 16)
  have h519_lt : 2 ^ 519 < p521Mod :=
    lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 519 < 520)) two_pow_520_lt_p521Mod
  have h15_lt_p : 2 ^ 16 < p521Mod :=
    lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 16 < 520)) two_pow_520_lt_p521Mod
  exact ⟨lt_trans hx_lt h519_lt, by change yVal z < p521Mod; rw [hy_eq]; exact lt_trans hy_lt15 h15_lt_p⟩

private lemma p521RotFace16_faceRow' (s : Fin 521) (b : Fin 521) :
    faceRow (p521RotFace16 s) p521MulBits b =
      bitZ2 (P521Cert15.rotL521 p521QuarterVal16 s.1) b.1 := by
  rw [p521RotFace16_eq_rotCoordFace s,
      faceRow_rotCoordFace521 s ⟨0, by omega⟩ _ (rectFace_base_zero 519 (2 ^ 16 - 1)) p521_rect16_valid b,
      p521_k16_quarter_faceRow_eq, bitZ2_rotL521 p521QuarterVal16_lt' s.isLt b.isLt]
  simp [Nat.mod_eq_of_lt s.isLt]

private lemma p521RotFace16_dim' (s : Fin 521) : 535 ≤ (p521RotFace16 s).dim := by
  unfold CoordFace.dim p521RotFace16
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).image (Fin.castAdd 521))
      ((Finset.univ.filter fun j : Fin 521 => j.1 < 16).image (Fin.natAdd 521)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk1 with ⟨i, _, rfl⟩; rcases hk2 with ⟨j, _, h⟩
    have := congrArg Fin.val h; simp at this; omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective 521 521),
      Finset.card_image_of_injective _ (Fin.natAdd_injective 521 521)]
  have hc1 : (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).card = 519 := by
    have hbij : (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).card = (Finset.range 519).card := by
      refine Finset.card_bij (fun i _ => (i.1 + 521 - s.1) % 521)
        (fun i hi => by simp at hi ⊢; exact hi) ?_ ?_
      · intro i₁ _ i₂ _ h; ext
        have hinv1 := rotMod521_il i₁.isLt s.isLt
        have hinv2 := rotMod521_il i₂.isLt s.isLt
        rw [h] at hinv1; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        have hinv := rotMod521_lr (by omega : k < 521) s.isLt
        exact ⟨⟨(k + s.1) % 521, Nat.mod_lt _ (by omega)⟩, by simp [hinv, hk], hinv⟩
    rw [hbij, Finset.card_range]
  have hc2 : (Finset.univ.filter fun j : Fin 521 => j.1 < 16).card = 16 := by
    have hbij : (Finset.univ.filter fun j : Fin 521 => j.1 < 16).card = (Finset.range 16).card := by
      refine Finset.card_bij (fun j _ => j.1) (fun j hj => by simp at hj ⊢; exact hj)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, by simp at hk; omega⟩, by simp at hk ⊢; exact hk, rfl⟩)
    rw [hbij, Finset.card_range]
  omega

private lemma p521RotFace16_valid' (s : Fin 521) (z : Fin (521 + 521) → Bool)
    (hz : z ∈ facePoints (p521RotFace16 s)) : ValidP521Pair z := by
  simp only [mem_facePoints_iff, p521RotFace16, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz
  constructor
  · set i0 : Fin 521 := ⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
    have hi0_inv : (i0.1 + 521 - s.1) % 521 = 519 := rotMod521_lr (by omega) s.isLt
    have hfalse : z (Fin.castAdd 521 i0) = false := by
      apply hz (Fin.castAdd 521 i0)
      refine ⟨fun i hi heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      have : i = i0 := Fin.castAdd_injective 521 521 heq; subst this; omega
    have hx_lt : bitsVal 521 (fstBits z) < 2 ^ 521 := bitsVal_lt 521 _
    have hx_ne : bitsVal 521 (fstBits z) ≠ 2 ^ 521 - 1 := by
      intro heq
      have htb := congrArg (fun n => n.testBit i0.1) heq
      rw [testBit_bitsVal, Nat.testBit_two_pow_sub_one] at htb
      simp only [i0.isLt, ↓reduceDIte, decide_true] at htb
      exact absurd (htb.symm.trans hfalse) (by decide)
    rw [p521Mod_eq]; omega
  · have hy_lt : bitsVal 521 (sndBits z) < 2 ^ 16 := by
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [testBit_bitsVal]
      by_cases hk521 : k < 521
      · simp only [hk521, ↓reduceDIte]
        apply hz (Fin.natAdd 521 ⟨k, hk521⟩)
        exact ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega,
               fun j hj heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      · simp [hk521]
    have h15_lt : 2 ^ 16 < p521Mod :=
      lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 16 < 520)) two_pow_520_lt_p521Mod
    exact lt_trans hy_lt h15_lt

/-- Full 521-bit row span from the single 521-rotation family of `535`-dim faces! -/
theorem p521_k16_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun s : Fin 521 => faceRow (p521RotFace16 s) p521MulBits) = ⊤ := by
  set S := Submodule.span (ZMod 2) (Set.range fun s : Fin 521 => faceRow (p521RotFace16 s) p521MulBits)
  have hQ_lt : p521QuarterVal16 < 2 ^ 521 := p521QuarterVal16_lt'
  have hrot_mem : ∀ s : Fin 521,
      (fun b : Fin 521 => bitZ2 (P521Cert15.rotL521 p521QuarterVal16 s.1) b.1) ∈ S := by
    intro s
    have heq : faceRow (p521RotFace16 s) p521MulBits =
        fun b : Fin 521 => bitZ2 (P521Cert15.rotL521 p521QuarterVal16 s.1) b.1 :=
      funext (p521RotFace16_faceRow' s)
    rw [← heq]
    exact Submodule.subset_span ⟨s, rfl⟩
  -- Shifting `combineRot521Tree p521QuarterVal15 p521RotInvMask15 10 0 = 1` by `j` gives `Pi.single j 1 ∈ S` directly!
  have hej_mem : ∀ j : Fin 521, Pi.single j (1 : ZMod 2) ∈ S := by
    intro j
    have hcomb : Pi.single j (1 : ZMod 2) =
        ∑ i : Fin 521, bitZ2 p521RotInvMask16 i.1 •
          (fun b : Fin 521 => bitZ2 (P521Cert15.rotL521 p521QuarterVal16 ((i.1 + j.1) % 521)) b.1) := by
      funext b
      simp only [Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      set b' := (b.1 + 521 - j.1) % 521
      have hb' : b' < 521 := Nat.mod_lt _ (by omega)
      have hcert := congrArg (fun n => bitZ2 n b') p521_k16_rot_inv_cert
      rw [combineRot521Tree_spec] at hcert
      have hsum521 : (∑ t ∈ Finset.range (2 ^ 10),
            if 0 + t < 521 then bitZ2 p521RotInvMask16 (0 + t) *
              bitZ2 (P521Cert15.rotL521 p521QuarterVal16 (0 + t)) b' else 0) =
          ∑ i : Fin 521, bitZ2 p521RotInvMask16 i.1 *
            bitZ2 (P521Cert15.rotL521 p521QuarterVal16 i.1) b' := by
        rw [Fin.sum_univ_eq_sum_range (fun t => bitZ2 p521RotInvMask16 t *
              bitZ2 (P521Cert15.rotL521 p521QuarterVal16 t) b') 521]
        have hsplit : Finset.range (2 ^ 10) = Finset.range 521 ∪ Finset.Ico 521 (2 ^ 10) := by
          ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range 521) (Finset.Ico 521 (2 ^ 10)) := by
          rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ t ∈ Finset.Ico 521 (2 ^ 10),
            (if 0 + t < 521 then bitZ2 p521RotInvMask16 (0 + t) *
              bitZ2 (P521Cert15.rotL521 p521QuarterVal16 (0 + t)) b' else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          simp only [Finset.mem_Ico, zero_add] at ht ⊢
          rw [ite_eq_right (by omega)]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_range, zero_add] at ht ⊢
        rw [ite_eq_left ht]
      rw [hsum521] at hcert
      have hLHS : (if b = j then (1 : ZMod 2) else 0) = bitZ2 1 b' := by
        have hbj0 : b = j ↔ b' = 0 := by
          constructor
          · rintro rfl; dsimp [b']; simp
          · intro h0; ext
            have hbi := b.isLt; have hji := j.isLt
            dsimp [b'] at h0
            by_cases hle : j.1 ≤ b.1
            · rw [show b.1 + 521 - j.1 = (b.1 - j.1) + 521 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        by_cases hA : b = j
        · simp only [hA, ↓reduceIte, hbj0.mp hA]; decide
        · have h0 : b' ≠ 0 := fun h => hA (hbj0.mpr h)
          simp only [hA, ↓reduceIte]
          symm
          exact bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) (by omega))
      rw [hLHS, ← hcert]
      refine Finset.sum_congr rfl fun i _ => ?_
      apply congrArg (bitZ2 p521RotInvMask16 i.1 * ·)
      rw [bitZ2_rotL521 hQ_lt i.isLt hb', bitZ2_rotL521 hQ_lt (Nat.mod_lt _ (by omega)) b.isLt]
      apply congrArg (bitZ2 p521QuarterVal16)
      have hbi := b.isLt; have hji := j.isLt; have hii := i.isLt
      dsimp only [b']
      have hmod_sub : ∀ x y' : ℕ, x < 521 → y' < 521 →
          ((b.1 + 521 - x) % 521 + 521 - y') % 521 = (b.1 + 521 - (y' + x) % 521) % 521 := by
        intro x y' hx hy'
        by_cases hbx : x ≤ b.1
        · have h1 : (b.1 + 521 - x) % 521 = b.1 - x := by
            rw [show b.1 + 521 - x = (b.1 - x) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          by_cases hxy : y' + x < 521
          · rw [Nat.mod_eq_of_lt hxy]
            by_cases hbxy : y' + x ≤ b.1
            · rw [show b.1 - x + 521 - y' = (b.1 - (y' + x)) + 521 by omega,
                  show b.1 + 521 - (y' + x) = (b.1 - (y' + x)) + 521 by omega]
            · rw [show b.1 - x + 521 - y' = b.1 + 521 - (y' + x) by omega]
          · have hxy_mod : (y' + x) % 521 = y' + x - 521 := by
              have hrew : y' + x = (y' + x - 521) + 521 := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hxy_mod, show b.1 + 521 - (y' + x - 521) = (b.1 - x + 521 - y') + 521 by omega, Nat.add_mod_right]
        · have h1 : (b.1 + 521 - x) % 521 = b.1 + 521 - x := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          by_cases hxy : y' + x < 521
          · rw [Nat.mod_eq_of_lt hxy, show b.1 + 521 - x + 521 - y' = (b.1 + 521 - (y' + x)) + 521 by omega,
                Nat.add_mod_right]
          · have hxy_mod : (y' + x) % 521 = y' + x - 521 := by
              have hrew : y' + x = (y' + x - 521) + 521 := by omega
              conv_lhs => rw [hrew]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hxy_mod]
            by_cases hle2 : y' + x - 521 ≤ b.1
            · rw [show b.1 + 521 - x + 521 - y' = (b.1 - (y' + x - 521)) + 521 by omega,
                  show b.1 + 521 - (y' + x - 521) = (b.1 - (y' + x - 521)) + 521 by omega]
            · rw [show b.1 + 521 - x + 521 - y' = b.1 + 521 - (y' + x - 521) by omega]
      exact hmod_sub j.1 i.1 hji hii
    rw [hcomb]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hrot_mem ⟨(i.1 + j.1) % 521, Nat.mod_lt _ (by omega)⟩)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ k : Fin 521, v k • Pi.single k (1 : ZMod 2) := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hej_mem k)

/-- Additive QNR parity indicator `0` (square) / `1` (non-square) on nonzero elements of `ZMod p521_p`. -/
private noncomputable def qnrBit521 (a : ZMod p521_p) : ZMod 2 :=
  if IsSquare a then 0 else 1

private lemma qnrBit521_mul {a b : ZMod p521_p} (ha : a ≠ 0) (hb : b ≠ 0) :
    qnrBit521 (a * b) = qnrBit521 a + qnrBit521 b := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  unfold qnrBit521
  rcases pow_half_eq_one_or_neg_one ha with ha1 | ha2 <;>
    rcases pow_half_eq_one_or_neg_one hb with hb1 | hb2
  · have h1 : IsSquare a := (isSquare_iff_pow_half_p521 ha).mpr ha1
    have h2 : IsSquare b := (isSquare_iff_pow_half_p521 hb).mpr hb1
    have h3 : IsSquare (a * b) := (isSquare_iff_pow_half_p521 hab).mpr (by rw [mul_pow, ha1, hb1, mul_one])
    simp only [h1, h2, h3, ↓reduceIte, add_zero]
  · have h1 : IsSquare a := (isSquare_iff_pow_half_p521 ha).mpr ha1
    have h2 : ¬ IsSquare b := by rw [isSquare_iff_pow_half_p521 hb, hb2]; exact neg_one_ne_one_p521
    have h3 : ¬ IsSquare (a * b) := by
      rw [isSquare_iff_pow_half_p521 hab, mul_pow, ha1, hb2, one_mul]; exact neg_one_ne_one_p521
    simp only [h1, h2, h3, ↓reduceIte, zero_add]
  · have h1 : ¬ IsSquare a := by rw [isSquare_iff_pow_half_p521 ha, ha2]; exact neg_one_ne_one_p521
    have h2 : IsSquare b := (isSquare_iff_pow_half_p521 hb).mpr hb1
    have h3 : ¬ IsSquare (a * b) := by
      rw [isSquare_iff_pow_half_p521 hab, mul_pow, ha2, hb1, mul_one]; exact neg_one_ne_one_p521
    simp only [h1, h2, h3, ↓reduceIte, add_zero]
  · have h1 : ¬ IsSquare a := by rw [isSquare_iff_pow_half_p521 ha, ha2]; exact neg_one_ne_one_p521
    have h2 : ¬ IsSquare b := by rw [isSquare_iff_pow_half_p521 hb, hb2]; exact neg_one_ne_one_p521
    have h3 : IsSquare (a * b) := (isSquare_iff_pow_half_p521 hab).mpr (by rw [mul_pow, ha2, hb2]; ring)
    simp only [h1, h2, h3, ↓reduceIte]; decide

private lemma qnrBit521_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod p521_p)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    qnrBit521 (∏ i ∈ s, f i) = ∑ i ∈ s, qnrBit521 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, qnrBit521, IsSquare.one, ↓reduceIte]
  | @insert a t hat ih =>
      have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
      have ht : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hpt : (∏ i ∈ t, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr ht
      rw [Finset.prod_insert hat, Finset.sum_insert hat, qnrBit521_mul ha hpt, ih ht]

private lemma prodTreeMod521_cast : ∀ (d lo : ℕ),
    (prodTreeMod521 d lo : ZMod p521_p) =
      ∏ j ∈ Finset.range (2 ^ d), ((if lo + j = 0 then 1 else lo + j : ℕ) : ZMod p521_p)
  | 0, lo => by
      simp only [prodTreeMod521, pow_zero, Finset.range_one, Finset.prod_singleton, add_zero,
        p521Mod_eq_p521_p', ZMod.natCast_mod]
      cases lo <;> rfl
  | d + 1, lo => by
      simp only [prodTreeMod521, p521Mod_eq_p521_p', ZMod.natCast_mod, Nat.cast_mul]
      rw [prodTreeMod521_cast d lo, prodTreeMod521_cast d (lo + 2 ^ d),
        show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by rw [add_assoc]

/-- Exact `65535! mod (2^521 - 1)` and its `-1`-QNR square-root witness `w16² ≡ -65535! (mod p)`. -/
def p521Fact16Mod : ℕ :=
  0x1cfd2e57610c670707fd1d2d145f580f72dd4929b914a4e57ca4f67a8266c9fa7287b71783c03cc07b11e42530e8058c763e242ffaa6e165d850715005bcd7025c6

def p521Fact16NegSqrt : ℕ :=
  0x6448968eeea0e62b55739a17b1980c7882eedad6363011b9c4c0a2d1318e986488302e7cbca3d6b793cf581e44ac2843bc01230e954c95bc00f875a069e212ccd5

private theorem p521_fact16_cert :
    prodTreeMod521 16 0 = p521Fact16Mod ∧
    0 < p521Fact16Mod ∧ p521Fact16Mod < p521Mod ∧
    (p521Fact16NegSqrt * p521Fact16NegSqrt) % p521Mod = p521Mod - p521Fact16Mod := by
  unfold p521Fact16Mod p521Fact16NegSqrt p521Mod P521Cert15.p521Mod
  decide +kernel

private theorem p521_fact16_not_isSquare :
    ¬ IsSquare (∏ y ∈ Finset.Icc (1 : ℕ) 65535, (y : ZMod p521_p)) := by
  have : Fact p521_p.Prime := ⟨p521_p_prime⟩
  obtain ⟨hprod, hpos, hlt, hsq⟩ := p521_fact16_cert
  have hp_eq : p521Mod = p521_p := p521Mod_eq_p521_p'
  have hcast : (∏ y ∈ Finset.Icc (1 : ℕ) 65535, (y : ZMod p521_p)) = (p521Fact16Mod : ZMod p521_p) := by
    rw [← hprod, prodTreeMod521_cast 16 0]
    have hsp : Finset.range (2 ^ 16) = insert 0 (Finset.Icc (1 : ℕ) 65535) := by
      ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have : (2 : ℕ) ^ 16 = 65536 := by norm_num
      omega
    rw [hsp, Finset.prod_insert (by simp)]
    simp only [zero_add, ↓reduceIte, Nat.cast_one, one_mul]
    refine Finset.prod_congr rfl fun y hy => ?_
    simp only [Finset.mem_Icc] at hy
    simp [show y ≠ 0 by omega]
  rw [hcast]
  rintro ⟨u, hu⟩
  have hFne : (p521Fact16Mod : ZMod p521_p) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have hu_ne : u ≠ 0 := fun h => hFne (by rw [hu, h, mul_zero])
  have hw2 : (p521Fact16NegSqrt : ZMod p521_p) ^ 2 = -(p521Fact16Mod : ZMod p521_p) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod p521_p)) hsq
    rw [hp_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega), ZMod.natCast_self] at hc
    linear_combination hc
  apply p521_neg_one_not_isSquare'
  refine ⟨(p521Fact16NegSqrt : ZMod p521_p) / u, ?_⟩
  field_simp [hu_ne]
  linear_combination hu - hw2

/-- **Certified `536`-Dim Half-Interval Face `G = (x < 2^520, y < 2^16)` Inside `ValidP521Pair`:**
Its `faceRow` on `p521MulBits` is identically `allOnes` (`fun _ => 1`)! -/
theorem p521_half_k16_faceRow_eq_one :
    let G := rectFace 521 520 0 (2 ^ 16 - 1)
    G.dim = 536 ∧
    (∀ z ∈ facePoints G, ValidP521Pair z) ∧
    (∀ b : Fin 521, faceRow G p521MulBits b = 1) := by
  intro G
  have h15_lt : (2 : ℕ) ^ 16 - 1 < 2 ^ 521 := by
    have : (2 : ℕ) ^ 16 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    omega
  have hdim : G.dim = 536 := by
    dsimp only [G]
    rw [rectFace_dim (by omega)]
    have hcard : (Finset.univ.filter fun j : Fin 521 => (2 ^ 16 - 1 : ℕ).testBit j.1 = true).card = 16 := by
      have hbij : (Finset.univ.filter fun j : Fin 521 => (2 ^ 16 - 1 : ℕ).testBit j.1 = true).card =
          (Finset.range 16).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_two_pow_sub_one,
            decide_eq_true_eq] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro k hk; simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_two_pow_sub_one,
            decide_eq_true_eq]
          exact hk
      rw [hbij, Finset.card_range]
    omega
  have hvalid : ∀ z ∈ facePoints G, ValidP521Pair z := by
    intro z hz
    rw [rectFace_mem_iff (by omega) (two_pow_pos_521 521) h15_lt (by simp)] at hz
    rcases hz with ⟨hx_lt, y', _, hy'_sub, hy_eq⟩
    rw [zero_add] at hy_eq
    have hy_lt15 : y' < 2 ^ 16 := by
      rw [land_two_pow_sub_one_eq_mod] at hy'_sub
      rw [← hy'_sub]; exact Nat.mod_lt _ (two_pow_pos_521 16)
    have h520_lt := two_pow_520_lt_p521Mod
    have h15_lt_p : 2 ^ 16 < p521Mod := lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 16 < 520)) h520_lt
    exact ⟨lt_trans hx_lt h520_lt, by change yVal z < p521Mod; rw [hy_eq]; exact lt_trans hy_lt15 h15_lt_p⟩
  refine ⟨hdim, hvalid, fun b => ?_⟩
  unfold p521MulBits
  dsimp only [G]
  rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos_521 521) h15_lt (by simp)]
  have hfilt : (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ 16 - 1) = y') =
      Finset.range 65536 := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
    have h15 : (2 ^ 16 : ℕ) = 65536 := by norm_num
    have h15_lt2 : 65536 < 2 ^ 521 := by rw [← h15]; exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    rw [h15]
    exact ⟨fun ⟨_, hm⟩ => hm ▸ Nat.mod_lt _ (by omega), fun hy => ⟨lt_trans hy h15_lt2, Nat.mod_eq_of_lt hy⟩⟩
  rw [hfilt]
  have hsp : Finset.range 65536 = insert 0 (Finset.Icc 1 65535) := by
    ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsp, Finset.sum_insert (by simp)]
  simp only [add_zero, mul_zero, Nat.zero_mod, bitZ2_zero, Finset.sum_const_zero, zero_add]
  have h15_lt_p : 65536 < p521Mod := by
    have : (65536 : ℕ) = 2 ^ 16 := by norm_num
    rw [this]; exact lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 16 < 520)) two_pow_520_lt_p521Mod
  have hterm : ∀ y ∈ Finset.Icc 1 65535,
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) b.1) =
        qnrBit521 (y : ZMod p521_p) := by
    intro y hy
    simp only [Finset.mem_Icc] at hy
    exact p521_gauss_lemma_all_bits hy.1 (by omega) b
  rw [Finset.sum_congr rfl hterm]
  have hne : ∀ y ∈ Finset.Icc (1 : ℕ) 65535, (y : ZMod p521_p) ≠ 0 := by
    intro y hy h0
    simp only [Finset.mem_Icc] at hy
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by rw [← p521Mod_eq_p521_p']; omega), ZMod.val_zero] at hv; omega
  rw [← qnrBit521_prod _ _ hne]
  simp [qnrBit521, p521_fact16_not_isSquare]

private def pluckerA (s : Fin 521) (t : Fin 533) : Fin (521 + 521) :=
  if t.1 < 518 then Fin.castAdd 521 ⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
  else Fin.natAdd 521 ⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩

private def pluckerV (s : Fin 521) (p : Fin 4) : Fin (521 + 521) :=
  match p.1 with
  | 0 => Fin.castAdd 521 ⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
  | 1 => Fin.castAdd 521 ⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
  | 2 => Fin.natAdd 521 ⟨0, by omega⟩
  | _ => Fin.natAdd 521 ⟨16, by omega⟩

private def pluckerFace (s : Fin 521) (p q : Fin 4) : CoordFace (521 + 521) :=
  ⟨fun _ => false, (Finset.univ.image (pluckerA s)) ∪ {pluckerV s p, pluckerV s q}⟩

private lemma mod521_shift_inj {s k₁ k₂ : ℕ} (hs : s < 521) (h1 : k₁ < 521) (h2 : k₂ < 521)
    (heq : (k₁ + s) % 521 = (k₂ + s) % 521) : k₁ = k₂ := by
  have r1 := rotMod521_lr h1 hs
  have r2 := rotMod521_lr h2 hs
  rw [heq] at r1; omega

private lemma mod521_shift_eq_of_sub {s i k : ℕ} (hs : s < 521) (hi : i < 521) (hk : k < 521)
    (h : (i + 521 - s) % 521 = k) : i = (k + s) % 521 := by
  have h2 := rotMod521_il hi hs
  rw [h] at h2
  have h3 := rotMod521_il (Nat.mod_lt (k + s) (by omega)) hs
  rw [rotMod521_lr hk hs] at h3
  omega

private lemma pluckerFace_valid_and_equiv (s : Fin 521) (p q : Fin 4) (hpq : p < q) :
    (∀ z ∈ facePoints (pluckerFace s p q), ValidP521Pair z) ∧
    ∃ e : Fin 535 ≃ (pluckerFace s p q).free,
      ∀ idx : Fin 535, (e idx).1 =
        if h : idx.1 < 533 then pluckerA s ⟨idx.1, h⟩
        else if idx.1 = 533 then pluckerV s p else pluckerV s q := by
  have hcast_ne_nat : ∀ (i j : Fin 521), Fin.castAdd 521 i ≠ Fin.natAdd 521 j := by
    intro i j heq; have hv := congrArg Fin.val heq; simp at hv; omega
  have hvp_not_a : ∀ t : Fin 533, pluckerA s t ≠ pluckerV s p := by
    intro t; fin_cases p <;> unfold pluckerA pluckerV <;> split_ifs with ht
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have hv' : (t.1 + 1 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
    · exact (hcast_ne_nat _ _).symm
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
    · exact (hcast_ne_nat _ _).symm
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
  have hvq_not_a : ∀ t : Fin 533, pluckerA s t ≠ pluckerV s q := by
    intro t; fin_cases q <;> unfold pluckerA pluckerV <;> split_ifs with ht
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have hv' : (t.1 + 1 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
    · exact (hcast_ne_nat _ _).symm
    · intro h; have hv := congrArg Fin.val h; simp at hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
    · exact (hcast_ne_nat _ _).symm
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
  have hvpq_ne : pluckerV s p ≠ pluckerV s q := by
    fin_cases p <;> fin_cases q <;> simp_all only [Fin.lt_def] <;> try omega
    · intro h; have hv := congrArg Fin.val h; simp [pluckerV] at hv
      have hv' : (0 + s.1) % 521 = (519 + s.1) % 521 := by simpa using hv
      have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
    · exact hcast_ne_nat _ _
    · exact hcast_ne_nat _ _
    · exact hcast_ne_nat _ _
    · exact hcast_ne_nat _ _
    · intro h; have hv := congrArg Fin.val h; simp [pluckerV] at hv
  have ha_inj : Function.Injective (pluckerA s) := by
    intro t₁ t₂ heq; unfold pluckerA at heq; split_ifs at heq with h1 h2 h2
    · have hv := congrArg Fin.val heq; simp at hv
      exact Fin.ext (by have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega)
    · exact absurd heq (hcast_ne_nat _ _)
    · exact absurd heq.symm (hcast_ne_nat _ _)
    · have hv := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t₁.1 - 517 < 521),
            Nat.mod_eq_of_lt (by omega : t₂.1 - 517 < 521)] at hv
      exact Fin.ext (by omega)
  constructor
  · intro z hz
    simp only [mem_facePoints_iff, pluckerFace, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, not_or, not_exists] at hz
    constructor
    · set i0 : Fin 521 := ⟨(520 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hfalse : z (Fin.castAdd 521 i0) = false := by
        apply hz (Fin.castAdd 521 i0)
        refine ⟨fun t heq => ?_, ?_, ?_⟩
        · unfold pluckerA at heq; split_ifs at heq with ht
          · have hv := congrArg Fin.val heq; simp [i0] at hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
          · exact hcast_ne_nat _ _ heq.symm
        · fin_cases p <;> unfold pluckerV
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have hv' : (520 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
          · exact hcast_ne_nat _ _
          · exact hcast_ne_nat _ _
        · fin_cases q <;> unfold pluckerV
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have hv' : (520 + s.1) % 521 = (0 + s.1) % 521 := by simpa using hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv'; omega
          · intro h; have hv := congrArg Fin.val h; simp [i0] at hv
            have := mod521_shift_inj s.isLt (by omega) (by omega) hv; omega
          · exact hcast_ne_nat _ _
          · exact hcast_ne_nat _ _
      have hx_lt : bitsVal 521 (fstBits z) < 2 ^ 521 := bitsVal_lt 521 _
      have hx_ne : bitsVal 521 (fstBits z) ≠ 2 ^ 521 - 1 := by
        intro heq
        have htb := congrArg (fun n => n.testBit i0.1) heq
        rw [testBit_bitsVal, Nat.testBit_two_pow_sub_one] at htb
        simp only [i0.isLt, ↓reduceDIte, decide_true] at htb
        exact absurd (htb.symm.trans hfalse) (by decide)
      rw [p521Mod_eq]; omega
    · have hy_lt : bitsVal 521 (sndBits z) < 2 ^ 17 := by
        refine nat_lt_two_pow_of_testBit fun k hk => ?_
        rw [testBit_bitsVal]
        by_cases hk521 : k < 521
        · simp only [hk521, ↓reduceDIte]
          apply hz (Fin.natAdd 521 ⟨k, hk521⟩)
          refine ⟨fun t heq => ?_, ?_, ?_⟩
          · unfold pluckerA at heq; split_ifs at heq with ht
            · exact hcast_ne_nat _ _ heq
            · have hv := congrArg Fin.val heq
              simp only [Fin.val_natAdd, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)] at hv; omega
          · fin_cases p <;> unfold pluckerV
            · exact (hcast_ne_nat _ _).symm
            · exact (hcast_ne_nat _ _).symm
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
          · fin_cases q <;> unfold pluckerV
            · exact (hcast_ne_nat _ _).symm
            · exact (hcast_ne_nat _ _).symm
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
            · intro h; have hv := congrArg Fin.val h; simp at hv; omega
        · simp [hk521]
      have h16_lt : 2 ^ 17 < p521Mod :=
        lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 17 < 520)) two_pow_520_lt_p521Mod
      exact lt_trans hy_lt h16_lt
  · let f : Fin 535 → (pluckerFace s p q).free := fun idx =>
      if h : idx.1 < 533 then ⟨pluckerA s ⟨idx.1, h⟩, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
      else if idx.1 = 533 then ⟨pluckerV s p, Finset.mem_union_right _ (by simp)⟩
      else ⟨pluckerV s q, Finset.mem_union_right _ (by simp)⟩
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq; have hv := congrArg Subtype.val heq; dsimp only [f] at hv
      split_ifs at hv with h1 h2 h3 h4 h5 h6
      · exact Fin.ext (congrArg (Fin.val : Fin 533 → ℕ) (ha_inj hv))
      · exact absurd hv (hvp_not_a _)
      · exact absurd hv (hvq_not_a _)
      · exact absurd hv.symm (hvp_not_a _)
      · exact Fin.ext (by omega)
      · exact absurd hv hvpq_ne
      · exact absurd hv.symm (hvq_not_a _)
      · exact absurd hv.symm hvpq_ne
      · exact Fin.ext (by omega)
    have hf_surj : Function.Surjective f := by
      rintro ⟨k, hk⟩
      simp only [pluckerFace, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with ⟨t, rfl⟩ | rfl | rfl
      · refine ⟨⟨t.1, by omega⟩, Subtype.ext ?_⟩; simp [f, t.isLt]
      · refine ⟨⟨533, by omega⟩, Subtype.ext ?_⟩; simp [f]
      · refine ⟨⟨534, by omega⟩, Subtype.ext ?_⟩; simp [f]
    refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun idx => ?_⟩
    change (f idx).1 = _
    dsimp only [f]; split_ifs <;> rfl

private lemma pluckerF01_eq (s : Fin 521) :
    pluckerFace s 0 1 = rotCoordFace521 s ⟨1, by omega⟩ (rectFace 521 520 0 (2 ^ 15 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1 + 1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 518, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              show t.1 - 517 + 520 = (t.1 - 518) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · left; refine ⟨⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
    · left; refine ⟨⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨519, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s.1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq := mod521_shift_eq_of_sub s.isLt i.isLt i'.isLt hv
      by_cases h0 : i'.1 = 0
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h0, hi_eq]))
      · by_cases h519 : i'.1 = 519
        · right; right; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h519, hi_eq]))
        · left; refine ⟨⟨i'.1 - 1, by omega⟩, ?_⟩
          unfold pluckerA; simp only [show i'.1 - 1 < 518 by omega, ↓reduceIte]
          exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; rw [show i'.1 - 1 + 1 = i'.1 by omega, hi_eq]))
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : (j.1 + 521 - 1) % 521 = j'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      have hj_eq : j.1 = j'.1 + 1 := by
        have := mod521_shift_eq_of_sub (by omega : 1 < 521) j.isLt j'.isLt hv
        rwa [Nat.mod_eq_of_lt (by omega : j'.1 + 1 < 521)] at this
      left; refine ⟨⟨518 + j'.1, by omega⟩, ?_⟩
      unfold pluckerA; simp only [show ¬ (518 + j'.1 < 518) by omega, ↓reduceIte]
      exact congrArg (Fin.natAdd 521) (Fin.ext (by
        dsimp; rw [show 518 + j'.1 - 517 = j'.1 + 1 by omega, Nat.mod_eq_of_lt (by omega), hj_eq]))

private lemma pluckerF02_eq (s : Fin 521) :
    pluckerFace s 0 2 = rotCoordFace521 s ⟨0, by omega⟩ (rectFace 521 519 0 (2 ^ 16 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter, Nat.sub_zero]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1 + 1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 517, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)]))
    · left; refine ⟨⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
    · right; refine ⟨⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s.1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq := mod521_shift_eq_of_sub s.isLt i.isLt i'.isLt hv
      by_cases h0 : i'.1 = 0
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h0, hi_eq]))
      · left; refine ⟨⟨i'.1 - 1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 - 1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; rw [show i'.1 - 1 + 1 = i'.1 by omega, hi_eq]))
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : j.1 = j'.1 := by
        have := congrArg Fin.val heq; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at this; omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      by_cases h0 : j'.1 = 0
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨517 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (517 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 517 + j'.1 - 517 = j'.1 by omega, Nat.mod_eq_of_lt (by omega), hv]))

private lemma pluckerF12_eq (s : Fin 521) :
    pluckerFace s 1 2 = rotCoordFace521 ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩
      (rectFace 521 519 0 (2 ^ 16 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter, Nat.sub_zero]
  set s1 : ℕ := (s.1 + 1) % 521
  have hs1 : s1 < 521 := Nat.mod_lt _ (by omega)
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by
          dsimp
          have hmod : (t.1 + 1 + s.1) % 521 = (t.1 + s1) % 521 := by
            dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
          rw [hmod, rotMod521_lr (by omega) hs1]))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 517, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521)]))
    · left; refine ⟨⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨518, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by
        dsimp
        have hmod : (519 + s.1) % 521 = (518 + s1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        rw [hmod, rotMod521_lr (by omega) hs1]))
    · right; refine ⟨⟨0, by omega⟩, Or.inr ⟨⟨0, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq : i.1 = (i'.1 + 1 + s.1) % 521 := by
        have h := mod521_shift_eq_of_sub hs1 i.isLt i'.isLt hv
        have hmod : (i'.1 + s1) % 521 = (i'.1 + 1 + s.1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        omega
      by_cases h518 : i'.1 = 518
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h518, hi_eq]))
      · left; refine ⟨⟨i'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext hi_eq.symm)
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : j.1 = j'.1 := by
        have := congrArg Fin.val heq; simp [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] at this; omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      by_cases h0 : j'.1 = 0
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨517 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (517 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 517 + j'.1 - 517 = j'.1 by omega, Nat.mod_eq_of_lt (by omega), hv]))

private lemma pluckerF03_eq (s : Fin 521) :
    pluckerFace s 0 3 = rotCoordFace521 s ⟨1, by omega⟩ (rectFace 521 519 0 (2 ^ 16 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1 + 1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 518, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              show t.1 - 517 + 520 = (t.1 - 518) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · left; refine ⟨⟨(0 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨0, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; exact (rotMod521_lr (by omega) s.isLt).symm))
    · right; refine ⟨⟨16, by omega⟩, Or.inr ⟨⟨15, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s.1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq := mod521_shift_eq_of_sub s.isLt i.isLt i'.isLt hv
      by_cases h0 : i'.1 = 0
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h0, hi_eq]))
      · left; refine ⟨⟨i'.1 - 1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 - 1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext (by dsimp; rw [show i'.1 - 1 + 1 = i'.1 by omega, hi_eq]))
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : (j.1 + 521 - 1) % 521 = j'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      have hj_eq : j.1 = j'.1 + 1 := by
        have := mod521_shift_eq_of_sub (by omega : 1 < 521) j.isLt j'.isLt hv
        rwa [Nat.mod_eq_of_lt (by omega : j'.1 + 1 < 521)] at this
      by_cases h14 : j'.1 = 15
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨518 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (518 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 518 + j'.1 - 517 = j'.1 + 1 by omega, Nat.mod_eq_of_lt (by omega), hj_eq]))

private lemma pluckerF13_eq (s : Fin 521) :
    pluckerFace s 1 3 = rotCoordFace521 ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩
      (rectFace 521 519 0 (2 ^ 16 - 1)) := by
  unfold pluckerFace rotCoordFace521 rectFace
  refine congrArg (CoordFace.mk (fun _ => false)) ?_
  ext k
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_filter]
  set s1 : ℕ := (s.1 + 1) % 521
  have hs1 : s1 < 521 := Nat.mod_lt _ (by omega)
  constructor
  · rintro (⟨t, rfl⟩ | rfl | rfl)
    · unfold pluckerA; split_ifs with ht
      · left; refine ⟨⟨(t.1 + 1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
          Or.inl ⟨⟨t.1, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
        exact congrArg (Fin.castAdd 521) (Fin.ext (by
          dsimp
          have hmod : (t.1 + 1 + s.1) % 521 = (t.1 + s1) % 521 := by
            dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
          rw [hmod, rotMod521_lr (by omega) hs1]))
      · right; refine ⟨⟨(t.1 - 517) % 521, Nat.mod_lt _ (by omega)⟩, Or.inr ⟨⟨t.1 - 518, by omega⟩, ?_, ?_⟩, rfl⟩
        · rw [Nat.testBit_two_pow_sub_one]; simp; omega
        · exact congrArg (Fin.natAdd 521) (Fin.ext (by
            dsimp
            rw [Nat.mod_eq_of_lt (by omega : t.1 - 517 < 521),
              show t.1 - 517 + 520 = (t.1 - 518) + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
    · left; refine ⟨⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩,
        Or.inl ⟨⟨518, by omega⟩, by dsimp; omega, ?_⟩, rfl⟩
      exact congrArg (Fin.castAdd 521) (Fin.ext (by
        dsimp
        have hmod : (519 + s.1) % 521 = (518 + s1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        rw [hmod, rotMod521_lr (by omega) hs1]))
    · right; refine ⟨⟨16, by omega⟩, Or.inr ⟨⟨15, by omega⟩, by rw [Nat.testBit_two_pow_sub_one]; simp,
        congrArg (Fin.natAdd 521) (Fin.ext (by dsimp))⟩, rfl⟩
  · rintro (⟨i, (⟨i', hi', heq⟩ | ⟨j', _, heq⟩), rfl⟩ | ⟨j, (⟨i', _, heq⟩ | ⟨j', hj', heq⟩), rfl⟩)
    · have hv : (i.1 + 521 - s1) % 521 = i'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      have hi_eq : i.1 = (i'.1 + 1 + s.1) % 521 := by
        have h := mod521_shift_eq_of_sub hs1 i.isLt i'.isLt hv
        have hmod : (i'.1 + s1) % 521 = (i'.1 + 1 + s.1) % 521 := by
          dsimp only [s1]; rw [Nat.add_mod_mod]; congr 1; omega
        omega
      by_cases h518 : i'.1 = 518
      · right; left; unfold pluckerV; exact congrArg (Fin.castAdd 521) (Fin.ext (by simp [h518, hi_eq]))
      · left; refine ⟨⟨i'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show i'.1 < 518 by omega, ↓reduceIte]
        exact congrArg (Fin.castAdd 521) (Fin.ext hi_eq.symm)
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv := congrArg Fin.val heq; simp at hv; omega
    · have hv : (j.1 + 521 - 1) % 521 = j'.1 := by have := congrArg Fin.val heq; simpa using this.symm
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
      have hj_eq : j.1 = j'.1 + 1 := by
        have := mod521_shift_eq_of_sub (by omega : 1 < 521) j.isLt j'.isLt hv
        rwa [Nat.mod_eq_of_lt (by omega : j'.1 + 1 < 521)] at this
      by_cases h14 : j'.1 = 15
      · right; right; unfold pluckerV; exact congrArg (Fin.natAdd 521) (Fin.ext (by dsimp; omega))
      · left; refine ⟨⟨518 + j'.1, by omega⟩, ?_⟩
        unfold pluckerA; simp only [show ¬ (518 + j'.1 < 518) by omega, ↓reduceIte]
        exact congrArg (Fin.natAdd 521) (Fin.ext (by
          dsimp; rw [show 518 + j'.1 - 517 = j'.1 + 1 by omega, Nat.mod_eq_of_lt (by omega), hj_eq]))

private lemma pluckerF01_dot_zero (s : Fin 521) (c : Fin 521 → ZMod 2)
    (hcsum0 : ∑ j : Fin 521, c j = 0) :
    ∑ j : Fin 521, c j * faceRow (pluckerFace s 0 1) p521MulBits j = 0 := by
  have h14_lt : (2 : ℕ) ^ 15 - 1 < 2 ^ 521 := by
    have : (2 : ℕ) ^ 15 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num); omega
  have h14_val : ∀ z ∈ facePoints (rectFace 521 520 0 (2 ^ 15 - 1)), ValidP521Pair z := by
    intro z hz
    rw [rectFace_mem_iff (by omega) (two_pow_pos_521 521) h14_lt (by simp)] at hz
    rcases hz with ⟨hx_lt, y', _, hy'_sub, hy_eq⟩; rw [zero_add] at hy_eq
    have hy_lt14 : y' < 2 ^ 15 := by
      rw [land_two_pow_sub_one_eq_mod] at hy'_sub; rw [← hy'_sub]; exact Nat.mod_lt _ (two_pow_pos_521 15)
    have h14_lt_p : 2 ^ 15 < p521Mod :=
      lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 15 < 520)) two_pow_520_lt_p521Mod
    exact ⟨lt_trans hx_lt two_pow_520_lt_p521Mod, by change yVal z < p521Mod; rw [hy_eq]; exact lt_trans hy_lt14 h14_lt_p⟩
  have hconst : ∀ b : Fin 521,
      faceRow (rectFace 521 520 0 (2 ^ 15 - 1)) p521MulBits b =
        ∑ y ∈ Finset.Icc (1 : ℕ) (2 ^ 15 - 1), qnrBit521 (y : ZMod p521_p) := by
    intro b; unfold p521MulBits
    rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos_521 521) h14_lt (by simp)]
    have hfilt : (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ 15 - 1) = y') =
        Finset.range (2 ^ 15) := by
      ext y'; simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
      have h14_lt2 : (2 : ℕ) ^ 15 < 2 ^ 521 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
      exact ⟨fun ⟨_, hm⟩ => hm ▸ Nat.mod_lt _ (two_pow_pos_521 15), fun hy => ⟨lt_trans hy h14_lt2, Nat.mod_eq_of_lt hy⟩⟩
    rw [hfilt]
    have hsp : Finset.range (2 ^ 15) = insert 0 (Finset.Icc 1 (2 ^ 15 - 1)) := by
      ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have : 1 ≤ (2 : ℕ) ^ 15 := two_pow_pos_521 15; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [add_zero, mul_zero, Nat.zero_mod, bitZ2_zero, Finset.sum_const_zero, zero_add]
    have h14_lt_p : 2 ^ 15 < p521Mod :=
      lt_trans (pow_lt_pow_right₀ (by norm_num) (by norm_num : 15 < 520)) two_pow_520_lt_p521Mod
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_Icc] at hy
    exact p521_gauss_lemma_all_bits hy.1 (by omega) b
  rw [pluckerF01_eq]
  simp_rw [faceRow_rotCoordFace521 s ⟨1, by omega⟩ _ (rectFace_base_zero 520 (2 ^ 15 - 1)) h14_val, hconst]
  rw [← Finset.sum_mul, hcsum0, zero_mul]

private lemma orth_of_span_range {ι : Type*} {n : ℕ} (f : ι → Fin n → ZMod 2)
    (c : Fin n → ZMod 2) (hgen : ∀ i, ∑ k : Fin n, c k * f i k = 0)
    (hspan : Submodule.span (ZMod 2) (Set.range f) = ⊤) :
    ∀ j : Fin n, c j = 0 := by
  intro j
  have hmem : Pi.single j (1 : ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range f) := by
    rw [hspan]; trivial
  have horth : ∀ v ∈ Submodule.span (ZMod 2) (Set.range f), ∑ k : Fin n, c k * v k = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => ∑ k : Fin n, c k * v k = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩; exact hgen i
    · simp
    · intro x y _ _ hx hy; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    · intro a x _ hx; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, hx, mul_zero]
  have hj := horth _ hmem
  rw [Finset.sum_eq_single j] at hj
  · simpa using hj
  · intro k _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **RECORD 1A — New Repository Record on Literal `NIST P-521` Modular Multiplication (`1,055 ≤ MC`, Valid Pairs):**
Every unrestricted arbitrary-depth AND/XOR/1 circuit computing `(x * y) mod (2^521 - 1)` on
canonical valid pairs `0 ≤ x, y < 2^521 - 1` requires at least **`1,055`** AND gates
(`D + r - 1 = 535 + 521 - 1 = 1,055`, strictly surpassing Shield 41's `1,054`). -/
theorem p521_modMul_mc_ge_1055_on_valid (C : Track38.MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1055 ≤ C.mcSize := by
  have hpl : 535 + 521 - 1 ≤ C.mcSize := by
    refine mc_ge_add_sub_one_of_plucker_obstruction (D := 535) (by omega) (by omega)
      ValidP521Pair p521MulBits p521RotFace16 p521RotFace16_dim' p521RotFace16_valid'
      p521_k16_faces_full_span ?_ C hC
    intro c hc_ne hG0
    obtain ⟨hGdim, hGval, hGrow⟩ := p521_half_k16_faceRow_eq_one
    have hcsum0 : ∑ j : Fin 521, c j = 0 := by
      have h0 := hG0 (rectFace 521 520 0 (2 ^ 16 - 1)) (by omega) hGval
      simp only [hGrow, mul_one] at h0; exact h0
    let u : Fin 521 → ZMod 2 := fun s =>
      ∑ j : Fin 521, c j * bitZ2 (P521Cert15.rotL521 p521QuarterVal16 s.1) j.1
    have hu_eq : ∀ s : Fin 521, u s = ∑ j : Fin 521, c j * faceRow (p521RotFace16 s) p521MulBits j :=
      fun s => Finset.sum_congr rfl fun j _ => by rw [p521RotFace16_faceRow']
    have hex_s : ∃ s : Fin 521,
        u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ +
          u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ = 1 := by
      by_contra hall
      push Not at hall
      have hrel : ∀ s : Fin 521,
          u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ =
            u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ := by
        intro s
        have h0 : u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ +
            u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ = 0 := by
          rcases Track38.z2_eq_zero_or_one (u s * u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ +
              u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩) with h | h
          · exact h
          · exact absurd h (hall s)
        have hadd := congrArg (· + u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩) h0
        simpa [add_assoc] using hadd.symm
      by_cases hex0 : ∃ s₀ : Fin 521, u s₀ = 0
      · obtain ⟨s₀, hs₀⟩ := hex0
        have hall0_step : ∀ k : ℕ, u ⟨(s₀.1 + k) % 521, Nat.mod_lt _ (by omega)⟩ = 0 := by
          intro k
          induction k with
          | zero => simpa [Nat.mod_eq_of_lt s₀.isLt] using hs₀
          | succ k ih =>
              have h1 := hrel ⟨(s₀.1 + k) % 521, Nat.mod_lt _ (by omega)⟩
              have hfin : (⟨((s₀.1 + k) % 521 + 1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) =
                  ⟨(s₀.1 + (k + 1)) % 521, Nat.mod_lt _ (by omega)⟩ := by
                ext; dsimp; rw [Nat.mod_add_mod, add_assoc]
              rw [hfin, ih, zero_mul] at h1; exact h1
        have hall0 : ∀ s : Fin 521, ∑ j : Fin 521, c j * faceRow (p521RotFace16 s) p521MulBits j = 0 := by
          intro s; rw [← hu_eq s]
          have hfin : s = ⟨(s₀.1 + (s.1 + 521 - s₀.1)) % 521, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp; have hs0 := s₀.isLt; have hsi := s.isLt
            rw [show s₀.1 + (s.1 + 521 - s₀.1) = s.1 + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hsi]
          rw [hfin]; exact hall0_step _
        apply hc_ne; funext j
        exact orth_of_span_range (fun s => faceRow (p521RotFace16 s) p521MulBits) c hall0 p521_k16_faces_full_span j
      · push Not at hex0
        have hall1 : ∀ s : Fin 521, u s = 1 := fun s => by
          rcases Track38.z2_eq_zero_or_one (u s) with h | h
          · exact absurd h (hex0 s)
          · exact h
        let c' : Fin 521 → ZMod 2 := fun j => c j + 1
        have hrot_wt : ∀ s : Fin 521,
            ∑ j : Fin 521, faceRow (p521RotFace16 s) p521MulBits j = 1 := by
          intro s
          simp_rw [p521RotFace16_faceRow' s, bitZ2_rotL521 p521QuarterVal16_lt' s.isLt (Fin.isLt _)]
          rw [← p521QuarterVal16_odd_weight]
          refine Finset.sum_bij (fun j _ => ⟨(j.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun j₁ _ j₂ _ h => by
              ext; have h1 := rotMod521_il j₁.isLt s.isLt; have h2 := rotMod521_il j₂.isLt s.isLt
              have hv : (j₁.1 + 521 - s.1) % 521 = (j₂.1 + 521 - s.1) % 521 := congrArg Fin.val h
              rw [hv] at h1; omega)
            (fun k _ => ⟨⟨(k.1 + s.1) % 521, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _,
              Fin.ext (rotMod521_lr k.isLt s.isLt)⟩)
            (fun _ _ => rfl)
        have hc'_orth_gen : ∀ s : Fin 521,
            ∑ j : Fin 521, c' j * faceRow (p521RotFace16 s) p521MulBits j = 0 := by
          intro s
          simp only [c', add_mul, one_mul, Finset.sum_add_distrib, ← hu_eq s, hall1 s, hrot_wt s]
          decide
        have hc'_zero : ∀ j : Fin 521, c' j = 0 :=
          orth_of_span_range (fun s => faceRow (p521RotFace16 s) p521MulBits) c' hc'_orth_gen p521_k16_faces_full_span
        have hc_all1 : ∀ j : Fin 521, c j = 1 := fun j => by
          have h := hc'_zero j; dsimp only [c'] at h
          rcases Track38.z2_eq_zero_or_one (c j) with h0 | h1
          · rw [h0] at h; exact absurd h (by decide)
          · exact h1
        have h521 : (∑ j : Fin 521, c j) = 1 := by simp_rw [hc_all1]; simp; decide
        rw [h521] at hcsum0; exact absurd hcsum0 (by decide)
    obtain ⟨s, hs⟩ := hex_s
    refine ⟨pluckerA s, pluckerV s, pluckerFace s, pluckerFace_valid_and_equiv s, ?_⟩
    dsimp only
    have hbi_face : ∀ (sx sy : Fin 521) (b : Fin 521),
        faceRow (rotCoordFace521 sx sy (rectFace 521 519 0 (2 ^ 16 - 1))) p521MulBits b =
          bitZ2 (P521Cert15.rotL521 p521QuarterVal16 ((sx.1 + sy.1) % 521)) b.1 := by
      intro sx sy b
      rw [faceRow_rotCoordFace521 sx sy _ (rectFace_base_zero 519 (2 ^ 16 - 1)) p521_rect16_valid b,
          p521_k16_quarter_faceRow_eq, bitZ2_rotL521 p521QuarterVal16_lt' (Nat.mod_lt _ (by omega)) b.isLt]
    have hval01 := pluckerF01_dot_zero s c hcsum0
    have hval02 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 0 2) p521MulBits j = u s := by
      rw [pluckerF02_eq]; simp_rw [hbi_face]; simp [u, Nat.mod_eq_of_lt s.isLt]
    have hval12 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 1 2) p521MulBits j =
        u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ := by
      rw [pluckerF12_eq]; simp_rw [hbi_face]
      simp [u, Nat.mod_eq_of_lt (Nat.mod_lt (s.1 + 1) (by norm_num : 0 < 521))]
    have hval03 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 0 3) p521MulBits j =
        u ⟨(s.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ := by
      rw [pluckerF03_eq]; simp_rw [hbi_face]; rfl
    have hval13 : ∑ j : Fin 521, c j * faceRow (pluckerFace s 1 3) p521MulBits j =
        u ⟨(s.1 + 2) % 521, Nat.mod_lt _ (by omega)⟩ := by
      rw [pluckerF13_eq]; simp_rw [hbi_face]
      have hmod : ((s.1 + 1) % 521 + 1) % 521 = (s.1 + 2) % 521 := by rw [Nat.mod_add_mod, add_assoc]
      simp [u, hmod]
    rw [hval01, hval02, hval13, hval03, hval12, zero_mul, zero_add, Track38.z2_mul_self]
    exact hs
  omega

/-- **RECORD 1B — New Repository Record on Literal `NIST P-521` Modular Multiplication (`1,055 ≤ B₂ NL`, Valid Pairs):** -/
theorem p521_modMul_b2_nl_ge_1055_on_valid (B : Track38.B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1055 ≤ B.nonlinearGateCount := by
  rw [← b2Circuit_to_mcCircuit_mcSize B]
  exact p521_modMul_mc_ge_1055_on_valid (b2Circuit_to_mcCircuit B) (b2Circuit_to_mcCircuit_computesOn B hB)

/-- **RECORD 1C — Unconditional `1,055 ≤ binaryGateCount C` on Canonical `NIST P-521` `MulMod` (`Cslib` De Morgan `BoolCircuit`):** -/
theorem p521_modMul_bool_binary_ge_1055_on_valid (C : BoolCircuit (521 + 521) 521)
    (hC : ∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) :
    1055 ≤ binaryGateCount C := by
  have hn : 0 < 521 + 521 := by decide
  let B := boolCircuitToT38B2 hn C
  have hB : B.computesOn ValidP521Pair p521MulBits := fun z hz => by
    rw [boolCircuitToT38B2_eval hn C z]; exact hC z hz
  have hnl := p521_modMul_b2_nl_ge_1055_on_valid B hB
  rwa [boolCircuitToT38B2_nl_eq_binaryGateCount hn C] at hnl

/-- **RECORD 1D — `1,055 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1,066 ≤ C.size` on canonical
`NIST P-521` `MulMod` (`ValidP521Pair`, `Cslib` De Morgan `BoolCircuit`):** Record 1C (`1,055`) plus
Shield 41's universal `11`-NOT Markov bound (`p521_modMul_bool_size_ge_1065_on_valid`). -/
theorem p521_modMul_bool_size_ge_1066_on_valid (C : BoolCircuit (521 + 521) 521)
    (hC : ∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) :
    1055 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1066 ≤ C.size := by
  have hbin : 1055 ≤ binaryGateCount C := p521_modMul_bool_binary_ge_1055_on_valid C hC
  have hnot : 11 ≤ notGateCount C := (p521_modMul_bool_size_ge_1065_on_valid C hC).2.1
  have hsz := binaryGateCount_add_notGateCount_le_size C
  exact ⟨hbin, hnot, by omega⟩

end Section3RotatedFaces16

/-! ## Section 4: Master Shield 52 Suite (`P521Shield52Suite`) -/

section Shield52Suite

/-- **Shield 52 record suite** (all on canonical valid pairs `0 ≤ x, y < 2^521 − 1`):
`1,055 ≤ MC`, `1,055 ≤ B₂ NL`, `1,055 ≤ binaryGateCount ∧ 11 ≤ notGateCount ∧ 1,066 ≤ size`, together
with the structural `k = 16` facts behind them (exact `535`-dim quarter row, full rotation span,
`536`-dim all-ones Gauss half-face, and soundness of `p521OddU16` for every odd `u < 2^16`). -/
def P521Shield52Suite : Prop :=
  (∀ C : Track38.MCCircuit (521 + 521) 521,
    C.computesOn ValidP521Pair p521MulBits → 1055 ≤ C.mcSize) ∧
  (∀ B : Track38.B2Circuit (521 + 521) 521,
    B.computesOn ValidP521Pair p521MulBits → 1055 ≤ B.nonlinearGateCount) ∧
  (∀ C : BoolCircuit (521 + 521) 521,
    (∀ z, ValidP521Pair z → evalBool C z = p521MulBits z) →
      1055 ≤ binaryGateCount C ∧ 11 ≤ notGateCount C ∧ 1066 ≤ C.size) ∧
  (∀ b : Fin 521, faceRow (rectFace 521 519 0 (2 ^ 16 - 1)) p521MulBits b = bitZ2 p521QuarterVal16 b.1) ∧
  (Submodule.span (ZMod 2) (Set.range fun s : Fin 521 => faceRow (p521RotFace16 s) p521MulBits) = ⊤) ∧
  (let G := rectFace 521 520 0 (2 ^ 16 - 1)
   G.dim = 536 ∧ (∀ z ∈ facePoints G, ValidP521Pair z) ∧ ∀ b : Fin 521, faceRow G p521MulBits b = 1) ∧
  (∀ u : ℕ, u % 2 = 1 → u < 65536 →
    p521OddU16 u < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (p521OddU16 u) b = ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p521Mod) b)

/-- **Master Theorem for Shield 52 (`0 sorry`, `0 native_decide`, standard 3 axioms).** -/
theorem p521_shield52_suite : P521Shield52Suite :=
  ⟨p521_modMul_mc_ge_1055_on_valid,
   p521_modMul_b2_nl_ge_1055_on_valid,
   p521_modMul_bool_size_ge_1066_on_valid,
   p521_k16_quarter_faceRow_eq,
   p521_k16_faces_full_span,
   p521_half_k16_faceRow_eq_one,
   fun _ h1 h2 => p521OddU16_sound h1 h2⟩

end Shield52Suite

end RhoFloor.P521ExtremePeakMCAndMulMod1055
