module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import ModMulMC.EngineAndSharpness
public import ModMulMC.P521Cert

/-!
# Flagship Target 1 — Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`, `B₂ ≥ 1,052`)

Pure-Mathlib4 soundness and full-rank span proof for `(x * y) mod (2^521 - 1)`:
- Mersenne cyclic bit-rotation (`rotL521_eq_mul_two_pow_mod`, `bitZ2_mul_two_pow_mod_p521`).
- Single-`D`-loop soundness (`p521OddU_sound`) and exact 521-bit quarter face row
  (`p521_quarter_faceRow_eq`, `D = 533`, Hamming weight `274`).
- Order-argument coprimality (`p521_coprime_of_lt_32768`), `±`-pairing (`mersenne_half_all_bits_eq`),
  and exact 534-dim half-face all-ones row (`p521_half_faceRow_eq_ones`).
- Full 521-bit row span (`p521_faces_full_span`) and flagship lower bounds
  (`p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052_on_valid`, plus total-domain corollaries).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536

namespace ModMulMC.Proofs

open scoped BigOperators
open Finset
open ModMulMC

/-! ## Section 3: Flagship Target 1 — Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`) -/

section Section3P521Flagship

private lemma two_pow_521_split : (2 : ℕ) ^ 521 = 2 ^ 256 * 2 ^ 256 * 2 ^ 9 := by
  rw [← pow_add, ← pow_add]

private lemma two_pow_521_eq_4_mul : (2 : ℕ) ^ 521 = 4 * 2 ^ 519 := by
  rw [show (521 : ℕ) = 519 + 2 by rfl, pow_add, show (2 : ℕ) ^ 2 = 4 by rfl, mul_comm]

private lemma two_pow_521_eq_2_mul : (2 : ℕ) ^ 521 = 2 * 2 ^ 520 := by
  rw [show (521 : ℕ) = 520 + 1 by rfl, pow_succ, mul_comm]

private lemma two_pow_520_eq_2_mul : (2 : ℕ) ^ 520 = 2 * 2 ^ 519 := by
  rw [show (520 : ℕ) = 519 + 1 by rfl, pow_succ, mul_comm]

private lemma two_pow_519_gt_16384 : 16384 < (2 : ℕ) ^ 519 :=
  lt_of_eq_of_lt (by norm_num : (16384 : ℕ) = 2 ^ 14)
    (pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : 14 < 519))

private lemma two_pow_521_gt_two_pow_14 : (2 : ℕ) ^ 14 < 2 ^ 521 :=
  pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : 14 < 521)

lemma p521Mod_eq : p521Mod = 2 ^ 521 - 1 := rfl

lemma p521CertMod_eq : P521Cert.p521Mod = p521Mod := by
  unfold P521Cert.p521Mod p521Mod
  rw [nat_sub_eq, shiftLeft_eq', one_mul]

lemma p521Mod_pos : 0 < p521Mod := by
  rw [p521Mod_eq]
  have h1 : 1 < (2 : ℕ) ^ 521 := lt_of_eq_of_lt (by norm_num : (1 : ℕ) = 2 ^ 0)
    (pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (by norm_num : 0 < 521))
  omega

lemma p521Mod_odd : p521Mod % 2 = 1 := by
  rw [p521Mod_eq]
  have h2 := two_pow_521_eq_2_mul
  have hpos : 0 < (2 : ℕ) ^ 520 := two_pow_pos' 520
  omega

lemma p521Mod_lt : p521Mod < 2 ^ 521 := by
  rw [p521Mod_eq]; have := two_pow_pos' 521; omega

/-! ### 3.1 Definitional Bridges Between `P521Cert` and `SecpCert` Shared Primitives -/

private lemma p521_rotMod_eq (y mask X s : ℕ) :
    P521Cert.rotMod y mask X s = SecpCert.rotMod y mask X s := rfl

private lemma p521_oddMaskRev_eq (u : ℕ) :
    P521Cert.oddMaskRev u = SecpCert.oddMaskRev u := rfl

private lemma p521_buildA_eq : ∀ (fuel y mask c k : ℕ),
    P521Cert.buildA fuel y mask c k = SecpCert.buildA fuel y mask c k
  | 0, _, _, _, _ => rfl
  | fuel + 1, y, mask, c, k => by
      simp only [P521Cert.buildA, SecpCert.buildA, p521_rotMod_eq, p521_buildA_eq fuel]

private lemma p521_suffXorLoop_eq : ∀ (k sh p : ℕ),
    P521Cert.suffXorLoop k sh p = SecpCert.suffXorLoop k sh p
  | 0, _, _ => rfl
  | k + 1, sh, p => by
      simp only [P521Cert.suffXorLoop, SecpCert.suffXorLoop, p521_suffXorLoop_eq k]

private lemma p521_fsRaw_eq : ∀ (fuel n m a b s : ℕ),
    P521Cert.fsRaw fuel n m a b s = SecpCert.fsRaw fuel n m a b s
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, n, m, a, b, s => by
      simp only [P521Cert.fsRaw, SecpCert.fsRaw, p521_fsRaw_eq fuel]

/-! ### 3.2 Mersenne Cyclic Bit-Rotation (`rotL521`) & Arithmetic Correspondence -/

lemma rotL521_lt {w e : ℕ} (hw : w < 2 ^ 521) (he : e < 521) :
    P521Cert.rotL521 w e < 2 ^ 521 := by
  unfold P521Cert.rotL521
  rw [p521_rotMod_eq, show P521Cert.p521Mod = 2 ^ 521 - 1 from p521CertMod_eq]
  exact rotMod_lt (by omega) hw he

lemma bitZ2_rotL521 {w e b : ℕ} (hw : w < 2 ^ 521) (he : e < 521) (hb : b < 521) :
    bitZ2 (P521Cert.rotL521 w e) b = bitZ2 w ((b + 521 - e) % 521) := by
  unfold P521Cert.rotL521
  rw [p521_rotMod_eq, show P521Cert.p521Mod = 2 ^ 521 - 1 from p521CertMod_eq]
  exact bitZ2_rotMod hw he hb

/-- For ANY `r < 2^521 - 1` and `e < 521`, multiplying by `2^e` mod `2^521 - 1` is exact 521-bit left rotation. -/
theorem rotL521_eq_mul_two_pow_mod {r e : ℕ} (hr : r < p521Mod) (he : e < 521) :
    (r * 2 ^ e) % p521Mod = P521Cert.rotL521 r e := by
  have hp : p521Mod = 2 ^ 521 - 1 := p521Mod_eq
  have h521 : 521 = (521 - e) + e := by omega
  have hpow : 2 ^ 521 = 2 ^ (521 - e) * 2 ^ e := by conv_lhs => rw [h521, pow_add]
  set lo := r % 2 ^ (521 - e)
  set hi := r / 2 ^ (521 - e)
  have hdm : 2 ^ (521 - e) * hi + lo = r := Nat.div_add_mod r (2 ^ (521 - e))
  have hlo_lt : lo < 2 ^ (521 - e) := Nat.mod_lt r (Nat.two_pow_pos _)
  have hhi_lt : hi < 2 ^ e := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    have hr2 : r < 2 ^ 521 := lt_trans hr p521Mod_lt
    rw [hpow, mul_comm] at hr2
    exact hr2
  have hmul : r * 2 ^ e = lo * 2 ^ e + hi * 2 ^ 521 := by
    calc r * 2 ^ e = (2 ^ (521 - e) * hi + lo) * 2 ^ e := by rw [hdm]
      _ = lo * 2 ^ e + hi * (2 ^ (521 - e) * 2 ^ e) := by ring
      _ = lo * 2 ^ e + hi * 2 ^ 521 := by rw [← hpow]
  have hval_lt : lo * 2 ^ e + hi < p521Mod := by
    have h1 : lo * 2 ^ e + hi < 2 ^ 521 := by
      have hle : (lo + 1) * 2 ^ e ≤ 2 ^ 521 := by rw [hpow]; exact Nat.mul_le_mul_right _ (by omega)
      have hadd : (lo + 1) * 2 ^ e = lo * 2 ^ e + 2 ^ e := by ring
      omega
    have hne : lo * 2 ^ e + hi ≠ 2 ^ 521 - 1 := by
      intro heq
      have hlo_max : lo = 2 ^ (521 - e) - 1 := by
        by_contra hne_lo
        have hlo_le : lo + 2 ≤ 2 ^ (521 - e) := by omega
        have hle2 : (lo + 2) * 2 ^ e ≤ 2 ^ 521 := by rw [hpow]; exact Nat.mul_le_mul_right _ hlo_le
        have hmul2 : (lo + 2) * 2 ^ e = lo * 2 ^ e + 2 ^ e + 2 ^ e := by ring
        have h2e : 1 ≤ 2 ^ e := Nat.two_pow_pos e
        have h2_521 : 1 ≤ 2 ^ 521 := two_pow_pos' 521
        omega
      have hhi_max : hi = 2 ^ e - 1 := by
        have h2e : 1 ≤ 2 ^ e := Nat.two_pow_pos e
        have h2me : 1 ≤ 2 ^ (521 - e) := Nat.two_pow_pos _
        have hlo1 : (2 ^ (521 - e) - 1) * 2 ^ e + 2 ^ e = 2 ^ 521 := by
          rw [hpow]; cases h : 2 ^ (521 - e) with | zero => omega | succ k => simp; ring
        rw [hlo_max] at heq
        omega
      have hr_max : r = 2 ^ 521 - 1 := by
        rw [← hdm, hlo_max, hhi_max]
        have h2e : 1 ≤ 2 ^ e := Nat.two_pow_pos e
        have h2me : 1 ≤ 2 ^ (521 - e) := Nat.two_pow_pos _
        have : 2 ^ (521 - e) * (2 ^ e - 1) + (2 ^ (521 - e) - 1) + 1 = 2 ^ 521 := by
          rw [hpow]
          cases h1 : 2 ^ e with | zero => omega | succ a =>
            cases h2 : 2 ^ (521 - e) with | zero => omega | succ b => simp; ring
        omega
      omega
    omega
  have hmod_eq : (r * 2 ^ e) % p521Mod = lo * 2 ^ e + hi := by
    have h2 : r * 2 ^ e = (lo * 2 ^ e + hi) + p521Mod * hi := by
      have hp1 : 2 ^ 521 = p521Mod + 1 := by have := two_pow_pos' 521; omega
      rw [hmul, hp1]; ring
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hval_lt]
  rw [hmod_eq]
  -- Now show P521Cert.rotL521 r e = lo * 2^e + hi!
  unfold P521Cert.rotL521 P521Cert.rotMod
  dsimp only
  have hS : Nat.shiftLeft r e = lo * 2 ^ e + hi * 2 ^ 521 := by
    rw [shiftLeft_eq', hmul]
  have hland : Nat.land (Nat.shiftLeft r e) P521Cert.p521Mod = lo * 2 ^ e := by
    rw [show P521Cert.p521Mod = 2 ^ 521 - 1 from p521CertMod_eq, land_two_pow_sub_one_eq_mod, hS,
        Nat.add_mul_mod_self_right]
    apply Nat.mod_eq_of_lt
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hlo_lt (Nat.two_pow_pos e)
  have hshr : Nat.shiftRight (Nat.shiftLeft r e) 521 = hi := by
    rw [shiftRight_eq', hS, Nat.add_mul_div_right _ _ (two_pow_pos' 521)]
    have hlt : lo * 2 ^ e < 2 ^ 521 := by
      rw [hpow]; exact Nat.mul_lt_mul_of_pos_right hlo_lt (Nat.two_pow_pos e)
    rw [Nat.div_eq_of_lt hlt, zero_add]
  rw [hland, hshr]
  have hdisj : Nat.land (lo * 2 ^ e) hi = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land, Nat.zero_testBit]
    by_cases hk : k < e
    · have h0 : (lo * 2 ^ e).testBit k = false := by
        rw [← shiftLeft_eq', testBit_shiftLeft']
        have : ¬ e ≤ k := Nat.not_le_of_lt hk
        simp [this]
      simp [h0]
    · have h0 : hi.testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hhi_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h0]
  exact (add_eq_xor_of_land_zero hdisj)

lemma bitZ2_mul_two_pow_mod_p521 {a e b : ℕ} (he : e < 521) (hb : b < 521) :
    bitZ2 ((a * 2 ^ e) % p521Mod) b = bitZ2 (a % p521Mod) ((b + 521 - e) % 521) := by
  have hmod : (a * 2 ^ e) % p521Mod = ((a % p521Mod) * 2 ^ e) % p521Mod := by
    rw [Nat.mul_mod (a % p521Mod), Nat.mod_mod, ← Nat.mul_mod]
  rw [hmod, rotL521_eq_mul_two_pow_mod (Nat.mod_lt a p521Mod_pos) he]
  exact bitZ2_rotL521 (lt_trans (Nat.mod_lt a p521Mod_pos) p521Mod_lt) he hb

/-! ### 3.3 Exact Soundness of `P521Cert.p521OddU`, `p521OddContrib`, & `p521TreeOdd` -/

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
      let res := P521Cert.loopD1 u mask inv2 steps hm D ans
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
  have hdouble : ∀ (X : ℕ) (hX : X < 2 ^ u) (e A : ℕ) (f : ℕ → ZMod 2),
      (∀ m < u, bitZ2 X m = ∑ t ∈ Finset.range A, f ((m + u - (t * 2 ^ (e + 1)) % u) % u)) →
      ∀ m < u, bitZ2 (Nat.xor X (SecpCert.rotMod u mask X (2 ^ e % u))) m =
        ∑ t ∈ Finset.range (2 * A), f ((m + u - (t * 2 ^ e) % u) % u) := by
    intro X hX e A f hX_spec m hm
    have he_lt : 2 ^ e % u < u := Nat.mod_lt _ hu
    rw [bitZ2_xor, hX_spec m hm, bitZ2_rotMod hX he_lt hm, hX_spec _ (Nat.mod_lt _ hu)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * A)) (fun t => t % 2 = 0)]
    congr 1
    · refine Finset.sum_bij (fun t _ => 2 * t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
      · intro t₁ _ t₂ _ h; omega
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
        exact ⟨t / 2, by omega, by omega⟩
      · intro t _; have : t * 2 ^ (e + 1) = (2 * t) * 2 ^ e := by rw [pow_succ]; ring
        rw [this]
    · refine Finset.sum_bij (fun t _ => 2 * t + 1) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
      · intro t₁ _ t₂ _ h; omega
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
        exact ⟨t / 2, by omega, by omega⟩
      · intro t _
        congr 1
        have hmul : (2 * t + 1) * 2 ^ e = t * 2 ^ (e + 1) + 2 ^ e := by rw [pow_succ]; ring
        rw [hmul, Nat.add_mod]
        set B := 2 ^ e % u
        set C := (t * 2 ^ (e + 1)) % u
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
  induction steps with
  | zero =>
      intro i hm D ans _ _ _ hD_lt hD_spec
      simp only [P521Cert.loopD1, Nat.sub_zero, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨hD_lt, hD_spec, fun _ => trivial⟩
  | succ steps ih =>
      intro i hm D ans hst hi hhm hD_lt hD_spec
      unfold P521Cert.loopD1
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
      have hD1_eq : D1 = Nat.xor D (SecpCert.rotMod u mask D (2 ^ (i - 1) % u)) := by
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
        -- Apply hdouble to D = D_c + D_l by linearity of rotMod on bitZ2!
        have he_lt : 2 ^ (i - 1) % u < u := Nat.mod_lt _ hu
        -- Define Dc, Dl implicitly via bitZ2 on D1:
        -- Actually even cleaner: apply the same sum_filter_add_sum_filter_not via hdouble on f := fun x => ...!
        -- Better yet, construct Dc and Dl as ℕ? No, just repeat the linearity of bitZ2_xor + bitZ2_rotMod!
        -- Wait: hdouble works on ANY X! Let's prove the linear version directly on the two sums!
        rw [bitZ2_xor, hD_spec m hm_u, bitZ2_rotMod hD_lt he_lt hm_u, hD_spec _ (Nat.mod_lt _ hu)]
        have hstep_sum : ∀ (A : ℕ) (f : ℕ → ZMod 2),
            (∑ t ∈ Finset.range A, f ((m + u - (t * 2 ^ i) % u) % u)) +
            (∑ t ∈ Finset.range A, f ((((m + u - 2 ^ (i - 1) % u) % u) + u - (t * 2 ^ i) % u) % u)) =
            ∑ t ∈ Finset.range (2 * A), f ((m + u - (t * 2 ^ (i - 1)) % u) % u) := by
          intro A f
          -- Build the Nat X representing the single sum? No, just prove directly in 10 lines!
          -- Wait: we already proved hdouble for ANY X! Construct X := ∑ v ∈ range u, if f v = 1 then 2^v else 0!
          -- Even simpler: repeat the 5-line bijection directly!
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
        rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft, bitZ2_land]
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

private lemma p521OddU_sound_one :
    P521Cert.p521OddU 1 < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (P521Cert.p521OddU 1) b =
      ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * 1) % p521Mod) b := by
  have hval : P521Cert.p521OddU 1 = 0 := rfl
  rw [hval]
  refine ⟨two_pow_pos' 521, fun b hb => ?_⟩
  simp only [bitZ2_zero]
  symm
  have hmod : ∀ x ∈ Finset.range (2 ^ 519), (x * 1) % p521Mod = x := by
    intro x hx
    simp only [Finset.mem_range, mul_one] at hx ⊢
    have hlt : x < p521Mod := by
      rw [p521Mod_eq]
      have h1 := two_pow_521_eq_4_mul
      have h2 := two_pow_519_gt_16384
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
        refine ⟨Nat.xor y (2 ^ c), ?_, by simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hy.1 (pow_le_pow_right₀ (by norm_num) hk)),
              bitZ2_eq_zero_of_lt (pow_lt_pow_right₀ (by norm_num) (by omega)), add_zero]
        · rw [testBit_xor', hyt, Nat.testBit_two_pow_self]; rfl
      · intro x _
        rw [bitZ2_xor]
        have h0 : bitZ2 (2 ^ c) b = 0 := by simp [bitZ2, hcb]
        rw [h0, add_zero]
    rw [hpair, z2_add_self]
  · refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_range] at hx
    exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le hx (pow_le_pow_right₀ (by norm_num) (by omega)))

private lemma p521OddU_strip_formula {u : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u) (hu_lt : u < 16384) :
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
  have hk_lt : k < 4096 := by omega
  have hpow521 : 2 ^ 521 = 4 * 2 ^ 519 := two_pow_521_eq_4_mul
  have hpow519_big : 16384 < 2 ^ 519 := two_pow_519_gt_16384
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
  congr 1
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
    congr 1
    rw [← Nat.cast_sum]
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
    rw [htele]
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
    congr 1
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

private lemma p521OddU_elim {u : ℕ} (hu : u ≠ 1) (P : ℕ → Prop)
    (h : ∀ (p mask omRev k Arev Pc0 Pc loLast vLast Pl0 Pl inv2 hm520 hm519
        Dc520 loOdd bit520c Dc519 bit519c r : ℕ)
      (top res512 resFin : ℕ × ℕ)
      (D0 exIdx exBit bit0 : ℕ),
      p = p521Mod →
      mask = 2 ^ u - 1 →
      omRev = SecpCert.oddMaskRev u →
      k = u / 4 →
      Arev = SecpCert.buildA 13 u mask (p % u) k →
      Pc0 = P521Cert.suffXor14No0 mask Arev →
      Pc = cond (Nat.beq (Nat.land k 1) 1) (Nat.xor Pc0 omRev) Pc0 →
      loLast = (k * p + u - 1) / u →
      vLast = u * loLast - k * p →
      Pl0 = cond (Nat.ble u (Nat.add vLast 1)) 0
        (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub (Nat.sub u 1) vLast)) 1) 1) →
      Pl = Nat.xor Pl0 omRev →
      inv2 = (u + 1) / 2 →
      hm520 = Nat.mod (Nat.shiftLeft 1 520) u →
      hm519 = Nat.mod (Nat.mul hm520 inv2) u →
      Dc520 = Nat.xor Pc (SecpCert.rotMod u mask Pc hm520) →
      loOdd = Nat.land loLast 1 →
      bit520c = Nat.xor (Nat.land Dc520 1) loOdd →
      Dc519 = Nat.xor Dc520 (SecpCert.rotMod u mask Dc520 hm519) →
      bit519c = Nat.xor (Nat.land Dc519 1) loOdd →
      r = u % 4 →
      top = cond (Nat.beq r 1)
        (Nat.lor (Nat.shiftLeft bit520c 1) bit519c, Nat.xor Dc519 Pl)
        (let Dl520 := Nat.xor Pl (SecpCert.rotMod u mask Pl hm520)
         let bit520l := Nat.xor (Nat.land Dl520 1) loOdd
         let Dl519 := Nat.xor (Nat.xor Pl (SecpCert.rotMod u mask Pl hm519)) (SecpCert.rotMod u mask Pl hm520)
         let bit519l := Nat.land Dl519 1
         (Nat.lor (Nat.shiftLeft (Nat.xor bit520c bit520l) 1) (Nat.xor bit519c bit519l), Nat.xor Dc519 Dl519)) →
      res512 = P521Cert.loopD1 u mask inv2 512 hm519 top.2 top.1 →
      resFin = P521Cert.loopD1 u mask inv2 6 (Nat.mod (Nat.shiftLeft 1 7) u) res512.1 res512.2 →
      D0 = Nat.xor resFin.1 (SecpCert.rotMod u mask resFin.1 1) →
      exIdx = Nat.mod (Nat.sub u (Nat.mod p u)) u →
      exBit = Nat.land (Nat.shiftRight Pc exIdx) 1 →
      bit0 = Nat.xor (Nat.xor (Nat.xor (Nat.land D0 1) exBit) loOdd) (Nat.land k 1) →
      P (Nat.lor (Nat.shiftLeft resFin.2 1) bit0)) :
    P (P521Cert.p521OddU u) := by
  unfold P521Cert.p521OddU
  rw [nat_beq_false hu, Bool.cond_false]
  have hk_eq : Nat.shiftRight u 2 = u / 4 := by rw [shiftRight_eq']; rfl
  have hr_eq : Nat.land u 3 = u % 4 := by
    have : (3 : ℕ) = 2 ^ 2 - 1 := by norm_num
    rw [this, land_two_pow_sub_one_eq_mod]; rfl
  have hmask_eq : Nat.sub (Nat.shiftLeft 1 u) 1 = 2 ^ u - 1 := by rw [shiftLeft_eq', one_mul]; rfl
  have hinv2_eq : Nat.shiftRight (Nat.add u 1) 1 = (u + 1) / 2 := by rw [shiftRight_eq']; rfl
  have hL8 : ∀ a b c d e f g, P521Cert.loopD8 a b c d e f g = P521Cert.loopD1 a b c (Nat.mul 8 d) e f g :=
    P521Cert.loopD8_eq_loopD1
  simp -zeta -zetaDelta only [hk_eq, hr_eq, hmask_eq, hinv2_eq, p521_rotMod_eq,
    p521_oddMaskRev_eq, p521_buildA_eq, hL8]
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    p521CertMod_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma p521OddU_bit0_match {u k r p mask Pc Pl resFin1 loLast loOdd vLast D0 exIdx exBit bit0 : ℕ}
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
    (hD0_def : D0 = Nat.xor resFin1 (SecpCert.rotMod u mask resFin1 1))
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

private lemma p521OddU_mid_bits_match {u k r p Pc Pl loLast vLast resFin2 res5122 top1 b' : ℕ}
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

/-- **Exact Soundness of `P521Cert.p521OddU`:** For EVERY odd `1 ≤ u < 16384`,
`p521OddU u` is `< 2^521` and its `b`-th bit equals `∑_{x < 2^519} bitZ2 ((x * u) % p521Mod) b`. -/
theorem p521OddU_sound {u : ℕ} (hu_odd : u % 2 = 1) (hu_lt : u < 16384) :
    P521Cert.p521OddU u < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (P521Cert.p521OddU u) b =
      ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * u) % p521Mod) b := by
  by_cases hu1 : u = 1
  · subst hu1; exact p521OddU_sound_one
  · have hu3 : 3 ≤ u := by omega
    have hu_pos : 0 < u := by omega
    refine p521OddU_elim hu1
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
    have hk_lt : k < 4096 := by rw [hk_def]; omega
    have hpow521 : 2 ^ 521 = 4 * 2 ^ 519 := two_pow_521_eq_4_mul
    have hpow519_big : 16384 < 2 ^ 519 := two_pow_519_gt_16384
    let lo : ℕ → ℕ := fun j => (j * p + u - 1) / u
    let v : ℕ → ℕ := fun j => u * lo j - j * p
    have hlo_k : lo k = loLast := hloLast_def.symm
    have hv_k : v k = vLast := by dsimp only [v]; rw [hlo_k, hvLast_def]
    obtain ⟨hv_lt, hv_mod, hstrip_formula⟩ := p521OddU_strip_formula hu_odd hu3 hu_lt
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
    -- Prove Pc and Pl specs!
    obtain ⟨hPc0_lt, hPc0_0, hPc0_bit⟩ := suffXorNo0_buildA_spec (steps := 14) (fuel := 13)
      (y := u) (p := p) (k := k) hu_pos (by norm_num; omega) (by norm_num; omega)
    have hPc0_eq : Pc0 = Nat.land (cond (Nat.beq (Nat.land (SecpCert.buildA 13 u (2 ^ u - 1) (p % u) k) 1) 1)
        (Nat.xor (SecpCert.suffXorLoop 14 1 (Nat.shiftRight (SecpCert.buildA 13 u (2 ^ u - 1) (p % u) k) 1)) (2 ^ u - 1))
        (SecpCert.suffXorLoop 14 1 (Nat.shiftRight (SecpCert.buildA 13 u (2 ^ u - 1) (p % u) k) 1))) (Nat.xor (2 ^ u - 1) 1) := by
      rw [hPc0_def, hArev_def, hmask_def]
      unfold P521Cert.suffXor14No0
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
        simp [hble, hnot]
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
    -- Bridge Pc and Pl to the strip sums for b ≥ 1!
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
    -- Match the exact top state at i = 519!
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
    -- Prove Dc520 and Dc519 specs!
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
    -- Prove top properties!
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
        congr 1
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
        rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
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
        congr 1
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
        rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hbit519c_0]
      · have hbr : Nat.beq r 1 = false := by rw [hr3]; rfl
        have hMl : (r * 2 ^ 519 - 1) / 2 ^ 519 = 2 := by
          rw [hr3]
          have h1 : 3 * 2 ^ 519 - 1 = (2 ^ 519 - 1) + 2 ^ 519 * 2 := by omega
          rw [h1, Nat.add_mul_div_left _ _ (two_pow_pos' 519), Nat.div_eq_of_lt (by omega), zero_add]
        rw [hMl]
        have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
        simp only [hbr, Bool.cond_false, h2z, mul_zero, zero_add]
        have hdisj : (Nat.shiftLeft (Nat.xor bit520c (Nat.xor (Nat.land (Nat.xor Pl (SecpCert.rotMod u (2 ^ u - 1) Pl hm520)) 1) loOdd)) 1).testBit 0 = false ∨
            (Nat.xor bit519c (Nat.land (Nat.xor (Nat.xor Pl (SecpCert.rotMod u (2 ^ u - 1) Pl hm519)) (SecpCert.rotMod u (2 ^ u - 1) Pl hm520)) 1)).testBit 0 = false := by
          left; simp
        rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, bitZ2_xor bit519c, bitZ2_land, h1_0, mul_one,
          hbit519c_0]
        congr 1
        rw [bitZ2_xor (Nat.xor Pl _), bitZ2_xor Pl, hPl_0, zero_add,
            bitZ2_rotMod hPl_lt (show hm519 < u by rw [hhm519]; exact Nat.mod_lt _ hu_pos) hu_pos,
            bitZ2_rotMod hPl_lt (show hm520 < u by rw [hhm520]; exact Nat.mod_lt _ hu_pos) hu_pos,
            hhm519, hhm520]
        have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
        rw [hIcc2, Finset.sum_pair (by omega)]
        rw [hPl_quot 519 1 (by omega), hPl_quot 519 2 (by omega)]
        simp only [zero_add, one_mul, two_pow_520_eq_2_mul]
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
        congr 1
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
        rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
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
        set bit519_tot := Nat.xor bit519c (Nat.land (Nat.xor (Nat.xor Pl (SecpCert.rotMod u (2 ^ u - 1) Pl hm519)) (SecpCert.rotMod u (2 ^ u - 1) Pl hm520)) 1)
        have hlt_519 : bit519_tot < 2 := by
          refine nat_lt_two_pow_of_bitZ2 (n := 1) fun j hj => ?_
          rw [bitZ2_xor bit519c,
              bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit519c_lt2 hj),
              bitZ2_land]
          have h1 : bitZ2 1 j = 0 := bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two (by norm_num) hj)
          simp [h1]
        have hdisj : (Nat.shiftLeft (Nat.xor bit520c (Nat.xor (Nat.land (Nat.xor Pl (SecpCert.rotMod u (2 ^ u - 1) Pl hm520)) 1) loOdd)) 1).testBit 1 = false ∨
            bit519_tot.testBit 1 = false := by
          right; exact Nat.testBit_lt_two_pow (by omega : bit519_tot < 2 ^ 1)
        rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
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
    -- Trace res512 and resFin!
    obtain ⟨h512_lt, h512_D, h512_ans⟩ :=
      p521_loopD1_spec hu_odd hu3 hPc_lt hPl_lt hPc_0 hPl_0 r 512 519 hm519 top.2 top.1
        (by omega) (le_refl 519) hhm519 htop_D_lt htop_D_spec
    have h512_eq : P521Cert.loopD1 u (2 ^ u - 1) ((u + 1) / 2) 512 hm519 top.2 top.1 = res512 := by
      rw [← hmask_def, ← hinv2_def, ← hres512_def]
    rw [h512_eq] at h512_lt h512_D h512_ans
    have hhm7 : Nat.mod (Nat.shiftLeft 1 7) u = 2 ^ 7 % u := by rw [nat_mod_eq, shiftLeft_eq', one_mul]
    obtain ⟨hfin_lt, hfin_D, hfin_ans⟩ :=
      p521_loopD1_spec hu_odd hu3 hPc_lt hPl_lt hPc_0 hPl_0 r 6 7 (Nat.mod (Nat.shiftLeft 1 7) u) res512.1 res512.2
        (by omega) (by omega) hhm7 h512_lt (by simpa only [show (519 - 512 : ℕ) = 7 by rfl] using h512_D)
    have hfin_eq : P521Cert.loopD1 u (2 ^ u - 1) ((u + 1) / 2) 6 (Nat.mod (Nat.shiftLeft 1 7) u) res512.1 res512.2 = resFin := by
      rw [← hmask_def, ← hinv2_def, ← hresFin_def]
    rw [hfin_eq] at hfin_lt hfin_D hfin_ans
    -- Final bit0 bound and resFin.2 bound:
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
      rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
      have h1 : 1 ≤ b := by omega
      simp only [h1, ↓reduceIte]
      rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le hresFin_ans_lt (pow_le_pow_right₀ (by norm_num) (by omega))),
          bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit0_lt2 (by omega)), add_zero]
    · have hdisj : (Nat.shiftLeft resFin.2 1).testBit b = false ∨ bit0.testBit b = false := by
        cases b with
        | zero => left; simp
        | succ b' => right; exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt_two hbit0_lt2 (by omega))
      rw [bitZ2_lor_of_disjoint hdisj, bitZ2_shiftLeft]
      cases b with
      | zero =>
          simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add]
          rw [hstrip_formula' 0]
          exact p521OddU_bit0_match hu_pos hu3 hu_odd hr_cases hp_eq hmask_def hv_lt hv_k hPc_0 hPl_0
            hPc_bit hPl_bit hfin_lt hfin_D hloOdd_def hD0_def hexIdx_def hexBit_def hbit0_def
      | succ b' =>
          have h1le : 1 ≤ b' + 1 := by omega
          simp only [h1le, ↓reduceIte, Nat.add_sub_cancel]
          rw [bitZ2_eq_zero_of_lt (lt_two_pow_of_lt_two hbit0_lt2 h1le), add_zero]
          by_cases hb519 : b' < 518
          · rw [hstrip_formula' (b' + 1)]
            exact p521OddU_mid_bits_match hr_cases hp_eq hb519 hPc_quot hPl_quot h512_ans hfin_ans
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

private lemma rotAccum_spec {w : ℕ} (hw : w < 2 ^ 521) :
    ∀ (fuel cur e : ℕ), 0 < cur → e + fuel ≤ 521 → cur * 2 ^ fuel ≥ 16384 →
      P521Cert.rotAccum w fuel cur e < 2 ^ 521 ∧
      ∀ b < 521, bitZ2 (P521Cert.rotAccum w fuel cur e) b =
        ∑ j ∈ (Finset.range fuel).filter (fun j => cur * 2 ^ j < 16384),
          bitZ2 w ((b + 521 - (e + j)) % 521)
  | 0, cur, e, _, _, hge => by
      have hcur : 16384 ≤ cur := by simpa using hge
      exact ⟨two_pow_pos' 521, fun b _ => by simp [P521Cert.rotAccum]⟩
  | fuel + 1, cur, e, hcur_pos, he, hge => by
      unfold P521Cert.rotAccum
      by_cases hbig : 16384 ≤ cur
      · have hble : Nat.ble 16384 cur = true := Nat.ble_eq.mpr hbig
        simp only [hble, Bool.cond_true]
        refine ⟨two_pow_pos' 521, fun b _ => ?_⟩
        simp only [bitZ2_zero]
        symm
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have : cur ≤ cur * 2 ^ j := Nat.le_mul_of_pos_right cur (Nat.two_pow_pos j)
        omega
      · have hble : Nat.ble 16384 cur = false := by
          cases h : Nat.ble 16384 cur
          · rfl
          · exact absurd (Nat.ble_eq.mp h) hbig
        simp only [hble, Bool.cond_false]
        have hsh : Nat.shiftLeft cur 1 = cur * 2 := by rw [shiftLeft_eq']; rfl
        have hge' : (cur * 2) * 2 ^ fuel ≥ 16384 := by
          have : cur * 2 * 2 ^ fuel = cur * 2 ^ (fuel + 1) := by rw [pow_succ]; ring
          omega
        obtain ⟨ih_lt, ih_bit⟩ := rotAccum_spec hw fuel (cur * 2) (e + 1) (by omega) (by omega) hge'
        have hrot_lt : P521Cert.rotL521 w e < 2 ^ 521 := rotL521_lt hw (by omega)
        rw [hsh]
        refine ⟨?_, fun b hb => ?_⟩
        · refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (pow_le_pow_right₀ (by norm_num) hk)),
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le ih_lt (pow_le_pow_right₀ (by norm_num) hk)), add_zero]
        · rw [bitZ2_xor, bitZ2_rotL521 hw (by omega) hb, ih_bit b hb]
          have h0_mem : 0 ∈ (Finset.range (fuel + 1)).filter (fun j => cur * 2 ^ j < 16384) := by
            simp only [Finset.mem_filter, Finset.mem_range, pow_zero, mul_one]; omega
          have hsplit : (Finset.range (fuel + 1)).filter (fun j => cur * 2 ^ j < 16384) =
              insert 0 (((Finset.range fuel).filter (fun j => cur * 2 * 2 ^ j < 16384)).image (· + 1)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro ⟨hj, hlt⟩
              cases j with
              | zero => exact Or.inl rfl
              | succ j' =>
                  refine Or.inr ⟨j', ⟨by omega, ?_⟩, rfl⟩
                  have : cur * 2 * 2 ^ j' = cur * 2 ^ (j' + 1) := by rw [pow_succ]; ring
                  omega
            · rintro (rfl | ⟨j', ⟨hj', hlt⟩, rfl⟩)
              · simp; omega
              · refine ⟨by omega, ?_⟩
                have : cur * 2 ^ (j' + 1) = cur * 2 * 2 ^ j' := by rw [pow_succ]; ring
                omega
          rw [hsplit, Finset.sum_insert (by simp),
              Finset.sum_image (fun a _ b _ h => by omega)]
          simp only [add_zero]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by congr 2; omega

private lemma p521OddContrib_sound {u : ℕ} (hu_odd : u % 2 = 1) (hu_lt : u < 16384) :
    P521Cert.p521OddContrib u < 2 ^ 521 ∧
    ∀ b < 521, bitZ2 (P521Cert.p521OddContrib u) b =
      ∑ e ∈ (Finset.range 15).filter (fun e => u * 2 ^ e < 16384),
        ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * (u * 2 ^ e)) % p521Mod) b := by
  obtain ⟨hU_lt, hU_bit⟩ := p521OddU_sound hu_odd hu_lt
  have hge : u * 2 ^ 15 ≥ 16384 := by
    have h15 : (2 : ℕ) ^ 15 = 32768 := by norm_num
    rw [h15]; omega
  obtain ⟨hR_lt, hR_bit⟩ := rotAccum_spec hU_lt 15 u 0 (by omega) (by omega) hge
  refine ⟨hR_lt, fun b hb => ?_⟩
  unfold P521Cert.p521OddContrib
  rw [hR_bit b hb]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at he
  simp only [zero_add]
  rw [hU_bit _ (Nat.mod_lt _ (by omega))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  exact (bitZ2_mul_two_pow_mod_p521 (by omega) hb).symm

private lemma p521TreeOdd_spec : ∀ (d idx b : ℕ), b < 521 →
    bitZ2 (P521Cert.p521TreeOdd d idx) b =
      ∑ j ∈ Finset.range (2 ^ d), bitZ2 (P521Cert.p521OddContrib (2 * (idx + j) + 1)) b
  | 0, idx, b, _ => by simp [P521Cert.p521TreeOdd]
  | d + 1, idx, b, hb => by
      unfold P521Cert.p521TreeOdd
      rw [bitZ2_xor, p521TreeOdd_spec d idx b hb,
          p521TreeOdd_spec d (Nat.add idx (Nat.shiftLeft 1 d)) b hb]
      have hsh : Nat.shiftLeft 1 d = 2 ^ d := by rw [shiftLeft_eq', one_mul]
      rw [hsh]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [nat_add_eq]; congr 3; omega

private def v2 (n : ℕ) : ℕ :=
  if _h : n = 0 ∨ n % 2 = 1 then 0 else v2 (n / 2) + 1
termination_by n
decreasing_by omega

private lemma v2_spec : ∀ n, 0 < n → 2 ^ v2 n ∣ n ∧ (n / 2 ^ v2 n) % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      rw [v2]
      by_cases hodd : n % 2 = 1
      · have hc : n = 0 ∨ n % 2 = 1 := Or.inr hodd
        simp only [hc, ↓reduceDIte, pow_zero, Nat.div_one]
        exact ⟨one_dvd n, hodd⟩
      · have hc : ¬ (n = 0 ∨ n % 2 = 1) := by omega
        simp only [hc, ↓reduceDIte]
        obtain ⟨hdvd, hodd'⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · rw [pow_succ]
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have : n = 2 * (n / 2) := by omega
          conv_lhs => rw [this, hq]
          ring
        · rw [pow_succ, mul_comm _ 2, ← Nat.div_div_eq_div_mul]; exact hodd'

private lemma v2_mul_two_pow {a : ℕ} (ha : a % 2 = 1) : ∀ k, v2 (a * 2 ^ k) = k
  | 0 => by
      rw [pow_zero, mul_one, v2]
      have hc : a = 0 ∨ a % 2 = 1 := Or.inr ha
      simp only [hc, ↓reduceDIte]
  | k + 1 => by
      rw [v2]
      have hne : a * 2 ^ (k + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.two_pow_pos _).ne'
      have hev : (a * 2 ^ (k + 1)) % 2 = 0 := by rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
      have hc : ¬ (a * 2 ^ (k + 1) = 0 ∨ (a * 2 ^ (k + 1)) % 2 = 1) := by omega
      simp only [hc, ↓reduceDIte]
      have hdiv : a * 2 ^ (k + 1) / 2 = a * 2 ^ k := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv, v2_mul_two_pow ha k]

private lemma sum_Ico_two_pow_bij (f : ℕ → ZMod 2) (k : ℕ) :
    (∑ y ∈ Finset.Ico 1 (2 ^ k), f y) =
      ∑ j ∈ Finset.range (2 ^ (k - 1)),
        ∑ e ∈ (Finset.range (k + 1)).filter (fun e => (2 * j + 1) * 2 ^ e < 2 ^ k),
          f ((2 * j + 1) * 2 ^ e) := by
  cases k with
  | zero => simp
  | succ k =>
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun y _ => ⟨(y / 2 ^ v2 y) / 2, v2 y⟩) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_Ico, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hy ⊢
        obtain ⟨hdvd, hodd⟩ := v2_spec y hy.1
        have he_lt : v2 y < k + 2 := by
          by_contra hge
          have h2 : 2 ^ (k + 1) ≤ 2 ^ v2 y := pow_le_pow_right₀ (by norm_num) (by omega)
          have hle : 2 ^ v2 y ≤ y := Nat.le_of_dvd hy.1 hdvd
          omega
        have hy_eq : (2 * ((y / 2 ^ v2 y) / 2) + 1) * 2 ^ v2 y = y := by
          have h1 : 2 * ((y / 2 ^ v2 y) / 2) + 1 = y / 2 ^ v2 y := by omega
          rw [h1, Nat.div_mul_cancel hdvd]
        refine ⟨?_, he_lt, ?_⟩
        · have : y / 2 ^ v2 y ≤ y := Nat.div_le_self y _
          rw [Nat.add_sub_cancel]; rw [pow_succ] at hy; omega
        · rw [hy_eq]; exact hy.2
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_Ico] at hy₁ hy₂
        obtain ⟨hd1, ho1⟩ := v2_spec y₁ hy₁.1
        obtain ⟨hd2, ho2⟩ := v2_spec y₂ hy₂.1
        have hfst : (y₁ / 2 ^ v2 y₁) / 2 = (y₂ / 2 ^ v2 y₂) / 2 := congrArg Sigma.fst heq
        have hsnd : v2 y₁ = v2 y₂ := by have := congrArg Sigma.snd heq; simpa using this
        have hq : y₁ / 2 ^ v2 y₁ = y₂ / 2 ^ v2 y₂ := by omega
        rw [← Nat.div_mul_cancel hd1, ← Nat.div_mul_cancel hd2, hq, hsnd]
      · rintro ⟨j, e⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hmem
        rcases hmem with ⟨hj, _he, hlt⟩
        set y := (2 * j + 1) * 2 ^ e
        have hy_pos : 0 < y := Nat.mul_pos (by omega) (Nat.two_pow_pos e)
        refine ⟨y, Finset.mem_Ico.mpr ⟨hy_pos, hlt⟩, ?_⟩
        have heq_e : v2 y = e := v2_mul_two_pow (by omega) e
        refine Sigma.ext ?_ (heq_of_eq heq_e)
        dsimp only
        rw [heq_e, show y / 2 ^ e = 2 * j + 1 from Nat.mul_div_cancel _ (Nat.two_pow_pos e)]
        omega
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        obtain ⟨hdvd, hodd⟩ := v2_spec y hy.1
        dsimp only
        have h1 : 2 * ((y / 2 ^ v2 y) / 2) + 1 = y / 2 ^ v2 y := by omega
        rw [h1, Nat.div_mul_cancel hdvd]

/-- **Exact Quarter-Face Parity Row for NIST `P-521`:**
On `x < 2^519, y < 2^14`, `faceRow (rectFace 521 519 0 (2^14 - 1)) p521MulBits` equals `P521Cert.p521QuarterVal`. -/
theorem p521_quarter_faceRow_eq (b : Fin 521) :
    faceRow (rectFace 521 519 0 (2 ^ 14 - 1)) p521MulBits b =
      bitZ2 P521Cert.p521QuarterVal b.1 := by
  rw [← P521Cert.p521_quarter_row_cert, p521TreeOdd_spec 13 0 b.1 b.isLt]
  unfold p521MulBits
  rw [faceRow_rectFace_modMulBits (by omega) (two_pow_pos' 521)
      (lt_trans (by norm_num : 2 ^ 14 - 1 < 2 ^ 14) two_pow_521_gt_two_pow_14) (by simp)]
  -- Filter submasks of 2^14 - 1 = range 16384:
  have hfilt : (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ 14 - 1) = y') =
      Finset.range 16384 := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
    have h14 : (2 ^ 14 : ℕ) = 16384 := by norm_num
    have h14_lt : 16384 < 2 ^ 521 := by rw [← h14]; exact two_pow_521_gt_two_pow_14
    rw [h14]
    constructor
    · rintro ⟨_, hmod⟩
      rw [← hmod]; exact Nat.mod_lt _ (by omega)
    · intro hy; exact ⟨lt_trans hy h14_lt, Nat.mod_eq_of_lt hy⟩
  rw [hfilt]
  -- Drop y = 0 (contributes 0) and apply generic 2-adic valuation bijection at k = 14!
  have hdrop0 : (∑ y ∈ Finset.range 16384, ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * (0 + y)) % p521Mod) b.1) =
      ∑ y ∈ Finset.Ico 1 16384, ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * y) % p521Mod) b.1 := by
    have hsp : Finset.range 16384 = insert 0 (Finset.Ico 1 16384) := by
      ext y; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    simp only [add_zero, mul_zero, Nat.zero_mod, bitZ2_zero, Finset.sum_const_zero, zero_add]
  rw [hdrop0]
  have hRHS : (∑ j ∈ Finset.range (2 ^ 13), bitZ2 (P521Cert.p521OddContrib (2 * (0 + j) + 1)) b.1) =
      ∑ j ∈ Finset.range (2 ^ (14 - 1)),
        ∑ e ∈ (Finset.range (14 + 1)).filter (fun e => (2 * j + 1) * 2 ^ e < 2 ^ 14),
          ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * ((2 * j + 1) * 2 ^ e)) % p521Mod) b.1 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range, zero_add] at hj ⊢
    exact (p521OddContrib_sound (by omega) (by norm_num at hj ⊢; omega)).2 b.1 b.isLt
  rw [hRHS, show (16384 : ℕ) = 2 ^ 14 by norm_num]
  exact sum_Ico_two_pow_bij (fun y => ∑ x ∈ Finset.range (2 ^ 519), bitZ2 ((x * y) % p521Mod) b.1) 14

/-! ### 3.4 Rotated 533-Dim Faces for NIST `P-521` -/

private lemma rotMod521_left_right {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + s) % 521 + 521 - s) % 521 = a := by
  by_cases h : a + s < 521
  · rw [Nat.mod_eq_of_lt h, show a + s + 521 - s = a + 521 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (a + s) % 521 = a + s - 521 := by
      have hrew : a + s = (a + s - 521) + 521 := by omega
      conv_lhs => rw [hrew]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + s - 521 + 521 - s = a by omega, Nat.mod_eq_of_lt ha]

private lemma rotMod521_inv_right {a s : ℕ} (ha : a < 521) (hs : s < 521) :
    ((a + 521 - (521 - s) % 521) % 521 + 521 - s) % 521 = a := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (by omega : 521 - s < 521),
        show a + 521 - (521 - s) = a + s by omega]
    exact rotMod521_left_right ha hs

private lemma rotMod521_inv_left {a s : ℕ} (ha : a < 521) (hs : s < 521) :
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

/-- Rotate a 521-bit Boolean vector left by `s` bit positions (`(rotBits521 s v)_i = v_{(i - s) mod 521}`). -/
def rotBits521 (s : Fin 521) (v : Fin 521 → Bool) : Fin 521 → Bool :=
  fun i => v ⟨(i.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩

private lemma bitsToNat_rotBits521 (s : Fin 521) (v : Fin 521 → Bool) :
    bitsToNat (rotBits521 s v) = P521Cert.rotL521 (bitsToNat v) s.1 := by
  apply nat_eq_of_bitZ2_eq
  intro k
  by_cases hk : k < 521
  · rw [bitZ2_rotL521 (bitsToNat_lt v) s.isLt hk]
    simp only [bitZ2, testBit_bitsToNat, hk, ↓reduceDIte, Nat.mod_lt _ (by omega : 0 < 521), rotBits521]
  · rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le (bitsToNat_lt _) (pow_le_pow_right₀ (by norm_num) (by omega))),
        bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotL521_lt (bitsToNat_lt v) s.isLt) (pow_le_pow_right₀ (by norm_num) (by omega)))]

/-- The `s`-th rotated 533-dim coordinate face for NIST `P-521` (`s ∈ Fin 521`). -/
def p521RotFace (s : Fin 521) : CoordFace (521 + 521) where
  base := fun _ => false
  free :=
    (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).image (Fin.castAdd 521) ∪
    (Finset.univ.filter fun j : Fin 521 => j.1 < 14).image (Fin.natAdd 521)

private lemma p521RotFace_dim (s : Fin 521) : (p521RotFace s).dim = 533 := by
  unfold CoordFace.dim p521RotFace
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).image (Fin.castAdd 521))
      ((Finset.univ.filter fun j : Fin 521 => j.1 < 14).image (Fin.natAdd 521)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk1 with ⟨i, _, rfl⟩
    rcases hk2 with ⟨j, _, h⟩
    have := congrArg Fin.val h; simp at this; omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective 521 521),
      Finset.card_image_of_injective _ (Fin.natAdd_injective 521 521)]
  have hcard1 : (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).card = 519 := by
    have hbij : (Finset.univ.filter fun i : Fin 521 => (i.1 + 521 - s.1) % 521 < 519).card = (Finset.range 519).card := by
      refine Finset.card_bij (fun i _ => (i.1 + 521 - s.1) % 521) ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; exact hi
      · intro i₁ _ i₂ _ h
        ext
        have hi1 := i₁.isLt; have hi2 := i₂.isLt; have hs := s.isLt
        by_cases h1 : s.1 ≤ i₁.1 <;> by_cases h2 : s.1 ≤ i₂.1
        · rw [show i₁.1 + 521 - s.1 = (i₁.1 - s.1) + 521 by omega,
              show i₂.1 + 521 - s.1 = (i₂.1 - s.1) + 521 by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [show i₁.1 + 521 - s.1 = (i₁.1 - s.1) + 521 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [show i₂.1 + 521 - s.1 = (i₂.1 - s.1) + 521 by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
          omega
      · intro k hk; simp only [Finset.mem_range] at hk
        have hinv := rotMod521_left_right (by omega : k < 521) s.isLt
        refine ⟨⟨(k + s.1) % 521, Nat.mod_lt _ (by omega)⟩, by simp [hinv, hk], hinv⟩
    rw [hbij, Finset.card_range]
  have hcard2 : (Finset.univ.filter fun j : Fin 521 => j.1 < 14).card = 14 := by
    have hbij : (Finset.univ.filter fun j : Fin 521 => j.1 < 14).card = (Finset.range 14).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; simp at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard1, hcard2]

private lemma p521RotFace_valid (s : Fin 521) (z : Fin (521 + 521) → Bool)
    (hz : z ∈ facePoints (p521RotFace s)) : ValidP521Pair z := by
  simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, p521RotFace,
    Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz
  constructor
  · -- xVal z < p521Mod = 2^521 - 1 because coordinate i0 = (519 + s) % 521 is fixed to false!
    set i0 : Fin 521 := ⟨(519 + s.1) % 521, Nat.mod_lt _ (by omega)⟩
    have hi0_inv : (i0.1 + 521 - s.1) % 521 = 519 := rotMod521_left_right (by omega) s.isLt
    have hfalse : z (Fin.castAdd 521 i0) = false := by
      apply hz (Fin.castAdd 521 i0)
      refine ⟨fun i hi heq => ?_, fun j _ heq => ?_⟩
      · have : i = i0 := Fin.castAdd_injective 521 521 heq
        subst this; omega
      · have := congrArg Fin.val heq; simp at this; omega
    have hx_lt : xVal z < 2 ^ 521 := bitsToNat_lt _
    have hx_ne : xVal z ≠ 2 ^ 521 - 1 := by
      intro heq
      have htb := congrArg (fun n => n.testBit i0.1) heq
      rw [xVal, testBit_bitsToNat, Nat.testBit_two_pow_sub_one] at htb
      simp only [i0.isLt, ↓reduceDIte, decide_true] at htb
      exact absurd (htb.symm.trans hfalse) (by decide)
    rw [p521Mod_eq]; omega
  · -- yVal z < 2^14 < p521Mod!
    have hy_lt : yVal z < 2 ^ 14 := by
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [yVal, testBit_bitsToNat]
      by_cases hk521 : k < 521
      · simp only [hk521, ↓reduceDIte]
        apply hz (Fin.natAdd 521 ⟨k, hk521⟩)
        refine ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega,
                fun j hj heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      · simp [hk521]
    rw [p521Mod_eq]
    have h1 := two_pow_521_eq_4_mul
    have h2 := two_pow_519_gt_16384
    have h14 : (2 : ℕ) ^ 14 = 16384 := by norm_num
    omega

private lemma p521RotFace_faceRow (s : Fin 521) (b : Fin 521) :
    faceRow (p521RotFace s) p521MulBits b =
      bitZ2 (P521Cert.rotL521 P521Cert.p521QuarterVal s.1) b.1 := by
  have hQ_lt : P521Cert.p521QuarterVal < 2 ^ 521 := by
    rw [two_pow_521_split]; unfold P521Cert.p521QuarterVal; norm_num
  rw [bitZ2_rotL521 hQ_lt s.isLt b.isLt,
      ← p521_quarter_faceRow_eq ⟨(b.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩]
  unfold faceRow faceSum
  refine Finset.sum_bij (fun z _ => pairBits (rotBits521 ⟨(521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩ (leftHalf z)) (rightHalf z))
    ?_ ?_ ?_ ?_
  · intro z hz
    simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, p521RotFace,
      rectFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz ⊢
    intro k ⟨hk1, hk2⟩
    revert hk1 hk2
    refine Fin.addCases ?_ ?_ k
    · intro i hk1 _
      have hi519 : ¬ i.1 < 519 := fun h => hk1 i h rfl
      simp only [pairBits, Fin.append_left, rotBits521, leftHalf]
      set idx : Fin 521 := ⟨(i.1 + 521 - (521 - s.1) % 521) % 521, Nat.mod_lt _ (by omega)⟩
      have hidx_inv : (idx.1 + 521 - s.1) % 521 = i.1 := rotMod521_inv_right i.isLt s.isLt
      apply hz (Fin.castAdd 521 idx)
      refine ⟨fun i' hi' heq => ?_, fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
      have : i' = idx := Fin.castAdd_injective 521 521 heq
      subst this; rw [hidx_inv] at hi'; exact hi519 hi'
    · intro j _ hk2
      have hj14 : ¬ j.1 < 14 := by
        intro hlt
        apply hk2 j _ rfl
        have htb : (2 ^ 14 - 1 : ℕ).testBit j.1 = true := by
          rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
        exact htb
      simp only [pairBits, Fin.append_right, rightHalf, natToBits, Nat.zero_testBit]
      apply hz (Fin.natAdd 521 j)
      refine ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega,
              fun j' hj' heq => by
                have : j' = j := Fin.natAdd_injective 521 521 heq
                subst this; exact hj14 hj'⟩
  · intro z₁ _ z₂ _ heq
    have hL : rotBits521 ⟨(521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩ (leftHalf z₁) =
        rotBits521 ⟨(521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩ (leftHalf z₂) := by
      have := congrArg leftHalf heq; simpa using this
    have hR : rightHalf z₁ = rightHalf z₂ := by
      have := congrArg rightHalf heq; simpa using this
    have hL' : leftHalf z₁ = leftHalf z₂ := by
      funext i
      set j : Fin 521 := ⟨(i.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩
      have hj_eq : (j.1 + 521 - (521 - s.1) % 521) % 521 = i.1 := rotMod521_inv_left i.isLt s.isLt
      have := congrFun hL j
      simp only [rotBits521] at this
      have hfin : (⟨(j.1 + 521 - (521 - s.1) % 521) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = i :=
        Fin.ext hj_eq
      rwa [hfin] at this
    rw [← pairBits_leftHalf_rightHalf z₁, ← pairBits_leftHalf_rightHalf z₂, hL', hR]
  · intro z hz
    refine ⟨pairBits (rotBits521 s (leftHalf z)) (rightHalf z), ?_, ?_⟩
    · simp only [facePoints, Finset.mem_filter, Finset.mem_univ, true_and, p521RotFace,
        rectFace, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hz ⊢
      intro k ⟨hk1, hk2⟩
      revert hk1 hk2
      refine Fin.addCases ?_ ?_ k
      · intro i hk1 _
        have hi_not : ¬ (i.1 + 521 - s.1) % 521 < 519 := fun h => hk1 i h rfl
        simp only [pairBits, Fin.append_left, rotBits521, leftHalf]
        set idx : Fin 521 := ⟨(i.1 + 521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩
        have h := hz (Fin.castAdd 521 idx)
          ⟨fun i' hi' heq => by
              have : i' = idx := Fin.castAdd_injective 521 521 heq
              subst this; exact hi_not hi',
           fun j _ heq => by have := congrArg Fin.val heq; simp at this; omega⟩
        simpa [pairBits, Fin.append_left] using h
      · intro j _ hk2
        have hj_not : ¬ j.1 < 14 := fun h => hk2 j h rfl
        simp only [pairBits, Fin.append_right, rightHalf]
        have h := hz (Fin.natAdd 521 j)
          ⟨fun i _ heq => by have := congrArg Fin.val heq; simp at this; omega,
           fun j' hj' heq => by
              have : j' = j := Fin.natAdd_injective 521 521 heq
              subst this
              simp only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj'
              exact hj_not hj'⟩
        rw [pairBits, Fin.append_right] at h
        simpa [natToBits, Nat.zero_testBit] using h
    · rw [← pairBits_leftHalf_rightHalf z]
      congr 1
      · funext i
        simp only [leftHalf_pairBits, rotBits521]
        exact congrArg (leftHalf z) (Fin.ext (rotMod521_inv_right i.isLt s.isLt))
      · simp
  · intro z hz
    have hv : ValidP521Pair z := p521RotFace_valid s z hz
    -- Let w := rotBits521 (521 - s) (leftHalf z). Then rotBits521 s w = leftHalf z, so xVal z = (bitsToNat w * 2^s) % p521Mod!
    set w := rotBits521 ⟨(521 - s.1) % 521, Nat.mod_lt _ (by omega)⟩ (leftHalf z)
    have hrot_back : rotBits521 s w = leftHalf z := by
      funext i
      simp only [rotBits521, w]
      exact congrArg (leftHalf z) (Fin.ext (rotMod521_inv_left i.isLt s.isLt))
    have hw_lt : bitsToNat w < p521Mod := by
      have hlt2 := bitsToNat_lt w
      have hne : bitsToNat w ≠ 2 ^ 521 - 1 := by
        intro heq
        have h1 : xVal z = P521Cert.rotL521 (bitsToNat w) s.1 := by
          rw [xVal, ← hrot_back, bitsToNat_rotBits521]
        rw [heq] at h1
        have hones : P521Cert.rotL521 (2 ^ 521 - 1) s.1 = 2 ^ 521 - 1 := by
          apply nat_eq_of_bitZ2_eq; intro k
          by_cases hk : k < 521
          · rw [bitZ2_rotL521 (by have := two_pow_pos' 521; omega) s.isLt hk,
                bitZ2_two_pow_sub_one, bitZ2_two_pow_sub_one]
            simp [hk, Nat.mod_lt _ (by omega : 0 < 521)]
          · rw [bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotL521_lt (by have := two_pow_pos' 521; omega) s.isLt)
                  (pow_le_pow_right₀ (by norm_num) (by omega))),
                bitZ2_two_pow_sub_one]
            simp [hk]
        rw [hones, ← p521Mod_eq] at h1
        exact absurd h1 (ne_of_lt hv.1)
      rw [p521Mod_eq]; omega
    have hx_eq : xVal z = (bitsToNat w * 2 ^ s.1) % p521Mod := by
      rw [rotL521_eq_mul_two_pow_mod hw_lt s.isLt, ← bitsToNat_rotBits521, hrot_back]; rfl
    have hprod : (xVal z * yVal z) % p521Mod = ((bitsToNat w * yVal z) * 2 ^ s.1) % p521Mod := by
      rw [hx_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, show bitsToNat w * 2 ^ s.1 * yVal z = bitsToNat w * yVal z * 2 ^ s.1 by ring]
    simp only [p521MulBits, modMulBits, natToBits, xVal, yVal, leftHalf_pairBits, rightHalf_pairBits]
    change bitZ2 ((xVal z * yVal z) % p521Mod) b.1 = bitZ2 ((bitsToNat w * yVal z) % p521Mod) ((b.1 + 521 - s.1) % 521)
    rw [hprod]
    exact bitZ2_mul_two_pow_mod_p521 s.isLt b.isLt

/-! ### 3.5 Coprimality of `1 ≤ y < 32768` to `2^521 - 1` & 534-Dim Half-Face All-Ones Row -/

private lemma checkNoSmallFactor521_spec :
    ∀ k : ℕ, P521Cert.checkNoSmallFactor521 k = true →
      ∀ m, 1 ≤ m → m ≤ k → p521Mod % (1042 * m + 1) ≠ 0
  | 0, _, _, hm1, hm0 => by omega
  | k + 1, h, m, hm1, hmk => by
      unfold P521Cert.checkNoSmallFactor521 at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      by_cases hmeq : m = k + 1
      · subst hmeq
        rw [← p521CertMod_eq]
        exact nat_beq_false_mp h.1
      · exact checkNoSmallFactor521_spec k h.2 m hm1 (by omega)

/-- **Elementary Order-Argument Coprimality Certificate:**
Every `1 ≤ y < 32768` is coprime to `2^521 - 1` (since `521` is prime, any prime divisor `q ∣ 2^521 - 1`
satisfies `1042 ∣ q - 1`, and `P521Cert.p521_no_small_factor_cert` rules out all `31` candidates `< 32768`). -/
theorem p521_coprime_of_lt_32768 {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y < 32768) :
    Nat.Coprime y p521Mod := by
  by_contra hnc
  have hgcd_ne : Nat.gcd y p521Mod ≠ 1 := hnc
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hgcd_ne
  have hq_y : q ∣ y := dvd_trans hq_dvd (Nat.gcd_dvd_left y p521Mod)
  have hq_p : q ∣ p521Mod := dvd_trans hq_dvd (Nat.gcd_dvd_right y p521Mod)
  have hq_le : q ≤ y := Nat.le_of_dvd (by omega) hq_y
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2
    have := Nat.mod_eq_zero_of_dvd hq_p
    have := p521Mod_odd; omega
  have hq_odd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · have h2d : 2 ∣ q := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hq_prime).mp h2d with h | h
      · omega
      · exact absurd h.symm hq_ne2
    · exact h1
  have : Fact q.Prime := ⟨hq_prime⟩
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hq2 := hq_prime.two_le
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h2_pow : (2 : ZMod q) ^ 521 = 1 := by
    have h0 : ((p521Mod : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff p521Mod q).mpr hq_p
    have hadd : p521Mod + 1 = 2 ^ 521 := by rw [p521Mod_eq]; have := two_pow_pos' 521; omega
    have hz := congrArg (fun n : ℕ => (n : ZMod q)) hadd
    simp only [Nat.cast_add, h0, zero_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hz
    exact hz.symm
  have hord_dvd : orderOf (2 : ZMod q) ∣ 521 := orderOf_dvd_of_pow_eq_one h2_pow
  have h521_prime : Nat.Prime 521 := by norm_num
  have hord_eq : orderOf (2 : ZMod q) = 521 := by
    rcases (Nat.dvd_prime h521_prime).mp hord_dvd with h1 | h521
    · exfalso
      have h21 : (2 : ZMod q) = 1 := by simpa [h1] using pow_orderOf_eq_one (2 : ZMod q)
      have h10 : ((1 : ℕ) : ZMod q) = 0 := by
        have := congrArg (fun x : ZMod q => x - 1) h21
        simp [show (2 : ZMod q) - 1 = 1 by ring] at this
      have hd1 : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h10
      have := hq_prime.two_le
      have := Nat.le_of_dvd (by omega) hd1
      omega
    · exact h521
  have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  have h521_dvd : 521 ∣ q - 1 := by
    rw [← hord_eq]; exact orderOf_dvd_of_pow_eq_one hflt
  have h2_dvd : 2 ∣ q - 1 := by omega
  have h1042_dvd : 1042 ∣ q - 1 := by
    have hcop : Nat.Coprime 2 521 := by norm_num
    simpa using hcop.mul_dvd_of_dvd_of_dvd h2_dvd h521_dvd
  obtain ⟨m, hm⟩ := h1042_dvd
  have hq3 : 3 ≤ q := by have := hq_prime.two_le; omega
  have hm1 : 1 ≤ m := by omega
  have hm31 : m ≤ 31 := by omega
  have hq_eq : q = 1042 * m + 1 := by omega
  have hmod0 : p521Mod % (1042 * m + 1) = 0 := by
    rw [← hq_eq]; exact Nat.mod_eq_zero_of_dvd hq_p
  exact checkNoSmallFactor521_spec 31 P521Cert.p521_no_small_factor_cert m hm1 hm31 hmod0

/-- **`±`-Pairing Symmetry on Half-Range `[0, 2^520)`:**
For any `y` coprime to `2^521 - 1`, ALL 521 bit-parities of `∑_{x < 2^520} (x * y) mod (2^521 - 1)` are equal! -/
theorem mersenne_half_all_bits_eq {y : ℕ} (hcop : Nat.Coprime y p521Mod) :
    ∀ b < 521,
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) b) =
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) 0) := by
  -- Prove step: bit (b + 1) = bit b for every b < 520!
  have hstep : ∀ b < 520,
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) (b + 1)) =
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) b) := by
    intro b hb
    have hdrop : ∀ k, (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * y) % p521Mod) k) =
        ∑ x ∈ Finset.Ico 1 (2 ^ 520), bitZ2 ((x * y) % p521Mod) k := by
      intro k
      have hsp : Finset.range (2 ^ 520) = insert 0 (Finset.Ico 1 (2 ^ 520)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := two_pow_pos' 520; omega
      rw [hsp, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      simp only [zero_mul, Nat.zero_mod, bitZ2_zero, zero_add]
    rw [hdrop (b + 1), hdrop b]
    -- Bijection f : Ico 1 (2^520) → Ico 1 (2^520), f(x) = if x < 2^519 then 2*x else p521Mod - 2*x!
    let f : ℕ → ℕ := fun x => if x < 2 ^ 519 then 2 * x else p521Mod - 2 * x
    have h2_520 : 2 ^ 520 = 2 * 2 ^ 519 := two_pow_520_eq_2_mul
    have hp_520 : p521Mod = 2 * 2 ^ 520 - 1 := by
      rw [p521Mod_eq, two_pow_521_eq_2_mul]
    have hbij : (∑ x ∈ Finset.Ico 1 (2 ^ 520), bitZ2 ((x * y) % p521Mod) (b + 1)) =
        ∑ x ∈ Finset.Ico 1 (2 ^ 520), bitZ2 ((f x * y) % p521Mod) (b + 1) := by
      symm
      refine Finset.sum_bij (fun x _ => f x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ico, f] at hx ⊢
        split_ifs with hlt <;> omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_Ico, f] at hx₁ hx₂ heq
        split_ifs at heq with h1 h2
        · omega
        · have hodd := p521Mod_odd; omega
        · have hodd := p521Mod_odd; omega
        · omega
      · intro u hu
        simp only [Finset.mem_Ico] at hu
        rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
        · refine ⟨u / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          simp only [f, show u / 2 < 2 ^ 519 by omega, ↓reduceIte]; omega
        · refine ⟨(p521Mod - u) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have hodd := p521Mod_odd
          have hge : ¬ (p521Mod - u) / 2 < 2 ^ 519 := by omega
          simp only [f, hge, ↓reduceIte]; omega
      · intro _ _; rfl
    rw [hbij]
    have hterm : ∀ x ∈ Finset.Ico 1 (2 ^ 520),
        bitZ2 ((f x * y) % p521Mod) (b + 1) =
          bitZ2 ((x * y) % p521Mod) b + if x < 2 ^ 519 then 0 else 1 := by
      intro x hx
      simp only [Finset.mem_Ico] at hx
      have hrot1 : bitZ2 (((2 * x) * y) % p521Mod) (b + 1) = bitZ2 ((x * y) % p521Mod) b := by
        have hre : (2 * x) * y = (x * y) * 2 ^ 1 := by ring
        rw [hre, bitZ2_mul_two_pow_mod_p521 (by omega) (by omega)]
        rw [show (b + 1 + 521 - 1) % 521 = b by
          rw [show b + 1 + 521 - 1 = b + 521 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      by_cases hlt : x < 2 ^ 519
      · simp only [f, hlt, ↓reduceIte, add_zero]; exact hrot1
      · simp only [f, hlt, ↓reduceIte]
        -- Show ((p521Mod - 2*x) * y) % p521Mod = p521Mod - ((2*x) * y) % p521Mod!
        have hnz : ((2 * x) * y) % p521Mod ≠ 0 := by
          intro h0
          have hdvd : p521Mod ∣ (2 * x) * y := Nat.dvd_of_mod_eq_zero h0
          have hdvd2x : p521Mod ∣ 2 * x := hcop.symm.dvd_of_dvd_mul_right hdvd
          have hpos : 0 < 2 * x := by omega
          have hle := Nat.le_of_dvd hpos hdvd2x
          omega
        have hcompl : ((p521Mod - 2 * x) * y) % p521Mod = p521Mod - ((2 * x) * y) % p521Mod := by
          have hlt2x : 2 * x < p521Mod := by omega
          set r := ((2 * x) * y) % p521Mod
          have hr_lt : r < p521Mod := Nat.mod_lt _ p521Mod_pos
          have hr_pos : 0 < r := Nat.pos_of_ne_zero hnz
          have hsum : (p521Mod - 2 * x) * y + (2 * x) * y = p521Mod * y := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hlt2x)]
          have hmod_sum : (((p521Mod - 2 * x) * y) % p521Mod + r) % p521Mod = 0 := by
            rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
          set a := ((p521Mod - 2 * x) * y) % p521Mod
          have ha_lt : a < p521Mod := Nat.mod_lt _ p521Mod_pos
          have ha_pos : 0 < a := by
            by_contra h0; have ha0 : a = 0 := by omega
            rw [ha0, zero_add, Nat.mod_eq_of_lt hr_lt] at hmod_sum; omega
          have hdvd_ar : p521Mod ∣ a + r := Nat.dvd_of_mod_eq_zero hmod_sum
          obtain ⟨q, hq⟩ := hdvd_ar
          have hq1 : q = 1 := by
            have hq_pos : 0 < q := by
              cases q with
              | zero => simp at hq; omega
              | succ _ => omega
            have hq_lt2 : q < 2 := by
              by_contra hge
              have : 2 * p521Mod ≤ p521Mod * q := by
                rw [mul_comm p521Mod q]; exact Nat.mul_le_mul_right p521Mod (by omega)
              omega
            omega
          rw [hq1, mul_one] at hq
          omega
        rw [hcompl]
        -- Bit (b + 1) of (2^521 - 1 - r) equals 1 + bit (b + 1) of r!
        set r := ((2 * x) * y) % p521Mod
        have hr_lt : r < 2 ^ 521 := lt_trans (Nat.mod_lt _ p521Mod_pos) p521Mod_lt
        have hxor : p521Mod - r = Nat.xor (2 ^ 521 - 1) r := by
          rw [p521Mod_eq]
          have hadd : Nat.xor (2 ^ 521 - 1) r + r = 2 ^ 521 - 1 := by
            have hdisj : Nat.land (Nat.xor (2 ^ 521 - 1) r) r = 0 := by
              apply Nat.eq_of_testBit_eq; intro k
              rw [testBit_land, testBit_xor', Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
              by_cases hk : k < 521
              · simp [hk]
              · have h0 : r.testBit k = false :=
                  Nat.testBit_lt_two_pow (lt_of_lt_of_le hr_lt (pow_le_pow_right₀ (by norm_num) (by omega)))
                simp [h0]
            rw [add_eq_xor_of_land_zero hdisj, nat_xor_assoc, nat_xor_self, nat_xor_zero]
          omega
        rw [hxor, bitZ2_xor, bitZ2_two_pow_sub_one]
        simp only [show b + 1 < 521 by omega, ↓reduceIte, hrot1, add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hcount0 : (∑ x ∈ Finset.Ico 1 (2 ^ 520), if x < 2 ^ 519 then (0 : ZMod 2) else 1) = 0 := by
      rw [← Finset.sum_filter_not_add_sum_filter (Finset.Ico 1 (2 ^ 520)) (fun x => x < 2 ^ 519)]
      have h0 : ∑ x ∈ (Finset.Ico 1 (2 ^ 520)).filter (fun x => x < 2 ^ 519),
          (if x < 2 ^ 519 then (0 : ZMod 2) else 1) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp only [(Finset.mem_filter.mp hx).2, ↓reduceIte]
      rw [h0, add_zero]
      have hset : (Finset.Ico 1 (2 ^ 520)).filter (fun x => ¬ x < 2 ^ 519) = Finset.Ico (2 ^ 519) (2 ^ 520) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; have := two_pow_pos' 519; omega
      rw [hset]
      have h1 : ∀ x ∈ Finset.Ico (2 ^ 519) (2 ^ 520), (if x < 2 ^ 519 then (0 : ZMod 2) else 1) = (1 : ZMod 2) := by
        intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Nat.not_lt_of_ge hx.1, ↓reduceIte]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
          show 2 ^ 520 - 2 ^ 519 = 2 ^ 519 by omega, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 (by omega)
    rw [hcount0, add_zero]
  intro b hb
  induction b with
  | zero => rfl
  | succ b ih => rw [hstep b (by omega), ih (by omega)]

private lemma p521HalfTree_spec : ∀ (d lo : ℕ),
    ((P521Cert.p521HalfTree d lo : ℕ) : ZMod 2) =
      ∑ j ∈ Finset.range (2 ^ d), ((P521Cert.p521HalfBit0 (lo + j) : ℕ) : ZMod 2)
  | 0, lo => by simp [P521Cert.p521HalfTree]
  | d + 1, lo => by
      unfold P521Cert.p521HalfTree
      rw [natCast_z2_eq_bit0, bitZ2_xor, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0,
          p521HalfTree_spec d lo, p521HalfTree_spec d (Nat.add lo (Nat.shiftLeft 1 d))]
      have hsh : Nat.shiftLeft 1 d = 2 ^ d := by rw [shiftLeft_eq', one_mul]
      rw [hsh, show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [pow_succ]; ring, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [nat_add_eq]; congr 2; omega

/-- **534-Dim Half-Face All-Ones Theorem (`p521_half_faceRow_eq_ones`):**
On the 534-dim face `x < 2^520, 2^14 ≤ y < 2^15`, EVERY output bit parity equals `1` in `ZMod 2`. -/
theorem p521_half_faceRow_eq_ones (b : Fin 521) :
    faceRow (rectFace 521 520 (2 ^ 14) (2 ^ 14 - 1)) p521MulBits b = 1 := by
  unfold p521MulBits
  rw [faceRow_rectFace_modMulBits (by omega) two_pow_521_gt_two_pow_14
      (lt_trans (by norm_num : 2 ^ 14 - 1 < 2 ^ 14) two_pow_521_gt_two_pow_14) (by decide)]
  have hfilt : (Finset.range (2 ^ 521)).filter (fun y' => Nat.land y' (2 ^ 14 - 1) = y') =
      Finset.range (2 ^ 14) := by
    ext y'
    simp only [Finset.mem_filter, Finset.mem_range, land_two_pow_sub_one_eq_mod]
    have h14_lt : 2 ^ 14 < 2 ^ 521 := two_pow_521_gt_two_pow_14
    constructor
    · rintro ⟨_, hmod⟩; rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 14)
    · intro hy; exact ⟨lt_trans hy h14_lt, Nat.mod_eq_of_lt hy⟩
  rw [hfilt]
  have hterm : ∀ j ∈ Finset.range (2 ^ 14),
      (∑ x ∈ Finset.range (2 ^ 520), bitZ2 ((x * (2 ^ 14 + j)) % p521Mod) b.1) =
        ((P521Cert.p521HalfBit0 (16384 + j) : ℕ) : ZMod 2) := by
    intro j hj
    simp only [Finset.mem_range] at hj
    have h14 : (2 ^ 14 : ℕ) = 16384 := by norm_num
    rw [h14]
    have hcop : Nat.Coprime (16384 + j) p521Mod :=
      p521_coprime_of_lt_32768 (by omega) (by omega)
    rw [mersenne_half_all_bits_eq hcop b.1 b.isLt, bit0_mod_odd_sum p521Mod_odd (by omega)]
    unfold P521Cert.p521HalfBit0
    rw [p521_fsRaw_eq]
    have hsh : Nat.shiftLeft 1 520 = 2 ^ 520 := by rw [shiftLeft_eq', one_mul]
    rw [hsh, p521CertMod_eq]
    have hmod_lt : (16384 + j) % p521Mod < 2 ^ (64 / 2) := by
      have h1 : (16384 + j) % p521Mod ≤ 16384 + j := Nat.mod_le _ _
      norm_num at hj ⊢; omega
    have hfs := fsRaw_sound 64 (2 ^ 520) p521Mod (16384 + j) 0 0 p521Mod_pos (by omega) hmod_lt
    change ((floorSum (2 ^ 520) p521Mod (16384 + j) 0 : ℕ) : ZMod 2) =
      ((SecpCert.fsRaw 64 (2 ^ 520) p521Mod (16384 + j) 0 0 : ℕ) : ZMod 2)
    rw [hfs, Nat.cast_zero, zero_add]
  rw [Finset.sum_congr rfl hterm, ← p521HalfTree_spec 14 16384, P521Cert.p521_half_bit0_cert]
  rfl

/-! ### 3.6 Full 521-Bit Row Span & Flagship `P-521` Lower Bounds (`MC ≥ 1,052`) -/

private lemma combineRot521Loop_spec (row mask : ℕ) (hrow : row < 2 ^ 521) :
    ∀ (k acc b : ℕ), k ≤ 521 → b < 521 →
      bitZ2 (P521Cert.combineRot521Loop row mask k acc) b =
        bitZ2 acc b + ∑ i ∈ Finset.range k, bitZ2 mask i * bitZ2 (P521Cert.rotL521 row i) b
  | 0, acc, b, _, _ => by simp [P521Cert.combineRot521Loop]
  | k + 1, acc, b, hk, hb => by
      unfold P521Cert.combineRot521Loop
      rw [combineRot521Loop_spec row mask hrow k _ b (by omega) hb, Finset.sum_range_succ]
      have hland : Nat.land (Nat.shiftRight mask k) 1 = (mask / 2 ^ k) % 2 := by
        rw [land_one_is_mod, shiftRight_eq']
      have hbit_k : bitZ2 mask k = (((mask / 2 ^ k) % 2 : ℕ) : ZMod 2) := by
        rw [bitZ2_eq_div, ZMod.natCast_mod]
      rcases Nat.mod_two_eq_zero_or_one (mask / 2 ^ k) with h0 | h1
      · have hbe : Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1 = false := by rw [hland, h0]; rfl
        simp only [hbe, Bool.cond_false, hbit_k, h0, Nat.cast_zero, zero_mul, add_zero]
      · have hbe : Nat.beq (Nat.land (Nat.shiftRight mask k) 1) 1 = true := by rw [hland, h1]; rfl
        simp only [hbe, Bool.cond_true, hbit_k, h1, Nat.cast_one, one_mul, bitZ2_xor]
        ring

/-- The 522 canonical faces for NIST `P-521`: 521 rotated 533-dim faces + 1 half 534-dim face. -/
def p521Faces : Fin 522 → CoordFace (521 + 521) := fun a =>
  if h : a.1 < 521 then p521RotFace ⟨a.1, h⟩
  else rectFace 521 520 (2 ^ 14) (2 ^ 14 - 1)

private lemma p521Faces_dim (a : Fin 522) : 533 ≤ (p521Faces a).dim := by
  unfold p521Faces
  split_ifs with h
  · rw [p521RotFace_dim]
  · rw [rectFace_dim (by omega)]
    have hcard : (Finset.univ.filter fun j : Fin 521 => (2 ^ 14 - 1).testBit j.1 = true).card = 14 := by
      have hbij : (Finset.univ.filter fun j : Fin 521 => (2 ^ 14 - 1).testBit j.1 = true).card =
          (Finset.range 14).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.testBit_two_pow_sub_one, decide_eq_true_eq, Finset.mem_range] at hj ⊢; exact hj
        · intro j₁ _ j₂ _ heq; exact Fin.ext heq
        · intro k hk; simp only [Finset.mem_range] at hk
          have htb : (2 ^ 14 - 1 : ℕ).testBit k = true := by
            rw [Nat.testBit_two_pow_sub_one]; simp [hk]
          exact ⟨⟨k, by omega⟩, by simpa using htb, rfl⟩
      rw [hbij, Finset.card_range]
    omega

private lemma p521Faces_valid (a : Fin 522) (z : Fin (521 + 521) → Bool)
    (hz : z ∈ facePoints (p521Faces a)) : ValidP521Pair z := by
  unfold p521Faces at hz
  split_ifs at hz with h
  · exact p521RotFace_valid ⟨a.1, h⟩ z hz
  · rw [rectFace_mem_iff (by omega) two_pow_521_gt_two_pow_14
        (lt_trans (by norm_num : 2 ^ 14 - 1 < 2 ^ 14) two_pow_521_gt_two_pow_14) (by decide)] at hz
    rcases hz with ⟨hx, y', hy'_lt, hy'_sub, hy_eq⟩
    have hy'_small : y' < 2 ^ 14 := by
      have hmod : y' % 2 ^ 14 = y' := by rw [← land_two_pow_sub_one_eq_mod]; exact hy'_sub
      rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos 14)
    refine ⟨?_, ?_⟩
    · rw [p521Mod_eq]
      have h1 := two_pow_521_eq_2_mul
      have h2 := two_pow_520_eq_2_mul
      have h3 := two_pow_519_gt_16384
      omega
    · rw [hy_eq, p521Mod_eq]
      have h1 := two_pow_521_eq_4_mul
      have h2 := two_pow_519_gt_16384
      have h14 : (2 : ℕ) ^ 14 = 16384 := by norm_num
      omega

theorem p521_faces_full_span :
    Submodule.span (ZMod 2) (Set.range fun a : Fin 522 => faceRow (p521Faces a) p521MulBits) = ⊤ := by
  set S := Submodule.span (ZMod 2) (Set.range fun a : Fin 522 => faceRow (p521Faces a) p521MulBits)
  have hQ_lt : P521Cert.p521QuarterVal < 2 ^ 521 := by
    rw [two_pow_521_split]; unfold P521Cert.p521QuarterVal; norm_num
  -- Every rotated row is in S:
  have hrot_mem : ∀ s : Fin 521,
      (fun b : Fin 521 => bitZ2 (P521Cert.rotL521 P521Cert.p521QuarterVal s.1) b.1) ∈ S := by
    intro s
    have heq : faceRow (p521Faces ⟨s.1, by omega⟩) p521MulBits =
        fun b : Fin 521 => bitZ2 (P521Cert.rotL521 P521Cert.p521QuarterVal s.1) b.1 := by
      funext b
      simp only [p521Faces, s.isLt, ↓reduceDIte]
      exact p521RotFace_faceRow s b
    rw [← heq]
    exact Submodule.subset_span ⟨⟨s.1, by omega⟩, rfl⟩
  -- The all-ones vector is in S:
  have hones_mem : (fun _ : Fin 521 => (1 : ZMod 2)) ∈ S := by
    have heq : faceRow (p521Faces ⟨521, by omega⟩) p521MulBits = fun _ => 1 := by
      funext b
      simp only [p521Faces, lt_self_iff_false, ↓reduceDIte]
      exact p521_half_faceRow_eq_ones b
    rw [← heq]
    exact Submodule.subset_span ⟨⟨521, by omega⟩, rfl⟩
  -- Using P521Cert.p521_rot_mask_cert, every adjacent pair e_j + e_{(j+1) % 521} is in S!
  have hadj_mem : ∀ j : Fin 521,
      Pi.single j (1 : ZMod 2) + Pi.single ⟨(j.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ (1 : ZMod 2) ∈ S := by
    intro j
    have hcomb : Pi.single j (1 : ZMod 2) + Pi.single ⟨(j.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ (1 : ZMod 2) =
        ∑ i : Fin 521, bitZ2 P521Cert.p521RotMask i.1 •
          (fun b : Fin 521 => bitZ2 (P521Cert.rotL521 P521Cert.p521QuarterVal ((i.1 + j.1) % 521)) b.1) := by
      funext b
      simp only [Pi.add_apply, Pi.single_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      set b' := (b.1 + 521 - j.1) % 521
      have hb' : b' < 521 := Nat.mod_lt _ (by omega)
      have hcert := congrArg (fun n => bitZ2 n b') P521Cert.p521_rot_mask_cert
      unfold P521Cert.combineRot521 at hcert
      rw [combineRot521Loop_spec P521Cert.p521QuarterVal P521Cert.p521RotMask hQ_lt 521 0 b' (le_refl 521) hb',
          bitZ2_zero, zero_add] at hcert
      have hLHS : (if b = j then (1 : ZMod 2) else 0) +
          (if b = ⟨(j.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ then (1 : ZMod 2) else 0) = bitZ2 3 b' := by
        have h3_0 : bitZ2 3 0 = 1 := by decide
        have h3_1 : bitZ2 3 1 = 1 := by decide
        have h3_ge : ∀ k, 2 ≤ k → bitZ2 3 k = 0 := fun k hk =>
          bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk))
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
        have hbj1 : b = ⟨(j.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩ ↔ b' = 1 := by
          constructor
          · intro heq; have hv := congrArg Fin.val heq; dsimp only at hv
            dsimp only [b']; rw [hv]
            have hji := j.isLt
            by_cases h520 : j.1 + 1 < 521
            · rw [Nat.mod_eq_of_lt h520, show j.1 + 1 + 521 - j.1 = 1 + 521 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            · have hj520 : j.1 = 520 := by omega
              rw [hj520]
          · intro h1; ext; dsimp only
            have hbi := b.isLt; have hji := j.isLt
            dsimp [b'] at h1
            by_cases hle : j.1 ≤ b.1
            · rw [show b.1 + 521 - j.1 = (b.1 - j.1) + 521 by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega)] at h1
              rw [show j.1 + 1 = b.1 by omega, Nat.mod_eq_of_lt hbi]
            · rw [Nat.mod_eq_of_lt (by omega)] at h1
              have : b.1 = 0 ∧ j.1 = 520 := by omega
              rw [this.1, this.2]
        by_cases hA : b = j <;> by_cases hB : b = ⟨(j.1 + 1) % 521, Nat.mod_lt _ (by omega)⟩
        · have h0 := hbj0.mp hA; have h1 := hbj1.mp hB; omega
        · simp only [hB, ↓reduceIte, add_zero]
          simp only [hA, ↓reduceIte, hbj0.mp hA, h3_0]
        · simp only [hA, ↓reduceIte, zero_add]
          simp only [hB, ↓reduceIte, hbj1.mp hB, h3_1]
        · have h0 : b' ≠ 0 := fun h => hA (hbj0.mpr h)
          have h1 : b' ≠ 1 := fun h => hB (hbj1.mpr h)
          simp only [hA, hB, ↓reduceIte, add_zero, h3_ge b' (by omega)]
      rw [hLHS, ← hcert, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      apply congrArg (bitZ2 P521Cert.p521RotMask i.1 * ·)
      rw [bitZ2_rotL521 hQ_lt i.isLt hb', bitZ2_rotL521 hQ_lt (Nat.mod_lt _ (by omega)) b.isLt]
      apply congrArg (bitZ2 P521Cert.p521QuarterVal)
      have hbi := b.isLt; have hji := j.isLt; have hii := i.isLt
      dsimp only [b']
      -- Both sides equal (b + 1042 - i - j) % 521!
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
  -- Telescope to get e_0 + e_k ∈ S for every k : Fin 521:
  let eVec : Fin 521 → (Fin 521 → ZMod 2) := fun k => Pi.single k (1 : ZMod 2)
  have hpair_mem : ∀ k : Fin 521, eVec ⟨0, by omega⟩ + eVec k ∈ S := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
        have h0 : eVec ⟨0, by omega⟩ + eVec ⟨0, hk⟩ = 0 := by
          funext b; simp [eVec]
        rw [h0]; exact Submodule.zero_mem _
    | succ k ih =>
        have hprev := ih (by omega)
        have hstep := hadj_mem ⟨k, by omega⟩
        have hmod : ((k + 1) % 521) = k + 1 := Nat.mod_eq_of_lt hk
        have hfin : (⟨(k + 1) % 521, Nat.mod_lt _ (by omega)⟩ : Fin 521) = ⟨k + 1, hk⟩ := Fin.ext hmod
        rw [hfin] at hstep
        have heq : eVec ⟨0, by omega⟩ + eVec ⟨k + 1, hk⟩ =
            (eVec ⟨0, by omega⟩ + eVec ⟨k, by omega⟩) +
            (eVec ⟨k, by omega⟩ + eVec ⟨k + 1, hk⟩) := by
          funext b; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (eVec ⟨k, by omega⟩ b), z2_add_self, zero_add]
        rw [heq]
        exact Submodule.add_mem _ hprev hstep
  -- Since 521 is odd, (∑ k, (e_0 + e_k)) + ones = e_0 ∈ S!
  have he0_mem : eVec ⟨0, by omega⟩ ∈ S := by
    have hsum_mem : (∑ k : Fin 521, (eVec ⟨0, by omega⟩ + eVec k)) +
        (fun _ : Fin 521 => (1 : ZMod 2)) ∈ S :=
      Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => hpair_mem k) hones_mem
    have heq : (∑ k : Fin 521, (eVec ⟨0, by omega⟩ + eVec k)) +
        (fun _ : Fin 521 => (1 : ZMod 2)) = eVec ⟨0, by omega⟩ := by
      funext b
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, eVec, Pi.single_apply]
      have h521 : ((521 : ℕ) : ZMod 2) = 1 := by decide
      have hsum1 : ∑ k : Fin 521, (if b = k then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro k _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [h521, one_mul, hsum1, add_assoc, z2_add_self, add_zero]
    rwa [heq] at hsum_mem
  -- Every standard basis vector e_k = e_0 + (e_0 + e_k) ∈ S!
  have hek_mem : ∀ k : Fin 521, eVec k ∈ S := by
    intro k
    have heq : eVec k = eVec ⟨0, by omega⟩ + (eVec ⟨0, by omega⟩ + eVec k) := by
      funext b; simp only [Pi.add_apply, ← add_assoc, z2_add_self, zero_add]
    rw [heq]
    exact Submodule.add_mem _ he0_mem (hpair_mem k)
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ k : Fin 521, v k • eVec k := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec, Pi.single_apply]
    rw [Finset.sum_eq_single b]
    · simp
    · intro k _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hek_mem k)

/-- **FLAGSHIP THEOREM 1A — Literal NIST `P-521` Modular Multiplication (`MCCircuit`, Promised Canonical Valid Pairs):**
Every unrestricted arbitrary-depth AND/XOR/1 circuit computing `(x * y) mod (2^521 - 1)` on all
canonical valid pairs `0 ≤ x, y < 2^521 - 1` requires at least **`1,052`** AND gates (`533 + 521 - 2`). -/
theorem p521_modMul_mc_ge_1052_on_valid (C : MCCircuit (521 + 521) 521)
    (hC : C.computesOn ValidP521Pair p521MulBits) :
    1052 ≤ C.mcSize :=
  mc_ge_of_face_full_span (D := 533) (by omega) (by omega)
    ValidP521Pair p521MulBits p521Faces p521Faces_dim p521Faces_valid p521_faces_full_span C hC

/-- **FLAGSHIP THEOREM 1B — Literal NIST `P-521` Modular Multiplication (`MCCircuit`, Total Domain):**
Every unrestricted AND/XOR/1 circuit computing `(x * y) mod (2^521 - 1)` on all `(521 + 521)`-bit
inputs requires at least **`1,052`** AND gates. -/
theorem p521_modMul_mc_ge_1052 (C : MCCircuit (521 + 521) 521)
    (hC : C.computes p521MulBits) :
    1052 ≤ C.mcSize :=
  p521_modMul_mc_ge_1052_on_valid C (C.computes_imp_computesOn hC)

/-- **FLAGSHIP THEOREM 1C — Literal NIST `P-521` Modular Multiplication (Full 16-Gate `B₂`, Valid Pairs):**
Every unrestricted full-`B₂` circuit computing `(x * y) mod (2^521 - 1)` on canonical valid pairs
`0 ≤ x, y < 2^521 - 1` requires at least **`1,052`** nonlinear binary gates. -/
theorem p521_modMul_b2_nl_ge_1052_on_valid (B : B2Circuit (521 + 521) 521)
    (hB : B.computesOn ValidP521Pair p521MulBits) :
    1052 ≤ B.nonlinearGateCount :=
  b2_nl_ge_of_face_full_span (D := 533) (by omega) (by omega)
    ValidP521Pair p521MulBits p521Faces p521Faces_dim p521Faces_valid p521_faces_full_span B hB

/-- **FLAGSHIP THEOREM 1D — Literal NIST `P-521` Modular Multiplication (Full 16-Gate `B₂`, Total Domain):** -/
theorem p521_modMul_b2_nl_ge_1052 (B : B2Circuit (521 + 521) 521)
    (hB : B.computes p521MulBits) :
    1052 ≤ B.nonlinearGateCount :=
  p521_modMul_b2_nl_ge_1052_on_valid B (B.computes_imp_computesOn hB)

end Section3P521Flagship

end ModMulMC.Proofs
