module

public import RhoFloor.CircuitDefs

/-!
# Concrete 256-Bit `secp256k1` Push #8 Certificate Core (`Push8CertCore`)

Pure-kernel elliptic-curve arithmetic-progression generator, Kronecker 2-multiplication
`v ⊗ v` outer-product matrix builder, `Lut6` Four-Russians bit-parallel OR evaluator,
single-lane early-exit fallback verifier, and complete soundness theorems reducing
4-coordinate full-16 coverage on an arithmetic progression to modular `decide +kernel`
slice theorems.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero banned tokens.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertCore

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs

/-! ## Section 1: Pure-Kernel `Nat` Bitwise & Kronecker Primitives -/

def repPowFuelP8 (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 0 then 0
      else
        let h := n / 2
        let half := repPowFuelP8 step fuel h
        let dbl := Nat.lor half (Nat.shiftLeft half (h * step))
        if n % 2 = 0 then dbl
        else Nat.lor dbl (Nat.shiftLeft 1 ((n - 1) * step))

def mkUpperTriAuxP8 (m s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
      let row := Nat.shiftLeft ((Nat.shiftLeft 1 (m - 1 - c)) - 1) (c * s + c + 1)
      mkUpperTriAuxP8 m s c (Nat.lor acc row)

def mkUpperTriP8 (m : ℕ) : ℕ := mkUpperTriAuxP8 m (m + 1) m 0

def mkLowerTriAuxP8 (m s : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
      let row := Nat.shiftLeft ((Nat.shiftLeft 1 c) - 1) (c * s)
      mkLowerTriAuxP8 m s c (Nat.lor acc row)

def mkLowerTriP8 (m : ℕ) : ℕ := mkLowerTriAuxP8 m (m + 1) m 0

def mkRowSubP8 (v m r1 diag up lo : ℕ) : ℕ :=
  let mask := (Nat.shiftLeft 1 m) - 1
  let v1 := Nat.land v mask
  let v0 := Nat.xor mask v1
  let e0 := Nat.land (v0 * r1) diag
  let e1 := Nat.land (v1 * r1) diag
  Nat.lor (Nat.land (v0 * e0) up) (Nat.land (v1 * e1) lo)

def laneOffDiagP8 (m k diag allOff : ℕ) : ℕ :=
  let s := m + 1
  let rowPref := (Nat.shiftLeft 1 (k * s)) - 1
  let colPref := ((Nat.shiftLeft 1 k) - 1) * diag
  let excl := Nat.lor rowPref colPref
  Nat.xor allOff (Nat.land allOff excl)

def mkBaseAllLanesAuxP8 (m stride diag allOff : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, k, acc =>
      let lane := laneOffDiagP8 m k diag allOff
      mkBaseAllLanesAuxP8 m stride diag allOff rem (k + 1)
        (Nat.lor acc (Nat.shiftLeft lane (k * stride)))

def mkBaseAllLanesP8 (m B stride diag allOff : ℕ) : ℕ :=
  mkBaseAllLanesAuxP8 m stride diag allOff B 0 0

def bRowColExclP8 (m b' diag : ℕ) : ℕ :=
  let s := m + 1
  Nat.lor (Nat.shiftLeft ((Nat.shiftLeft 1 m) - 1) (b' * s)) (Nat.shiftLeft diag b')

def dupRepFuelP8 (x stride : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 0 then 0
      else
        let h := n / 2
        let half := dupRepFuelP8 x stride fuel h
        let dbl := Nat.lor half (Nat.shiftLeft half (h * stride))
        if n % 2 = 0 then dbl
        else Nat.lor dbl (Nat.shiftLeft x ((n - 1) * stride))

def reqPackedP8 (B stride baseAllLanes bRowCol b' : ℕ) : ℕ :=
  let activeBase :=
    if b' + 1 < B then
      Nat.land baseAllLanes ((Nat.shiftLeft 1 ((b' + 1) * stride)) - 1)
    else baseAllLanes
  let packedExcl := dupRepFuelP8 bRowCol stride 6 B
  Nat.xor activeBase (Nat.land activeBase packedExcl)

/-! ### Bitwise & Kronecker Soundness Proofs -/

theorem testBit_lor_p8 (a b k : ℕ) :
    (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k

theorem testBit_land_p8 (a b k : ℕ) :
    (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k

theorem testBit_xor_p8 (a b k : ℕ) :
    (Nat.xor a b).testBit k = xor (a.testBit k) (b.testBit k) := Nat.testBit_xor a b k

theorem testBit_shiftLeft_p8 (a k n : ℕ) :
    (Nat.shiftLeft a k).testBit n = (decide (k ≤ n) && a.testBit (n - k)) :=
  Nat.testBit_shiftLeft a

theorem testBit_shiftRight_p8 (a k n : ℕ) :
    (Nat.shiftRight a k).testBit n = a.testBit (n + k) := by
  change (a >>> k).testBit n = _
  rw [Nat.testBit_shiftRight, Nat.add_comm]

theorem testBit_fullMask_p8 (m k : ℕ) :
    ((Nat.shiftLeft 1 m) - 1).testBit k = decide (k < m) := by
  have hpow : Nat.shiftLeft 1 m - 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  rw [hpow, Nat.testBit_two_pow_sub_one]

theorem testBit_one_p8 (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ m => rw [Nat.testBit_succ]; simp

theorem testBit_xor_land_p8 (a b k : ℕ) :
    (Nat.xor a (Nat.land a b)).testBit k = (a.testBit k && !(b.testBit k)) := by
  rw [testBit_xor_p8, testBit_land_p8]
  cases a.testBit k <;> cases b.testBit k <;> rfl

theorem testBit_add_mul_two_pow_p8 {a b k m : ℕ} (ha : a < 2 ^ k) :
    (a + b * 2 ^ k).testBit m = if m < k then a.testBit m else b.testBit (m - k) := by
  by_cases hmk : m < k
  · simp only [hmk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ m * 2 ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hmk)]
    rw [hsplit, ← mul_assoc, mul_comm b (2 ^ m), mul_assoc, mul_comm (2 ^ m),
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    have heven : 2 ∣ 2 ^ (k - m) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hq, mul_comm b (2 * q), mul_assoc 2 q b, Nat.add_mul_mod_self_left]
  · simp only [hmk, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hkm : k ≤ m := by omega
    have hsplit : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
    rw [hsplit, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt ha, zero_add]

def sparseSumP8 (N step : ℕ) (f : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range N, if f i then 2 ^ (i * step) else 0

theorem sparseSumP8_mul_lt (step : ℕ) (f : ℕ → Bool) (y : ℕ) (hy : y < 2 ^ step) :
    ∀ N : ℕ, sparseSumP8 N step f * y < 2 ^ (N * step)
  | 0 => by simp [sparseSumP8]
  | N + 1 => by
      have ih := sparseSumP8_mul_lt step f y hy N
      have hstep : sparseSumP8 (N + 1) step f * y =
          sparseSumP8 N step f * y + (if f N then y * 2 ^ (N * step) else 0) := by
        unfold sparseSumP8; rw [Finset.sum_range_succ, add_mul]; split_ifs <;> ring
      rw [hstep, show 2 ^ ((N + 1) * step) = 2 ^ (N * step) * 2 ^ step by rw [Nat.succ_mul, pow_add]]
      cases f N
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact lt_of_lt_of_le ih (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
      · simp only [↓reduceIte]
        have hmul : 2 ^ (N * step) * (y + 1) ≤ 2 ^ (N * step) * 2 ^ step := Nat.mul_le_mul_left _ hy
        have hsum : sparseSumP8 N step f * y + y * 2 ^ (N * step) < 2 ^ (N * step) * (y + 1) := by
          have : 2 ^ (N * step) * (y + 1) = 2 ^ (N * step) + y * 2 ^ (N * step) := by ring
          omega
        exact lt_of_lt_of_le hsum hmul

theorem testBit_sparseSumP8_mul (step : ℕ) (f : ℕ → Bool) (y : ℕ) (hy : y < 2 ^ step) :
    ∀ (N i r : ℕ), i < N → r < step →
      (sparseSumP8 N step f * y).testBit (i * step + r) = (f i && y.testBit r)
  | 0, _, _, hi, _ => by omega
  | N + 1, i, r, hi, hr => by
      have hstep : sparseSumP8 (N + 1) step f * y =
          sparseSumP8 N step f * y + (if f N then y else 0) * 2 ^ (N * step) := by
        unfold sparseSumP8; rw [Finset.sum_range_succ, add_mul]; split_ifs <;> ring
      rw [hstep, testBit_add_mul_two_pow_p8 (sparseSumP8_mul_lt step f y hy N)]
      by_cases hiN : i < N
      · have hlt : i * step + r < N * step := by
          have h1 : (i + 1) * step ≤ N * step := Nat.mul_le_mul_right step hiN
          rw [Nat.succ_mul] at h1; omega
        simp only [hlt, ↓reduceIte]
        exact testBit_sparseSumP8_mul step f y hy N i r hiN hr
      · have hieq : i = N := by omega
        rw [hieq]
        have hge : ¬ (N * step + r < N * step) := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
        cases f N <;> simp

theorem testBit_sparseSumP8 {step N k : ℕ} (hs : 1 ≤ step) (f : ℕ → Bool) :
    (sparseSumP8 N step f).testBit k = (decide (k / step < N) && decide (k % step = 0) && f (k / step)) := by
  have h1lt : 1 < 2 ^ step := by
    have : 2 ^ 1 ≤ 2 ^ step := Nat.pow_le_pow_right (by decide : 0 < 2) hs; omega
  by_cases hlt : k / step < N
  · have hdecomp : k = (k / step) * step + k % step := by
      have h := (Nat.div_add_mod k step).symm; rw [mul_comm] at h; exact h
    have hrm : k % step < step := Nat.mod_lt k (by omega)
    have hsp := testBit_sparseSumP8_mul step f 1 h1lt N (k / step) (k % step) hlt hrm
    rw [mul_one, ← hdecomp, testBit_one_p8] at hsp
    rw [hsp, decide_eq_true hlt, Bool.true_and, Bool.and_comm]
  · have hge : N * step ≤ k := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
    have hsp_lt : sparseSumP8 N step f < 2 ^ k := by
      have h1 : sparseSumP8 N step f < 2 ^ (N * step) := by
        simpa using sparseSumP8_mul_lt step f 1 h1lt N
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
    rw [decide_eq_false hlt, Bool.false_and, Bool.false_and, Nat.testBit_lt_two_pow hsp_lt]

theorem testBit_repPowFuelP8 {step : ℕ} (hs : 1 ≤ step) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → ∀ k : ℕ,
      (repPowFuelP8 step fuel n).testBit k = (decide (k / step < n) && decide (k % step = 0))
  | 0, n, hn, k => by
      have hn0 : n = 0 := by omega
      subst hn0; simp [repPowFuelP8]
  | fuel + 1, n, hn, k => by
      unfold repPowFuelP8
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp only [hn0, ↓reduceIte]
        set h := n / 2
        have hh_lt : h < 2 ^ fuel := by rw [pow_succ] at hn; omega
        have ih := testBit_repPowFuelP8 hs fuel h hh_lt
        have hdbl : ∀ k', (Nat.lor (repPowFuelP8 step fuel h)
            (Nat.shiftLeft (repPowFuelP8 step fuel h) (h * step))).testBit k' =
            (decide (k' / step < 2 * h) && decide (k' % step = 0)) := by
          intro k'
          rw [testBit_lor_p8, testBit_shiftLeft_p8, ih k', ih (k' - h * step)]
          by_cases hmod : k' % step = 0
          · simp only [hmod, decide_true, Bool.and_true]
            by_cases hlt1 : k' / step < h
            · have hlt2 : k' / step < 2 * h := by omega
              have hnle : ¬ (h * step ≤ k') := by
                intro hle; have := (Nat.le_div_iff_mul_le (by omega)).mpr hle; omega
              simp [hlt1, hlt2, hnle]
            · have hge : h ≤ k' / step := by omega
              have hle : h * step ≤ k' := (Nat.le_div_iff_mul_le (by omega)).mp hge
              have hks : k' = (k' / step - h) * step + h * step := by
                have hdm := Nat.div_add_mod k' step
                rw [hmod, add_zero, mul_comm] at hdm
                have : (k' / step - h) * step + h * step = (k' / step) * step := by
                  rw [← add_mul, Nat.sub_add_cancel hge]
                omega
              have hdiv_sub : (k' - h * step) / step = k' / step - h := by
                conv_lhs => rw [hks]
                rw [Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
              have hmod_sub : (k' - h * step) % step = 0 := by
                conv_lhs => rw [hks]
                rw [Nat.add_sub_cancel, Nat.mul_mod_left]
              simp only [hlt1, decide_false, Bool.false_or, hle, decide_true, Bool.true_and,
                hdiv_sub, hmod_sub, Bool.and_true]
              by_cases hlt2 : k' / step < 2 * h
              · simp [hlt2, show k' / step - h < h by omega]
              · simp [hlt2, show ¬ (k' / step - h < h) by omega]
          · simp only [hmod, decide_false, Bool.and_false, Bool.false_or]
            by_cases hle : h * step ≤ k'
            · have hmod_sub : (k' - h * step) % step ≠ 0 := by
                intro h0
                have hadd : k' = (k' - h * step) + h * step := (Nat.sub_add_cancel hle).symm
                rw [hadd, Nat.add_mul_mod_self_right] at hmod; exact hmod h0
              simp [hle, hmod_sub]
            · simp [hle]
        by_cases heven : n % 2 = 0
        · simp only [heven, ↓reduceIte]
          rw [hdbl k, show 2 * h = n by omega]
        · simp only [heven, ↓reduceIte]
          rw [testBit_lor_p8, hdbl k, testBit_shiftLeft_p8, testBit_one_p8]
          have h2h : 2 * h = n - 1 := by omega
          rw [h2h]
          by_cases hmod : k % step = 0
          · simp only [hmod, decide_true, Bool.and_true]
            by_cases hlt1 : k / step < n - 1
            · simp [hlt1, show k / step < n by omega]
            · by_cases heq : k / step = n - 1
              · have hk_eq : k = (n - 1) * step := by
                  have hdm := Nat.div_add_mod k step; rw [hmod, add_zero, heq, mul_comm] at hdm; exact hdm.symm
                rw [decide_eq_true (by omega : k / step < n), decide_eq_false hlt1, hk_eq]
                simp
              · have hgt : n ≤ k / step := by omega
                have hgt_k : (n - 1) * step < k := by
                  have h1 : n * step ≤ k := (Nat.le_div_iff_mul_le (by omega)).mp hgt
                  have h2 : (n - 1) * step + step = n * step := by
                    have : (n - 1) + 1 = n := by omega
                    calc (n - 1) * step + step = ((n - 1) + 1) * step := by ring
                      _ = n * step := by rw [this]
                  omega
                simp [hlt1, show ¬ (k / step < n) by omega, show k - (n - 1) * step ≠ 0 by omega]
          · simp only [hmod, decide_false, Bool.and_false, Bool.false_or]
            by_cases hle : (n - 1) * step ≤ k
            · have hne0 : k - (n - 1) * step ≠ 0 := by
                intro h0
                have hk_eq : k = (n - 1) * step := by omega
                rw [hk_eq, Nat.mul_mod_left] at hmod; exact hmod rfl
              simp [hle, hne0]
            · simp [hle]

theorem repPowFuelP8_eq_sparseSum {step fuel n : ℕ} (hs : 1 ≤ step) (hn : n < 2 ^ fuel) :
    repPowFuelP8 step fuel n = sparseSumP8 n step (fun _ => true) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_repPowFuelP8 hs fuel n hn k, testBit_sparseSumP8 hs]
  simp

theorem testBit_dupRepFuelP8 {x stride : ℕ} (hx : x < 2 ^ stride) (hs : 1 ≤ stride) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → ∀ (i r : ℕ), i < n → r < stride →
      (dupRepFuelP8 x stride fuel n).testBit (i * stride + r) = x.testBit r
  | 0, n, hn, _, _, hi, _ => by omega
  | fuel + 1, n, hn, i, r, hi, hr => by
      unfold dupRepFuelP8
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      set h := n / 2
      have hh_lt : h < 2 ^ fuel := by rw [pow_succ] at hn; omega
      have hdup_lt : ∀ (f' m' : ℕ), dupRepFuelP8 x stride f' m' < 2 ^ (m' * stride) := by
        intro f'
        induction f' with
        | zero => intro m'; unfold dupRepFuelP8; exact Nat.two_pow_pos _
        | succ f' ihf =>
            intro m'
            unfold dupRepFuelP8
            by_cases hm0 : m' = 0
            · subst hm0; simp
            · simp only [hm0, ↓reduceIte]
              have hhalf := ihf (m' / 2)
              have hshift : Nat.shiftLeft (dupRepFuelP8 x stride f' (m' / 2)) ((m' / 2) * stride) <
                  2 ^ (2 * (m' / 2) * stride) := by
                change dupRepFuelP8 x stride f' (m' / 2) <<< ((m' / 2) * stride) < _
                rw [Nat.shiftLeft_eq, show 2 ^ (2 * (m' / 2) * stride) = 2 ^ ((m' / 2) * stride) * 2 ^ ((m' / 2) * stride) by
                  rw [← pow_add, show (m' / 2) * stride + (m' / 2) * stride = 2 * (m' / 2) * stride by ring]]
                exact Nat.mul_lt_mul_of_pos_right hhalf (Nat.two_pow_pos _)
              have hhalf2 : dupRepFuelP8 x stride f' (m' / 2) < 2 ^ (2 * (m' / 2) * stride) :=
                lt_of_lt_of_le hhalf (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right stride (by omega)))
              have hdbl_lt : Nat.lor (dupRepFuelP8 x stride f' (m' / 2))
                  (Nat.shiftLeft (dupRepFuelP8 x stride f' (m' / 2)) ((m' / 2) * stride)) <
                  2 ^ (2 * (m' / 2) * stride) := Nat.or_lt_two_pow hhalf2 hshift
              by_cases hev : m' % 2 = 0
              · simp only [hev, ↓reduceIte]
                rwa [show 2 * (m' / 2) = m' by omega] at hdbl_lt
              · simp only [hev, ↓reduceIte]
                have hdbl_m : Nat.lor (dupRepFuelP8 x stride f' (m' / 2))
                    (Nat.shiftLeft (dupRepFuelP8 x stride f' (m' / 2)) ((m' / 2) * stride)) <
                    2 ^ (m' * stride) :=
                  lt_of_lt_of_le hdbl_lt (Nat.pow_le_pow_right (by decide)
                    (Nat.mul_le_mul_right stride (by omega)))
                have hlast : Nat.shiftLeft x ((m' - 1) * stride) < 2 ^ (m' * stride) := by
                  change x <<< ((m' - 1) * stride) < _
                  rw [Nat.shiftLeft_eq, show m' * stride = stride + (m' - 1) * stride by
                    have : m' = 1 + (m' - 1) := by omega
                    conv_lhs => rw [this]; rw [add_mul, one_mul], pow_add]
                  exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
                exact Nat.or_lt_two_pow hdbl_m hlast
      have hdbl_bit : ∀ j, j < 2 * h →
          (Nat.lor (dupRepFuelP8 x stride fuel h)
            (Nat.shiftLeft (dupRepFuelP8 x stride fuel h) (h * stride))).testBit (j * stride + r) = x.testBit r := by
        intro j hj
        rw [testBit_lor_p8, testBit_shiftLeft_p8]
        by_cases hjh : j < h
        · have hnle : ¬ (h * stride ≤ j * stride + r) := by
            have h1 : (j + 1) * stride ≤ h * stride := Nat.mul_le_mul_right stride hjh
            rw [Nat.succ_mul] at h1; omega
          rw [testBit_dupRepFuelP8 hx hs fuel h hh_lt j r hjh hr, decide_eq_false hnle]; simp
        · have hge : h ≤ j := by omega
          have hle : h * stride ≤ j * stride + r :=
            le_trans (Nat.mul_le_mul_right stride hge) (Nat.le_add_right _ _)
          have h0 : (dupRepFuelP8 x stride fuel h).testBit (j * stride + r) = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (hdup_lt fuel h) (Nat.pow_le_pow_right (by decide) hle))
          have hsub : j * stride + r - h * stride = (j - h) * stride + r := by
            have : j * stride = (j - h) * stride + h * stride := by
              rw [← add_mul, Nat.sub_add_cancel hge]
            omega
          rw [h0, Bool.false_or, decide_eq_true hle, Bool.true_and, hsub]
          exact testBit_dupRepFuelP8 hx hs fuel h hh_lt (j - h) r (by omega) hr
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte]
        exact hdbl_bit i (by omega)
      · simp only [hev, ↓reduceIte]
        rw [testBit_lor_p8, testBit_shiftLeft_p8]
        by_cases hi1 : i < n - 1
        · have hnle : ¬ ((n - 1) * stride ≤ i * stride + r) := by
            have h1 : (i + 1) * stride ≤ (n - 1) * stride := Nat.mul_le_mul_right stride hi1
            rw [Nat.succ_mul] at h1; omega
          rw [hdbl_bit i (by omega), decide_eq_false hnle]; simp
        · have hieq : i = n - 1 := by omega
          subst hieq
          have hge : (n - 1) * stride ≤ (n - 1) * stride + r := Nat.le_add_right _ _
          have h2h : 2 * h = n - 1 := by omega
          have h0 : (Nat.lor (dupRepFuelP8 x stride fuel h)
              (Nat.shiftLeft (dupRepFuelP8 x stride fuel h) (h * stride))).testBit ((n - 1) * stride + r) = false := by
            have hlt1 : dupRepFuelP8 x stride fuel h < 2 ^ (2 * h * stride) :=
              lt_of_lt_of_le (hdup_lt fuel h) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right stride (by omega)))
            have hlt2 : Nat.shiftLeft (dupRepFuelP8 x stride fuel h) (h * stride) < 2 ^ (2 * h * stride) := by
              change dupRepFuelP8 x stride fuel h <<< (h * stride) < _
              rw [Nat.shiftLeft_eq, show 2 ^ (2 * h * stride) = 2 ^ (h * stride) * 2 ^ (h * stride) by
                rw [← pow_add, show h * stride + h * stride = 2 * h * stride by ring]]
              exact Nat.mul_lt_mul_of_pos_right (hdup_lt fuel h) (Nat.two_pow_pos _)
            have hdbl_lt : Nat.lor (dupRepFuelP8 x stride fuel h)
                (Nat.shiftLeft (dupRepFuelP8 x stride fuel h) (h * stride)) < 2 ^ ((n - 1) * stride) := by
              rw [← h2h]; exact Nat.or_lt_two_pow hlt1 hlt2
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hdbl_lt (Nat.pow_le_pow_right (by decide) hge))
          rw [h0, Bool.false_or, decide_eq_true hge, Bool.true_and, Nat.add_sub_cancel_left]

theorem testBit_mkUpperTriAuxP8 (m s : ℕ) (hs : m ≤ s) :
    ∀ (c acc k : ℕ), c ≤ m →
      (mkUpperTriAuxP8 m s c acc).testBit k =
        (acc.testBit k || (decide (k / s < c) && decide (k / s < k % s) && decide (k % s < m)))
  | 0, acc, k, _ => by simp [mkUpperTriAuxP8]
  | c + 1, acc, k, hc => by
      unfold mkUpperTriAuxP8
      rw [testBit_mkUpperTriAuxP8 m s hs c _ k (by omega)]
      rw [testBit_lor_p8, testBit_shiftLeft_p8, testBit_fullMask_p8, Bool.or_assoc]
      congr 1
      have hdm : (k / s) * s + k % s = k := by have h := Nat.div_add_mod k s; rw [mul_comm] at h; exact h
      have hmod_lt : k % s < s := Nat.mod_lt k (by omega)
      by_cases hdiv : k / s = c
      · have hk_eq : k = c * s + k % s := by rw [← hdiv]; exact hdm.symm
        have hlt_c : ¬ (k / s < c) := by omega
        have hlt_c1 : k / s < c + 1 := by omega
        simp only [hlt_c, decide_false, Bool.false_and, Bool.or_false, hlt_c1, decide_true, Bool.true_and]
        by_cases hle : c * s + c + 1 ≤ k
        · have hgt : c < k % s := by omega
          have hsub : k - (c * s + c + 1) < m - 1 - c ↔ k % s < m := by omega
          simp [hle, hgt, hdiv, hsub]
        · have hnotgt : ¬ (c < k % s) := by omega
          simp [hle, hnotgt, hdiv]
      · have hzero : (decide (c * s + c + 1 ≤ k) && decide (k - (c * s + c + 1) < m - 1 - c)) = false := by
          by_cases hle : c * s + c + 1 ≤ k
          · have hlt_or_gt : k / s < c ∨ c + 1 ≤ k / s := by omega
            rcases hlt_or_gt with hlt | hgt
            · exfalso
              have h1 : (k / s + 1) * s ≤ c * s := Nat.mul_le_mul_right s hlt
              rw [Nat.succ_mul] at h1; omega
            · have h1 : (c + 1) * s ≤ (k / s) * s := Nat.mul_le_mul_right s hgt
              rw [Nat.succ_mul] at h1
              have : ¬ (k - (c * s + c + 1) < m - 1 - c) := by omega
              simp [hle, this]
          · simp [hle]
        rw [hzero, Bool.false_or]
        have hiff : (k / s < c) ↔ (k / s < c + 1) := by omega
        simp [hiff]

theorem testBit_mkUpperTriP8 {m k : ℕ} :
    (mkUpperTriP8 m).testBit k =
      (decide (k / (m + 1) < m) && decide (k / (m + 1) < k % (m + 1)) && decide (k % (m + 1) < m)) := by
  unfold mkUpperTriP8
  rw [testBit_mkUpperTriAuxP8 m (m + 1) (by omega) m 0 k (le_refl _)]
  simp

theorem testBit_mkLowerTriAuxP8 (m s : ℕ) (hs : m ≤ s) :
    ∀ (c acc k : ℕ), c ≤ m →
      (mkLowerTriAuxP8 m s c acc).testBit k =
        (acc.testBit k || (decide (k / s < c) && decide (k % s < k / s)))
  | 0, acc, k, _ => by simp [mkLowerTriAuxP8]
  | c + 1, acc, k, hc => by
      unfold mkLowerTriAuxP8
      rw [testBit_mkLowerTriAuxP8 m s hs c _ k (by omega)]
      rw [testBit_lor_p8, testBit_shiftLeft_p8, testBit_fullMask_p8, Bool.or_assoc]
      congr 1
      have hdm : (k / s) * s + k % s = k := by have h := Nat.div_add_mod k s; rw [mul_comm] at h; exact h
      have hmod_lt : k % s < s := Nat.mod_lt k (by omega)
      by_cases hdiv : k / s = c
      · have hk_eq : k = c * s + k % s := by rw [← hdiv]; exact hdm.symm
        have hlt_c : ¬ (k / s < c) := by omega
        have hlt_c1 : k / s < c + 1 := by omega
        simp only [hlt_c, decide_false, Bool.false_and, Bool.or_false, hlt_c1, decide_true, Bool.true_and]
        have hle : c * s ≤ k := by omega
        have hsub : k - c * s = k % s := by omega
        simp [hle, hsub, hdiv]
      · have hzero : (decide (c * s ≤ k) && decide (k - c * s < c)) = false := by
          by_cases hle : c * s ≤ k
          · have hlt_or_gt : k / s < c ∨ c + 1 ≤ k / s := by omega
            rcases hlt_or_gt with hlt | hgt
            · exfalso
              have h1 : (k / s + 1) * s ≤ c * s := Nat.mul_le_mul_right s hlt
              rw [Nat.succ_mul] at h1; omega
            · have h1 : (c + 1) * s ≤ (k / s) * s := Nat.mul_le_mul_right s hgt
              rw [Nat.succ_mul] at h1
              have : ¬ (k - c * s < c) := by omega
              simp [hle, this]
          · simp [hle]
        rw [hzero, Bool.false_or]
        have hiff : (k / s < c) ↔ (k / s < c + 1) := by omega
        simp [hiff]

theorem testBit_mkLowerTriP8 {m k : ℕ} :
    (mkLowerTriP8 m).testBit k = (decide (k / (m + 1) < m) && decide (k % (m + 1) < k / (m + 1))) := by
  unfold mkLowerTriP8
  rw [testBit_mkLowerTriAuxP8 m (m + 1) (by omega) m 0 k (le_refl _)]
  simp

theorem lt_two_pow_of_testBit_eq_false_p8 {x N : ℕ}
    (h : ∀ k, N ≤ k → x.testBit k = false) : x < 2 ^ N := by
  by_contra hge
  have hle : 2 ^ N ≤ x := Nat.le_of_not_lt hge
  have hne : x ≠ 0 := by
    have : 0 < 2 ^ N := Nat.two_pow_pos N; omega
  have hlog : N ≤ Nat.log2 x := (Nat.le_log2 hne).mpr hle
  have hbit := Nat.testBit_log2 hne
  rw [h (Nat.log2 x) hlog] at hbit
  cases hbit

theorem mkUpperTriP8_lt (m : ℕ) : mkUpperTriP8 m < 2 ^ (m * (m + 1)) := by
  apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
  rw [testBit_mkUpperTriP8]
  have hge : m ≤ k / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hk
  simp [show ¬ (k / (m + 1) < m) by omega]

theorem mkLowerTriP8_lt (m : ℕ) : mkLowerTriP8 m < 2 ^ (m * (m + 1)) := by
  apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
  rw [testBit_mkLowerTriP8]
  have hge : m ≤ k / (m + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hk
  simp [show ¬ (k / (m + 1) < m) by omega]

theorem mkRowSubP8_lt (v m r1 diag : ℕ) :
    mkRowSubP8 v m r1 diag (mkUpperTriP8 m) (mkLowerTriP8 m) < 2 ^ (m * (m + 1)) := by
  unfold mkRowSubP8; dsimp only
  apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
  rw [testBit_lor_p8, testBit_land_p8, testBit_land_p8]
  have h1 : (mkUpperTriP8 m).testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkUpperTriP8_lt m) (Nat.pow_le_pow_right (by decide) hk))
  have h2 : (mkLowerTriP8 m).testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (mkLowerTriP8_lt m) (Nat.pow_le_pow_right (by decide) hk))
  simp [h1, h2]

theorem testBit_kronecker_p8 {m u r t : ℕ} (hm : 1 ≤ m) (hm10 : m < 2 ^ 10)
    (hu : u < 2 ^ m) (hr : r < m) (ht : t < m) :
    (u * Nat.land (u * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m)).testBit (r * (m + 1) + t) =
      (u.testBit r && u.testBit t) := by
  have hr1 : repPowFuelP8 m 10 m = sparseSumP8 m m (fun _ => true) :=
    repPowFuelP8_eq_sparseSum hm hm10
  have hdiag : repPowFuelP8 (m + 1) 10 m = sparseSumP8 m (m + 1) (fun _ => true) :=
    repPowFuelP8_eq_sparseSum (by omega) hm10
  have he_eq : Nat.land (u * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m) =
      sparseSumP8 m (m + 1) (fun i => u.testBit i) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_land_p8, hr1, hdiag, testBit_sparseSumP8 (by omega : 1 ≤ m + 1),
      testBit_sparseSumP8 (by omega : 1 ≤ m + 1)]
    simp only [Bool.and_true]
    by_cases hcond : k / (m + 1) < m ∧ k % (m + 1) = 0
    · obtain ⟨hdiv, hmod⟩ := hcond
      set c := k / (m + 1)
      have hk_eq : k = c * m + c := by
        have hdm := Nat.div_add_mod k (m + 1)
        rw [hmod, add_zero] at hdm
        have : k = c * (m + 1) := by dsimp [c]; linarith
        linarith
      rw [mul_comm u, hk_eq, testBit_sparseSumP8_mul m (fun _ => true) u hu m c c hdiv hdiv]
      rw [← hk_eq, decide_eq_true hdiv, decide_eq_true hmod]; simp [c]
    · have hf : (decide (k / (m + 1) < m) && decide (k % (m + 1) = 0)) = false := by
        by_cases h1 : k / (m + 1) < m
        · have h2 : k % (m + 1) ≠ 0 := fun h => hcond ⟨h1, h⟩
          simp [h1, h2]
        · simp [h1]
      simp [hf]
  rw [he_eq, mul_comm u]
  have hu2 : u < 2 ^ (m + 1) := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
  exact testBit_sparseSumP8_mul (m + 1) (fun i => u.testBit i) u hu2 m r t hr (by omega)

theorem testBit_mkRowSubP8_sound {v a0 m r t : ℕ} (hm : 1 ≤ m) (hm10 : m < 2 ^ 10)
    (hr : r < m) (ht : t < m) :
    let row := mkRowSubP8 (Nat.shiftRight v (a0 + 1)) m
      (repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m) (mkUpperTriP8 m) (mkLowerTriP8 m)
    (r < t → row.testBit (r * (m + 1) + t) = true →
      v.testBit (a0 + 1 + r) = false ∧ v.testBit (a0 + 1 + t) = false) ∧
    (t < r → row.testBit (r * (m + 1) + t) = true →
      v.testBit (a0 + 1 + r) = true ∧ v.testBit (a0 + 1 + t) = true) := by
  intro row
  set mask := (Nat.shiftLeft 1 m) - 1
  set v1 := Nat.land (Nat.shiftRight v (a0 + 1)) mask
  set v0 := Nat.xor mask v1
  have hv1_lt : v1 < 2 ^ m := by
    apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
    rw [testBit_land_p8, testBit_fullMask_p8, decide_eq_false (by omega : ¬ k < m), Bool.and_false]
  have hv0_lt : v0 < 2 ^ m := by
    apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
    rw [testBit_xor_p8, testBit_fullMask_p8, decide_eq_false (by omega : ¬ k < m),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv1_lt (Nat.pow_le_pow_right (by decide) hk))]; rfl
  have hv1_bit : ∀ i, i < m → v1.testBit i = v.testBit (a0 + 1 + i) := fun i hi => by
    dsimp only [v1, mask]
    rw [testBit_land_p8, testBit_shiftRight_p8, testBit_fullMask_p8, decide_eq_true hi, Bool.and_true, Nat.add_comm]
  have hv0_bit : ∀ i, i < m → v0.testBit i = !(v.testBit (a0 + 1 + i)) := fun i hi => by
    dsimp only [v0, mask]
    rw [testBit_xor_p8, testBit_fullMask_p8, decide_eq_true hi, hv1_bit i hi]
    cases v.testBit (a0 + 1 + i) <;> rfl
  have hdiv : (r * (m + 1) + t) / (m + 1) = r := by
    rw [mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : t < m + 1), add_zero]
  have hmod : (r * (m + 1) + t) % (m + 1) = t := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : t < m + 1)]
  constructor
  · intro hrt hbit
    have hlo0 : (mkLowerTriP8 m).testBit (r * (m + 1) + t) = false := by
      rw [testBit_mkLowerTriP8, hdiv, hmod, decide_eq_false (by omega : ¬ t < r), Bool.and_false]
    have hbit' : (v0 * Nat.land (v0 * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m)).testBit
        (r * (m + 1) + t) = true := by
      change (Nat.lor (Nat.land (v0 * Nat.land (v0 * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m))
        (mkUpperTriP8 m)) (Nat.land (v1 * Nat.land (v1 * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m))
        (mkLowerTriP8 m))).testBit (r * (m + 1) + t) = true at hbit
      rw [testBit_lor_p8, testBit_land_p8, testBit_land_p8, hlo0, Bool.and_false, Bool.or_false,
        Bool.and_eq_true] at hbit
      exact hbit.1
    rw [testBit_kronecker_p8 hm hm10 hv0_lt hr ht, Bool.and_eq_true, hv0_bit r hr, hv0_bit t ht] at hbit'
    exact ⟨by cases h : v.testBit (a0 + 1 + r) <;> simp [h] at hbit' ⊢,
      by cases h : v.testBit (a0 + 1 + t) <;> simp [h] at hbit' ⊢⟩
  · intro htr hbit
    have hup0 : (mkUpperTriP8 m).testBit (r * (m + 1) + t) = false := by
      rw [testBit_mkUpperTriP8, hdiv, hmod, decide_eq_false (by omega : ¬ r < t), Bool.and_false, Bool.false_and]
    have hbit' : (v1 * Nat.land (v1 * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m)).testBit
        (r * (m + 1) + t) = true := by
      change (Nat.lor (Nat.land (v0 * Nat.land (v0 * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m))
        (mkUpperTriP8 m)) (Nat.land (v1 * Nat.land (v1 * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m))
        (mkLowerTriP8 m))).testBit (r * (m + 1) + t) = true at hbit
      rw [testBit_lor_p8, testBit_land_p8, testBit_land_p8, hup0, Bool.and_false, Bool.false_or,
        Bool.and_eq_true] at hbit
      exact hbit.1
    rw [testBit_kronecker_p8 hm hm10 hv1_lt hr ht, Bool.and_eq_true, hv1_bit r hr, hv1_bit t ht] at hbit'
    exact hbit'

theorem testBit_reqPackedP8 {m B k b' r t : ℕ}
    (hm : 1 ≤ m) (hm10 : m < 2 ^ 10) (hB6 : B < 2 ^ 6)
    (hk : k < B) (hkb : k ≤ b') (hb' : b' < m)
    (hr : r < m) (ht : t < m) (hkr : k ≤ r) (hkt : k ≤ t)
    (hrt : r ≠ t) (hrb : r ≠ b') (htb : t ≠ b') :
    let stride := m * (m + 1)
    let diag := repPowFuelP8 (m + 1) 10 m
    let allOff := Nat.lor (mkUpperTriP8 m) (mkLowerTriP8 m)
    let baseAllLanes := mkBaseAllLanesP8 m B stride diag allOff
    let bRowCol := bRowColExclP8 m b' diag
    (reqPackedP8 B stride baseAllLanes bRowCol b').testBit (k * stride + (r * (m + 1) + t)) = true := by
  intro stride diag allOff baseAllLanes bRowCol
  have hpos_lt : r * (m + 1) + t < stride := by
    have h1 : (r + 1) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) hr
    rw [Nat.succ_mul] at h1; omega
  have hdiv : (r * (m + 1) + t) / (m + 1) = r := by
    rw [mul_comm r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega : t < m + 1), add_zero]
  have hmod : (r * (m + 1) + t) % (m + 1) = t := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : t < m + 1)]
  have hdiag_eq : diag = sparseSumP8 m (m + 1) (fun _ => true) :=
    repPowFuelP8_eq_sparseSum (by omega) hm10
  have hallOff_true : allOff.testBit (r * (m + 1) + t) = true := by
    rw [testBit_lor_p8, testBit_mkUpperTriP8, testBit_mkLowerTriP8, hdiv, hmod]
    rcases lt_or_gt_of_ne hrt with hlt | hgt
    · simp [hr, ht, hlt]
    · simp [hr, hgt]
  have hlane_true : (laneOffDiagP8 m k diag allOff).testBit (r * (m + 1) + t) = true := by
    unfold laneOffDiagP8
    rw [testBit_xor_land_p8, hallOff_true, Bool.true_and, testBit_lor_p8, testBit_fullMask_p8]
    have hrow0 : ¬ (r * (m + 1) + t < k * (m + 1)) := by
      have : k * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) hkr; omega
    have hcol_lt : (Nat.shiftLeft 1 k) - 1 < 2 ^ (m + 1) := by
      change (1 <<< k) - 1 < 2 ^ (m + 1)
      rw [Nat.shiftLeft_eq, one_mul]
      have h1 : 2 ^ k ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    have hcol0 : (((Nat.shiftLeft 1 k) - 1) * diag).testBit (r * (m + 1) + t) = false := by
      rw [hdiag_eq, mul_comm, testBit_sparseSumP8_mul (m + 1) (fun _ => true) _ hcol_lt m r t hr (by omega)]
      rw [Bool.true_and, testBit_fullMask_p8, decide_eq_false (by omega : ¬ t < k)]
    simp only [hrow0, decide_false, Bool.false_or]
    rw [hcol0]; rfl
  have hbase_aux : ∀ (rem k0 acc : ℕ), k0 ≤ k → k < k0 + rem →
      (mkBaseAllLanesAuxP8 m stride diag allOff rem k0 acc).testBit (k * stride + (r * (m + 1) + t)) = true := by
    intro rem
    induction rem with
    | zero => intro k0 acc _ hklt; omega
    | succ rem ih =>
        intro k0 acc hle hklt
        unfold mkBaseAllLanesAuxP8
        by_cases heq : k0 = k
        · subst k0
          have hmon : ∀ (r' k' a : ℕ), a.testBit (k * stride + (r * (m + 1) + t)) = true →
              (mkBaseAllLanesAuxP8 m stride diag allOff r' k' a).testBit (k * stride + (r * (m + 1) + t)) = true := by
            intro r'
            induction r' with
            | zero => intro _ _ ha; exact ha
            | succ r' ih' =>
                intro k' a ha
                unfold mkBaseAllLanesAuxP8
                exact ih' (k' + 1) _ (by rw [testBit_lor_p8, ha, Bool.true_or])
          apply hmon
          rw [testBit_lor_p8, testBit_shiftLeft_p8]
          have hge : k * stride ≤ k * stride + (r * (m + 1) + t) := Nat.le_add_right _ _
          rw [decide_eq_true hge, Bool.true_and, Nat.add_sub_cancel_left, hlane_true, Bool.or_true]
        · exact ih (k0 + 1) _ (by omega) (by omega)
  have hbase_true : baseAllLanes.testBit (k * stride + (r * (m + 1) + t)) = true :=
    hbase_aux B 0 0 (Nat.zero_le k) (by omega)
  have hbRowCol_lt : bRowCol < 2 ^ stride := by
    apply lt_two_pow_of_testBit_eq_false_p8; intro p hp
    dsimp only [bRowCol]; unfold bRowColExclP8
    rw [testBit_lor_p8, testBit_shiftLeft_p8, testBit_fullMask_p8, testBit_shiftLeft_p8,
      testBit_repPowFuelP8 (by omega : 1 ≤ m + 1) 10 m hm10]
    have h1 : (decide (b' * (m + 1) ≤ p) && decide (p - b' * (m + 1) < m)) = false := by
      have hmax : (b' + 1) * (m + 1) ≤ stride := Nat.mul_le_mul_right (m + 1) hb'
      rw [Nat.succ_mul] at hmax
      by_cases hle : b' * (m + 1) ≤ p
      · simp [hle, show ¬ (p - b' * (m + 1) < m) by omega]
      · simp [hle]
    have h2 : (decide (b' ≤ p) && (decide ((p - b') / (m + 1) < m) && decide ((p - b') % (m + 1) = 0))) = false := by
      by_cases hle : b' ≤ p
      · by_cases hlt : (p - b') / (m + 1) < m
        · have hne0 : (p - b') % (m + 1) ≠ 0 := by
            intro h0
            have hdm := Nat.div_add_mod (p - b') (m + 1)
            rw [h0, add_zero] at hdm
            have hq : (p - b') / (m + 1) ≤ m - 1 := by omega
            have hmul : (m + 1) * ((p - b') / (m + 1)) ≤ (m + 1) * (m - 1) := Nat.mul_le_mul_left _ hq
            have hsm : (m + 1) * (m - 1) + b' < m * (m + 1) := by
              have : (m + 1) * (m - 1) + (m + 1) = m * (m + 1) := by
                have hm1 : (m - 1) + 1 = m := by omega
                calc (m + 1) * (m - 1) + (m + 1) = (m + 1) * ((m - 1) + 1) := by ring
                  _ = (m + 1) * m := by rw [hm1]
                  _ = m * (m + 1) := mul_comm _ _
              omega
            omega
          simp [hle, hlt, hne0]
        · simp [hle, hlt]
      · simp [hle]
    rw [h1, h2]; rfl
  have hbRowCol_false : bRowCol.testBit (r * (m + 1) + t) = false := by
    dsimp only [bRowCol]; unfold bRowColExclP8
    rw [testBit_lor_p8, testBit_shiftLeft_p8, testBit_fullMask_p8, testBit_shiftLeft_p8,
      testBit_repPowFuelP8 (by omega : 1 ≤ m + 1) 10 m hm10]
    have h1 : (decide (b' * (m + 1) ≤ r * (m + 1) + t) && decide (r * (m + 1) + t - b' * (m + 1) < m)) = false := by
      rcases lt_or_gt_of_ne hrb with hlt | hgt
      · have hle : (r + 1) * (m + 1) ≤ b' * (m + 1) := Nat.mul_le_mul_right (m + 1) hlt
        rw [Nat.succ_mul] at hle
        simp [show ¬ (b' * (m + 1) ≤ r * (m + 1) + t) by omega]
      · have hle : (b' + 1) * (m + 1) ≤ r * (m + 1) := Nat.mul_le_mul_right (m + 1) hgt
        rw [Nat.succ_mul] at hle
        simp [show ¬ (r * (m + 1) + t - b' * (m + 1) < m) by omega]
    have h2 : (decide (b' ≤ r * (m + 1) + t) &&
        (decide ((r * (m + 1) + t - b') / (m + 1) < m) && decide ((r * (m + 1) + t - b') % (m + 1) = 0))) = false := by
      by_cases hle : b' ≤ r * (m + 1) + t
      · have hne0 : (r * (m + 1) + t - b') % (m + 1) ≠ 0 := by
          intro h0
          rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
          rw [mul_comm (m + 1) q] at hq
          have hsum : r * (m + 1) + t = q * (m + 1) + b' := by omega
          have hmt := congrArg (· % (m + 1)) hsum
          rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt (by omega : t < m + 1), Nat.mod_eq_of_lt (by omega : b' < m + 1)] at hmt
          exact htb hmt
        simp [hle, hne0]
      · simp [hle]
    rw [h1, h2]; rfl
  have hstride_pos : 1 ≤ stride := by
    have : 1 * 2 ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega); omega
  have hpack_excl_false : (dupRepFuelP8 bRowCol stride 6 B).testBit (k * stride + (r * (m + 1) + t)) = false := by
    rw [testBit_dupRepFuelP8 hbRowCol_lt hstride_pos 6 B hB6 k (r * (m + 1) + t) hk hpos_lt, hbRowCol_false]
  unfold reqPackedP8
  rw [testBit_xor_land_p8, hpack_excl_false, Bool.not_false, Bool.and_true]
  split_ifs with hltB
  · rw [testBit_land_p8, hbase_true, Bool.true_and, testBit_fullMask_p8]
    have h1 : (k + 1) * stride ≤ (b' + 1) * stride := Nat.mul_le_mul_right stride (by omega)
    rw [Nat.succ_mul] at h1
    exact decide_eq_true (by omega)
  · exact hbase_true

/-! ## Section 2: `Lut6` Four-Russians + Early-Exit Fallback Checker & Soundness -/

inductive LutP8 where
  | leaf (v : ℕ)
  | node (l r : LutP8)

def addBitP8 (r : ℕ) : LutP8 → LutP8
  | .leaf v => .node (.leaf v) (.leaf (Nat.lor v r))
  | .node l t => .node (addBitP8 r l) (addBitP8 r t)

/-- Note: `r0` is innermost (bit 0 at root), `r5` is outermost (bit 5 at leaves)! -/
def buildLut6P8 (r0 r1 r2 r3 r4 r5 : ℕ) : LutP8 :=
  addBitP8 r5 (addBitP8 r4 (addBitP8 r3 (addBitP8 r2 (addBitP8 r1 (addBitP8 r0 (.leaf 0))))))

def lookupLutP8 (m : ℕ) : LutP8 → ℕ
  | .leaf v => v
  | .node l r =>
      match Nat.land m 1 with
      | 0 => lookupLutP8 (Nat.shiftRight m 1) l
      | _ => lookupLutP8 (Nat.shiftRight m 1) r

def buildTbls6P8 : List ℕ → List LutP8
  | r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: rest =>
      buildLut6P8 r0 r1 r2 r3 r4 r5 :: buildTbls6P8 rest
  | _ => []

def runTbls6P8 (tbls : List LutP8) (m acc : ℕ) : ℕ :=
  match tbls with
  | [] => acc
  | t :: rest => runTbls6P8 rest (Nat.shiftRight m 6) (Nat.lor acc (lookupLutP8 m t))

def packLanesAuxP8 (a0 stride : ℕ) (sa : Bool) (v row : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | rem + 1, k, acc =>
      let acc' := if v.testBit (a0 + k) == sa then Nat.lor acc (Nat.shiftLeft row (k * stride)) else acc
      packLanesAuxP8 a0 stride sa v row rem (k + 1) acc'

def packLanesP8 (a0 B stride : ℕ) (sa : Bool) (v row : ℕ) : ℕ :=
  packLanesAuxP8 a0 stride sa v row B 0 0

def colMaskTrueP8 (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: rest =>
      let tail := Nat.shiftLeft (colMaskTrueP8 b rest) 1
      if v.testBit b then Nat.lor tail 1 else tail

def scanFallbackP8 (a : ℕ) (sa : Bool) (b : ℕ) (sb : Bool) : List (ℕ × ℕ) → ℕ → Bool
  | _, 0 => true
  | [], _ => false
  | (v, row) :: rest, rem =>
      if v.testBit a == sa && v.testBit b == sb then
        scanFallbackP8 a sa b sb rest (Nat.xor rem (Nat.land rem row))
      else
        scanFallbackP8 a sa b sb rest rem

def checkFallbackLanesP8 (a0 stride : ℕ) (sa : Bool) (b : ℕ) (sb : Bool)
    (restPairs : List (ℕ × ℕ)) (laneMask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | remB + 1, k, missing =>
      let laneRem := Nat.land missing laneMask
      let ok := if laneRem == 0 then true else scanFallbackP8 (a0 + k) sa b sb restPairs laneRem
      ok && checkFallbackLanesP8 a0 stride sa b sb restPairs laneMask remB (k + 1)
        (Nat.shiftRight missing stride)

def checkOneBSbP8 (a0 B stride : ℕ) (sa : Bool) (b : ℕ) (sb : Bool)
    (tbls : List LutP8) (restPairs : List (ℕ × ℕ)) (laneMask reqPacked maskB1 : ℕ) : Bool :=
  let acc := runTbls6P8 tbls maskB1 0
  let missing := Nat.xor reqPacked (Nat.land acc reqPacked)
  if missing == 0 then true
  else checkFallbackLanesP8 a0 stride sa b sb restPairs laneMask B 0 missing

def checkBRangeLoopP8 (a0 m B stride : ℕ) (sa : Bool) (vs1 : List ℕ) (allS1Mask : ℕ)
    (diag baseAllLanes laneMask : ℕ)
    (tbls : List LutP8) (restPairs : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | b, cnt + 1 =>
      let b' := b - (a0 + 1)
      let bRowCol := bRowColExclP8 m b' diag
      let reqPacked := reqPackedP8 B stride baseAllLanes bRowCol b'
      let mTrue := colMaskTrueP8 b vs1
      let mFalse := Nat.xor allS1Mask mTrue
      checkOneBSbP8 a0 B stride sa b false tbls restPairs laneMask reqPacked mFalse &&
      checkOneBSbP8 a0 B stride sa b true tbls restPairs laneMask reqPacked mTrue &&
      checkBRangeLoopP8 a0 m B stride sa vs1 allS1Mask diag baseAllLanes laneMask tbls restPairs (b + 1) cnt

def checkChunkSliceP8 (vs : List ℕ) (s1 a0 B : ℕ) (sa : Bool) (bStart bCount : ℕ) : Bool :=
  let m := 511 - a0
  let stride := m * (m + 1)
  let r1 := repPowFuelP8 m 10 m
  let diag := repPowFuelP8 (m + 1) 10 m
  let up := mkUpperTriP8 m
  let lo := mkLowerTriP8 m
  let allOff := Nat.lor up lo
  let rows := vs.map fun v => mkRowSubP8 (Nat.shiftRight v (a0 + 1)) m r1 diag up lo
  let vs1 := vs.take s1
  let rows1 := rows.take s1
  let vs2 := vs.drop s1
  let rows2 := rows.drop s1
  let packed1 := List.zipWith (packLanesP8 a0 B stride sa) vs1 rows1
  let tbls := buildTbls6P8 packed1
  let restPairs := vs2.zip rows2
  let baseAllLanes := mkBaseAllLanesP8 m B stride diag allOff
  let laneMask := (Nat.shiftLeft 1 stride) - 1
  let allS1Mask := (Nat.shiftLeft 1 vs1.length) - 1
  checkBRangeLoopP8 a0 m B stride sa vs1 allS1Mask diag baseAllLanes laneMask tbls restPairs bStart bCount

/-! ### `Lut6` + Fallback Soundness Proofs -/

inductive LutDepthP8 : ℕ → LutP8 → Prop where
  | leaf (v : ℕ) : LutDepthP8 0 (.leaf v)
  | node {d : ℕ} {l r : LutP8} : LutDepthP8 d l → LutDepthP8 d r → LutDepthP8 (d + 1) (.node l r)

theorem addBitP8_depth {d : ℕ} {r : ℕ} {t : LutP8} (hd : LutDepthP8 d t) :
    LutDepthP8 (d + 1) (addBitP8 r t) := by
  induction hd with
  | leaf v => exact .node (.leaf v) (.leaf _)
  | node _ _ ihL ihR => exact .node ihL ihR

theorem land_one_eq_ite_testBit0_p8 (m : ℕ) :
    Nat.land m 1 = if m.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  have hmod : Nat.land m 1 = m % 2 := Nat.and_one_is_mod m
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

theorem lookup_addBitP8 {d : ℕ} {r : ℕ} {t : LutP8} (hd : LutDepthP8 d t) :
    ∀ m : ℕ, lookupLutP8 m (addBitP8 r t) =
      if m.testBit d then Nat.lor (lookupLutP8 m t) r else lookupLutP8 m t := by
  induction hd with
  | leaf v =>
      intro m
      unfold addBitP8 lookupLutP8
      rw [land_one_eq_ite_testBit0_p8]
      cases hm : m.testBit 0 <;> simp [lookupLutP8]
  | @node d' l r hl hr ihL ihR =>
      intro m
      unfold addBitP8 lookupLutP8
      rw [land_one_eq_ite_testBit0_p8]
      have hsh : (Nat.shiftRight m 1).testBit d' = m.testBit (d' + 1) := by
        rw [testBit_shiftRight_p8]
      cases hm : m.testBit 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ihL (Nat.shiftRight m 1), hsh]
      · simp only [↓reduceIte]
        rw [ihR (Nat.shiftRight m 1), hsh]

private theorem testBit_ite_lor_p8 {c : Bool} {x r p : ℕ}
    (h : (if c = true then Nat.lor x r else x).testBit p = true) :
    x.testBit p = true ∨ (c = true ∧ r.testBit p = true) := by
  cases c
  · exact Or.inl (by simpa using h)
  · simp only [↓reduceIte, testBit_lor_p8, Bool.or_eq_true] at h
    rcases h with hx | hr
    · exact Or.inl hx
    · exact Or.inr ⟨rfl, hr⟩

theorem testBit_buildLut6P8 (r0 r1 r2 r3 r4 r5 m p : ℕ) :
    (lookupLutP8 m (buildLut6P8 r0 r1 r2 r3 r4 r5)).testBit p = true →
      (m.testBit 0 = true ∧ r0.testBit p = true) ∨
      (m.testBit 1 = true ∧ r1.testBit p = true) ∨
      (m.testBit 2 = true ∧ r2.testBit p = true) ∨
      (m.testBit 3 = true ∧ r3.testBit p = true) ∨
      (m.testBit 4 = true ∧ r4.testBit p = true) ∨
      (m.testBit 5 = true ∧ r5.testBit p = true) := by
  intro h
  have hd0 : LutDepthP8 0 (.leaf 0) := .leaf 0
  have hd1 := addBitP8_depth (r := r0) hd0
  have hd2 := addBitP8_depth (r := r1) hd1
  have hd3 := addBitP8_depth (r := r2) hd2
  have hd4 := addBitP8_depth (r := r3) hd3
  have hd5 := addBitP8_depth (r := r4) hd4
  unfold buildLut6P8 at h
  rw [lookup_addBitP8 hd5] at h
  rcases testBit_ite_lor_p8 h with h | h5; swap; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
  rw [lookup_addBitP8 hd4] at h
  rcases testBit_ite_lor_p8 h with h | h4; swap; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  rw [lookup_addBitP8 hd3] at h
  rcases testBit_ite_lor_p8 h with h | h3; swap; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  rw [lookup_addBitP8 hd2] at h
  rcases testBit_ite_lor_p8 h with h | h2; swap; exact Or.inr (Or.inr (Or.inl h2))
  rw [lookup_addBitP8 hd1] at h
  rcases testBit_ite_lor_p8 h with h | h1; swap; exact Or.inr (Or.inl h1)
  rw [lookup_addBitP8 hd0] at h
  rcases testBit_ite_lor_p8 h with h | h0; swap; exact Or.inl h0
  simp [lookupLutP8] at h

theorem testBit_colMaskTrueP8 (b : ℕ) :
    ∀ (L : List ℕ) (i : ℕ), (colMaskTrueP8 b L).testBit i =
      if h : i < L.length then L[i].testBit b else false
  | [], i => by simp [colMaskTrueP8]
  | v :: rest, 0 => by
      unfold colMaskTrueP8
      cases hv : v.testBit b
      · simp [hv]
      · simp [hv]
  | v :: rest, i + 1 => by
      unfold colMaskTrueP8
      have ih := testBit_colMaskTrueP8 b rest i
      cases hv : v.testBit b
      · simp only [Bool.false_eq_true, ↓reduceIte, testBit_shiftLeft_p8, show 1 ≤ i + 1 by omega,
          decide_true, Bool.true_and, Nat.add_sub_cancel, ih]
        by_cases hi : i < rest.length
        · simp [hi, show i + 1 < rest.length + 1 by omega]
        · simp [hi, show ¬ (i + 1 < rest.length + 1) by omega]
      · simp only [↓reduceIte, testBit_lor_p8, testBit_shiftLeft_p8, show 1 ≤ i + 1 by omega,
          decide_true, Bool.true_and, Nat.add_sub_cancel, testBit_one_p8,
          show i + 1 ≠ 0 by omega, decide_false, Bool.or_false, ih]
        by_cases hi : i < rest.length
        · simp [hi, show i + 1 < rest.length + 1 by omega]
        · simp [hi, show ¬ (i + 1 < rest.length + 1) by omega]

theorem runTbls6P8_sound (p : ℕ) :
    ∀ (W : List ℕ) (m acc : ℕ),
      (runTbls6P8 (buildTbls6P8 W) m acc).testBit p = true →
        acc.testBit p = true ∨ ∃ i : ℕ, ∃ hi : i < W.length, m.testBit i = true ∧ W[i].testBit p = true
  | [], _, acc, h => Or.inl h
  | [_], _, acc, h => Or.inl h
  | [_, _], _, acc, h => Or.inl h
  | [_, _, _], _, acc, h => Or.inl h
  | [_, _, _, _], _, acc, h => Or.inl h
  | [_, _, _, _, _], _, acc, h => Or.inl h
  | r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: rest, m, acc, h => by
      unfold buildTbls6P8 runTbls6P8 at h
      rcases runTbls6P8_sound p rest (Nat.shiftRight m 6)
          (Nat.lor acc (lookupLutP8 m (buildLut6P8 r0 r1 r2 r3 r4 r5))) h with hacc | ⟨i, hi, hm, hW⟩
      · rw [testBit_lor_p8, Bool.or_eq_true] at hacc
        rcases hacc with ha | hlut
        · exact Or.inl ha
        · right
          rcases testBit_buildLut6P8 r0 r1 r2 r3 r4 r5 m p hlut with
            ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨0, by simp, h1, h2⟩
          · exact ⟨1, by simp, h1, h2⟩
          · exact ⟨2, by simp, h1, h2⟩
          · exact ⟨3, by simp, h1, h2⟩
          · exact ⟨4, by simp, h1, h2⟩
          · exact ⟨5, by simp, h1, h2⟩
      · right
        rw [testBit_shiftRight_p8] at hm
        exact ⟨i + 6, by simp; omega, hm, by simpa using hW⟩

theorem packLanesAuxP8_sound {a0 stride : ℕ} {sa : Bool} {v row : ℕ}
    (hrow : row < 2 ^ stride) {k pos : ℕ} (hpos : pos < stride) :
    ∀ (rem k0 acc : ℕ),
      (packLanesAuxP8 a0 stride sa v row rem k0 acc).testBit (k * stride + pos) = true →
        acc.testBit (k * stride + pos) = true ∨
        (k0 ≤ k ∧ k < k0 + rem ∧ v.testBit (a0 + k) = sa ∧ row.testBit pos = true)
  | 0, _, _, h => Or.inl h
  | rem + 1, k0, acc, h => by
      unfold packLanesAuxP8 at h
      rcases packLanesAuxP8_sound hrow hpos rem (k0 + 1) _ h with hacc | ⟨hge, hlt, hv, hr⟩
      · split_ifs at hacc with hcond
        · rw [testBit_lor_p8, Bool.or_eq_true] at hacc
          rcases hacc with ha | hsh
          · exact Or.inl ha
          · rw [testBit_shiftLeft_p8, Bool.and_eq_true, decide_eq_true_eq] at hsh
            have hk0_eq : k0 = k := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have hge' : stride ≤ k * stride + pos - k0 * stride := by
                  have h1 : (k0 + 1) * stride ≤ k * stride := Nat.mul_le_mul_right stride hlt'
                  rw [Nat.succ_mul] at h1; omega
                have h0 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by decide) hge'))
                rw [h0] at hsh; cases hsh.2
              · have h1 : (k + 1) * stride ≤ k0 * stride := Nat.mul_le_mul_right stride hgt'
                rw [Nat.succ_mul] at h1; omega
            subst hk0_eq
            rw [Nat.add_sub_cancel_left] at hsh
            right
            exact ⟨le_refl _, by omega, by simpa using hcond, hsh.2⟩
        · exact Or.inl hacc
      · right; exact ⟨by omega, by omega, hv, hr⟩

theorem packLanesP8_sound {a0 B stride : ℕ} {sa : Bool} {v row : ℕ}
    (hrow : row < 2 ^ stride) {k pos : ℕ} (hpos : pos < stride)
    (hbit : (packLanesP8 a0 B stride sa v row).testBit (k * stride + pos) = true) :
    k < B ∧ v.testBit (a0 + k) = sa ∧ row.testBit pos = true := by
  rcases packLanesAuxP8_sound hrow hpos B 0 0 hbit with h0 | ⟨_, hlt, hv, hr⟩
  · simp at h0
  · exact ⟨by omega, hv, hr⟩

theorem scanFallbackP8_sound {a : ℕ} {sa : Bool} {b : ℕ} {sb : Bool} {pos : ℕ} :
    ∀ (L : List (ℕ × ℕ)) (rem : ℕ),
      scanFallbackP8 a sa b sb L rem = true →
      rem.testBit pos = true →
      ∃ p ∈ L, p.1.testBit a = sa ∧ p.1.testBit b = sb ∧ p.2.testBit pos = true
  | _, 0, _, hbit => by simp at hbit
  | [], rem + 1, hok, _ => by simp [scanFallbackP8] at hok
  | (v, row) :: rest, rem + 1, hok, hbit => by
      unfold scanFallbackP8 at hok
      by_cases hcond : (v.testBit a == sa && v.testBit b == sb) = true
      · simp only [hcond, ↓reduceIte] at hok
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        by_cases hr : row.testBit pos = true
        · exact ⟨(v, row), List.mem_cons_self, hcond.1, hcond.2, hr⟩
        · have hrf : row.testBit pos = false := Bool.eq_false_iff.mpr hr
          have hbit' : (Nat.xor (rem + 1) (Nat.land (rem + 1) row)).testBit pos = true := by
            rw [testBit_xor_land_p8, hbit, hrf]; rfl
          obtain ⟨p, hp, h1, h2, h3⟩ := scanFallbackP8_sound rest _ hok hbit'
          exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, h3⟩
      · simp only [hcond] at hok
        obtain ⟨p, hp, h1, h2, h3⟩ := scanFallbackP8_sound rest (rem + 1) hok hbit
        exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2, h3⟩

theorem checkFallbackLanesP8_sound {a0 stride : ℕ} {sa : Bool} {b : ℕ} {sb : Bool}
    {restPairs : List (ℕ × ℕ)} {k pos : ℕ} (hpos : pos < stride) :
    ∀ (remB k0 missing : ℕ),
      k0 ≤ k → k < k0 + remB →
      checkFallbackLanesP8 a0 stride sa b sb restPairs ((Nat.shiftLeft 1 stride) - 1) remB k0 missing = true →
      missing.testBit ((k - k0) * stride + pos) = true →
      ∃ p ∈ restPairs, p.1.testBit (a0 + k) = sa ∧ p.1.testBit b = sb ∧ p.2.testBit pos = true
  | 0, _, _, _, hlt, _, _ => by omega
  | remB + 1, k0, missing, hle, hlt, hok, hbit => by
      unfold checkFallbackLanesP8 at hok
      rw [Bool.and_eq_true] at hok
      by_cases heq : k0 = k
      · subst heq
        rw [Nat.sub_self, zero_mul, zero_add] at hbit
        have hrem_bit : (Nat.land missing ((Nat.shiftLeft 1 stride) - 1)).testBit pos = true := by
          rw [testBit_land_p8, hbit, testBit_fullMask_p8, decide_eq_true hpos]; rfl
        have hne0 : (Nat.land missing ((Nat.shiftLeft 1 stride) - 1) == 0) = false := by
          rw [beq_eq_false_iff_ne]
          intro h0; rw [h0] at hrem_bit; simp at hrem_bit
        have hscan := hok.1
        rw [hne0] at hscan
        exact scanFallbackP8_sound restPairs _ hscan hrem_bit
      · have hsub : (k - k0) * stride + pos = ((k - (k0 + 1)) * stride + pos) + stride := by
          have h1 : k - k0 = (k - (k0 + 1)) + 1 := by omega
          rw [h1, Nat.succ_mul]; omega
        have hbit' : (Nat.shiftRight missing stride).testBit ((k - (k0 + 1)) * stride + pos) = true := by
          rw [testBit_shiftRight_p8, ← hsub]; exact hbit
        exact checkFallbackLanesP8_sound hpos remB (k0 + 1) (Nat.shiftRight missing stride)
          (by omega) (by omega) hok.2 hbit'

theorem checkChunkSliceP8_sound {vs : List ℕ} {s1 a0 B bStart bCount : ℕ} {sa : Bool}
    (ha0 : a0 < 511) (hB6 : B < 2 ^ 6)
    (hchk : checkChunkSliceP8 vs s1 a0 B sa bStart bCount = true) :
    ∀ (a b c d : ℕ) (sb qpair : Bool),
      a0 ≤ a → a < a0 + B →
      bStart ≤ b → b < bStart + bCount → b < 512 →
      a < b → a < c → c < d → d < 512 → c ≠ b → d ≠ b →
      ∃ v ∈ vs, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair := by
  intro a b c d sb qpair ha_lo ha_hi hb_lo hb_hi hb_512 hab hac hcd hd_512 hcb hdb
  set m := 511 - a0
  have hm : 1 ≤ m := by omega
  have hm10 : m < 2 ^ 10 := by omega
  set stride := m * (m + 1)
  set r1 := repPowFuelP8 m 10 m
  set diag := repPowFuelP8 (m + 1) 10 m
  set up := mkUpperTriP8 m
  set lo := mkLowerTriP8 m
  set allOff := Nat.lor up lo
  set rows := vs.map fun v => mkRowSubP8 (Nat.shiftRight v (a0 + 1)) m r1 diag up lo
  set vs1 := vs.take s1
  set rows1 := rows.take s1
  set vs2 := vs.drop s1
  set rows2 := rows.drop s1
  set packed1 := List.zipWith (packLanesP8 a0 B stride sa) vs1 rows1
  set tbls := buildTbls6P8 packed1
  set restPairs := vs2.zip rows2
  set baseAllLanes := mkBaseAllLanesP8 m B stride diag allOff
  set laneMask := (Nat.shiftLeft 1 stride) - 1
  set allS1Mask := (Nat.shiftLeft 1 vs1.length) - 1
  have hloop : ∀ (bs cnt : ℕ), bs ≤ b → b < bs + cnt →
      checkBRangeLoopP8 a0 m B stride sa vs1 allS1Mask diag baseAllLanes laneMask tbls restPairs bs cnt = true →
      checkOneBSbP8 a0 B stride sa b sb tbls restPairs laneMask
        (reqPackedP8 B stride baseAllLanes (bRowColExclP8 m (b - (a0 + 1)) diag) (b - (a0 + 1)))
        (if sb then colMaskTrueP8 b vs1 else Nat.xor allS1Mask (colMaskTrueP8 b vs1)) = true := by
    intro bs cnt
    induction cnt generalizing bs with
    | zero => intro h1 h2; omega
    | succ cnt ih =>
        intro h1 h2 hok
        unfold checkBRangeLoopP8 at hok
        simp only [Bool.and_eq_true] at hok
        by_cases heq : bs = b
        · subst heq
          cases sb
          · exact hok.1.1
          · exact hok.1.2
        · exact ih (bs + 1) (by omega) (by omega) hok.2
  have hone := hloop bStart bCount hb_lo hb_hi hchk
  set k := a - a0
  set b' := b - (a0 + 1)
  set c' := c - (a0 + 1)
  set d' := d - (a0 + 1)
  have hk : k < B := by omega
  have hkb : k ≤ b' := by omega
  have hb' : b' < m := by omega
  have hc' : c' < m := by omega
  have hd' : d' < m := by omega
  have hkc : k ≤ c' := by omega
  have hkd : k ≤ d' := by omega
  have hcd' : c' < d' := by omega
  have hcb' : c' ≠ b' := by omega
  have hdb' : d' ≠ b' := by omega
  set rr := if qpair then d' else c'
  set tt := if qpair then c' else d'
  have hrr : rr < m := by cases qpair <;> simpa [rr]
  have htt : tt < m := by cases qpair <;> simpa [tt]
  have hkrr : k ≤ rr := by cases qpair <;> simpa [rr]
  have hktt : k ≤ tt := by cases qpair <;> simpa [tt]
  have hrrtt : rr ≠ tt := by cases qpair <;> simp [rr, tt] <;> omega
  have hrrb' : rr ≠ b' := by cases qpair <;> simpa [rr]
  have httb' : tt ≠ b' := by cases qpair <;> simpa [tt]
  set pos := rr * (m + 1) + tt
  have hpos_lt : pos < stride := by
    have h1 : (rr + 1) * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) hrr
    rw [Nat.succ_mul] at h1; omega
  have hreq_true : (reqPackedP8 B stride baseAllLanes (bRowColExclP8 m b' diag) b').testBit
      (k * stride + pos) = true :=
    testBit_reqPackedP8 hm hm10 hB6 hk hkb hb' hrr htt hkrr hktt hrrtt hrrb' httb'
  have hfrom_vrow : ∀ v : ℕ, v ∈ vs → v.testBit a = sa → v.testBit b = sb →
      (mkRowSubP8 (Nat.shiftRight v (a0 + 1)) m r1 diag up lo).testBit pos = true →
      ∃ v' ∈ vs, v'.testBit a = sa ∧ v'.testBit b = sb ∧ v'.testBit c = qpair ∧ v'.testBit d = qpair := by
    intro v hv hva hvb hrowbit
    refine ⟨v, hv, hva, hvb, ?_⟩
    have hsound := testBit_mkRowSubP8_sound (v := v) (a0 := a0) hm hm10 hrr htt
    cases qpair
    · simp only [Bool.false_eq_true, ↓reduceIte, rr, tt] at hsound hrowbit pos
      obtain ⟨h1, h2⟩ := hsound.1 hcd' hrowbit
      rw [show a0 + 1 + c' = c by omega] at h1
      rw [show a0 + 1 + d' = d by omega] at h2
      exact ⟨h1, h2⟩
    · simp only [↓reduceIte, rr, tt] at hsound hrowbit pos
      obtain ⟨h1, h2⟩ := hsound.2 hcd' hrowbit
      rw [show a0 + 1 + d' = d by omega] at h1
      rw [show a0 + 1 + c' = c by omega] at h2
      exact ⟨h2, h1⟩
  set maskB1 := if sb then colMaskTrueP8 b vs1 else Nat.xor allS1Mask (colMaskTrueP8 b vs1)
  set acc := runTbls6P8 tbls maskB1 0
  set reqP := reqPackedP8 B stride baseAllLanes (bRowColExclP8 m b' diag) b'
  set missing := Nat.xor reqP (Nat.land acc reqP)
  by_cases hacc : acc.testBit (k * stride + pos) = true
  · rcases runTbls6P8_sound (k * stride + pos) packed1 maskB1 0 hacc with h0 | ⟨i, hi, hm_bit, hW_bit⟩
    · simp at h0
    · have hlen_rows : rows.length = vs.length := List.length_map ..
      have hlen_vs1 : vs1.length = min s1 vs.length := List.length_take ..
      have hlen_rows1 : rows1.length = min s1 vs.length := by rw [List.length_take, hlen_rows]
      have hlen_pack : packed1.length = vs1.length := by
        simp [packed1, List.length_zipWith, hlen_vs1, hlen_rows1]
      have hi_vs1 : i < vs1.length := by omega
      have hi_rows1 : i < rows1.length := by omega
      have hget_pack : packed1[i] = packLanesP8 a0 B stride sa vs1[i] rows1[i] := by
        simp [packed1, List.getElem_zipWith]
      rw [hget_pack] at hW_bit
      have hi_vs : i < vs.length := by omega
      have hvs1_eq : vs1[i] = vs[i] := List.getElem_take
      have hrows1_eq : rows1[i] = mkRowSubP8 (Nat.shiftRight vs[i] (a0 + 1)) m r1 diag up lo := by
        simp [rows1, rows]
      rw [hvs1_eq, hrows1_eq] at hW_bit
      have hrow_lt : mkRowSubP8 (Nat.shiftRight vs[i] (a0 + 1)) m r1 diag up lo < 2 ^ stride :=
        mkRowSubP8_lt _ m r1 diag
      obtain ⟨_, hva, hrowbit⟩ := packLanesP8_sound hrow_lt hpos_lt hW_bit
      rw [show a0 + k = a by omega] at hva
      have hvb : vs[i].testBit b = sb := by
        dsimp only [maskB1] at hm_bit
        cases sb
        · simp only [Bool.false_eq_true, ↓reduceIte] at hm_bit
          rw [testBit_xor_p8, testBit_fullMask_p8, decide_eq_true hi_vs1, testBit_colMaskTrueP8,
            dite_eq_left hi_vs1, hvs1_eq] at hm_bit
          cases h : vs[i].testBit b <;> simp [h] at hm_bit; rfl
        · simp only [↓reduceIte, testBit_colMaskTrueP8, hi_vs1, ↓reduceDIte, hvs1_eq] at hm_bit
          exact hm_bit
      exact hfrom_vrow vs[i] (List.getElem_mem hi_vs) hva hvb hrowbit
  · have hacc_f : acc.testBit (k * stride + pos) = false := Bool.eq_false_iff.mpr hacc
    have hmiss_true : missing.testBit (k * stride + pos) = true := by
      dsimp only [missing]
      rw [testBit_xor_p8, testBit_land_p8, hreq_true, hacc_f]; rfl
    have hmiss_ne0 : (missing == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h0; rw [h0] at hmiss_true; simp at hmiss_true
    unfold checkOneBSbP8 at hone
    change (if missing == 0 then true
      else checkFallbackLanesP8 a0 stride sa b sb restPairs laneMask B 0 missing) = true at hone
    rw [hmiss_ne0] at hone
    obtain ⟨⟨v, row⟩, hmem, hva, hvb, hrowbit⟩ :=
      checkFallbackLanesP8_sound hpos_lt B 0 missing (Nat.zero_le k) (by omega) hone (by simpa using hmiss_true)
    rw [show a0 + k = a by omega] at hva
    -- Show `v ∈ vs` and `row = mkRowSubP8 (v >>> (a0 + 1)) ...`!
    have hmem_zip : ∃ i : ℕ, ∃ hi : i < restPairs.length, restPairs[i] = (v, row) :=
      List.getElem_of_mem hmem
    obtain ⟨i, hi, hget⟩ := hmem_zip
    have hlen_rows : rows.length = vs.length := List.length_map ..
    have hi_vs2 : i < vs2.length := by
      have : restPairs.length = min vs2.length rows2.length := List.length_zip ..
      omega
    have hi_rows2 : i < rows2.length := by
      have : restPairs.length = min vs2.length rows2.length := List.length_zip ..
      omega
    have hv_eq : v = vs2[i] := by
      have h1 : restPairs[i] = (vs2[i], rows2[i]) := List.getElem_zip
      rw [h1] at hget; exact (Prod.mk.inj hget).1.symm
    have hrow_eq : row = rows2[i] := by
      have h1 : restPairs[i] = (vs2[i], rows2[i]) := List.getElem_zip
      rw [h1] at hget; exact (Prod.mk.inj hget).2.symm
    have hi_vs : s1 + i < vs.length := by
      have : vs2.length = vs.length - s1 := List.length_drop ..
      omega
    have hv_eq2 : v = vs[s1 + i] := by rw [hv_eq]; exact List.getElem_drop
    have hrow_eq2 : row = mkRowSubP8 (Nat.shiftRight vs[s1 + i] (a0 + 1)) m r1 diag up lo := by
      rw [hrow_eq]; simp [rows2, rows]
    rw [hv_eq2] at hva hvb
    rw [hrow_eq2] at hrowbit
    exact hfrom_vrow vs[s1 + i] (List.getElem_mem hi_vs) hva hvb hrowbit

/-! ## Section 3: 4-Coordinate Symmetry Reduction (`a = min`, Pigeonhole) -/

theorem all16_quad_of_ordered_p8 (vs : List ℕ)
    (hord : ∀ (a b c d : ℕ) (sa sb qpair : Bool),
      a < b → b < 512 → a < c → c < d → d < 512 → c ≠ b → d ≠ b →
      ∃ v ∈ vs, v.testBit a = sa ∧ v.testBit b = sb ∧ v.testBit c = qpair ∧ v.testBit d = qpair)
    (a b c d : Fin 512)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (sa sb sc sd : Bool) :
    ∃ v ∈ vs, v.testBit a.val = sa ∧ v.testBit b.val = sb ∧
      v.testBit c.val = sc ∧ v.testBit d.val = sd := by
  have hmin : ∀ (p q r s : Fin 512) (sp sq sr ss : Bool),
      p.val < q.val → p.val < r.val → p.val < s.val →
      q ≠ r → q ≠ s → r ≠ s →
      ∃ v ∈ vs, v.testBit p.val = sp ∧ v.testBit q.val = sq ∧
        v.testBit r.val = sr ∧ v.testBit s.val = ss := by
    intro p q r s sp sq sr ss hpq hpr hps hqr hqs hrs
    have hpair : ∀ (x y z : Fin 512) (sx sy : Bool),
        p.val < x.val → p.val < y.val → p.val < z.val →
        y ≠ x → z ≠ x → y ≠ z →
        ∃ v ∈ vs, v.testBit p.val = sp ∧ v.testBit x.val = sx ∧
          v.testBit y.val = sy ∧ v.testBit z.val = sy := by
      intro x y z sx sy hpx hpy hpz hyx hzx hyz
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hyz) with hlt | hgt
      · exact hord p.val x.val y.val z.val sp sx sy hpx x.isLt hpy hlt z.isLt
          (Fin.val_ne_of_ne hyx) (Fin.val_ne_of_ne hzx)
      · obtain ⟨v, hv, h1, h2, h3, h4⟩ := hord p.val x.val z.val y.val sp sx sy hpx x.isLt hpz hgt y.isLt
          (Fin.val_ne_of_ne hzx) (Fin.val_ne_of_ne hyx)
        exact ⟨v, hv, h1, h2, h4, h3⟩
    by_cases h1 : sr = ss
    · subst h1
      exact hpair q r s sq sr hpq hpr hps hqr.symm hqs.symm hrs
    · by_cases h2 : sq = ss
      · subst h2
        obtain ⟨v, hv, hp, hr, hq, hs⟩ := hpair r q s sr sq hpr hpq hps hqr hrs.symm hqs
        exact ⟨v, hv, hp, hq, hr, hs⟩
      · have h3 : sq = sr := by cases sq <;> cases sr <;> cases ss <;> simp_all
        subst h3
        obtain ⟨v, hv, hp, hs, hq, hr⟩ := hpair s q r ss sq hps hpq hpr hqs hrs hqr
        exact ⟨v, hv, hp, hq, hr, hs⟩
  have h1 := Fin.val_ne_of_ne hab
  have h2 := Fin.val_ne_of_ne hac
  have h3 := Fin.val_ne_of_ne had
  have h4 := Fin.val_ne_of_ne hbc
  have h5 := Fin.val_ne_of_ne hbd
  have h6 := Fin.val_ne_of_ne hcd
  by_cases ha : a.val < b.val ∧ a.val < c.val ∧ a.val < d.val
  · exact hmin a b c d sa sb sc sd ha.1 ha.2.1 ha.2.2 hbc hbd hcd
  · by_cases hb : b.val < a.val ∧ b.val < c.val ∧ b.val < d.val
    · obtain ⟨v, hv, hvb, hva, hvc, hvd⟩ := hmin b a c d sb sa sc sd hb.1 hb.2.1 hb.2.2 hac had hcd
      exact ⟨v, hv, hva, hvb, hvc, hvd⟩
    · by_cases hc : c.val < a.val ∧ c.val < b.val ∧ c.val < d.val
      · obtain ⟨v, hv, hvc, hva, hvb, hvd⟩ := hmin c a b d sc sa sb sd hc.1 hc.2.1 hc.2.2 hab had hbd
        exact ⟨v, hv, hva, hvb, hvc, hvd⟩
      · have hd : d.val < a.val ∧ d.val < b.val ∧ d.val < c.val := by omega
        obtain ⟨v, hv, hvd, hva, hvb, hvc⟩ := hmin d a b c sd sa sb sc hd.1 hd.2.1 hd.2.2 hab hac hbc
        exact ⟨v, hv, hva, hvb, hvc, hvd⟩

/-! ## Section 4: Pure-Kernel `secp256k1` Arithmetic Progressions (`K0_hi, K1_hi, K0_lo, K1_lo`) -/

def powModLoopP8 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, exp, acc =>
      let acc' := if exp % 2 = 1 then (acc * base) % Secp256k1.p else acc
      powModLoopP8 fuel ((base * base) % Secp256k1.p) (exp / 2) acc'

def invModP8 (a : ℕ) : ℕ :=
  powModLoopP8 256 (a % Secp256k1.p) (Secp256k1.p - 2) 1

def batchInvFwdP8 : List ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) × ℕ
  | [], acc, out => (out, acc)
  | d :: ds, acc, out =>
      let d' := d % Secp256k1.p
      batchInvFwdP8 ds ((acc * d') % Secp256k1.p) ((d', acc) :: out)

def batchInvBwdP8 : List (ℕ × ℕ) → ℕ → List ℕ → List ℕ
  | [], _, out => out
  | (d, pref) :: rest, invAll, out =>
      let inv_d := (invAll * pref) % Secp256k1.p
      let invAll' := (invAll * d) % Secp256k1.p
      batchInvBwdP8 rest invAll' (inv_d :: out)

def batchInvP8 (ds : List ℕ) : List ℕ :=
  let (revPairs, totalProd) := batchInvFwdP8 ds 1 []
  batchInvBwdP8 revPairs (invModP8 totalProd) []

def jacDblListP8 : ℕ → (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | n + 1, P => P :: jacDblListP8 n (jacDbl P)

def jacAddStepListP8 : ℕ → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | 0, _, _ => []
  | n + 1, cur, step => cur :: jacAddStepListP8 n (jacAdd cur step) step

def jacToAffBatchP8 (Js : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ) :=
  let invs := batchInvP8 (Js.map fun J => J.2.2)
  Js.zipWith (fun J invZ =>
    let z2 := (invZ * invZ) % Secp256k1.p
    let z3 := (z2 * invZ) % Secp256k1.p
    ((J.1 * z2) % Secp256k1.p, (J.2.1 * z3) % Secp256k1.p)) invs

def checkAffDblP8 (P₁ P₂ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let s := (3 * ((x₁ * x₁) % Secp256k1.p)) % Secp256k1.p
  let d := (2 * y₁) % Secp256k1.p
  decide (x₂ < Secp256k1.p) && decide (y₂ < Secp256k1.p) && decide (y₁ ≠ 0) &&
  decide ((s * s) % Secp256k1.p = (((d * d) % Secp256k1.p) * ((x₂ + 2 * x₁) % Secp256k1.p)) % Secp256k1.p) &&
  decide ((d * ((y₂ + y₁) % Secp256k1.p)) % Secp256k1.p = (s * msub x₁ x₂) % Secp256k1.p)

def checkAffAddP8 (P₁ P₂ P₃ : ℕ × ℕ) : Bool :=
  let (x₁, y₁) := P₁
  let (x₂, y₂) := P₂
  let (x₃, y₃) := P₃
  let s := msub y₂ y₁
  let d := msub x₂ x₁
  decide (x₃ < Secp256k1.p) && decide (y₃ < Secp256k1.p) && decide (x₁ ≠ x₂) &&
  decide ((s * s) % Secp256k1.p = (((d * d) % Secp256k1.p) * ((x₃ + x₁ + x₂) % Secp256k1.p)) % Secp256k1.p) &&
  decide ((d * ((y₃ + y₁) % Secp256k1.p)) % Secp256k1.p = (s * msub x₁ x₃) % Secp256k1.p)

def checkPowsChainP8 : List (ℕ × ℕ) → Bool
  | [] => true
  | [(x, y)] => decide (x < Secp256k1.p) && decide (y < Secp256k1.p) && decide (y ≠ 0)
  | p1 :: p2 :: rest =>
      decide (p1.1 < Secp256k1.p) && decide (p1.2 < Secp256k1.p) && decide (p1.2 ≠ 0) &&
      checkAffDblP8 p1 p2 && checkPowsChainP8 (p2 :: rest)

def checkStepChainP8 (step : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | p1 :: p2 :: rest => checkAffAddP8 p1 step p2 && checkStepChainP8 step (p2 :: rest)

def ptBits512P8 (pt : ℕ × ℕ) : ℕ := pt.1 ||| (pt.2 <<< 256)

def secpPows256P8 : List (ℕ × ℕ) :=
  jacToAffBatchP8 (jacDblListP8 256 (Secp256k1.Gx, Secp256k1.Gy, 1))

def ptG_P8 : ℕ × ℕ := (Secp256k1.Gx, Secp256k1.Gy)
def ptNegG_P8 : ℕ × ℕ := (Secp256k1.Gx, Secp256k1.p - Secp256k1.Gy)
def pt2_128_P8 : ℕ × ℕ := secpPows256P8.getD 128 (0, 0)
def ptNeg2_128_P8 : ℕ × ℕ := (pt2_128_P8.1, Secp256k1.p - pt2_128_P8.2)
def pt2_255_P8 : ℕ × ℕ := secpPows256P8.getD 255 (0, 0)

def affAddComputeP8 (P₁ P₂ : ℕ × ℕ) : ℕ × ℕ :=
  let inv := invModP8 (msub P₂.1 P₁.1)
  let lam := (msub P₂.2 P₁.2 * inv) % Secp256k1.p
  let x3 := msub (msub ((lam * lam) % Secp256k1.p) P₁.1) P₂.1
  let y3 := msub ((lam * msub P₁.1 x3) % Secp256k1.p) P₁.2
  (x3, y3)

def pt2_255_sub1_P8 : ℕ × ℕ := affAddComputeP8 pt2_255_P8 ptNegG_P8

def genProgPtsP8 (P0 step : ℕ × ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  jacToAffBatchP8 (jacAddStepListP8 n (P0.1, P0.2, 1) (step.1, step.2, 1))

def ptsK0HiP8 : List (ℕ × ℕ) := genProgPtsP8 pt2_255_P8 ptG_P8 448
def ptsK1HiP8 : List (ℕ × ℕ) := genProgPtsP8 pt2_255_sub1_P8 ptNegG_P8 448
def ptsK0LoP8 : List (ℕ × ℕ) := genProgPtsP8 pt2_255_P8 pt2_128_P8 480
def ptsK1LoP8 : List (ℕ × ℕ) := genProgPtsP8 pt2_255_sub1_P8 ptNeg2_128_P8 448

def vsK0HiP8 : List ℕ := ptsK0HiP8.map ptBits512P8
def vsK1HiP8 : List ℕ := ptsK1HiP8.map ptBits512P8
def vsK0LoP8 : List ℕ := ptsK0LoP8.map ptBits512P8
def vsK1LoP8 : List ℕ := ptsK1LoP8.map ptBits512P8

/-! ### EC Verification Theorems (`< 0.5s` Pure Kernel!) -/

private theorem secpPows256P8_len : secpPows256P8.length = 256 := by decide +kernel
private theorem secpPows256P8_head : secpPows256P8.head? = some ptG_P8 := by decide +kernel
private theorem secpPows256P8_ok : checkPowsChainP8 secpPows256P8 = true := by decide +kernel
private theorem pt2_255_sub1_P8_ok : checkAffAddP8 pt2_255_P8 ptNegG_P8 pt2_255_sub1_P8 = true := by decide +kernel

private theorem ptsK0HiP8_len : ptsK0HiP8.length = 448 := by decide +kernel
private theorem ptsK0HiP8_head : ptsK0HiP8.head? = some pt2_255_P8 := by decide +kernel
private theorem ptsK0HiP8_ok : checkStepChainP8 ptG_P8 ptsK0HiP8 = true := by decide +kernel

private theorem ptsK1HiP8_len : ptsK1HiP8.length = 448 := by decide +kernel
private theorem ptsK1HiP8_head : ptsK1HiP8.head? = some pt2_255_sub1_P8 := by decide +kernel
private theorem ptsK1HiP8_ok : checkStepChainP8 ptNegG_P8 ptsK1HiP8 = true := by decide +kernel

private theorem ptsK0LoP8_len : ptsK0LoP8.length = 480 := by decide +kernel
private theorem ptsK0LoP8_head : ptsK0LoP8.head? = some pt2_255_P8 := by decide +kernel
private theorem ptsK0LoP8_ok : checkStepChainP8 pt2_128_P8 ptsK0LoP8 = true := by decide +kernel

private theorem ptsK1LoP8_len : ptsK1LoP8.length = 448 := by decide +kernel
private theorem ptsK1LoP8_head : ptsK1LoP8.head? = some pt2_255_sub1_P8 := by decide +kernel
private theorem ptsK1LoP8_ok : checkStepChainP8 ptNeg2_128_P8 ptsK1LoP8 = true := by decide +kernel

private theorem msub_cast_p8 (a b : ℕ) :
    ((msub a b : ℕ) : ZMod Secp256k1.p) = (a : ZMod Secp256k1.p) - (b : ZMod Secp256k1.p) := by
  unfold msub
  have hbp : b % Secp256k1.p ≤ Secp256k1.p := le_of_lt (Nat.mod_lt b Secp256k1.p_prime.pos)
  have hle : b % Secp256k1.p ≤ a % Secp256k1.p + Secp256k1.p :=
    le_trans hbp (Nat.le_add_left Secp256k1.p (a % Secp256k1.p))
  rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
    ZMod.natCast_self, add_zero]

private theorem zmod_eq_of_mod_eq_p8 {a b : ℕ} (h : a % Secp256k1.p = b % Secp256k1.p) :
    (a : ZMod Secp256k1.p) = (b : ZMod Secp256k1.p) := by
  rw [← ZMod.natCast_mod a Secp256k1.p, ← ZMod.natCast_mod b Secp256k1.p, h]

private theorem two_ne_zero_zmod_p8 : (2 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
  have hle : Secp256k1.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hgt : 2 < Secp256k1.p := by decide
  omega

private theorem affDblP8_sound {P₁ P₂ : ℕ × ℕ}
    (hy₁ : P₁.2 < Secp256k1.p)
    (hns₁ : affCurve.Nonsingular (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p))
    (hstep : checkAffDblP8 P₁ P₂ = true) :
    P₂.1 < Secp256k1.p ∧ P₂.2 < Secp256k1.p ∧
    ∃ hns₂ : affCurve.Nonsingular (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p) hns₁) +
        (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p) hns₁) =
        WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p) hns₂ := by
  rcases P₁ with ⟨x₁, y₁⟩; rcases P₂ with ⟨x₂, y₂⟩
  dsimp only at hy₁ hns₁ ⊢
  unfold checkAffDblP8 at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₂, hy₂⟩, hy₁_ne0⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₂, hy₂, ?_⟩
  have hy₁_z_ne : (y₁ : ZMod Secp256k1.p) ≠ 0 := by
    intro h0; have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hy₁, ZMod.val_zero] at hv; exact hy₁_ne0 hv
  have h2y₁_ne : (2 : ZMod Secp256k1.p) * (y₁ : ZMod Secp256k1.p) ≠ 0 :=
    mul_ne_zero two_ne_zero_zmod_p8 hy₁_z_ne
  have hnegY : affCurve.negY (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) = -(y₁ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.negY]; have ha1 : affCurve.a₁ = 0 := rfl; have ha3 : affCurve.a₃ = 0 := rfl
    rw [ha1, ha3]; ring
  have hyneg : (y₁ : ZMod Secp256k1.p) ≠ affCurve.negY (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) := by
    rw [hnegY]; intro heq; apply h2y₁_ne; linear_combination heq
  have hadd := WeierstrassCurve.Affine.Point.add_of_Y_ne hyneg (h₁ := hns₁) (h₂ := hns₁)
  have hsl : affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) =
      3 * (x₁ : ZMod Secp256k1.p) ^ 2 / (2 * (y₁ : ZMod Secp256k1.p)) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, hnegY]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha2 : affCurve.a₂ = 0 := rfl; have ha4 : affCurve.a₄ = 0 := rfl
    rw [ha1, ha2, ha4]; congr 1 <;> ring
  have hX_z : (3 * ((x₁ : ZMod Secp256k1.p) * (x₁ : ZMod Secp256k1.p))) * (3 * ((x₁ : ZMod Secp256k1.p) * (x₁ : ZMod Secp256k1.p))) =
      ((2 * (y₁ : ZMod Secp256k1.p)) * (2 * (y₁ : ZMod Secp256k1.p))) * ((x₂ : ZMod Secp256k1.p) + 2 * (x₁ : ZMod Secp256k1.p)) := by
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat] using zmod_eq_of_mod_eq_p8 hX_mod
  have hY_z : (2 * (y₁ : ZMod Secp256k1.p)) * ((y₂ : ZMod Secp256k1.p) + (y₁ : ZMod Secp256k1.p)) =
      (3 * ((x₁ : ZMod Secp256k1.p) * (x₁ : ZMod Secp256k1.p))) * ((x₁ : ZMod Secp256k1.p) - (x₂ : ZMod Secp256k1.p)) := by
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, Nat.cast_ofNat, msub_cast_p8] using zmod_eq_of_mod_eq_p8 hY_mod
  have haddX_eq : affCurve.addX (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p)
      (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)) = (x₂ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha2 : affCurve.a₂ = 0 := rfl; rw [ha1, ha2]
    field_simp [two_ne_zero_zmod_p8, hy₁_z_ne]; linear_combination hX_z
  have haddY_eq : affCurve.addY (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)
      (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)) = (y₂ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, haddX_eq, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha3 : affCurve.a₃ = 0 := rfl; rw [ha1, ha3]
    field_simp [two_ne_zero_zmod_p8, hy₁_z_ne]; linear_combination -hY_z
  have hns_add := WeierstrassCurve.Affine.nonsingular_add hns₁ hns₁ (fun ⟨_, h⟩ => hyneg h)
  have hns₂ : affCurve.Nonsingular (x₂ : ZMod Secp256k1.p) (y₂ : ZMod Secp256k1.p) := by
    rw [← haddX_eq, ← haddY_eq]; exact hns_add
  refine ⟨hns₂, ?_⟩
  rw [hadd]
  have hsome_eq : ∀ {a₁ a₂ b₁ b₂ : ZMod Secp256k1.p} {ha : affCurve.Nonsingular a₁ b₁} {hb : affCurve.Nonsingular a₂ b₂},
      a₁ = a₂ → b₁ = b₂ → WeierstrassCurve.Affine.Point.some a₁ b₁ ha = WeierstrassCurve.Affine.Point.some a₂ b₂ hb := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hsome_eq haddX_eq haddY_eq

private theorem affAddP8_sound {P₁ P₂ P₃ : ℕ × ℕ}
    (hx₁ : P₁.1 < Secp256k1.p) (hx₂ : P₂.1 < Secp256k1.p)
    (hns₁ : affCurve.Nonsingular (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p))
    (hns₂ : affCurve.Nonsingular (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p))
    (hstep : checkAffAddP8 P₁ P₂ P₃ = true) :
    P₃.1 < Secp256k1.p ∧ P₃.2 < Secp256k1.p ∧
    ∃ hns₃ : affCurve.Nonsingular (P₃.1 : ZMod Secp256k1.p) (P₃.2 : ZMod Secp256k1.p),
      (WeierstrassCurve.Affine.Point.some (P₁.1 : ZMod Secp256k1.p) (P₁.2 : ZMod Secp256k1.p) hns₁) +
        (WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p) hns₂) =
        WeierstrassCurve.Affine.Point.some (P₃.1 : ZMod Secp256k1.p) (P₃.2 : ZMod Secp256k1.p) hns₃ := by
  rcases P₁ with ⟨x₁, y₁⟩; rcases P₂ with ⟨x₂, y₂⟩; rcases P₃ with ⟨x₃, y₃⟩
  dsimp only at hx₁ hx₂ hns₁ hns₂ ⊢
  unfold checkAffAddP8 at hstep
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨hx₃, hy₃⟩, hxne⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hx₃, hy₃, ?_⟩
  have hx_z_ne : (x₁ : ZMod Secp256k1.p) ≠ (x₂ : ZMod Secp256k1.p) := by
    intro heq; have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hx₁, ZMod.val_natCast_of_lt hx₂] at hv; exact hxne hv
  have hd_ne : (x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p) ≠ 0 := sub_ne_zero.mpr hx_z_ne.symm
  have hadd := WeierstrassCurve.Affine.Point.add_some (fun hxy => hx_z_ne hxy.1) (h₁ := hns₁) (h₂ := hns₂)
  have hsl : affCurve.slope (x₁ : ZMod Secp256k1.p) (x₂ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₂ : ZMod Secp256k1.p) =
      ((y₂ : ZMod Secp256k1.p) - (y₁ : ZMod Secp256k1.p)) / ((x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p)) := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx_z_ne]
    rw [show (y₁ : ZMod Secp256k1.p) - (y₂ : ZMod Secp256k1.p) = -((y₂ : ZMod Secp256k1.p) - (y₁ : ZMod Secp256k1.p)) by ring,
      show (x₁ : ZMod Secp256k1.p) - (x₂ : ZMod Secp256k1.p) = -((x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p)) by ring,
      neg_div_neg_eq]
  have hX_z : ((y₂ : ZMod Secp256k1.p) - (y₁ : ZMod Secp256k1.p)) * ((y₂ : ZMod Secp256k1.p) - (y₁ : ZMod Secp256k1.p)) =
      (((x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p)) * ((x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p))) *
      ((x₃ : ZMod Secp256k1.p) + (x₁ : ZMod Secp256k1.p) + (x₂ : ZMod Secp256k1.p)) := by
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, msub_cast_p8] using zmod_eq_of_mod_eq_p8 hX_mod
  have hY_z : ((x₂ : ZMod Secp256k1.p) - (x₁ : ZMod Secp256k1.p)) * ((y₃ : ZMod Secp256k1.p) + (y₁ : ZMod Secp256k1.p)) =
      ((y₂ : ZMod Secp256k1.p) - (y₁ : ZMod Secp256k1.p)) * ((x₁ : ZMod Secp256k1.p) - (x₃ : ZMod Secp256k1.p)) := by
    simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_add, msub_cast_p8] using zmod_eq_of_mod_eq_p8 hY_mod
  have haddX_eq : affCurve.addX (x₁ : ZMod Secp256k1.p) (x₂ : ZMod Secp256k1.p)
      (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₂ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₂ : ZMod Secp256k1.p)) = (x₃ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.addX, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha2 : affCurve.a₂ = 0 := rfl; rw [ha1, ha2]
    field_simp [hd_ne]; linear_combination hX_z
  have haddY_eq : affCurve.addY (x₁ : ZMod Secp256k1.p) (x₂ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p)
      (affCurve.slope (x₁ : ZMod Secp256k1.p) (x₂ : ZMod Secp256k1.p) (y₁ : ZMod Secp256k1.p) (y₂ : ZMod Secp256k1.p)) = (y₃ : ZMod Secp256k1.p) := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, haddX_eq, hsl]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha3 : affCurve.a₃ = 0 := rfl; rw [ha1, ha3]
    field_simp [hd_ne]; linear_combination -hY_z
  have hns_add := WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ (fun ⟨hx, _⟩ => hx_z_ne hx)
  have hns₃ : affCurve.Nonsingular (x₃ : ZMod Secp256k1.p) (y₃ : ZMod Secp256k1.p) := by
    rw [← haddX_eq, ← haddY_eq]; exact hns_add
  refine ⟨hns₃, ?_⟩
  rw [hadd]
  have hsome_eq : ∀ {a₁ a₂ b₁ b₂ : ZMod Secp256k1.p} {ha : affCurve.Nonsingular a₁ b₁} {hb : affCurve.Nonsingular a₂ b₂},
      a₁ = a₂ → b₁ = b₂ → WeierstrassCurve.Affine.Point.some a₁ b₁ ha = WeierstrassCurve.Affine.Point.some a₂ b₂ hb := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hsome_eq haddX_eq haddY_eq

private theorem negPointP8_sound {P : ℕ × ℕ} {x : ZMod Secp256k1.n}
    (hx : P.1 < Secp256k1.p) (hy : P.2 < Secp256k1.p) (hy0 : P.2 ≠ 0)
    {hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p)}
    (hpt : (x • Secp256k1.gen).1 = WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns) :
    P.1 < Secp256k1.p ∧ Secp256k1.p - P.2 < Secp256k1.p ∧
    ∃ hns' : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) ((Secp256k1.p - P.2 : ℕ) : ZMod Secp256k1.p),
      ((-x) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) ((Secp256k1.p - P.2 : ℕ) : ZMod Secp256k1.p) hns' := by
  have hny_cast : ((Secp256k1.p - P.2 : ℕ) : ZMod Secp256k1.p) = -(P.2 : ZMod Secp256k1.p) := by
    rw [Nat.cast_sub (le_of_lt hy), ZMod.natCast_self, zero_sub]
  have hns' : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) ((Secp256k1.p - P.2 : ℕ) : ZMod Secp256k1.p) := by
    rw [hny_cast]
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero curve_Δ_ne_zero).mp ?_
    have heq := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq ⊢
    have ha1 : affCurve.a₁ = 0 := rfl; have ha2 : affCurve.a₂ = 0 := rfl
    have ha3 : affCurve.a₃ = 0 := rfl; have ha4 : affCurve.a₄ = 0 := rfl
    have ha6 : affCurve.a₆ = 7 := rfl
    rw [ha1, ha2, ha3, ha4, ha6] at heq ⊢
    simpa [neg_sq] using heq
  refine ⟨hx, by omega, hns', ?_⟩
  rw [neg_smul]
  change -((x • Secp256k1.gen).1) = _
  rw [hpt, WeierstrassCurve.Affine.Point.neg_some]
  have hny : affCurve.negY (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) =
      ((Secp256k1.p - P.2 : ℕ) : ZMod Secp256k1.p) := by
    rw [hny_cast, WeierstrassCurve.Affine.negY]
    have ha1 : affCurve.a₁ = 0 := rfl; have ha3 : affCurve.a₃ = 0 := rfl
    rw [ha1, ha3]; ring
  have hsome_eq : ∀ {a b₁ b₂ : ZMod Secp256k1.p} {ha : affCurve.Nonsingular a b₁} {hb : affCurve.Nonsingular a b₂},
      b₁ = b₂ → WeierstrassCurve.Affine.Point.some a b₁ ha = WeierstrassCurve.Affine.Point.some a b₂ hb := by
    rintro _ _ _ _ _ rfl; rfl
  exact hsome_eq hny

private theorem powsChainP8_represents_aux :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ),
      checkPowsChainP8 L = true →
      (match L with
       | [] => True
       | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧ P.2 ≠ 0 ∧
           ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
             ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 =
               WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns) →
      ∀ (t : ℕ) (ht : t < L.length),
        L[t].1 < Secp256k1.p ∧ L[t].2 < Secp256k1.p ∧ L[t].2 ≠ 0 ∧
        ∃ hns : affCurve.Nonsingular (L[t].1 : ZMod Secp256k1.p) (L[t].2 : ZMod Secp256k1.p),
          (((k * 2 ^ t : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
            WeierstrassCurve.Affine.Point.some (L[t].1 : ZMod Secp256k1.p) (L[t].2 : ZMod Secp256k1.p) hns
  | [], _, _, _, _, ht => by simp at ht
  | [P], k, _, hhd, t, ht => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; simpa using hhd
  | P₁ :: P₂ :: rest, k, hchk, hhd, t, ht => by
      unfold checkPowsChainP8 at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      cases t with
      | zero => simpa using hhd
      | succ t' =>
          obtain ⟨_, hy₁, _, hns₁, hpt₁⟩ := hhd
          obtain ⟨hx₂, hy₂, hns₂, hdbl⟩ := affDblP8_sound hy₁ hns₁ hchk.1.2
          have hy2_ne : P₂.2 ≠ 0 := by
            cases rest with
            | nil =>
                unfold checkPowsChainP8 at hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.2.2
            | cons _ _ =>
                unfold checkPowsChainP8 at hchk
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.2.1.1.2
          have hpt₂ : (((2 * k : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p) hns₂ := by
            have h2k : ((2 * k : ℕ) : ZMod Secp256k1.n) = (k : ZMod Secp256k1.n) + (k : ZMod Secp256k1.n) := by
              push_cast; ring
            rw [h2k, add_smul]
            change ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 + ((k : ZMod Secp256k1.n) • Secp256k1.gen).1 = _
            rw [hpt₁, hdbl]
          have hrec := powsChainP8_represents_aux (P₂ :: rest) (2 * k) hchk.2
            ⟨hx₂, hy₂, hy2_ne, hns₂, hpt₂⟩ t' (by simp only [List.length_cons] at ht ⊢; omega)
          have hpow : 2 * k * 2 ^ t' = k * 2 ^ (t' + 1) := by ring
          rw [hpow] at hrec
          simpa using hrec

private theorem secpPows256P8_represents (t : ℕ) (ht : t < 256) :
    (secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).1 < Secp256k1.p ∧
    (secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).2 < Secp256k1.p ∧
    (secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).2 ≠ 0 ∧
    ∃ hns : affCurve.Nonsingular
        ((secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).1 : ZMod Secp256k1.p)
        ((secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).2 : ZMod Secp256k1.p),
      (((2 ^ t : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some
          ((secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).1 : ZMod Secp256k1.p)
          ((secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht)).2 : ZMod Secp256k1.p) hns := by
  have hhd : match secpPows256P8 with
      | [] => True
      | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧ P.2 ≠ 0 ∧
          ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
            ((1 : ZMod Secp256k1.n) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns := by
    cases hL : secpPows256P8 with
    | nil => trivial
    | cons P rest =>
        have hP : P = ptG_P8 := by
          have := secpPows256P8_head; rw [hL] at this; exact Option.some.inj this
        subst hP
        refine ⟨by decide, by decide, by decide, Secp256k1.G_nonsingular, ?_⟩
        rw [one_smul]; rfl
  have h := powsChainP8_represents_aux secpPows256P8 1 secpPows256P8_ok hhd t
    (by rw [secpPows256P8_len]; exact ht)
  simpa only [one_mul] using h

private theorem stepChainP8_represents_aux (step : ℕ × ℕ) (d : ZMod Secp256k1.n)
    (hsx : step.1 < Secp256k1.p)
    {hnsS : affCurve.Nonsingular (step.1 : ZMod Secp256k1.p) (step.2 : ZMod Secp256k1.p)}
    (hstep_pt : (d • Secp256k1.gen).1 =
      WeierstrassCurve.Affine.Point.some (step.1 : ZMod Secp256k1.p) (step.2 : ZMod Secp256k1.p) hnsS) :
    ∀ (L : List (ℕ × ℕ)) (k0 : ZMod Secp256k1.n),
      checkStepChainP8 step L = true →
      (match L with
       | [] => True
       | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧
           ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
             (k0 • Secp256k1.gen).1 =
               WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns) →
      ∀ (t : ℕ) (ht : t < L.length),
        L[t].1 < Secp256k1.p ∧ L[t].2 < Secp256k1.p ∧
        ∃ hns : affCurve.Nonsingular (L[t].1 : ZMod Secp256k1.p) (L[t].2 : ZMod Secp256k1.p),
          ((k0 + (t : ZMod Secp256k1.n) * d) • Secp256k1.gen).1 =
            WeierstrassCurve.Affine.Point.some (L[t].1 : ZMod Secp256k1.p) (L[t].2 : ZMod Secp256k1.p) hns
  | [], _, _, _, _, ht => by simp at ht
  | [P], k0, _, hhd, t, ht => by
      have ht0 : t = 0 := by simp at ht; omega
      subst ht0; simpa using hhd
  | P₁ :: P₂ :: rest, k0, hchk, hhd, t, ht => by
      unfold checkStepChainP8 at hchk
      rw [Bool.and_eq_true] at hchk
      cases t with
      | zero => simpa using hhd
      | succ t' =>
          obtain ⟨hx₁, _, hns₁, hpt₁⟩ := hhd
          obtain ⟨hx₂, hy₂, hns₂, hadd⟩ := affAddP8_sound hx₁ hsx hns₁ hnsS hchk.1
          have hpt₂ : ((k0 + d) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P₂.1 : ZMod Secp256k1.p) (P₂.2 : ZMod Secp256k1.p) hns₂ := by
            rw [add_smul]
            change (k0 • Secp256k1.gen).1 + (d • Secp256k1.gen).1 = _
            rw [hpt₁, hstep_pt, hadd]
          have hrec := stepChainP8_represents_aux step d hsx hstep_pt (P₂ :: rest) (k0 + d) hchk.2
            ⟨hx₂, hy₂, hns₂, hpt₂⟩ t' (by simp only [List.length_cons] at ht ⊢; omega)
          have hscalar : k0 + d + (t' : ZMod Secp256k1.n) * d = k0 + ((t' + 1 : ℕ) : ZMod Secp256k1.n) * d := by
            push_cast; ring
          rw [hscalar] at hrec
          simpa using hrec

theorem ptBits512P8_testBit {x : ZMod Secp256k1.n} {pt : ℕ × ℕ}
    (hx : pt.1 < Secp256k1.p) (hy : pt.2 < Secp256k1.p)
    {hns : affCurve.Nonsingular (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p)}
    (hpt : (x • Secp256k1.gen).1 = WeierstrassCurve.Affine.Point.some (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p) hns)
    (a : Fin 512) :
    (ptBits512P8 pt).testBit a.val = encodeSecpPoint (x • Secp256k1.gen) ⟨a.val + 1, by omega⟩ := by
  have hp : Secp256k1.p < 2 ^ 256 := by decide
  have hx2 : pt.1 < 2 ^ 256 := lt_trans hx hp
  unfold ptBits512P8 encodeSecpPoint
  rw [hpt]
  dsimp only [encodeAffinePoint]
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
  have hne0 : a.val + 1 ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  by_cases ha : a.val < 256
  · have hle : a.val + 1 ≤ 256 := by omega
    have hnot : ¬ (256 ≤ a.val) := by omega
    simp [hle, hnot]
  · have hnle : ¬ (a.val + 1 ≤ 256) := by omega
    have hge : 256 ≤ a.val := by omega
    have hx0 : pt.1.testBit a.val = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx2 (Nat.pow_le_pow_right (by decide) hge))
    simp [hnle, hge, hx0]

private theorem pt2_128_spec :
    pt2_128_P8.1 < Secp256k1.p ∧ pt2_128_P8.2 < Secp256k1.p ∧ pt2_128_P8.2 ≠ 0 ∧
    ∃ hns : affCurve.Nonsingular (pt2_128_P8.1 : ZMod Secp256k1.p) (pt2_128_P8.2 : ZMod Secp256k1.p),
      (((2 ^ 128 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (pt2_128_P8.1 : ZMod Secp256k1.p) (pt2_128_P8.2 : ZMod Secp256k1.p) hns := by
  have h := secpPows256P8_represents 128 (by decide)
  have heq : pt2_128_P8 = secpPows256P8[128]'(by rw [secpPows256P8_len]; decide) := by decide +kernel
  rw [heq]; exact h

private theorem pt2_255_spec :
    pt2_255_P8.1 < Secp256k1.p ∧ pt2_255_P8.2 < Secp256k1.p ∧ pt2_255_P8.2 ≠ 0 ∧
    ∃ hns : affCurve.Nonsingular (pt2_255_P8.1 : ZMod Secp256k1.p) (pt2_255_P8.2 : ZMod Secp256k1.p),
      (((2 ^ 255 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (pt2_255_P8.1 : ZMod Secp256k1.p) (pt2_255_P8.2 : ZMod Secp256k1.p) hns := by
  have h := secpPows256P8_represents 255 (by decide)
  have heq : pt2_255_P8 = secpPows256P8[255]'(by rw [secpPows256P8_len]; decide) := by decide +kernel
  rw [heq]; exact h

private theorem ptNegG_spec :
    ptNegG_P8.1 < Secp256k1.p ∧ ptNegG_P8.2 < Secp256k1.p ∧
    ∃ hns : affCurve.Nonsingular (ptNegG_P8.1 : ZMod Secp256k1.p) (ptNegG_P8.2 : ZMod Secp256k1.p),
      ((-1 : ZMod Secp256k1.n) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (ptNegG_P8.1 : ZMod Secp256k1.p) (ptNegG_P8.2 : ZMod Secp256k1.p) hns := by
  exact negPointP8_sound (P := ptG_P8) (x := 1) (by decide) (by decide) (by decide)
    (hns := Secp256k1.G_nonsingular) (by rw [one_smul]; rfl)

private theorem ptNeg2_128_spec :
    ptNeg2_128_P8.1 < Secp256k1.p ∧ ptNeg2_128_P8.2 < Secp256k1.p ∧
    ∃ hns : affCurve.Nonsingular (ptNeg2_128_P8.1 : ZMod Secp256k1.p) (ptNeg2_128_P8.2 : ZMod Secp256k1.p),
      ((-((2 ^ 128 : ℕ) : ZMod Secp256k1.n)) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (ptNeg2_128_P8.1 : ZMod Secp256k1.p) (ptNeg2_128_P8.2 : ZMod Secp256k1.p) hns := by
  obtain ⟨hx, hy, hy0, hns, hpt⟩ := pt2_128_spec
  exact negPointP8_sound hx hy hy0 hpt

private theorem pt2_255_sub1_spec :
    pt2_255_sub1_P8.1 < Secp256k1.p ∧ pt2_255_sub1_P8.2 < Secp256k1.p ∧
    ∃ hns : affCurve.Nonsingular (pt2_255_sub1_P8.1 : ZMod Secp256k1.p) (pt2_255_sub1_P8.2 : ZMod Secp256k1.p),
      (((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (pt2_255_sub1_P8.1 : ZMod Secp256k1.p) (pt2_255_sub1_P8.2 : ZMod Secp256k1.p) hns := by
  obtain ⟨hx1, _, _, hns1, hpt1⟩ := pt2_255_spec
  obtain ⟨hx2, _, hns2, hpt2⟩ := ptNegG_spec
  obtain ⟨hx3, hy3, hns3, hadd⟩ := affAddP8_sound hx1 hx2 hns1 hns2 pt2_255_sub1_P8_ok
  refine ⟨hx3, hy3, hns3, ?_⟩
  have hcast : ((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) = ((2 ^ 255 : ℕ) : ZMod Secp256k1.n) + (-1 : ZMod Secp256k1.n) := by
    rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 255)]; push_cast; ring
  rw [hcast, add_smul]
  change (((2 ^ 255 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 + ((-1 : ZMod Secp256k1.n) • Secp256k1.gen).1 = _
  rw [hpt1, hpt2, hadd]

theorem vsK0HiP8_mem_represents {v : ℕ} (hv : v ∈ vsK0HiP8) :
    ∃ t : ℕ, t < 448 ∧
      let k := 2 ^ 255 + t
      2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      (∀ j : Fin 256, 9 ≤ j.val → j.val ≤ 254 → k.testBit j.val = false) ∧
      k.testBit 255 = true ∧
      ∀ a : Fin 512, v.testBit a.val = encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ := by
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hv
  have hlen : vsK0HiP8.length = 448 := by unfold vsK0HiP8; rw [List.length_map, ptsK0HiP8_len]
  have ht448 : t < 448 := by omega
  have hhd : match ptsK0HiP8 with
      | [] => True
      | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧
          ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
            (((2 ^ 255 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns := by
    cases hL : ptsK0HiP8 with
    | nil => trivial
    | cons P _ =>
        have hP : P = pt2_255_P8 := by
          have := ptsK0HiP8_head; rw [hL] at this; exact Option.some.inj this
        subst hP
        obtain ⟨hx, hy, _, hns, hpt⟩ := pt2_255_spec
        exact ⟨hx, hy, hns, hpt⟩
  have hrep := stepChainP8_represents_aux ptG_P8 1 (by decide) (hnsS := Secp256k1.G_nonsingular)
    (by rw [one_smul]; rfl) ptsK0HiP8 ((2 ^ 255 : ℕ) : ZMod Secp256k1.n) ptsK0HiP8_ok hhd t
    (by rw [ptsK0HiP8_len]; exact ht448)
  obtain ⟨hx, hy, hns, hpt⟩ := hrep
  have hcast : ((2 ^ 255 : ℕ) : ZMod Secp256k1.n) + (t : ZMod Secp256k1.n) * 1 = ((2 ^ 255 + t : ℕ) : ZMod Secp256k1.n) := by
    push_cast; ring
  rw [hcast] at hpt
  have hv_eq : v = ptBits512P8 (ptsK0HiP8[t]'(by rw [ptsK0HiP8_len]; exact ht448)) := by
    rw [← hget]; simp [vsK0HiP8]
  refine ⟨t, ht448, ?_, ?_, ?_, ?_, ?_⟩
  · have hlo : 2 ^ 256 - Secp256k1.n ≤ 2 ^ 255 := by decide
    omega
  · have hhi : 2 ^ 255 + 448 < Secp256k1.n := by decide
    omega
  · intro j hj1 hj2
    have hlt : t < 2 ^ 9 := by omega
    have hlt_j : t < 2 ^ j.val := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hj1)
    have hsplit : 2 ^ 255 + t = t + 2 ^ (255 - j.val) * 2 ^ j.val := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 255), add_comm]
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val),
      Nat.div_eq_of_lt hlt_j, zero_add]
    have heven : 2 ∣ 2 ^ (255 - j.val) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩; rw [hq, Nat.mul_mod_right]; rfl
  · have hlt : t < 2 ^ 255 := by
      have : 448 < 2 ^ 255 := by decide
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 255 + t = t + 1 * 2 ^ 255 by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos 255), Nat.div_eq_of_lt hlt]; rfl
  · intro a; rw [hv_eq]; exact ptBits512P8_testBit hx hy hpt a

theorem vsK1HiP8_mem_represents {v : ℕ} (hv : v ∈ vsK1HiP8) :
    ∃ t : ℕ, t < 448 ∧
      let k := 2 ^ 255 - 1 - t
      2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      (∀ j : Fin 256, 9 ≤ j.val → j.val ≤ 254 → k.testBit j.val = true) ∧
      k.testBit 255 = false ∧
      ∀ a : Fin 512, v.testBit a.val = encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ := by
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hv
  have hlen : vsK1HiP8.length = 448 := by unfold vsK1HiP8; rw [List.length_map, ptsK1HiP8_len]
  have ht448 : t < 448 := by omega
  have hhd : match ptsK1HiP8 with
      | [] => True
      | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧
          ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
            (((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns := by
    cases hL : ptsK1HiP8 with
    | nil => trivial
    | cons P _ =>
        have hP : P = pt2_255_sub1_P8 := by
          have := ptsK1HiP8_head; rw [hL] at this; exact Option.some.inj this
        subst hP; exact pt2_255_sub1_spec
  obtain ⟨hsx, _, hnsS, hstep_pt⟩ := ptNegG_spec
  have hrep := stepChainP8_represents_aux ptNegG_P8 (-1) hsx hstep_pt
    ptsK1HiP8 ((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) ptsK1HiP8_ok hhd t
    (by rw [ptsK1HiP8_len]; exact ht448)
  obtain ⟨hx, hy, hns, hpt⟩ := hrep
  have hle_t : t ≤ 2 ^ 255 - 1 := by
    have : 448 ≤ 2 ^ 255 - 1 := by decide
    omega
  have hcast : ((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) + (t : ZMod Secp256k1.n) * (-1) =
      ((2 ^ 255 - 1 - t : ℕ) : ZMod Secp256k1.n) := by
    rw [Nat.cast_sub hle_t]; ring
  rw [hcast] at hpt
  have hv_eq : v = ptBits512P8 (ptsK1HiP8[t]'(by rw [ptsK1HiP8_len]; exact ht448)) := by
    rw [← hget]; simp [vsK1HiP8]
  refine ⟨t, ht448, ?_, ?_, ?_, ?_, ?_⟩
  · have hlo : 2 ^ 256 - Secp256k1.n ≤ 2 ^ 255 - 1 - 448 := by decide
    omega
  · have hhi : 2 ^ 255 < Secp256k1.n := by decide
    omega
  · intro j hj1 hj2
    -- `(2^255 - 1 - t) = (2^255 - 1) ^^^ t` since `t < 2^9 < 2^255`!
    have ht_lt : t < 2 ^ 9 := by omega
    have ht_ltj : t < 2 ^ j.val := lt_of_lt_of_le ht_lt (Nat.pow_le_pow_right (by decide) hj1)
    have hrem_lt : 2 ^ j.val - 1 - t < 2 ^ j.val := by
      have : 0 < 2 ^ j.val := Nat.two_pow_pos j.val; omega
    have hsplit : 2 ^ 255 - 1 - t = (2 ^ j.val - 1 - t) + (2 ^ (255 - j.val) - 1) * 2 ^ j.val := by
      have hpow : 2 ^ (255 - j.val) * 2 ^ j.val = 2 ^ 255 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 255)]
      have h1 : 1 ≤ 2 ^ (255 - j.val) := Nat.two_pow_pos _
      have h2 : 1 ≤ 2 ^ j.val := Nat.two_pow_pos _
      have h3 : (2 ^ (255 - j.val) - 1) * 2 ^ j.val + 2 ^ j.val = 2 ^ 255 := by
        calc (2 ^ (255 - j.val) - 1) * 2 ^ j.val + 2 ^ j.val
            = ((2 ^ (255 - j.val) - 1) + 1) * 2 ^ j.val := by ring
          _ = 2 ^ (255 - j.val) * 2 ^ j.val := by rw [Nat.sub_add_cancel h1]
          _ = 2 ^ 255 := hpow
      omega
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val),
      Nat.div_eq_of_lt hrem_lt, zero_add]
    have hodd : (2 ^ (255 - j.val) - 1) % 2 = 1 := by
      have hev : 2 ∣ 2 ^ (255 - j.val) := dvd_pow_self 2 (by omega)
      have hpos : 2 ≤ 2 ^ (255 - j.val) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 255 - j.val); simpa using this
      rcases hev with ⟨q, hq⟩; omega
    simp [hodd]
  · have hlt : 2 ^ 255 - 1 - t < 2 ^ 255 := by
      have : 0 < 2 ^ 255 := Nat.two_pow_pos 255; omega
    exact Nat.testBit_lt_two_pow hlt
  · intro a; rw [hv_eq]; exact ptBits512P8_testBit hx hy hpt a

theorem vsK0LoP8_mem_represents {v : ℕ} (hv : v ∈ vsK0LoP8) :
    ∃ t : ℕ, t < 480 ∧
      let k := 2 ^ 255 + t * 2 ^ 128
      2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      (∀ j : Fin 256, j.val < 128 → k.testBit j.val = false) ∧
      ∀ a : Fin 512, v.testBit a.val = encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ := by
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hv
  have hlen : vsK0LoP8.length = 480 := by unfold vsK0LoP8; rw [List.length_map, ptsK0LoP8_len]
  have ht480 : t < 480 := by omega
  have hhd : match ptsK0LoP8 with
      | [] => True
      | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧
          ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
            (((2 ^ 255 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns := by
    cases hL : ptsK0LoP8 with
    | nil => trivial
    | cons P _ =>
        have hP : P = pt2_255_P8 := by
          have := ptsK0LoP8_head; rw [hL] at this; exact Option.some.inj this
        subst hP
        obtain ⟨hx, hy, _, hns, hpt⟩ := pt2_255_spec
        exact ⟨hx, hy, hns, hpt⟩
  obtain ⟨hsx, _, _, hnsS, hstep_pt⟩ := pt2_128_spec
  have hrep := stepChainP8_represents_aux pt2_128_P8 ((2 ^ 128 : ℕ) : ZMod Secp256k1.n) hsx hstep_pt
    ptsK0LoP8 ((2 ^ 255 : ℕ) : ZMod Secp256k1.n) ptsK0LoP8_ok hhd t
    (by rw [ptsK0LoP8_len]; exact ht480)
  obtain ⟨hx, hy, hns, hpt⟩ := hrep
  have hcast : ((2 ^ 255 : ℕ) : ZMod Secp256k1.n) + (t : ZMod Secp256k1.n) * ((2 ^ 128 : ℕ) : ZMod Secp256k1.n) =
      ((2 ^ 255 + t * 2 ^ 128 : ℕ) : ZMod Secp256k1.n) := by
    push_cast; ring
  rw [hcast] at hpt
  have hv_eq : v = ptBits512P8 (ptsK0LoP8[t]'(by rw [ptsK0LoP8_len]; exact ht480)) := by
    rw [← hget]; simp [vsK0LoP8]
  refine ⟨t, ht480, ?_, ?_, ?_, ?_⟩
  · have hlo : 2 ^ 256 - Secp256k1.n ≤ 2 ^ 255 := by decide
    omega
  · have hhi : 2 ^ 255 + 480 * 2 ^ 128 < Secp256k1.n := by decide
    have hmul : t * 2 ^ 128 ≤ 480 * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_left hmul _) hhi
  · intro j hj
    have hdiv : 2 ^ 255 + t * 2 ^ 128 = (2 ^ (255 - j.val) + t * 2 ^ (128 - j.val)) * 2 ^ j.val := by
      rw [add_mul, mul_assoc, ← pow_add, ← pow_add,
        Nat.sub_add_cancel (by omega : j.val ≤ 255), Nat.sub_add_cancel (by omega : j.val ≤ 128)]
    rw [hdiv, Nat.testBit_eq_decide_div_mod_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos j.val)]
    have h1 : 2 ∣ 2 ^ (255 - j.val) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (128 - j.val) := dvd_pow_self 2 (by omega)
    rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
    rw [hq1, hq2, show 2 * q1 + t * (2 * q2) = 2 * (q1 + t * q2) by ring, Nat.mul_mod_right]; rfl
  · intro a; rw [hv_eq]; exact ptBits512P8_testBit hx hy hpt a

theorem vsK1LoP8_mem_represents {v : ℕ} (hv : v ∈ vsK1LoP8) :
    ∃ t : ℕ, t < 448 ∧
      let k := 2 ^ 255 - 1 - t * 2 ^ 128
      2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      (∀ j : Fin 256, j.val < 128 → k.testBit j.val = true) ∧
      ∀ a : Fin 512, v.testBit a.val = encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ := by
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hv
  have hlen : vsK1LoP8.length = 448 := by unfold vsK1LoP8; rw [List.length_map, ptsK1LoP8_len]
  have ht448 : t < 448 := by omega
  have hhd : match ptsK1LoP8 with
      | [] => True
      | P :: _ => P.1 < Secp256k1.p ∧ P.2 < Secp256k1.p ∧
          ∃ hns : affCurve.Nonsingular (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p),
            (((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
              WeierstrassCurve.Affine.Point.some (P.1 : ZMod Secp256k1.p) (P.2 : ZMod Secp256k1.p) hns := by
    cases hL : ptsK1LoP8 with
    | nil => trivial
    | cons P _ =>
        have hP : P = pt2_255_sub1_P8 := by
          have := ptsK1LoP8_head; rw [hL] at this; exact Option.some.inj this
        subst hP; exact pt2_255_sub1_spec
  obtain ⟨hsx, _, hnsS, hstep_pt⟩ := ptNeg2_128_spec
  have hrep := stepChainP8_represents_aux ptNeg2_128_P8 (-((2 ^ 128 : ℕ) : ZMod Secp256k1.n)) hsx hstep_pt
    ptsK1LoP8 ((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) ptsK1LoP8_ok hhd t
    (by rw [ptsK1LoP8_len]; exact ht448)
  obtain ⟨hx, hy, hns, hpt⟩ := hrep
  have hle_t : t * 2 ^ 128 ≤ 2 ^ 255 - 1 := by
    have h1 : 448 * 2 ^ 128 ≤ 2 ^ 255 - 1 := by decide
    exact le_trans (Nat.mul_le_mul_right _ (by omega)) h1
  have hcast : ((2 ^ 255 - 1 : ℕ) : ZMod Secp256k1.n) + (t : ZMod Secp256k1.n) * (-((2 ^ 128 : ℕ) : ZMod Secp256k1.n)) =
      ((2 ^ 255 - 1 - t * 2 ^ 128 : ℕ) : ZMod Secp256k1.n) := by
    rw [Nat.cast_sub hle_t]; push_cast; ring
  rw [hcast] at hpt
  have hv_eq : v = ptBits512P8 (ptsK1LoP8[t]'(by rw [ptsK1LoP8_len]; exact ht448)) := by
    rw [← hget]; simp [vsK1LoP8]
  refine ⟨t, ht448, ?_, ?_, ?_, ?_⟩
  · have hlo : 2 ^ 256 - Secp256k1.n ≤ 2 ^ 255 - 1 - 448 * 2 ^ 128 := by decide
    have h2 : t * 2 ^ 128 ≤ 448 * 2 ^ 128 := Nat.mul_le_mul_right _ (by omega)
    exact le_trans hlo (Nat.sub_le_sub_left h2 _)
  · have hhi : 2 ^ 255 < Secp256k1.n := by decide
    omega
  · intro j hj
    have h1 : 1 ≤ 2 ^ (255 - j.val) - t * 2 ^ (128 - j.val) := by
      have hpow : t * 2 ^ 128 < 2 ^ 255 := by omega
      have hmul : (t * 2 ^ (128 - j.val)) * 2 ^ j.val < (2 ^ (255 - j.val)) * 2 ^ j.val := by
        rw [mul_assoc, ← pow_add, ← pow_add,
          Nat.sub_add_cancel (by omega : j.val ≤ 128), Nat.sub_add_cancel (by omega : j.val ≤ 255)]
        exact hpow
      have hlt := Nat.lt_of_mul_lt_mul_right hmul
      omega
    have hsplit : 2 ^ 255 - 1 - t * 2 ^ 128 =
        (2 ^ j.val - 1) + (2 ^ (255 - j.val) - t * 2 ^ (128 - j.val) - 1) * 2 ^ j.val := by
      have h2j : 1 ≤ 2 ^ j.val := Nat.two_pow_pos j.val
      have hpow1 : 2 ^ (255 - j.val) * 2 ^ j.val = 2 ^ 255 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 255)]
      have hpow2 : (t * 2 ^ (128 - j.val)) * 2 ^ j.val = t * 2 ^ 128 := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : j.val ≤ 128)]
      have hmul : (2 ^ (255 - j.val) - t * 2 ^ (128 - j.val) - 1) * 2 ^ j.val + 2 ^ j.val =
          2 ^ 255 - t * 2 ^ 128 := by
        calc (2 ^ (255 - j.val) - t * 2 ^ (128 - j.val) - 1) * 2 ^ j.val + 2 ^ j.val
            = ((2 ^ (255 - j.val) - t * 2 ^ (128 - j.val) - 1) + 1) * 2 ^ j.val := by ring
          _ = (2 ^ (255 - j.val) - t * 2 ^ (128 - j.val)) * 2 ^ j.val := by rw [Nat.sub_add_cancel h1]
          _ = 2 ^ (255 - j.val) * 2 ^ j.val - (t * 2 ^ (128 - j.val)) * 2 ^ j.val := Nat.sub_mul ..
          _ = 2 ^ 255 - t * 2 ^ 128 := by rw [hpow1, hpow2]
      omega
    have hrem_lt : 2 ^ j.val - 1 < 2 ^ j.val := Nat.sub_lt (Nat.two_pow_pos j.val) (by decide)
    rw [hsplit, Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val),
      Nat.div_eq_of_lt hrem_lt, zero_add]
    have hd1 : 2 ∣ 2 ^ (255 - j.val) := dvd_pow_self 2 (by omega)
    have hd2 : 2 ∣ 2 ^ (128 - j.val) := dvd_pow_self 2 (by omega)
    rcases hd1 with ⟨q1, hq1⟩; rcases hd2 with ⟨q2, hq2⟩
    have hodd : (2 ^ (255 - j.val) - t * 2 ^ (128 - j.val) - 1) % 2 = 1 := by
      rw [hq1, hq2] at h1 ⊢
      have hev : 2 * q1 - t * (2 * q2) = 2 * (q1 - t * q2) := by
        rw [show t * (2 * q2) = 2 * (t * q2) by ring, ← Nat.mul_sub]
      rw [hev] at h1 ⊢
      have hpos : 1 ≤ q1 - t * q2 := by omega
      have hrep : 2 * (q1 - t * q2) - 1 = 2 * (q1 - t * q2 - 1) + 1 := by omega
      rw [hrep, Nat.mul_add_mod_self_left]
    simp [hodd]
  · intro a; rw [hv_eq]; exact ptBits512P8_testBit hx hy hpt a

end RhoFloor.Push8CertCore
