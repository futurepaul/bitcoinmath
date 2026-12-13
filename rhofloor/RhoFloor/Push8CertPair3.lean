module

public import RhoFloor.Push8CertCore
public import RhoFloor.Push8CertPair3Base
public import RhoFloor.Push8CertPair3W0
public import RhoFloor.Push8CertPair3W1
public import RhoFloor.Push8CertPair3W2
public import RhoFloor.Push8CertPair3W3

/-!
# Push #8 Pair-Output Triple-Coord & GF(2) Dual-Orthogonality Certificate (`Push8CertPair3`)

Pure-kernel certificates on the 12 covering-array bases `CA(12; 2, 256, 2)`:
1. **`secp256k1_exact_all32_pair_output_triple_coord`**: ALL 32 patterns of
   `(k_{j₁}, k_{j₂}, x_a, x_b, x_c)` across EVERY `j₁ ≠ j₂ : Fin 256` and EVERY 3 distinct
   coordinate bits `a, b, c : Fin 512` (23.23 trillion constraints, 12 bases × 230 points,
   262,656-bit Kronecker packed rows + 3-bit saturating counters `sat3`).
2. **`dual800_exact_orthogonality_p8`**: 256 GF(2) dual weight vectors over 800 verified
   nonzero `secp256k1` points (`bases[0..2]` × 256 + `bases[3]` × 32) orthogonal to constant `1`,
   all 512 input coordinates, and all 255 other output bits — proving that EVERY nonempty XOR
   combination of output bits (in particular every pair `k_{j₁} ⊕ k_{j₂}`) is non-affine over
   `GF(2)` on nonzero `secp256k1` points.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero banned tokens.
-/

@[expose] public section

set_option maxRecDepth 65536
set_option exponentiation.threshold 1024

namespace RhoFloor.Push8CertPair3

open scoped BigOperators
open RhoFloor.Secp256k1
open RhoFloor.CircuitDefs
open RhoFloor.Push8CertCore
open RhoFloor.Push8CertPair3Base
open RhoFloor.Push8CertPair3W0
open RhoFloor.Push8CertPair3W1
open RhoFloor.Push8CertPair3W2
open RhoFloor.Push8CertPair3W3

/-! ## Section 1: 12 Covering-Array Bases (`CA(12; 2, 256, 2)`) & Safe-Range Verification -/

def checkSafe256LoopP8 (B : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
      let k := Nat.xor B (Nat.shiftLeft 1 t)
      decide (2 ^ 256 - Secp256k1.n ≤ k) && decide (k < Secp256k1.n) && checkSafe256LoopP8 B t

def checkBasesSafe256P8 : List ℕ → Bool
  | [] => true
  | B :: Bs => decide (B < Secp256k1.n) && checkSafe256LoopP8 B 256 && checkBasesSafe256P8 Bs

private theorem bases12P8_safe_ok : checkBasesSafe256P8 bases12P8 = true := by decide +kernel

private theorem checkSafe256LoopP8_sound {B : ℕ} :
    ∀ n : ℕ, checkSafe256LoopP8 B n = true → ∀ t : ℕ, t < n →
      2 ^ 256 - Secp256k1.n ≤ Nat.xor B (Nat.shiftLeft 1 t) ∧ Nat.xor B (Nat.shiftLeft 1 t) < Secp256k1.n
  | 0, _, _, ht => by omega
  | n + 1, hok, t, ht => by
      unfold checkSafe256LoopP8 at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      by_cases htn : t = n
      · subst htn; exact hok.1
      · exact checkSafe256LoopP8_sound n hok.2 t (by omega)

theorem bases12P8_mem_safe {B : ℕ} (hB : B ∈ bases12P8) :
    B < Secp256k1.n ∧ ∀ t : ℕ, t < 256 →
      2 ^ 256 - Secp256k1.n ≤ B ^^^ 2 ^ t ∧ B ^^^ 2 ^ t < Secp256k1.n := by
  have hrec : ∀ {L : List ℕ}, checkBasesSafe256P8 L = true → ∀ B' ∈ L,
      B' < Secp256k1.n ∧ ∀ t : ℕ, t < 256 →
        2 ^ 256 - Secp256k1.n ≤ B' ^^^ 2 ^ t ∧ B' ^^^ 2 ^ t < Secp256k1.n := by
    intro L
    induction L with
    | nil => intro _ _ h; simp at h
    | cons x xs ih =>
        intro hok B' hmem
        unfold checkBasesSafe256P8 at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · refine ⟨hok.1.1, fun t ht => ?_⟩
          have h := checkSafe256LoopP8_sound 256 hok.1.2 t ht
          have heq : Nat.xor B' (Nat.shiftLeft 1 t) = B' ^^^ 2 ^ t := by
            change B' ^^^ (1 <<< t) = B' ^^^ 2 ^ t; simp [Nat.shiftLeft_eq]
          rwa [heq] at h
        · exact ih hok.2 B' hmem'
  exact hrec bases12P8_safe_ok B hB

def ca2CheckPairP8 (L : List ℕ) (r1 diag up lo : ℕ) : Bool :=
  let mask := (Nat.shiftLeft 1 256) - 1
  let rec go : List ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
    | [], a00, a01, a11 => (a00, a01, a11)
    | B :: Bs, a00, a01, a11 =>
        let b1 := Nat.land B mask
        let b0 := Nat.xor mask b1
        let e0 := Nat.land (b0 * r1) diag
        let e1 := Nat.land (b1 * r1) diag
        go Bs (Nat.lor a00 (b0 * e0)) (Nat.lor a01 (b1 * e0)) (Nat.lor a11 (b1 * e1))
  let (a00, a01, a11) := go L 0 0 0
  let off := Nat.lor up lo
  (Nat.land (Nat.land a00 (Nat.land a01 a11)) off) == off

def checkCA2P8 (L : List ℕ) : Bool :=
  ca2CheckPairP8 L (repPowFuelP8 256 10 256) (repPowFuelP8 257 10 256) (mkUpperTriP8 256) (mkLowerTriP8 256)

private theorem bases12P8_ca2_ok : checkCA2P8 bases12P8 = true := by decide +kernel

theorem testBit_kronecker_cross_p8 {m u v r t : ℕ} (hm : 1 ≤ m) (hm10 : m < 2 ^ 10)
    (hu : u < 2 ^ m) (hv : v < 2 ^ m) (hr : r < m) (ht : t < m) :
    (v * Nat.land (u * repPowFuelP8 m 10 m) (repPowFuelP8 (m + 1) 10 m)).testBit (r * (m + 1) + t) =
      (u.testBit r && v.testBit t) := by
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
  rw [he_eq, mul_comm v]
  have hv2 : v < 2 ^ (m + 1) := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  exact testBit_sparseSumP8_mul (m + 1) (fun i => u.testBit i) v hv2 m r t hr (by omega)

theorem bases12P8_ca2_cover (j₁ j₂ : Fin 256) (hne : j₁ ≠ j₂) (b₁ b₂ : Bool) :
    ∃ B ∈ bases12P8, B.testBit j₁.val = b₁ ∧ B.testBit j₂.val = b₂ := by
  have hok := bases12P8_ca2_ok
  unfold checkCA2P8 ca2CheckPairP8 at hok
  set r1 := repPowFuelP8 256 10 256
  set diag := repPowFuelP8 257 10 256
  set up := mkUpperTriP8 256
  set lo := mkLowerTriP8 256
  set off := Nat.lor up lo
  set mask := (Nat.shiftLeft 1 256) - 1
  have hgo_spec : ∀ (L : List ℕ) (a00 a01 a11 p : ℕ),
      let res := ca2CheckPairP8.go r1 diag mask L a00 a01 a11
      (res.1.testBit p = true → a00.testBit p = true ∨
        ∃ B ∈ L, ((Nat.xor mask (Nat.land B mask)) * Nat.land ((Nat.xor mask (Nat.land B mask)) * r1) diag).testBit p = true) ∧
      (res.2.1.testBit p = true → a01.testBit p = true ∨
        ∃ B ∈ L, ((Nat.land B mask) * Nat.land ((Nat.xor mask (Nat.land B mask)) * r1) diag).testBit p = true) ∧
      (res.2.2.testBit p = true → a11.testBit p = true ∨
        ∃ B ∈ L, ((Nat.land B mask) * Nat.land ((Nat.land B mask) * r1) diag).testBit p = true) := by
    intro L
    induction L with
    | nil => intro a00 a01 a11 p; exact ⟨Or.inl, Or.inl, Or.inl⟩
    | cons B Bs ih =>
        intro a00 a01 a11 p
        unfold ca2CheckPairP8.go
        let b1 := Nat.land B mask
        let b0 := Nat.xor mask b1
        let e0 := Nat.land (b0 * r1) diag
        let e1 := Nat.land (b1 * r1) diag
        have hrec := ih (Nat.lor a00 (b0 * e0)) (Nat.lor a01 (b1 * e0)) (Nat.lor a11 (b1 * e1)) p
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rcases hrec.1 h with h1 | ⟨B', hB', hb⟩
          · rw [testBit_lor_p8, Bool.or_eq_true] at h1
            rcases h1 with h0 | hcur
            · exact Or.inl h0
            · exact Or.inr ⟨B, List.mem_cons_self, hcur⟩
          · exact Or.inr ⟨B', List.mem_cons_of_mem _ hB', hb⟩
        · rcases hrec.2.1 h with h1 | ⟨B', hB', hb⟩
          · rw [testBit_lor_p8, Bool.or_eq_true] at h1
            rcases h1 with h0 | hcur
            · exact Or.inl h0
            · exact Or.inr ⟨B, List.mem_cons_self, hcur⟩
          · exact Or.inr ⟨B', List.mem_cons_of_mem _ hB', hb⟩
        · rcases hrec.2.2 h with h1 | ⟨B', hB', hb⟩
          · rw [testBit_lor_p8, Bool.or_eq_true] at h1
            rcases h1 with h0 | hcur
            · exact Or.inl h0
            · exact Or.inr ⟨B, List.mem_cons_self, hcur⟩
          · exact Or.inr ⟨B', List.mem_cons_of_mem _ hB', hb⟩
  have heq_off : Nat.land (Nat.land (ca2CheckPairP8.go r1 diag mask bases12P8 0 0 0).1
      (Nat.land (ca2CheckPairP8.go r1 diag mask bases12P8 0 0 0).2.1
        (ca2CheckPairP8.go r1 diag mask bases12P8 0 0 0).2.2)) off = off := by
    simpa [beq_iff_eq] using hok
  have hoff_bit : ∀ r t : Fin 256, r ≠ t → off.testBit (r.val * 257 + t.val) = true := by
    intro r t hrt
    have hdiv : (r.val * 257 + t.val) / 257 = r.val := by
      rw [mul_comm r.val, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : t.val < 257), add_zero]
    have hmod : (r.val * 257 + t.val) % 257 = t.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : t.val < 257)]
    rw [testBit_lor_p8, testBit_mkUpperTriP8, testBit_mkLowerTriP8, hdiv, hmod]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrt) with hlt | hgt
    · simp [r.isLt, t.isLt, hlt]
    · simp [r.isLt, hgt]
  have hbits_lt : ∀ B : ℕ, Nat.land B mask < 2 ^ 256 ∧ Nat.xor mask (Nat.land B mask) < 2 ^ 256 := fun B => by
    constructor
    · apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
      rw [testBit_land_p8, testBit_fullMask_p8, decide_eq_false (by omega : ¬ k < 256), Bool.and_false]
    · apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
      rw [testBit_xor_p8, testBit_fullMask_p8, decide_eq_false (by omega : ¬ k < 256),
        testBit_land_p8, testBit_fullMask_p8, decide_eq_false (by omega : ¬ k < 256), Bool.and_false]; rfl
  have hb1_bit : ∀ (B : ℕ) (i : Fin 256), (Nat.land B mask).testBit i.val = B.testBit i.val := fun B i => by
    rw [testBit_land_p8, testBit_fullMask_p8, decide_eq_true i.isLt, Bool.and_true]
  have hb0_bit : ∀ (B : ℕ) (i : Fin 256), (Nat.xor mask (Nat.land B mask)).testBit i.val = !(B.testBit i.val) := fun B i => by
    rw [testBit_xor_p8, testBit_fullMask_p8, decide_eq_true i.isLt, hb1_bit B i]
    cases B.testBit i.val <;> rfl
  have hget : ∀ (r t : Fin 256), r ≠ t →
      (ca2CheckPairP8.go r1 diag mask bases12P8 0 0 0).1.testBit (r.val * 257 + t.val) = true ∧
      (ca2CheckPairP8.go r1 diag mask bases12P8 0 0 0).2.1.testBit (r.val * 257 + t.val) = true ∧
      (ca2CheckPairP8.go r1 diag mask bases12P8 0 0 0).2.2.testBit (r.val * 257 + t.val) = true := by
    intro r t hrt
    have hb := congrArg (fun z => z.testBit (r.val * 257 + t.val)) heq_off
    rw [hoff_bit r t hrt, testBit_land_p8, testBit_land_p8, testBit_land_p8,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hb
    exact ⟨hb.1.1, hb.1.2.1, hb.1.2.2⟩
  cases b₁ <;> cases b₂
  · obtain ⟨h00, _, _⟩ := hget j₁ j₂ hne
    rcases (hgo_spec bases12P8 0 0 0 _).1 h00 with h0 | ⟨B, hB, hb⟩
    · simp at h0
    · rw [testBit_kronecker_cross_p8 (by decide) (by decide) (hbits_lt B).2 (hbits_lt B).2 j₁.isLt j₂.isLt,
        hb0_bit B j₁, hb0_bit B j₂, Bool.and_eq_true] at hb
      exact ⟨B, hB, by cases h : B.testBit j₁.val <;> simp [h] at hb ⊢,
        by cases h : B.testBit j₂.val <;> simp [h] at hb ⊢⟩
  · obtain ⟨_, h01, _⟩ := hget j₁ j₂ hne
    rcases (hgo_spec bases12P8 0 0 0 _).2.1 h01 with h0 | ⟨B, hB, hb⟩
    · simp at h0
    · rw [testBit_kronecker_cross_p8 (by decide) (by decide) (hbits_lt B).2 (hbits_lt B).1 j₁.isLt j₂.isLt,
        hb0_bit B j₁, hb1_bit B j₂, Bool.and_eq_true] at hb
      exact ⟨B, hB, by cases h : B.testBit j₁.val <;> simp [h] at hb ⊢, hb.2⟩
  · obtain ⟨_, h01, _⟩ := hget j₂ j₁ hne.symm
    rcases (hgo_spec bases12P8 0 0 0 _).2.1 h01 with h0 | ⟨B, hB, hb⟩
    · simp at h0
    · rw [testBit_kronecker_cross_p8 (by decide) (by decide) (hbits_lt B).2 (hbits_lt B).1 j₂.isLt j₁.isLt,
        hb0_bit B j₂, hb1_bit B j₁, Bool.and_eq_true] at hb
      exact ⟨B, hB, hb.2, by cases h : B.testBit j₂.val <;> simp [h] at hb ⊢⟩
  · obtain ⟨_, _, h11⟩ := hget j₁ j₂ hne
    rcases (hgo_spec bases12P8 0 0 0 _).2.2 h11 with h0 | ⟨B, hB, hb⟩
    · simp at h0
    · rw [testBit_kronecker_cross_p8 (by decide) (by decide) (hbits_lt B).1 (hbits_lt B).1 j₁.isLt j₂.isLt,
        hb1_bit B j₁, hb1_bit B j₂, Bool.and_eq_true] at hb
      exact ⟨B, hB, hb.1, hb.2⟩

/-! ## Section 2: On-the-Fly `xorBatch` EC Soundness -/

private theorem secpPows256P8_len : secpPows256P8.length = 256 := by decide +kernel
private theorem secpPows256P8_head : secpPows256P8.head? = some ptG_P8 := by decide +kernel
private theorem secpPows256P8_ok : checkPowsChainP8 secpPows256P8 = true := by decide +kernel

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


private theorem nat_xor_two_pow_eq_p8 (B t : ℕ) :
    (B.testBit t = true → 2 ^ t ≤ B ∧ B ^^^ 2 ^ t = B - 2 ^ t) ∧
    (B.testBit t = false → B ^^^ 2 ^ t = B + 2 ^ t) := by
  have hadd_or : ∀ (s a b : ℕ), a + b ≤ s → (a &&& b) = 0 → a + b = (a ||| b) := by
    intro s
    induction s with
    | zero =>
        intro a b hs _
        have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        simp [ha0, hb0]
    | succ s ih =>
        intro a b hs hand
        have h0 := congrArg (fun z => z.testBit 0) hand
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
        have hnot11 : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by rintro ⟨ha, hb⟩; simp [ha, hb] at h0
        have hdiv_and : ((a / 2) &&& (b / 2)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun z => z.testBit (k + 1)) hand
          rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
          rw [Nat.testBit_and, Nat.zero_testBit]; exact hk
        have hrec : a / 2 + b / 2 = ((a / 2) ||| (b / 2)) := by
          by_cases hzero : a / 2 + b / 2 = 0
          · have ha0 : a / 2 = 0 := by omega
            have hb0 : b / 2 = 0 := by omega
            simp [ha0, hb0]
          · exact ih (a / 2) (b / 2) (by omega) hdiv_and
        apply Nat.eq_of_testBit_eq; intro k
        cases k with
        | zero =>
            rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
            rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb
            · simp [ha, hb, show (a + b) % 2 = 0 by omega]
            · simp [ha, hb, show (a + b) % 2 = 1 by omega]
            · simp [ha, hb, show (a + b) % 2 = 1 by omega]
            · exact absurd ⟨ha, hb⟩ hnot11
        | succ m =>
            rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv : (a + b) / 2 = a / 2 + b / 2 := by omega
            rw [hdiv, hrec, Nat.testBit_or]
  have hdisj : ∀ x : ℕ, x.testBit t = false → x ^^^ 2 ^ t = x + 2 ^ t := by
    intro x hxf
    have hand : (x &&& 2 ^ t) = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
      by_cases htk : t = k
      · subst htk; simp [hxf]
      · simp [htk]
    have hxo : (x ^^^ 2 ^ t) = (x ||| 2 ^ t) := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun z => z.testBit k) hand
      rw [Nat.testBit_and, Nat.zero_testBit] at hk
      rw [Nat.testBit_xor, Nat.testBit_or]
      cases h1 : x.testBit k <;> cases h2 : (2 ^ t).testBit k <;> simp_all
    rw [hxo, ← hadd_or (x + 2 ^ t) x (2 ^ t) (le_refl _) hand]
  constructor
  · intro hbt
    have hmod1 : (B / 2 ^ t) % 2 = 1 := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hbt; exact of_decide_eq_true hbt
    have hdiv_pos : 1 ≤ B / 2 ^ t := by
      cases hq : B / 2 ^ t with
      | zero => rw [hq] at hmod1; simp at hmod1
      | succ _ => exact Nat.succ_pos _
    have hge : 2 ^ t ≤ B := le_trans (by simpa using Nat.mul_le_mul_right (2 ^ t) hdiv_pos) (Nat.div_mul_le_self B (2 ^ t))
    refine ⟨hge, ?_⟩
    have hxf : (B - 2 ^ t).testBit t = false := by
      have hdiv : (B - 2 ^ t) / 2 ^ t = B / 2 ^ t - 1 := by
        have h2 : B = (B - 2 ^ t) + 2 ^ t := (Nat.sub_add_cancel hge).symm
        have h3 : B / 2 ^ t = (B - 2 ^ t) / 2 ^ t + 1 := by
          conv_lhs => rw [h2]; exact Nat.add_div_right (B - 2 ^ t) (Nat.two_pow_pos t)
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
      simp [show (B / 2 ^ t - 1) % 2 = 0 by omega]
    have hadd := hdisj (B - 2 ^ t) hxf
    rw [Nat.sub_add_cancel hge] at hadd
    have hxor := congrArg (fun z => z ^^^ 2 ^ t) hadd
    simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hxor.symm
  · exact hdisj B

private theorem baseJacP8_sound {B : ℕ} {Bpt : ℕ × ℕ} (hBlt : B < Secp256k1.n)
    (hchk : checkBaseJacP8 B Bpt = true) :
    Bpt.1 < Secp256k1.p ∧ Bpt.2 < Secp256k1.p ∧
    ∃ hns : affCurve.Nonsingular (Bpt.1 : ZMod Secp256k1.p) (Bpt.2 : ZMod Secp256k1.p),
      ((B : ZMod Secp256k1.n) • Secp256k1.gen).1 =
        WeierstrassCurve.Affine.Point.some (Bpt.1 : ZMod Secp256k1.p) (Bpt.2 : ZMod Secp256k1.p) hns := by
  unfold checkBaseJacP8 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hBx, hBy⟩, hZne_nat⟩, hX_mod⟩, hY_mod⟩
  refine ⟨hBx, hBy, ?_⟩
  set J := jacSMul 256 B (Secp256k1.Gx, Secp256k1.Gy, 1)
  have hZne : (J.2.2 : ZMod Secp256k1.p) ≠ 0 := by
    intro h0; exact hZne_nat ((ZMod.natCast_eq_zero_iff _ _).mp h0 |> Nat.mod_eq_zero_of_dvd)
  have hB256 : B < 2 ^ 256 := lt_trans hBlt (by decide)
  have hspec := jacRep_smul_G 256 B hB256
  rcases hspec with ⟨hZ0, _⟩ | ⟨px, py, hns, _, hpt, hX, hY⟩
  · exact absurd hZ0 hZne
  · have hXc : (J.1 : ZMod Secp256k1.p) = (Bpt.1 : ZMod Secp256k1.p) * (J.2.2 : ZMod Secp256k1.p) ^ 2 := by
      have h1 : (J.1 : ZMod Secp256k1.p) = ((Bpt.1 * J.2.2 ^ 2 : ℕ) : ZMod Secp256k1.p) :=
        zmod_eq_of_mod_eq_p8 hX_mod
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    have hYc : (J.2.1 : ZMod Secp256k1.p) = (Bpt.2 : ZMod Secp256k1.p) * (J.2.2 : ZMod Secp256k1.p) ^ 3 := by
      have h1 : (J.2.1 : ZMod Secp256k1.p) = ((Bpt.2 * J.2.2 ^ 3 : ℕ) : ZMod Secp256k1.p) :=
        zmod_eq_of_mod_eq_p8 hY_mod
      simpa [Nat.cast_mul, Nat.cast_pow] using h1
    have hpx : px = (Bpt.1 : ZMod Secp256k1.p) := mul_right_cancel₀ (pow_ne_zero 2 hZne) (hX.symm.trans hXc)
    have hpy : py = (Bpt.2 : ZMod Secp256k1.p) := mul_right_cancel₀ (pow_ne_zero 3 hZne) (hY.symm.trans hYc)
    subst hpx; subst hpy
    refine ⟨hns, ?_⟩
    rw [zmod_smul_gen_val, ZMod.val_natCast_of_lt hBlt, hpt]

private theorem xorBatchP8_represents {B W : ℕ} (hBlt : B < Secp256k1.n) (hW : W ≤ 256)
    (hchk : checkXorBatchP8 (secpPows256P8.take W) B (xorBatchP8 (secpPows256P8.take W) B) = true) :
    (xorBatchP8 (secpPows256P8.take W) B).2.length = W ∧
    ∀ (t : ℕ) (ht : t < W),
      let pt := (xorBatchP8 (secpPows256P8.take W) B).2[t]'(by
        have hlen : (xorBatchP8 (secpPows256P8.take W) B).2.length = W := by
          unfold checkXorBatchP8 at hchk; rw [Bool.and_eq_true] at hchk
          have hadd_len : ∀ {P0 : ℕ × ℕ} {Q R : List (ℕ × ℕ)}, checkAddListP8 P0 Q R = true → Q.length = R.length := by
            intro P0 Q
            induction Q with
            | nil => intro R h; cases R <;> [rfl; simp [checkAddListP8] at h]
            | cons q qs ih =>
                intro R h; cases R with
                | nil => simp [checkAddListP8] at h
                | cons r rs => unfold checkAddListP8 at h; rw [Bool.and_eq_true] at h; simp [ih h.2]
          have hblen : ∀ (t0 : ℕ) (L : List (ℕ × ℕ)), (buildSignedPowsP8 B t0 L).length = L.length := by
            intro t0 L; induction L generalizing t0 with
            | nil => rfl
            | cons _ _ ih => simp [buildSignedPowsP8, ih]
          have h1 := hadd_len hchk.2
          rw [hblen, List.length_take, secpPows256P8_len, min_eq_left hW] at h1
          exact h1.symm
        omega)
      pt.1 < Secp256k1.p ∧ pt.2 < Secp256k1.p ∧
      ∃ hns : affCurve.Nonsingular (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p),
        ((((B ^^^ 2 ^ t : ℕ) : ZMod Secp256k1.n)) • Secp256k1.gen).1 =
          WeierstrassCurve.Affine.Point.some (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p) hns := by
  unfold checkXorBatchP8 at hchk
  rw [Bool.and_eq_true] at hchk
  have hadd_len : ∀ {P0 : ℕ × ℕ} {Q R : List (ℕ × ℕ)}, checkAddListP8 P0 Q R = true → Q.length = R.length := by
    intro P0 Q
    induction Q with
    | nil => intro R h; cases R <;> [rfl; simp [checkAddListP8] at h]
    | cons q qs ih =>
        intro R h; cases R with
        | nil => simp [checkAddListP8] at h
        | cons r rs => unfold checkAddListP8 at h; rw [Bool.and_eq_true] at h; simp [ih h.2]
  have hblen : ∀ (t0 : ℕ) (L : List (ℕ × ℕ)), (buildSignedPowsP8 B t0 L).length = L.length := by
    intro t0 L; induction L generalizing t0 with
    | nil => rfl
    | cons _ _ ih => simp [buildSignedPowsP8, ih]
  have hbget : ∀ (t0 : ℕ) (L : List (ℕ × ℕ)) (i : ℕ) (hi : i < L.length),
      (buildSignedPowsP8 B t0 L)[i]'(by rw [hblen]; exact hi) = signedPowP8 B (t0 + i) L[i] := by
    intro t0 L; induction L generalizing t0 with
    | nil => intro _ hi; simp at hi
    | cons q qs ih =>
        intro i hi; cases i with
        | zero => simp [buildSignedPowsP8]
        | succ i =>
            simp only [buildSignedPowsP8, List.getElem_cons_succ]
            rw [ih (t0 + 1) i (by simp at hi; omega), show t0 + 1 + i = t0 + (i + 1) by omega]
  have hadd_get : ∀ {P0 : ℕ × ℕ} {Q R : List (ℕ × ℕ)},
      checkAddListP8 P0 Q R = true → ∀ (i : ℕ) (hQ : i < Q.length) (hR : i < R.length),
        checkAffAddP8 P0 Q[i] R[i] = true := by
    intro P0 Q; induction Q with
    | nil => intro _ _ _ hQ; simp at hQ
    | cons q qs ih =>
        intro R h i hQ hR; cases R with
        | nil => simp [checkAddListP8] at h
        | cons r rs =>
            unfold checkAddListP8 at h; rw [Bool.and_eq_true] at h
            cases i with
            | zero => exact h.1
            | succ i => exact ih h.2 i (by simp at hQ; omega) (by simp at hR; omega)
  have hlen : (xorBatchP8 (secpPows256P8.take W) B).2.length = W := by
    have h1 := hadd_len hchk.2
    rw [hblen, List.length_take, secpPows256P8_len, min_eq_left hW] at h1
    exact h1.symm
  refine ⟨hlen, fun t ht => ?_⟩
  obtain ⟨hBx, _, hBns, hBpt⟩ := baseJacP8_sound hBlt hchk.1
  have ht256 : t < 256 := by omega
  obtain ⟨hPx, hPy, hPy0, hPns, hPpt⟩ := secpPows256P8_represents t ht256
  have htake_len : (secpPows256P8.take W).length = W := by rw [List.length_take, secpPows256P8_len, min_eq_left hW]
  have hadd_ok := hadd_get hchk.2 t (by rw [hblen, htake_len]; exact ht) (by rw [hlen]; exact ht)
  rw [hbget 0 (secpPows256P8.take W) t (by rw [htake_len]; exact ht), zero_add] at hadd_ok
  have htake_get : (secpPows256P8.take W)[t]'(by rw [htake_len]; exact ht) =
      secpPows256P8[t]'(by rw [secpPows256P8_len]; exact ht256) := List.getElem_take
  rw [htake_get] at hadd_ok
  cases hbt : B.testBit t with
  | false =>
      simp only [signedPowP8, hbt, Bool.false_eq_true, ↓reduceIte] at hadd_ok
      obtain ⟨hrx, hry, hrns, hsum⟩ := affAddP8_sound hBx hPx hBns hPns hadd_ok
      refine ⟨hrx, hry, hrns, ?_⟩
      rw [(nat_xor_two_pow_eq_p8 B t).2 hbt]
      have hcast : ((B + 2 ^ t : ℕ) : ZMod Secp256k1.n) = (B : ZMod Secp256k1.n) + ((2 ^ t : ℕ) : ZMod Secp256k1.n) := by push_cast; rfl
      rw [hcast, add_smul]
      change ((B : ZMod Secp256k1.n) • Secp256k1.gen).1 + (((2 ^ t : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 = _
      rw [hBpt, hPpt, hsum]
  | true =>
      simp only [signedPowP8, hbt, ↓reduceIte] at hadd_ok
      obtain ⟨hNx, _, hNns, hNpt⟩ := negPointP8_sound hPx hPy hPy0 hPpt
      obtain ⟨hrx, hry, hrns, hsum⟩ := affAddP8_sound (P₂ := (_, Secp256k1.p - _)) hBx hNx hBns hNns hadd_ok
      refine ⟨hrx, hry, hrns, ?_⟩
      obtain ⟨hge, hxor⟩ := (nat_xor_two_pow_eq_p8 B t).1 hbt
      rw [hxor]
      have hcast : ((B - 2 ^ t : ℕ) : ZMod Secp256k1.n) = (B : ZMod Secp256k1.n) + -((2 ^ t : ℕ) : ZMod Secp256k1.n) := by
        rw [Nat.cast_sub hge, sub_eq_add_neg]
      rw [hcast, add_smul]
      change ((B : ZMod Secp256k1.n) • Secp256k1.gen).1 + ((-((2 ^ t : ℕ) : ZMod Secp256k1.n)) • Secp256k1.gen).1 = _
      rw [hBpt, hNpt, hsum]

/-! ## Section 3: 3-Coord `sat3` Soundness on All 12 Bases (`all32_pair_output_triple_coord`) -/

private theorem all_bases12P8_sat3_ok : ∀ B ∈ bases12P8, checkBaseSat3P8 B = true := by
  intro B hB
  simp only [bases12P8, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chk_pair3_0
  · exact chk_pair3_1
  · exact chk_pair3_2
  · exact chk_pair3_3
  · exact chk_pair3_4
  · exact chk_pair3_5
  · exact chk_pair3_6
  · exact chk_pair3_7
  · exact chk_pair3_8
  · exact chk_pair3_9
  · exact chk_pair3_10
  · exact chk_pair3_11

private def countSatHitP8 (x0 : ℕ) (qx : Bool) (p : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (v, row) :: rest => (if v.testBit x0 == qx && row.testBit p then 1 else 0) + countSatHitP8 x0 qx p rest

private theorem splitSat3P8_spec (x0 p : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (s1 s2 s3 t1 t2 t3 : ℕ),
      ((splitSat3P8 x0 L s1 s2 s3 t1 t2 t3).1.testBit p = true →
        s3.testBit p = true ∨ (s2.testBit p = true ∧ 1 ≤ countSatHitP8 x0 false p L) ∨
        (s1.testBit p = true ∧ 2 ≤ countSatHitP8 x0 false p L) ∨ 3 ≤ countSatHitP8 x0 false p L) ∧
      ((splitSat3P8 x0 L s1 s2 s3 t1 t2 t3).2.testBit p = true →
        t3.testBit p = true ∨ (t2.testBit p = true ∧ 1 ≤ countSatHitP8 x0 true p L) ∨
        (t1.testBit p = true ∧ 2 ≤ countSatHitP8 x0 true p L) ∨ 3 ≤ countSatHitP8 x0 true p L) := by
  have hstep : ∀ (v row : ℕ) (rest : List (ℕ × ℕ)) (qx : Bool) (a1 a2 a3 : ℕ),
      (∀ (x1 x2 x3 : ℕ),
        (x3.testBit p = true ∨ (x2.testBit p = true ∧ 1 ≤ countSatHitP8 x0 qx p rest) ∨
         (x1.testBit p = true ∧ 2 ≤ countSatHitP8 x0 qx p rest) ∨ 3 ≤ countSatHitP8 x0 qx p rest) →
        x1 = (if v.testBit x0 == qx then Nat.lor a1 row else a1) →
        x2 = (if v.testBit x0 == qx then Nat.lor a2 (Nat.land a1 row) else a2) →
        x3 = (if v.testBit x0 == qx then Nat.lor a3 (Nat.land a2 row) else a3) →
        a3.testBit p = true ∨ (a2.testBit p = true ∧ 1 ≤ countSatHitP8 x0 qx p ((v, row) :: rest)) ∨
        (a1.testBit p = true ∧ 2 ≤ countSatHitP8 x0 qx p ((v, row) :: rest)) ∨
        3 ≤ countSatHitP8 x0 qx p ((v, row) :: rest)) := by
    intro v row rest qx a1 a2 a3 x1 x2 x3 h hx1 hx2 hx3
    subst hx1; subst hx2; subst hx3
    unfold countSatHitP8
    cases hmatch : (v.testBit x0 == qx)
    · rw [hmatch] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, zero_add] at h ⊢; exact h
    · rw [hmatch] at h
      simp only [↓reduceIte, Bool.true_and] at h ⊢
      cases hr : row.testBit p
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rcases h with h3 | ⟨h2, hc⟩ | ⟨h1, hc⟩ | hc
        · rw [testBit_lor_p8, testBit_land_p8, hr, Bool.and_false, Bool.or_false] at h3; exact Or.inl h3
        · rw [testBit_lor_p8, testBit_land_p8, hr, Bool.and_false, Bool.or_false] at h2; exact Or.inr (Or.inl ⟨h2, hc⟩)
        · rw [testBit_lor_p8, hr, Bool.or_false] at h1; exact Or.inr (Or.inr (Or.inl ⟨h1, hc⟩))
        · exact Or.inr (Or.inr (Or.inr hc))
      · simp only [↓reduceIte]
        rcases h with h3 | ⟨h2, hc⟩ | ⟨h1, hc⟩ | hc
        · rw [testBit_lor_p8, testBit_land_p8, hr, Bool.and_true, Bool.or_eq_true] at h3
          rcases h3 with h3' | h2'
          · exact Or.inl h3'
          · exact Or.inr (Or.inl ⟨h2', by omega⟩)
        · rw [testBit_lor_p8, testBit_land_p8, hr, Bool.and_true, Bool.or_eq_true] at h2
          rcases h2 with h2' | h1'
          · exact Or.inr (Or.inl ⟨h2', by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h1', by omega⟩))
        · rw [testBit_lor_p8, hr, Bool.or_eq_true] at h1
          rcases h1 with h1' | _
          · exact Or.inr (Or.inr (Or.inl ⟨h1', by omega⟩))
          · exact Or.inr (Or.inr (Or.inr (by omega)))
        · exact Or.inr (Or.inr (Or.inr (by omega)))
  intro L
  induction L with
  | nil => intro s1 s2 s3 t1 t2 t3; exact ⟨Or.inl, Or.inl⟩
  | cons hd rest ih =>
      rcases hd with ⟨v, row⟩
      intro s1 s2 s3 t1 t2 t3
      unfold splitSat3P8
      cases hv : v.testBit x0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (Nat.lor s1 row) (Nat.lor s2 (Nat.land s1 row)) (Nat.lor s3 (Nat.land s2 row)) t1 t2 t3
        exact ⟨fun h => hstep v row rest false s1 s2 s3 _ _ _ (hrec.1 h) (by simp [hv]) (by simp [hv]) (by simp [hv]),
          fun h => hstep v row rest true t1 t2 t3 _ _ _ (hrec.2 h) (by simp [hv]) (by simp [hv]) (by simp [hv])⟩
      · simp only [↓reduceIte]
        have hrec := ih s1 s2 s3 (Nat.lor t1 row) (Nat.lor t2 (Nat.land t1 row)) (Nat.lor t3 (Nat.land t2 row))
        exact ⟨fun h => hstep v row rest false s1 s2 s3 _ _ _ (hrec.1 h) (by simp [hv]) (by simp [hv]) (by simp [hv]),
          fun h => hstep v row rest true t1 t2 t3 _ _ _ (hrec.2 h) (by simp [hv]) (by simp [hv]) (by simp [hv])⟩

private theorem exists_hit_not_in_pair_p8 {x0 p : ℕ} {qx : Bool} {L : List (ℕ × ℕ)} (j1 j2 : ℕ)
    (h3 : 3 ≤ countSatHitP8 x0 qx p L) :
    ∃ t : ℕ, ∃ ht : t < L.length, t ≠ j1 ∧ t ≠ j2 ∧ L[t].1.testBit x0 = qx ∧ L[t].2.testBit p = true := by
  have hcnt : ∀ L' : List (ℕ × ℕ), countSatHitP8 x0 qx p L' =
      ((Finset.range L'.length).filter fun t =>
        if h : t < L'.length then L'[t].1.testBit x0 = qx ∧ L'[t].2.testBit p = true else False).card := by
    intro L'
    induction L' with
    | nil => simp [countSatHitP8]
    | cons hd rest ih =>
        rcases hd with ⟨v, row⟩
        rw [countSatHitP8, ih]
        simp only [List.length_cons]
        have hsplit : Finset.range (rest.length + 1) = insert 0 ((Finset.range rest.length).image Nat.succ) := by
          ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          cases t <;> simp
        rw [hsplit, Finset.filter_insert]
        have hnot0 : 0 ∉ ((Finset.range rest.length).image Nat.succ).filter
            (fun t => if h : t < rest.length + 1 then ((v, row) :: rest)[t].1.testBit x0 = qx ∧ ((v, row) :: rest)[t].2.testBit p = true else False) := by
          intro h; have := (Finset.mem_filter.mp h).1; simp at this
        have himg : (((Finset.range rest.length).image Nat.succ).filter
            (fun t => if h : t < rest.length + 1 then ((v, row) :: rest)[t].1.testBit x0 = qx ∧ ((v, row) :: rest)[t].2.testBit p = true else False)).card =
            ((Finset.range rest.length).filter fun t =>
              if h : t < rest.length then rest[t].1.testBit x0 = qx ∧ rest[t].2.testBit p = true else False).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
          congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨ht, hb⟩; refine ⟨ht, ?_⟩; simp only [show t + 1 < rest.length + 1 by omega, ↓reduceDIte, List.getElem_cons_succ] at hb; simpa [ht] using hb
          · rintro ⟨ht, hb⟩; refine ⟨ht, ?_⟩; simp only [ht, ↓reduceDIte] at hb; simpa [show t + 1 < rest.length + 1 by omega] using hb
        by_cases hc : v.testBit x0 = qx ∧ row.testBit p = true
        · have hbc : (v.testBit x0 == qx && row.testBit p) = true := by simp [hc.1, hc.2]
          rw [hbc]
          simp only [↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, hc, and_self]
          rw [Finset.card_insert_of_notMem hnot0, himg]; omega
        · have hbc : (v.testBit x0 == qx && row.testBit p) = false := by
            by_cases h1 : v.testBit x0 = qx
            · have h2 : row.testBit p = false := Bool.eq_false_iff.mpr fun h => hc ⟨h1, h⟩
              simp [h1, h2]
            · simp [h1]
          rw [hbc]
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.zero_lt_succ, ↓reduceDIte,
            List.getElem_cons_zero, hc]
          exact himg.symm
  let hits := (Finset.range L.length).filter fun t =>
    if h : t < L.length then L[t].1.testBit x0 = qx ∧ L[t].2.testBit p = true else False
  let bad : Finset ℕ := {j1, j2}
  have hbad_le : bad.card ≤ 2 := Finset.card_le_two
  have hne : (hits \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h0
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h0)
    have h3' : 3 ≤ hits.card := by rw [← hcnt L]; exact h3
    omega
  obtain ⟨t, ht⟩ := hne
  rcases Finset.mem_sdiff.mp ht with ⟨hth, htnot⟩
  rcases Finset.mem_filter.mp hth with ⟨htr, hb⟩
  have htlt : t < L.length := Finset.mem_range.mp htr
  simp only [htlt, ↓reduceDIte] at hb
  exact ⟨t, htlt, fun h => htnot (by simp [bad, h]), fun h => htnot (by simp [bad, h]), hb.1, hb.2⟩

private theorem bool_if_not_eq_true_p8 (c b : Bool) (h : (if !c then false else b) = true) :
    c = true ∧ b = true := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem checkBaseSat3P8_elim (B : ℕ) (h : checkBaseSat3P8 B = true) :
    let pows := secpPows256P8.take 230
    let res := xorBatchP8 pows B
    let r1 := repPowFuelP8 512 10 512
    let diag := repPowFuelP8 513 10 512
    let up := mkUpperTriP8 512
    let lo := mkLowerTriP8 512
    let allOff := Nat.lor up lo
    let rows := res.2.map fun pt => (ptBits512P8 pt, mkRowSubP8 (ptBits512P8 pt) 512 r1 diag up lo)
    checkXorBatchP8 pows B res = true ∧ checkSat3LoopP8 rows diag allOff 0 512 = true :=
  bool_if_not_eq_true_p8 _ _ h

private theorem checkSat3LoopP8_get (rows : List (ℕ × ℕ)) (diag allOff : ℕ) :
    ∀ (xs cnt x0 : ℕ), xs ≤ x0 → x0 < xs + cnt →
      checkSat3LoopP8 rows diag allOff xs cnt = true →
      let (s3, t3) := splitSat3P8 x0 rows 0 0 0 0 0 0
      let req := Nat.xor allOff (Nat.land allOff (bRowColExclP8 512 x0 diag))
      Nat.land (Nat.land s3 t3) req = req := by
  intro xs cnt
  induction cnt generalizing xs with
  | zero => intro _ h1 h2; omega
  | succ cnt ih =>
      intro x0 h1 h2 hok
      unfold checkSat3LoopP8 at hok
      rw [Bool.and_eq_true] at hok
      by_cases heq : xs = x0
      · subst heq; exact beq_iff_eq.mp hok.1
      · exact ih (xs + 1) x0 (by omega) (by omega) hok.2

private theorem pair_from_sym_of_sat3_p8 {B : ℕ} {pts : List (ℕ × ℕ)}
    {j₁ j₂ : Fin 256} {b₁ b₂ : Bool}
    (hBsafe : ∀ t < 256, 2 ^ 256 - Secp256k1.n ≤ B ^^^ 2 ^ t ∧ B ^^^ 2 ^ t < Secp256k1.n)
    (hBj1 : B.testBit j₁.val = b₁) (hBj2 : B.testBit j₂.val = b₂)
    (hpts_len : pts.length = 230)
    (hrep : ∀ (t : ℕ) (ht : t < 230),
      let pt := pts[t]'(by rw [hpts_len]; exact ht)
      pt.1 < Secp256k1.p ∧ pt.2 < Secp256k1.p ∧
      ∃ hns : affCurve.Nonsingular (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p),
        (((B ^^^ 2 ^ t : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
          WeierstrassCurve.Affine.Point.some (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p) hns)
    (r1 diag up lo allOff : ℕ)
    (hr1 : r1 = repPowFuelP8 512 10 512)
    (hdiag : diag = repPowFuelP8 513 10 512)
    (hup : up = mkUpperTriP8 512)
    (hlo : lo = mkLowerTriP8 512)
    (hallOff : allOff = Nat.lor up lo)
    (hchk : checkSat3LoopP8 (pts.map fun pt => (ptBits512P8 pt, mkRowSubP8 (ptBits512P8 pt) 512 r1 diag up lo)) diag allOff 0 512 = true)
    (x0 u v : Fin 512) (qx qpair : Bool) (hxu : x0 ≠ u) (hxv : x0 ≠ v) (huv : u ≠ v) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨x0.val + 1, by omega⟩ = qx ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨u.val + 1, by omega⟩ = qpair ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨v.val + 1, by omega⟩ = qpair := by
  let rows := pts.map fun pt => (ptBits512P8 pt, mkRowSubP8 (ptBits512P8 pt) 512 r1 diag up lo)
  have hrows_len : rows.length = 230 := by
    change (pts.map _).length = 230
    rw [List.length_map]; exact hpts_len
  have hone := checkSat3LoopP8_get rows diag allOff 0 512 x0.val (Nat.zero_le _) x0.isLt hchk
  set p_lo := min u.val v.val
  set p_hi := max u.val v.val
  have hlt_ph : p_lo < p_hi := by
    have := Fin.val_ne_of_ne huv
    dsimp only [p_lo, p_hi]; omega
  set rr := if qpair then p_hi else p_lo
  set tt := if qpair then p_lo else p_hi
  have hrr : rr < 512 := by cases qpair <;> simp [rr, p_lo, p_hi, u.isLt, v.isLt]
  have htt : tt < 512 := by cases qpair <;> simp [tt, p_lo, p_hi, u.isLt, v.isLt]
  have hrr_ne_tt : rr ≠ tt := by cases qpair <;> simp [rr, tt] <;> omega
  have hrr_ne_x : rr ≠ x0.val := by
    have h1 := Fin.val_ne_of_ne hxu.symm; have h2 := Fin.val_ne_of_ne hxv.symm
    cases qpair <;> simp only [rr, p_lo, p_hi, Bool.false_eq_true, ↓reduceIte] <;> omega
  have htt_ne_x : tt ≠ x0.val := by
    have h1 := Fin.val_ne_of_ne hxu.symm; have h2 := Fin.val_ne_of_ne hxv.symm
    cases qpair <;> simp only [tt, p_lo, p_hi, Bool.false_eq_true, ↓reduceIte] <;> omega
  set pos := rr * 513 + tt
  have hreq_pos : (Nat.xor allOff (Nat.land allOff (bRowColExclP8 512 x0.val diag))).testBit pos = true := by
    have hdiv : pos / 513 = rr := by
      dsimp only [pos]
      rw [mul_comm rr, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by omega : tt < 513), add_zero]
    have hmod : pos % 513 = tt := by
      dsimp only [pos]
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : tt < 513)]
    have hall_t : allOff.testBit pos = true := by
      rw [hallOff, hup, hlo, testBit_lor_p8, testBit_mkUpperTriP8, testBit_mkLowerTriP8, hdiv, hmod]
      rcases lt_or_gt_of_ne hrr_ne_tt with h | h <;> simp [hrr, htt, h]
    have hexcl_f : (bRowColExclP8 512 x0.val diag).testBit pos = false := by
      unfold bRowColExclP8
      rw [hdiag, testBit_lor_p8, testBit_shiftLeft_p8, testBit_fullMask_p8, testBit_shiftLeft_p8,
        testBit_repPowFuelP8 (by decide : 1 ≤ 513) 10 512 (by decide)]
      have h1 : (decide (x0.val * 513 ≤ pos) && decide (pos - x0.val * 513 < 512)) = false := by
        rcases lt_or_gt_of_ne hrr_ne_x with hlt | hgt
        · simp [show ¬ (x0.val * 513 ≤ pos) by omega]
        · simp [show ¬ (pos - x0.val * 513 < 512) by omega]
      have h2 : (decide (x0.val ≤ pos) &&
          (decide ((pos - x0.val) / 513 < 512) && decide ((pos - x0.val) % 513 = 0))) = false := by
        by_cases hle : x0.val ≤ pos
        · have hne0 : (pos - x0.val) % 513 ≠ 0 := by
            intro h0
            rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
            have hsum : rr * 513 + tt = q * 513 + x0.val := by omega
            have hmt := congrArg (· % 513) hsum
            rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt (by omega : tt < 513), Nat.mod_eq_of_lt (by omega : x0.val < 513)] at hmt
            exact htt_ne_x hmt
          simp [hle, hne0]
        · simp [hle]
      rw [h1, h2]; rfl
    rw [testBit_xor_land_p8, hall_t, hexcl_f]; rfl
  have hbit := congrArg (fun z => z.testBit pos) hone
  rw [hreq_pos, testBit_land_p8, testBit_land_p8, Bool.and_eq_true, Bool.and_eq_true] at hbit
  have h3 : 3 ≤ countSatHitP8 x0.val qx pos rows := by
    cases qx
    · rcases (splitSat3P8_spec x0.val pos rows 0 0 0 0 0 0).1 hbit.1.1 with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ | hcnt
      · rw [Nat.zero_testBit] at h0; cases h0
      · rw [Nat.zero_testBit] at h0; cases h0
      · rw [Nat.zero_testBit] at h0; cases h0
      · exact hcnt
    · rcases (splitSat3P8_spec x0.val pos rows 0 0 0 0 0 0).2 hbit.1.2 with h0 | ⟨h0, _⟩ | ⟨h0, _⟩ | hcnt
      · rw [Nat.zero_testBit] at h0; cases h0
      · rw [Nat.zero_testBit] at h0; cases h0
      · rw [Nat.zero_testBit] at h0; cases h0
      · exact hcnt
  obtain ⟨t, htL, hne1, hne2, hvx, hrowb⟩ := exists_hit_not_in_pair_p8 j₁.val j₂.val h3
  have ht230 : t < 230 := by omega
  obtain ⟨hpx, hpy, hns, hpt⟩ := hrep t ht230
  have hget_row : rows[t] = (ptBits512P8 (pts[t]'(by omega)), mkRowSubP8 (ptBits512P8 (pts[t]'(by omega))) 512 r1 diag up lo) :=
    List.getElem_map _
  rw [hget_row] at hvx hrowb
  set v512 := ptBits512P8 (pts[t]'(by omega))
  have hsound := testBit_mkRowSubP8_sound (v := Nat.shiftLeft v512 1) (a0 := 0) (m := 512) (r := rr) (t := tt)
    (by decide) (by decide) hrr htt
  have hsh_cancel : Nat.shiftRight (Nat.shiftLeft v512 1) 1 = v512 := by
    apply Nat.eq_of_testBit_eq; intro k; rw [testBit_shiftRight_p8, testBit_shiftLeft_p8]
    simp [show 1 ≤ k + 1 by omega]
  rw [hsh_cancel, ← hr1, ← hdiag, ← hup, ← hlo] at hsound
  have hv_bits : v512.testBit p_lo = qpair ∧ v512.testBit p_hi = qpair := by
    cases qpair
    · simp only [Bool.false_eq_true, ↓reduceIte, rr, tt] at hsound hrowb pos
      obtain ⟨h1, h2⟩ := hsound.1 hlt_ph hrowb
      rw [testBit_shiftLeft_p8, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left] at h1 h2
      exact ⟨h1, h2⟩
    · simp only [↓reduceIte, rr, tt] at hsound hrowb pos
      obtain ⟨h1, h2⟩ := hsound.2 hlt_ph hrowb
      rw [testBit_shiftLeft_p8, decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left] at h1 h2
      exact ⟨h2, h1⟩
  have huv_bits : v512.testBit u.val = qpair ∧ v512.testBit v.val = qpair := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with h | h
    · simpa [p_lo, p_hi, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)] using hv_bits
    · obtain ⟨h1, h2⟩ := hv_bits
      simp only [p_lo, p_hi, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)] at h1 h2
      exact ⟨h2, h1⟩
  obtain ⟨hlo_k, hhi_k⟩ := hBsafe t (by omega)
  refine ⟨B ^^^ 2 ^ t, hlo_k, hhi_k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false hne1, Bool.xor_false, hBj1]
  · rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false hne2, Bool.xor_false, hBj2]
  · rw [← ptBits512P8_testBit hpx hpy hpt x0]; exact hvx
  · rw [← ptBits512P8_testBit hpx hpy hpt u]; exact huv_bits.1
  · rw [← ptBits512P8_testBit hpx hpy hpt v]; exact huv_bits.2

/-- **5-Variable Pair-Output Triple-Coord Coverage (`secp256k1_exact_all32_pair_output_triple_coord`):**
For EVERY pair of distinct output bits `j₁ ≠ j₂ : Fin 256`, EVERY 3 distinct coordinate bits
`a, b, c : Fin 512`, and ALL 32 Boolean patterns `(b₁, b₂, sa, sb, sc)`, there exists a
uniquely recovered scalar `k ∈ [2^256 - n, n)` matching all 5 bits simultaneously! -/
theorem secp256k1_exact_all32_pair_output_triple_coord
    (j₁ j₂ : Fin 256) (hj : j₁ ≠ j₂)
    (a b c : Fin 512) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (b₁ b₂ sa sb sc : Bool) :
    ∃ k : ℕ, 2 ^ 256 - Secp256k1.n ≤ k ∧ k < Secp256k1.n ∧
      k.testBit j₁.val = b₁ ∧ k.testBit j₂.val = b₂ ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ = sa ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨b.val + 1, by omega⟩ = sb ∧
      encodeSecpPoint ((k : ZMod Secp256k1.n) • Secp256k1.gen) ⟨c.val + 1, by omega⟩ = sc := by
  obtain ⟨B, hBmem, hBj1, hBj2⟩ := bases12P8_ca2_cover j₁ j₂ hj b₁ b₂
  obtain ⟨hBlt, hBsafe⟩ := bases12P8_mem_safe hBmem
  have hpair := checkBaseSat3P8_elim B (all_bases12P8_sat3_ok B hBmem)
  have hxor_ok := hpair.1
  have hchk := hpair.2
  obtain ⟨hpts_len, hrep⟩ := xorBatchP8_represents hBlt (by decide) hxor_ok
  have hpair_from_sym := fun x0 u v qx qpair hxu hxv huv =>
    pair_from_sym_of_sat3_p8 hBsafe hBj1 hBj2 hpts_len hrep
      (repPowFuelP8 512 10 512) (repPowFuelP8 513 10 512) (mkUpperTriP8 512) (mkLowerTriP8 512)
      (Nat.lor (mkUpperTriP8 512) (mkLowerTriP8 512)) rfl rfl rfl rfl rfl hchk
      x0 u v qx qpair hxu hxv huv
  by_cases h1 : sb = sc
  · subst h1; exact hpair_from_sym a b c sa sb hab hac hbc
  · by_cases h2 : sa = sc
    · subst h2
      obtain ⟨k, h1', h2', h3', h4', hb', ha', hc'⟩ := hpair_from_sym b a c sb sa hab.symm hbc hac
      exact ⟨k, h1', h2', h3', h4', ha', hb', hc'⟩
    · have h3 : sa = sb := by cases sa <;> cases sb <;> cases sc <;> simp_all
      subst h3
      obtain ⟨k, h1', h2', h3', h4', hc', ha', hb'⟩ := hpair_from_sym c a b sc sa hac.symm hbc.symm hab
      exact ⟨k, h1', h2', h3', h4', ha', hb', hc'⟩

/-! ## Section 4: 800-Point GF(2) Dual-Orthogonality Certificate (`dual800_exact_orthogonality_p8`) -/

def duals800P8 : List ℕ := [
  0x1671073f3e57e4ae75d690e2fc9d7b509673c9168194cc052d0a0d9103860d51c8b01a8e8bfe49e905e182da819d81ebd076fbfe912e75a1b035b0e7b075c35530cbe266fb70579931ac3483a8c01513f3812987da7c72c2be73a1be1d5659a7,
  0x80b44af1029c742218fc2afd86e96fd89763dced4e42f2a959cd872d17338e610b337a756842e418b5360698c1b881daa2dcf521d5e6c54ba4cf0ca4384b0ab089186f9cc7dbf1dabb346bab19bcd7c74c3eee9612b1d1263f9f593892846e23f,
  0x814eccea847f62c11faa27b6cac2cf745160026b14ca2c703a66ae8b04b7595fbfa82cf369fc22679f4f3c55278f333f1f60f2db4d9524cf25b10243549d9baed0ec1fcea35aba78c17e3d58388d13e3fb84ebdf9399c3d93c9bb000fe8f5557,
  0x851ef9447aaa14c95ab12c363d3318f0875cfc04b0424f1ea0d5ad6a937fc27ee3dd8db9d5d17f3062bc1fbd3fe835b4a50c0c1b6366fee63d67aae84ed06bc06158f523304abcea6c14cb7fb12368fa11b7cfac658d1253caf0ed9337c19050f,
  0x85eaaae299581844d9a4df8fb1786eb4859f0ef0f007f114390f65d668cae492c86b29ea6a355730ee897b2f7808db34cbef35180af19a698c6cdf0764274315f3c690bc9effda9e58cd71b5cde79d9c5d9bae14cbf4f6e2cbdc2c1cdb6501ff,
  0x82fa353660c3f7603b1f9e4134013a4d2db14e35112f6b9b69156aeab07c42e4645f82575ef53d1da922615ea99bb08612231e02df45c45f9bd80a53a57ce1dd243ae8799333ab9d84c3b8d1c377b30e4613976d477f49003050b208a8fc49c91,
  0xff37b120d3ab72a7dc12fe4695cc4802ea277c6198d63c31f96d15ac286412e7a4c2d1a07e9d39c6950b70a08d11cc9da03d46b95988ff765324a6923149bfdcbf845bc6741f15c7b714dfb651af055e74a3651bd1771ab041b0dfe361a7cfb,
  0x854f03517d2a2293818f46b15e4af3e9dacd67e73722cbeb9006eadfbb0a536a6cac5d31700ded3c9b700b9fb70decb98734b3eb975083c5ebe23d77caa6bfeabe78dfbe921618bc4ee6b5da5abf5aee6e1eebbf16dbeb852ca63db99bc2d5662,
  0x8c2e377f53f2a0fe3b7ceecc3b7506f3e6f44c34c306dd00a48690d8268c143dab38540eb02f2429bf95d7cc9644c9f07d75eb55a892a7c14071516d7b32f879108de2af7cec53c4d0f0c1f41ec98abda86698d2dd3dd96ab3b52ba4b7d0d5ba4,
  0xb9aa5bacdf3485838b0bd91d5b2d9759e4c52eef1181b082807e9ea4056cdc052e59a2d8bf7058ea085db28c1ca46c52ef153b8ab677356c2cba0e4628a7e4b179f906a32e9d27b7c2cd4d2a924914a3be540e0a6d304e888f888c2a836ead16,
  0x3569aeb861f9ed276f794337c28207b7dd0c502623bc9856ab5cae44efe3448c6095437af8a3a2c62dc9bbea88586756f4c4957d1bbe83d0bf13fa13c98225b8bbf61215d783b53f032bde669f1a8f499c4cde34f2c4d0e03703489f88c4f296,
  0x8da87679bdfb34d1716d7ebf31d55d48237b530e9082e0a143264a828a9e5ff3ea63df3edfc5872dcb3adcc52d2cd9d9a0c416f7ce8d1519c4b4e625ffa70edb40502899fd0f64efee4e5a8eaf01c12fb0587a4ae8a65613d0d046b69f5768465,
  0x289d1bb64e25f234862cc2e15fc745e9680efa1260e44236b6fb313802c4f6775f04bb4646f96ead9dfbdd5edc0791969e698ee607535e3808d464c56ffad8f9c9deb344654e09737437caaa8757fc63e58ce10856b58191c090c330bab698e6,
  0x7681e3bafa4d49d3312da682428272ca9f642c0a45c2de4998e002f4fcfb20b91327c56bcdbf9860ff94ddf8f1587919a035856a7d080ddc2fb0e2f583e46c8f8bacd906792b2b6d8f225dc1661ae47b8ad5b20ff20c18f3941cfcc9d1bafb94,
  0x8deb5a598c3cddf909f0430a487f2ef48c93b3562b9928b91aed71c6b04a1b3b5973987915da0f774fa705bde328501d0a5bfd50a3853d80cbc808a2412bb1f056079d3834e3b36e50a90179f5ba472cff49895c0109f3fd13b8abd54c9d44395,
  0xd7529313c8711252b772a3369d96072c3b77288416250598e2108be7075424efdd9ae604cd8c2456de7826cb439fbaa4a9bbe06cfd9f26672c12dce92ad2502ab48f66a3686fa3ee06ea50e8da9e959481275d14dab8be60b0bdc1c3fa0e52ad,
  0x8f5322891a15da35ff31cdbb276a20bd72d8da775d9139de8cc59202fe007eba509f4ea129841ddcf59e7afff14d224ca9ff434402c9f7bcc1ef4b69397db53b31c693ff7d483d374b3491ff03e7ed596ea3825c959e05046e66c5a369d95c23,
  0x895f8743e2700e420144c36e68f3483651b08d5e1cee07a89aa7ce2c9cf3cdfd87c4fdc304570e7a156d0c434462eab1f98522e76e5a4c51d6bb8084cd8a02084c0425984b2261d802d788e3727c9b42d1b468e3fba1ad3d8e819c19ec8505079,
  0x1011e5140b91b47944b1e9daff6f3b111cccfc239bef971a525599724c1801eaa764f2419c4d3c8646284b5c57a89ba202f8ba9875bca8920699b6b3f5d4ca00597fe882d90572214302843d7d074f1babb05dd42495f4ee77803309176d5c48,
  0x8ff69b691568540e39a3beee2de425d1b5e74be43b7dd2987b6fd8dcfcaaaa32e838e8867209dce7a2b1f59459fc7dce5aa3d4743f138426f01961f449e4443d75512cf7ca64e9098dec0cb42af561da96c558ca8d7bb07a49eb6b9908b284fdc,
  0x99199816e562d0dc022902f9756f5d246c696e934b2c6c88f2d74cbd38502d31c884ec54affbdabad85d1f0b098d2a71a7311f57e14baf5227ac1bd18b16939bbf978b950440f0b89bef3b49a92298fd7edc6aab60a108bcf6374ba41df32908,
  0x8a4c630e9be5a1494c9af5c9f155fc3da17212f18a20a0bd9c9dadea25ca42a79430399347557d59143b936e4af10803b85cbd1e7da8f3893d9dc0e9984169c0a03b4929b12249fa3741b3b2bf33dc220ac53a13c68aceabdfbffbce6a238d0f,
  0xb50d972c8e6b43d52e23072b2de22df3e1a76ff42bf07f9ea84e7b75358cc2d0ddf3563d9f81e938a112dc11c94db1b4debd1be2119e37630f09d92cd890365386f43ec65f335033ceaafd81316f73ef8a9e6f79f0a8839b840bbe9143f96321,
  0xee64e3dfe6c2a64ff7249bdee8da47ba9728a29d580fbce3335fbb05de82d1797666309d288b48e03dd46eab7a683993953352013bf845396d5468328adc0c7f2645c0f6a3db7b45a51020609625563511f0656052f5644520b445fa83567b6e,
  0x8cab97e25acecefaa9b2cbc2e65d2f2f58f3df3c7fa910b8d35fa31262e3fcfef914704f4e1f10c1c738fa052e01a2f4add2bc1aafb2b0400a5e3960333da3348720b8b5b9d4bfdb7874760996b1b41e8ca0a47c590e463c1b9c48c3ec32b5382,
  0x8088200ea4aa77361978a969c7b9a039f806df74673ffa5e82b9901db0c831166873c88e87aa02d74c84f221b030abb772d9f1b8c044569b19a9e7e37c4b09870f60695ebc31a2f201e5a3bcc4714e30b938117f11d20f6ecc529def26cd017f9,
  0x459cc85a737a6e20cc60284b1c56111980e836a0c043448e856b26a0b71ed17accb7c75b507e2125aea65e20f5ac9ea6331c7bf604ff6228c575812b93d101646721f0d66dddb5db235d50d03c3a6017067056390e7aedc06352bb438e6a47bc,
  0x7cece7a2a513677f98cc49ef2a26ddbd11e0ae780608044fe7f5ebe71ac1044df88c63f3930de0b0745133a436795b11b70166adcd5f812cd84eaa7bdcff8a913a2797e55b8c1225837daf5e18c8aeb0b50a5d29fa5518fc4104d75119b628b4,
  0x81d79dd8229ceb745ba9d82f9d71ae2cd2d12bb5947f1aaa1070a0af4ffff8de113302d676dfdf2e1c6df30b4f77bccdf09a539c3caaafbc6e5a3b7006747685427bc016f94655ba513a6cea8ceb2b245bcabf7321c053d2bcb7496ef57764a90,
  0x858814ab303496a71c277e72b1addd3c4ab0fc9b1b3b07a470890b28a92248fe6376d9b591b2b410f9ae2924ecea2637044105a639421759cd6cdde8dc883c03a1654cc03eb7f5a4b190afa2eebfbeb57d16c68e94d0b356eaa73cd19dc44d133,
  0x87daa09bf2f8c95c6a1c1980e3676596dd9e06971a6adf0c8260fc90bf96664719b241a9baa45250b0e4ed820bcbeea0e1e9e9e9f41d8bba237fe48c4bc9373f0cf7be2ae559faeccc06b3ccb641b2f345f628246762b2726382caad4da3bb8a4,
  0x96f8531487de25f289c5ebbf606c402fd91a65642f295e562ac5683035634e18b4b62d1fb359f571e3b4096e59c2ff942d9fc9bcbd651c83aff393f6e0a10c719c096dbf59154569059137c43d3997a7e76e3924a34edf4afb896d0b824ae401,
  0xfe25bad26b5a95158bd1456f2f6ecf3de0e41653db738a50f156d49ff571ae7218a3ae1e9674f45702a3224e8ca73bbfac1f5a6f721711d8e2716623c9ca5d1658c1077890bcf4a8e692b234a75edc9e5f10d9c0986606176d982470eb33550c,
  0x8d99602643eced3b9c8341b21f5e2d0f346552dce02547e0eb69bca18cb5ce7f132aff78ccdd24a8203316f4c60837e168947b81dcede32946e01ab3b0b5b3d399281e8010001e80e8a9afb26aae5f506f1616ee8a610762facb4c03f66e44427,
  0x87a031fb67de0dfa82e19f52efbb46146d5fafab74f45a53c952ec25eec7efd15670fc75e37aa5a4aa1cc121e43151f59527abfc644b29f5df40e979f9f91177e34f929629a1c9be3e0319bd55672e2481f9c30d99aa9562d48fd7edeac21454e,
  0x84a770bf72334ed56e054e095111e61b812af048cb3876a998ea239029e04261bcb9e3b387a3d74ce4fa23412ba4a20c771b5b5d8ed68b005073454df80f96f2cf8512d26aa14e8adee695bcc94d01a9c5d694a6f3475e029fdb8cccbb81ed7d8,
  0x86077a04d422ea69b16b00670c4e2c47b16b280b3cb96aeaa0aa73f17d68334f23e0f89ceb24b49d4a8936fa993ea7b8145c3d3fe200acf3c985d8bb7a2caf0f3778dd8092033f14ed1c7153cb9db23adcb6d26e57ac20ddabb279fabab876b24,
  0x772d988d849943463d3dd3c7fba54ba187d19015b6bd0c12a3731f42df5db572532b941f2c1cdc0dbfaa77bd56bea9d2fed6891b2832d8e1c2e947ce6d091ecaca0cf345e65c6595c30c82c178db0ddbcc83026154491f9542d644641cf13c1a,
  0x200ee82d446c3333835a964cd2f6e5646441eba8d01a3dc8a1b55281b753594412c6ceccb8c2ad5064ebe376d5c692abfafe3d51f73f8c94c74e21b3fa4b8b4a8c8f3555913c0b898851a02f03a75fd38d54430516272cc31844e5bf9a907466,
  0xb407e84014a898f125bc586d3787cbfd4e299949917368b8e133c56043a4ce372ea92e26439ce0f3cddd6904b944c4161d50cd37a918e06cbbb5f2684ff5af6824e9d5d23aa6ede88781e47c8a5427f74092c1820969154b2439a145dbd9c737,
  0x90c0bb1835009562c7247d14f985b1e7c151af1f9ef8f77b23e94446afcb18437ba4252c73351dc8faa535a7bf82f1c92e2ef40a0a8b49aa82e4713033b6670d056e61e308ec72747c1a6e0893c7af865afb407a5eb575b7824128be32d8e8ec,
  0xf14178edc756cf60c05f2a54a4992fb3ebd64e655d0d8028a7d26c3bdab5eda383259a7f7bef723b66b7db2203fd94cbf5d362f53ca663d9ea71b6cfe1bd3250cc23f126d12b28b1c9082463a3f393640deeb96c50a97e6e331c4e39ec80799b,
  0x847a309d0c9410f2f53e4f551e5c1ede42bb4a427aec7927b66b94cd6ae75e9af215388246f0774a50e774f13d530399ce21d3ba70877a559912e81db0636107e1f489c1d555b0abf1c0c35090f758f9bf7da64bbcc2a0d9783b968130ea0673e,
  0x83269478990cdc6464bbfe848b08d184c645ddf85ebf6edfb169d2d1a1e027c6cf7aedc45afb642a7838a54cbb4b7e40b145d41a57a52facfad9fdfde93fc86aebc7f8625cc66f5d489aa33c83bbea7a44e73651bfb3e2d81cf2c5bda2b1d642d,
  0x55a77889df61530edb0de672c62420b9dfbb4cf1b4ef0e2d7a6305fdfba9d2680073541ca1c3c2dc2bf36757b644d81abfcaa7372abfccee624085374f69d13ebbded342307b6b0cb165a79ea5a0170bd5f5f0a9549609a53b6f8c021a6594f4,
  0x88acf8cab85bc9bad6779e1f77100a47babc3da0813d961d80b48616f72e578b839525fd26133796d98483a9006226b53e4add54df9f9abd993888e1b678bd5759a6822f334d9fcc190d5a78299f1537fd7727aed7b7ea64db11de46fcaa002e8,
  0x8b14c18e4057d01bcecac8b4ccae42f5f62957a3d981340a56d73ca5c7b3e512b2c5f612bb13119a7fa62c1c26a8588d8f5b96b2cb4815c24fc59c93b0f7a8e49b4e68845641a061a792a366b4eb23bd00f3064b9bdcc70cdb8f7687cab8a7047,
  0xe8e555b0f17306085a3be360002fd28f9db1818e6d27b7720fdd582afb96aeb78dde15351327dc3aaeda10277ace8d1857be09b28b60f06c7f3677f12ea30ccbdb7c53318fc64fd89b0126527e76778bd9e41dc0d745da810e54391602bd0414,
  0xe2760b56b2e031d2ffa0fdb5df23cb52fbf9f6a5a3a0ebb59a0dc0e771a59431f048fbb8ead526f67ad37d1d77fc26ea422a4d73cd55de50538f5d26d0adfb34ac79e35a35a782ceea9355bdac48c5a4aa382e2a5ff7a87ab73c0b0c7680c96d,
  0x80f206618a2eb8262aa84ee3a377ff6f02f0e004a9952d256531ee1909e5f77568197301ded95fcf18870cae7c5bbc388cbf1c34bbb73e8ef1cdef2bc4c4c61f5a742a78f9f2860924d1058381c17a92f7ce3b6a9b37f56f5661f38370dddb986,
  0xd5e45d3c2ef2f5ae8e2fd7855f6c0477b6df6302557f744d4f95aa3f8f829b21882efceca6fabff7929efa2643e93b1f4454397d0dbf7dfa8cfe14ac9f251b58b3c05e07c6d1b0875d2a0b18c945d0c0470f41109206c2d1e023a25bbe0217db,
  0x9e66ec2018774cfbc1ec552b15d80eee5fc7b5b1cce18825614a02f493612e7576ec6343edd2945453bf724831c0756448ee5179e0a6bcc5c5505cf47c7a4eda068070b4bb7c2271d3c801d8f1d89422a2adffa7e681ff86875e42c841bef70d,
  0x4c491fa3bfd7bce7674a50fcb77c46f37492e2c3090a835e0cf74e270c264001c35a1e97abc94223f674a5b924f25b6ce141bff448dc8b5c210bf6c496c115306119fee35ac7041ad0a5d3fe464ef237205746588b10c3640ea0a42b3442c293,
  0xe98e745a5a13a91aef853572c5aa3177f216c4a962c5697a5ef280cbea38ad8fe485f26c8d5ce5ea2a349d5d264958c442aea801d50ea4b1ca7672a3c5c32321b34c9582baddd91aaa517d3ae77441afa353f95486c95054ea1b64a5f87328c6,
  0x8b24d53c3ccf49e151f7ea9b3f7fc6c3591308f49a8f8b0fb58114cef580b842669d1dd9b9de2e598afdbe009cadd773cfaf4017bf0f1ac1a1662d7796ea44850a22493b1a20b0ab8f13ac6f102a540ea55b77509329326543a1d3a88904c5299,
  0x83161b0c63793483a3385a3084e78ee41d6c3ad3c188506c912c63e86a281282455acbc369aad6ed3773a977e8399d37f1a41c67c42b02e0106674cb90c2b54754d38fd7a7d6838e82b5b48932332a169549e1ee8cb6b44843dfc59247164d374,
  0x8763b43b646a6c5b679e69934438031f9a227e4f44bafc306ee78c914455c0fa4493c9e9a2641a0ddbb6b581a0f9a8f63209a59d89fa90fec937ac1754875970216f22ca6b0b17b6aad69bdcba2c922cd1aa1c8844558a0a655df237ad2e73783,
  0x8cdec632336c6dddfab7e7476afa6cbb1349a6b2336c8c112dea16aa7ce8a37550ed75a25b295254769ea3e7e36779a6e514a5e45626b52579bd74657b7f8c348ba8324ef774e89ad830bc543a6550a3c5ba3ce5d3e39a9f033588deedf916af2,
  0x8d231f48699aaa69c63ca807cc973dad9c8793fdb76ef7ea8d34c90d4d96274c1b51a72390a47e521e2b65f006789c3d240310d0b5775b53ae1e09c1518f21a694ede773543bb5dbcee98a3994029855c10544778b0c4a7de1f7127da1e5ec18d,
  0x193c51bae464dcc60db24951b698fa58b8514dea7e84e10c9946fe57cd4a8bb01f822724d756282fa45926524caf9136a3d07d4534772d7368dd449a16ea626bb8f9652a5ea06103c60bba16fea04372086aa5537bf151e087242c000c284fb3,
  0x8820c76443115c7a7b5480f20b83d1493df191615fdeb9f83b57b0c9496e2fdd3b17127869718f4932dd05ec73b6352634155738721726ed372c4b300d9258be41a88a048765b2d35f77c2d026d8ddaa70650103a4dc79d1cfe62948f9009d912,
  0x8bfe56a67302008f61d6bec5985ddf08f92045303a2693c60405fb731d5cf695867cb041dcfca8fd95a3e61b11a8615e88a22a4134e479d9d235723e85d10621df1db9ff02fbc992e28b1f10d71887930803a82b87d70cdb16ad5bfc25711a460,
  0x8481012e403013991336308647b8ca88c1cb1922aeeeb82a90892dd294fc5d31edd697d82ae36c3eca8bbf86eba88e6b9f1b2a741b2bc31b0b531ca452778e2a8d26adb0b3fa210127b0de50e562c52260696c95a5eca2c270235dabbe01b59,
  0x7427ecd90ccb25802d73aa80357ae01b2cd9045229735f42d26b801824eaffd2a06fe5f95321b2a229d3fb805f9b29edab75299dc591c9bc4d363e89569f3b903a42f6f711336dfc453b77bbbf21265e322836a026245d983c11a259dcd053e0,
  0x8184bf49244e94840e2f2dd60e26d0cc2f5dd22884ac1fd51f31fe88290fb442e5c8edd596410bd39bb4744ed4d5f08f9486f3a0f67318e15c74bd7b9003171cd3d7d3422d3e4844c182a16c690b65fd883c1e3bc476a49f0407a9e253629ab0c,
  0x8ead67f9a45ed89ee4146bed82d870ac3752898bc36f85cb38ca2c5b56a29296775fc667bf61daea90dd5558a8bb3c6416fe7e55d89bf7e01338d3483971c912de692040840ed56720d0c641999b0976124bc86dad5dd1805cb0150285bd626a5,
  0x8379a1ddba6f3ccf925908a5033a84b83aa0564be06aaca8a828b2a28cdcff79fba74ed92d7cec936abc7ea2f3b43bfea39f2a2b9489ecd9eebc6739d51ba7c49a41b01c3a16b1bcee1b31c9ae638683e0bebb3afdf6a6b5c409072ae43bb24f3,
  0x1847be0aceead9101a6f245fc03c8eecc18736dc2480e600db8744eece101402f0f2678d6df858ba38ef3cfcc4b05ec888669f9b654d57c525fafa00d94b240356f2ca33ce8014404d60cdb6001bf8385a0a3cbb70cf2c5280c22823c0d39669,
  0xa2cfa43762d2d9b1d3c1444cb24d52ac71f92922b0765261ce60d3fa9f18c10117983ad7929871b2f06599bb490a1e22b2c7398406ce2d6954fd6b62262cb3ff5b5d6137be9352dd623ffb4c2e87a32676ba0bc97c7eb47eb9d1a4501791e55c,
  0x8a7562ab621d9c8e93c14215ca4b689e3e13579f62d1723b1a98a7650a7aaa4b06e80b05cd63d4f9428e7c70a862584c45dfb76f33b374b8133ced2362f6896c2b06e870304f9f648556c691d1d1756c482bdf43e7cba52a5ee6a05782e21ac9d,
  0xf61d64078b0d3d2412706fc7a31dd1e92c0abd81b3a110d43585591fb9f5d7689c972dda87ab0ede75cd49f9064a85545814cc745503663df76b3e2afc63e634d4cd5a696134a610085df32ba1c07ca167f5e409d7a0eb36bc51f1f8921e9734,
  0x8263a05e601112c14dfdb0223bd01e1dff765e101c287ff03036a422397c66cd06057df45634d6df6940950a655e9a24595fbb177090b6b5d45191c9fc09fbb263fd5c74a914130d70a4dddced76c18795cedab4da116ae6b325dffa2f1ba4919,
  0x8be49771f6d87d547d96aa51cf9943538cea8f8d0f9d0f83edf4d037c2cdb204520c6b42d2679fd5751c4774e0834e3f32d13801e53ffdf325312e8e5dd5c93c5b77a32b89ba83611e74aaeb71f734a9c7ba70d663b714a40a582c0822e491ca5,
  0x8da5d2b47a632a87dafe88cafb2220e568c434804558eba2f9d373f7c501dddd5411a6c8f9fbc914afb7c8c1e0c678192468c5c2f6138da21d24e663899e16836e2ff5a21ca934802150b8ffa81c1d427f4bcef105e2c58bb3b57f85a6f1f2b0c,
  0x80172c762598ce310d74aab7a740d7c8807e4b77de4a9e918abe9f5d1c9b55ff6416c3ca98a77e06e0037659855264180ad46a07b5cd87614b4a31dccb059687969eb0a4103ad1d7fb899b207cff8a15f32be62ae292ff7403697c306a62298aa,
  0x3cfb8d1de7eebcce26919a8d39ee225ed24461f5dd36f51b0acc1c18c433e166d8fe7aaab5dcdf6fda8dfeb336723d84255b28db105c236a90da9be12bc968a55a42e4033fa0f64b93fcb12b0b0b37c6e4f4dcd2fc6843eee4a9113438722fab,
  0x867acdfaf7b9a05f1b3ba62e34272d05bac1eb5aec94da87942cc3508801bc83a50d518fcc8b126e2749d2a978170bee4e4fc5233bf9925e64ed85876565165b91e8c36d9637d3d12a8c334912dd1f2e8d0fe9235e78af1d325c94665098402a6,
  0x824846977955414245f3152d9acc1a1c88087ad9b7532e2ca42b80387467809b2b13007b4b7fcd5d7fb7549be4ad4c266ec55162d48f4ef2bad4fed5511da3facec0c732ad1b5b0c6e5db942cd991384d52a1408d575c17549bd94fccf141a8f1,
  0x128dffc148b05153ab15e6c59fdda410c60b01d6714e4d8ef2c7ffa3e7f5b33f2384d64e09cfa4b021608e78fc5d9a8d5caf4cc52903180602eb61c404436ea1d1a6d4fbace0580793c703003f8ec416c2e5fbeff425e3eac4ed52ed09efa7b,
  0x8705c4a45668d00f2c8140e35a5ea527a9d445990c0e2636c3d1649c5be3f1c31e0b9bb909fe831c2fee58f7b1867b70c80459af483c746984cc6e6dc4b36f36ae95dec3c0a784005776e0e058209be952372385f29bf9f4105fe0e0753ea71b4,
  0x8ed94fe86ad8704d28b6c4a295afff7c2a9c502482852f4406714f1e05b5a0d13cf86d5941228cfe7551e95c44cc758ecc2317e7d8bcfcfd7a92d9b1c76e6edeb5baa36fb4cb2ba009fed50a629bcf4cd5587870ec9060122ba17cbe28b5f7e17,
  0x87108920eb1c8976253a40f8f233242cf344aa5b2a0aa05d53f315a9d6796645b97b4e6c7454a1558c4931933a77215bee9533c3c2b202c60e957ca6a541794bccf49854324d49c3bf8d36a596a93cb264505ec261ad645f9ffbbbbecec4f5fc2,
  0xac911b8fb5f8ab05cd2f1068c29e25d0ea0e01365f865e63a86a4640cc7e8694d4416ef25dcc4c2cb277567455510fb3955f01bfdd8432ea9e9d168c62d034f3c69766c985a672c310b893099358027f6cba9575b304f1164848c6017926140f,
  0xb90bb17a408b53962c711673823706266cb85bbc2c18927d3e331d837ab961c09f9ce1b6a0e0778c9e314cb8128566047f734ec15e02abb7058c00a67bc61ab6c89daf1baeb2dec4f3db7c7045728f8aa64f0e12b8d4f2ac18f301edafdaecd4,
  0x83189510c5c8b28e8b785141aca43f3a203ac8b46ea87ddf65328b1b8faafe86de8a779164a2222f444e12348b6c704ce96f134d8c864383954cb1211b2c5fb19f0dbd990c6ff141d9c804bb792576b3b0d41ca36b3ad89832e3e88b297a4bc51,
  0x812b2185bc1ec92e41ae46ac8436f3b94dcb516ff184566e1da17be3811c01ba87dc6efd606f56a096f5043779173dde5edc17d8fc5c6f6cc79c53fa4c4b74b5f46810607174fe6ec1a50555a3ccf7a26a9681ed84cfdfc618a0faa870ab9ffd2,
  0x8dd474685c7300d577aef02acfe9dee0decc2c0e82786f52ce916e9c4c4d77f8df6480a2dcf18193428af8f22da105243b1a5e70751b6bb87f20b930bf84c99ec52b75141fb35655613df02c51b09e7ad6314dcd41cea741e6f33dbd19a78788e,
  0x888424bd60f346634745ce215aff0946049b0663e870c689697aaa0a55cd75e51556b7df0f5157742130fba26bb4fb3f5d094f06541453c8c32870d6e66027eb8f4dcc7ac2a770f7708b724d6fa6cbbc20138e3f3579738568cf086d0e51b8fcc,
  0x8c390abd79b4d92aab12243e2f74e66baa43008dcab8b83dfa00f8766ba117f99a1730db675333c82d5e98fa009a391456086167b54d2e6b08edd550220806a044b1657eb3e28b0290b2fb0a7103e6ba85caa6b0f6f070923070ff97f455fbab8,
  0x8d4ecfa7b958368aa3b19a5a69291d1abcc55309ac88d921e1c4295b98123e68368bb946e6e6fb2b6032b6e7ed7b97c0019d4dfbdc98a525008052038f877774dc5ef73fc08f1ab2979ad44937aacf648ebf2141c699dfafb6069149fdfb70f21,
  0x8ecaa2cb3b203c481f4c93992fd83c114474cdf054663a6be4704f81550a05a87613c27cb1a17464667e54a208ba7b127695910565d5d8348e76938150805244ff42e16915b09f3f2d2b3fcf949a02bd01066346875a41f43d443611efe46e027,
  0x400b7e57c320844689b755a99891f0b39ac04c6148b06cda08c022363ecb694fc878d25e5ced42d1a60e02479301a8c8a6ff6738c32cf649ce574de4cb3f56533634bfbdf25f537d405982fb0f0770672fd4bea5b29e070cb828f91f227c9974,
  0x8159fc307198bba34b4f0733d6a6e0fa20b004a1be896c2e88340439df157c59313a551f44fd76ad91f4eca87687ece89972763904ef0f7621623b780bd39ae254129269ec4c93a824b6bacbe9538dd3877b2d5aaa4fbaaf42af539cac4c803,
  0x8da64e0d6e9eef2910b191920c9dfcc0307e974d8441827d4350d33debea113a7f6dfa3edd8e6c7b2786ceabb3b2145f79d4657acd51778de7ccb3c7e6c0fc101054eb2b1e15e2b221c918f7e1c2d15a302b356dc20513346601b24bb0d607d83,
  0xc2600e1fb12eeb3595afcad93a6b384646a0a6e181ed807c2d3db37b538789c4a00d10b5c3a27d0077f94d3343127deaade4eac9e33b8f70dd36d98c71a76cde8c67e17d3c556ceba3cda151acb9aa045ec05747e810c46ad347763f8c8572b8,
  0x52713b82cb2f10fb3359f9a7af29b70b6867654a4a70c5bb3c8ab6462ed104b3c6b053fbeb09a4489a784699bc7287161bcb729fd8a07258821a6dc439a07d462a867bcd4db42159c6c16a2b17cc18016047822923d22a7cc02f4d4fc0f9df9d,
  0x5baffec6c10920ee1706e6195bf9d4f1048ce22e8000abfa844d0a7ba41f60f952e9127e9dcc17bb5c23e129488606d3407d1ec7550e1254070a7d7e21a3660ee74c136f121ccd8b0abe218bc6bf3d8af175e7871fc872c8a00b6bcd2b199155,
  0xb63b3ac8bf9c2d0dba381ea2bebec76baff562e8aff6d73036a0aa3242139417ac47b57dc0390954224b8ad1e11e556be7412dca0723aaf753d2117e9fbe11d4f4767062317cde87d9e8b2c88a607da8fd30544f6213b6a1463ea78473081261,
  0xeee2e4022eabcb0657493a91952c0b6e0224302f3aea5638601ee993c37c8166f98cde4c5f5eee0f772e7890b4765288900d7e2679369d57c833741ae10a0ddfa92929fa1c67b0e34f87971425cd71fa81c2dbf172de56f0d6920b44f5fe2ad1,
  0x8e7d1c9eb2e56fb9c0fcb2b268b1e46f9ad934b3b89d2cfb5c41c14e47854d1874ea75f3f32721438c82b4c54ff8f29b4e2fb153a12dcbb779817daa2487c5c2cd0ce8b3def399e91867fe8394b1534ae711ba532f1944e7728256f5896cb1344,
  0x812462ac25cf1eddfbd08ff485df9012eab097b5baef00916d0a859bf107ef3a8eed53748369b1394c7b10ef02b13ee5e2c4aca3de49aba4642e23c624a919b72852b006399778f7e3b267ef3496eb493b9304a4d20f089e5e664c4c3fc0cf635,
  0x83593f245ebfad59b8ec11c9dceb8fdfeb04c2942c528226fc1e05a2d017c12771792e5fa5b876ab3160a8e62293d8b1346bd9024164ef3bc8f29846e5b48fed05bb90a564360ce1dd9541db4d8012d0ec882427db9fceb663ae77f5dfcd77248,
  0x5e46931fe5a010b3eb6dfa76189a9750921a9768e38756a902dcce2c482ad8d3ef055f5b6f4d0af8b4ef0defeee1c7a6f4aa5fa4a6b75be8d8dfaf276240ffe45f493393c434e0951e19d12223bbbf5ed334d3e38ff6c627f94f7dc384cfb095,
  0xb4db05c3ee0db2046f6792ddeceebd56cf354029c1adda44b04615185b6af73892a85ac034b91f31c94cafcf2c287275032bda16f410f4b46cbf4b1795a71c1bc879a0d4946d57ebe7b01ba91506208b799a81d0ff7be596ffb542c760687c81,
  0xf211653cb0ebbc44410213488aa186e8799a4b60932a8fac6a6d7a0e7d19b25b823aa97c94152f94be5def0959cc61973eb5cd12a7d83964425ad8abf3fdff649e2133976a27690ebec4dafa06ad08d7f2ab9c1dfe347dae0b7bbe6d2041da9d,
  0x8b829540f9983a9b9c0bca668851778099cb02f4c72e748febc0f1c7be87dd72e95be811f8c9ae06440636304fa7c99a808041b3b1cd9b2db5e8de15446142a1c542fc8f9e60438e8c1404a2740efba42aac7cd4c04a4c09096ac5c31088a63dd,
  0x370632d18f6df1cfef576b80d96023b3ff9e69207f4507b51978e0e1c6bf2f69cc8a35814a9f7263744f574354b3945c77c2a06c8b5e65fb24357c744bd1d3c51586f8878b2b7972da831a78581358473dd8d6233edda9281e01805d23cb6b0e,
  0x8fa6c2573de04ca47df6a5c3be00364d9b19538faa51dea9b0f20be8bb45acbcc2211eab5f5ff5a801a95d13ddc91cbe59cc5eb21a27363a5a6f21751ae690779a1c5d22fd8e6e1f28460024d0316f4df132320e06df4b38bddfc08c4bcd0525a,
  0x80b9de09f7af15739d1587e5c9fe17dc746885ff28a26ae783c61d5212871632d721571cd1fc38528b58157bed7eeea58d8f0d42b47b6a702fe3f157c0afe4d5400308cbb962fa3242546a6a9778bcc7ca00b60e2a70a33cfb6706143846cb096,
  0xec913ed1e2494a32f93aa39843230046a041358e889cf7fdcdfcba923f467d18bf456eca64b1f46fa871af8bf0894da45fa897eda4d05a8184cabd1b4c345d77bddeafccc821448310d02aa8666aa24a4a6d990ce68a661a6a7a1b41ddd7b7cd,
  0x8ec9d96e8c97119a426b24c6f4901190c99d054683c1ac178583ce580a10a129a354f5ed647f45963bf45df08af4913b6fdf3f6328068b2e65b3cafd36a76e26af02739b45ed35ec6f613ef82089b96edfc3f97f22d2c1fd22add614814b25fd5,
  0x8b851bc8a55f5044c6c0063a542caa69bc05687593b63826508f1e647053a076cc1b596a460e832e4d49d9058d5f368d0e3644c562ffe2fa198397efdfe09d297005c37c7c600479df9027cb6a8bd95a81d41b0347e079771e4e639a45dd04b14,
  0xdad8d7b0e06b2f846a6b3092bd917b3f961479e4010aea075634191a13ecd4271871ee9cf76d42ce88c7234a3dace9b3c30d3eef3f44359d55e107c575a988107cee2a987a94f8a08d4cc6cd84aaba9046f3d2f70f4c42057d6a8812b1cdfa5f,
  0x7379f318a1ac47109e0a1254c4a1d55aced2e02ec747ee9cdc9532f3abb4f06747d21448f48ceb3b7b5002ae530b6f81135a77bd8832593c884cfca960193d33daa118871bf956f5a4c13641426a5573680e8cfc85b37cc67795d29265085af6,
  0x9cf9ae612bde74a56d6c6db6c88e5481a2555c55deae72fe8622fdca3f97bd52c8f6973b39a9e8d02e81f0d219f4c8923643a55a915d7b59a9fd5b56d1be3d15ba05c68d5cae66ab0276bbdf04ba73bb2196e2608535c2c10c93ba54408c17e5,
  0xa0acfc587ffe8b5aed5b734b2a4646c40dbca94337b2955a2c32b8f7fdf7d26d79611ef6e816ac8c9a572228a1e57b9c0b579c7e7f9c0a167651e0ee97c67372678af11afa7ab23c18ec84768f3415441508a0c1792c02d324dcced4bdb90777,
  0xaa59b40f7089df86840e9442b3d95c4380461f5ea51b7757529759861d7294fce8ac6b4cb33b499d3c4ceb851acc07f00019a2400fc543242659e67e14f52b32acff20948d6b6cc5f9d9597c7cd5b41b35cba6716018ff155782a330a722286c,
  0xf234f40cb4fc3442564b8dd755a31ed696fca7fe54c6ddb99a38d9fcce84ab419581a29cb718d7fdbc73f0cacf115b8623c1f1b6941116122435eae9599613cdd9f245246e76765585d8a8089e256d4ca6f6c3b4f1d55634c0b2a5d8409a1ee4,
  0x86a1d1d9fd477c0adf8d5b16ac2557417153a4e882800974d43690a2dc7d4381d04f76d8f0386632e23bee9b7532f4a3254a5c316dd267f756666928fa73bf47417526df924ecd2b69af4d796aefe65c67fac76a59fbcd28d512139bcc60c5286,
  0xbf97cda9fbd6865d7ce22b6ad2421316cbe7e133cc3e3991d9b828d536ff9c6db5d5b98cf1252033b56b978d1637b8c838b04f31cf2c5a48fb7c2c69c136eb08e4488bf2442a5cb088129a5c11b544764653b56dc9d4a8bf01881874596ce0c7,
  0x95a02e07703b18a73f1b3aca8dfba78c62642f9f44c78973bd3b1cb1c99ebebcfee7788afcdbf016a98d711488157025c687ffa2cc6f536ed36d915d65f45d84d5004539e1727d5bf9769ecb0179ffb5b60845c1b9aa478210e91b217be24550,
  0xe109de86193e95952c08fabac9a6f0d600e3744a16faf48e6e5c6c093eded3668694d092e79b3c441a4cfc9ef2687123473ade812c27d768b840aa45f3d119e08997f1c3b07c530f77df209fee0e6e5df05db1a4f01be880f550da8463aa5d24,
  0x24590934e178065950943457ed3c8a26b29e22d8753b0a441c51f72b5f82917233d7f91e799a7a83837f9739c01a32e665a56917c4e02337b8225d95d2ddaf5aa9c9e39ef570e930bc0b767b29b190dcc0d0de3380d9b4ecdacc3c735ad79840,
  0xc1d665b8d01a4f18d69c0321c34d555047b031a7fadd681928670e507be06f2941c75ac425e74f0f731203ff3501352e37cc0e9f52dc1a26909c0332001bd6723e562cc8986f95fdca6ed5cbf2db48626b97aac49903efa0c6449bafac731f33,
  0x4861c5dc1eac0bb72758dee223f1795d8e6c7f330901cbf362b716ef03cb4c1280e6f48867d806d19dbb7b35d7a8a824081b3ed7adc1edea26023ca47b801f72268dce8337adf7b8fb78836c21993ed123f35a8b6e06ed7f67f93683d6eec4c2,
  0x22d825aa3118f4aad5a36104fe51d9f27f0e45c2d74833f9651da40f18abea6d746d15c3ee99d201008b9c82e96135bb7e39071abaa86e0ea55c6010ef28f6c0b8bfcfbe9158dc7594b3db3dc2f003e194b359b7a7269691e30dd8d759268b0f,
  0x4df9ab9eb60f999424b201d00a128b913c4315aae155c5302ccebec68effd35ed9b1acfb0bac77cfdd70aad6cc694b5ef0ce65500741345ef8b4e1a016c94fef2a0f14d1d0317bb196227e13c2ece8d39f66e506d7166cf1aac5c9ab4fbe3ad9,
  0x88cb5d958191ff83c5e00647348aa38f2635f985bcde2cc30f08f5bcb2be5b10ff1d5f6a6588c792550d6d700b8fafc87710a415c553daacc0840b8cd1b16cdb604d83217b28ef02c4f493c38cfd49f96ac26223cf2455c498ce142189610e256,
  0x85fe98dd9d0a9a535b43d6a74dc9c98b3520b9b789ba88a6c103bc33b587bc034c9384cffffedf095fcb72cbedefb8c3bbd25b1a4571db74d5654e581fa63fb4abf2430acff124ba1276e3a2fecb488de77325f745deb516d6fb20da17dd6945b,
  0x8583895bd6356f4f8fb079eceffbfbf3f17b68c5e1362d0421c506714ec9bb04fad57c5cfb18e2c5f5033e05b1b077a1c4d34d0bdc56fc3c3875061a4bbf39daadc9aa1f8028ec6a6c4d002700a6b5976c29e294b47537fcdb2dd2dab88a682c0,
  0x80bf40b7a49952d4b62bdd4ac4242a01102d578e8c2b2cbc971f96105dc8a885da2044644beed36ba667b3a668f0aff1d54ea9c81c35fbde6df9e49002a3809f58005bcb4272e05f06b22922f239bc35fce2391c190b31a6387ba031e297c2e8d,
  0x8b94329d1eb597d9953e85f4c79885192a85734770cd21e0c40a561ece8a7e9f70865f3ed70c836a74d6e3f9d4826181fe8345d643c4c870d9d8eff0bc167505f98d32bb64bc7553f71621c34df7dd5d2d87f1cbba1c0f54df4f6b5fcf60e168d,
  0x4ff034ea396e4b9bf4ded638623baed9c676fc7fc8279984b58ddf99acea17a987ad57110f882a080db095e7b4da893a638f8a19f9fc168588118842ceafa1f728f29e8fdb79cc77e0dc28628aefdc68fdb8c09a9db73963095d9b51881ccc7,
  0x879070427ad18d94554a9bcdec2ebea5b237c40e1bafd61974ffd6cef101221049a92728faa83ee12f5f84514e0d4bcbdb51c8d6d9770f722316f7b2aa64cb63d9a2d6b41f4864662e0ce76811dbb0d25a81336b74717ac000abcb6db10bd09d6,
  0x88304ec993f462143884591b2e2a1451c333105e519552d87cb2383a48daa649a4cbf3e85611684e97abdaf2b9cff8b2e77db4e97de615ef37334d1255d57076ae64e23968e06bbab9d1c427c908d5225dcf63eda566a1f3891ca799a0f33ccd5,
  0x8c28f84f5052aff6e57d3116dd2c9d34c81b7ea4d587d6c0557526943b3cfbb084d3edbf5a569c1364bdfdb14e615bbc092d3bd82604bfaef0ffe5bb062e79f3da644ae8a7015205973e8b69cda0ff45b8b782267a968faa6717119e80ee68b10,
  0xcac25147b587585cd59979fc820091efe0cadf5ae14a25f26646da07b2ad03d795ee08227b5432738cb92d90be1369d1e200d0267566f99d516a61a74427ebffe16b4ad1a341ffc536c081793884d12211219a80a52e41f049932d6d21024e40,
  0x17d6c9394add429207c9ed65c7843ba00ed9b6170e82d8cf3b395116eee438135e92c8642c64b80f3722d58958f269a6bbb4d8294b104d59069c311eb6317884f70312e90b2b6f775f0bedf99be1781aa686fbc274900809431af6c58f5de6ff,
  0x86fb5adaa9a648a0854046e890bdf3c5619d68135098ee2723d77db8dd9405d272c4638c7422373db57e0fd661fd6126560e77453be222aae4c82bb5fd2bcdd043a4b88842b5a88e6427b1ca42b8d71d047420e5ddd36f26905dbc1ccad1f1ecc,
  0x8619172eff3f5f41fa43981b912fbf03c9b23a4660448935ef4ddaabeae486f7078e246c83deded410a7f2fc593477ea36a7e17e193ea6256ce377a41499d70243086c5ad1e4e075fc1a2d2996f6f1ac86941c62f06fc9d441337fbe4381bb071,
  0x812df44e2c1a5a493f6c92c116986145f44352fd51c8671ccfe43dbd078dd61c95845bdc285f2d90732f3dd4260bc9e1ef525142ee7a18ca021c0f6861e1f10dfaa350454a9c8d070dd889aee553570cae9518d07574b4b0eeb42e1dc8c9b0b3,
  0x825b79ed3392c1af92588bee658601952729e1d3171b369a26f606ea8d0b33ae90469aa45904e0b62d5479076fe0a416957a62debe9a6afab41cdb2f5efc72ebf5866297f5a7f60aeb150a1db99ee23d81b4bcbe1f28ffcbc5a837d4399978ab9,
  0xd5e5d9278a927e3ac44f5cc0a39a1274903ab41512fd7d71ca218293b5c0d100223a2fd9bb771dad06a22ad81ab704dec95161da98ae046233533c4e67ec7d2019d509297f3c9949837650a36cedb902ecefcea04095b275da3ea2157c893b82,
  0x8a7d93269aa93f1f4a20db9e21b89a88a10d4fdf220a8e6d23ca470979b89162caae0892994fffc063366f8e00af147a59459df0f004790b39e7001673088e67424cc4acaee3a13f3fe8f3de7ffabf3781c915755b1b11a2d8b095aeb74cf5f7d,
  0x8560eba3f0e7237bd74cd42987e0d968d7fd43ecc10a19e3f72a58b224d1af0cb25bdeb92e2e929ead1cd4c0cae1d663cab6f54864076f2953bbd896dd4e6469a5a46a0273ccd0056cae472713ec26ce64ca71fe2c18900e660c5295446321974,
  0x81358440e3c27679aff6e463231bcef7a835d0bcb1f57713364ede355c5f011c295d329465beffdf91b7f436335e6aa62d2dc07aea0e3140f6cc9f20a085e829aaf7e9cc2b79e84628bf579b4ea8bd94fc99d79cd2eea097021f93a4412603c7d,
  0x7806b930a70f9d1d63c7ed71e547aac01dcf8783fbb4f405e87c6b972389ca38007bbe506a6374c3f1f5b5b6f5853309d625b417fe0277359f0caa02e5adab869677f8b783b51300d3a97e7cc50676617e6e28fbcf704856543cdd5d6881f61c,
  0x4669c8a051fa1bec9cfad746c35cb405181fda73fd9f644d13f72d793880bc6864fb348da64a4b3036e9857eb06cc7647832ed0ac5f05c781ea5d1dd366ca1e6c23d01591a2ffd38b3a139852fbe89ea386c818594038e573993302ee4b567a,
  0x12e0867ba063de3b53f3374b3a0b115aee1317e9a6668202ab469699cdd678929de1e24940e11c0072a568051c41232a281d3fdbba2e90fd7653cb09733723ef314677868d1057d14eb68a5b22cd1a6cd5e5bdce2d4a8f60a3aacb5d6969fd15,
  0x1dd6b8c1eac36cd1ce672d8fe063b9c44404503c94c2bbca2faa31851ee1995d71bbe6a7dbfee2a1928b16b58585e66e83d92375c1ac263d26edb776b05090958267a1b17fe474ae1d771d81b006b002725968269fa856912a0b9a3b00149e6a,
  0x8bc634ff4515291668afbbc3d75d4af2e0aaac012cc47d158135dc9c18dc2602e1dab291b6bb423dbda071eb12755c78cc7fcfed93ca391ab7207b72d3a587623883d9765eab0acbc3f18de69bc12f4f5554a4b6361ba2cbf488755f76854b928,
  0x45195191e5d625665138f5f15fd0a0f7d1fa90f96cc7d8e301596041d88c0af773cbd28bf8a3762d63f2dd058772f60b2cad65d9958b5f1180a10be808ddf9d0889590ae70e7c6a15d2afde1dcb57ee0eebc60dcc84e1a6dff47fd6407d9554f,
  0x854221122dc120d59deed0a6a5181ae2df6a83187e0701e1f1e6784cd61a5f7fd5ffccc4c015e1a7d12306fad182f03407909924a3ac1ce3b5c841c02166ed92d7266c0872e5166118d42ea8c772af68eb1d258f6b02bea9136cd39d1d128b03f,
  0x5be8bde78b456831444a9abeb3569386128e7d4d2abe4fecdc5868f27af9c6955b7fdf07ff607d54c08e6e78b4687b0210dcd58aa577f2b74324675f6b41a452bed0715419b7808feb2421d301a9c09811b93d3bbecb20c4e1c39960c630c4af,
  0x878f4557f15ec03cd1d5bb923f0b8d0d0ee9fc5dfae0f5d69f0b34f7a02ce5f03fe594cd022abd57bceb68b752a16ffd1e63a58cd9ad14053c42bac171945f699af58e825e711c8b7bc094eb3307db35690b9e8baa58071761d45c876c44506bf,
  0xb115a674b36063bc8e7c293b1fc04fd0d20ce491ca437d7d85f63a79a02e59cf077c976fd97a92062915eb955440667d310d9e6de1667805b9dfd958e642d578082e22af07886450c88917bb471701b1f0eaef001a2798e7429675ec91e42adf,
  0x8ac661a875f767cd1c03a6c3f43e8bd2fb08060f6a6a44c81010df2d96c15ae9b7ae00e4e7ee0b7eb9799cc2af0452dafd5822db79880e1b7c99b50b861c9b0e1ff73e543f1c0d53b3847dcf04d7e0cd7fd1e38e9af7ac17ae14b897ad212b15f,
  0x8a360e86694d3ac0286d36ff6bd3c54971822032d2653dc2442e9b0060d9d728dfd6e69d85e24b623fc2abdc5577077fd893278978a8755ed72955c2af36562ab27b69c5739ea6b143b665d78f5c87889af638081c64eb37c44524d32581b8ec9,
  0x8c76401980666e9da6490107ac9b713a9fb1671e8400ad5de409a27a4f5b7a69d6ee9061be82a8053614e5b3e9e5b389c542b2b5fdc33768fb41544ddecd45563d0351a6a1d5118bc4441c40f286870d6914ea18cf6a399e480a1c267bf806d11,
  0xb53fcebba0a8518d9b501ac784a12e50af2a4666568d2c27320bafeb45e2bbc389548a79e491fa0124faac5cad49ccf267e2c15138916a5aee73cdb77f73736fd261bb150ae05152fe3190207c280d0a7d4c9c58a4da8d1bff347e9494345f0e,
  0xc09c9a18817550c2217655ee2944eb11c79821d7f4dc89dfcb749c735feb84db577d416a7a49459be4f0e1a30eb8da0d478a00b2931a7c7860b85842cfc2030679eb24a5b5e5ef87841d92f7f23cdeb435963a0aad003ec18880d8f93e8c107f,
  0x8cd9e3de0562f9e7f3ce6505d4d085638cb2062d4f30534695afee3507b4b9c78aa37a3740d61d300395b18a8028406eca933287a65cf0c9d6a665bc3e6e0d6f01e11837da8533c4a4422c7bc70080b375c60b195fc50024144b6198d3b48d467,
  0x89f462ff1fa308f9a64f19ab2a97c4c9432f218fcb7ed646fe971e26d53433f199e60079e5c954c16aa19f4f74cd1d90e0c8f27bc2562e19309685a7d1ff7812328d3d9e576f3dd8da10c12a40b7e09cda6614ae803d1e9b0c9c4930b937a111f,
  0xdb0b7513b682fb630d6fbdf35ec7ff784202ae2509d41658b56ae5c9e5643ad5c3ccc2af5dbf55b5b9b377b972cc262ed648e344841591dbbb7a387ea1acb00bf6cd486ba5e45408f547ecf9f9cb36fe21ce560e47074ce52d5cc17fea6d1d7c,
  0xca9fc69c7e312646b463f879940a7edc387b4904b5d0cf990bd1bdcce434ef9997b8fc62ac8db37b99c063af0bf7e4f8d65c5384019ff805f958814b15bbaca7e360294abf2e00d742434ed39b6ab238fdcc8f7c854daa038c36aa4a2607e556,
  0x8f238e8ba3368c9ad45002d6b4ea476a7c93c9a62b145fa6d7b2a948b8c356acb3baa08578c8d5370dc18b9d78f91fcf1aa6c03bc27c245a9da5a489883f4279db02afd044cf8ebe8d8871bd7feb1d1b55d2362e5fc1d8571d55e7d0da922d3b9,
  0x8e8cb0441f80f5495993fbfe09186e6258a4a526e3ee79464526943d20905732483d2ce09650cc37d6d2a10d924cf4892973bb25f29d93b9e528057babbbc6fa142ec3bc24d5589e99bf1d39c5b9a32e0856d95998660c3b629343f736d77b3a0,
  0x451a624903ae15aeaad64fa6793b65071177547f36f9d50041ea22d75c89849f48c9b3a36fa11bdfa4c7f43404068b5b7889204c24e660231c047643ba975304e9a2eaacb52650d7f01ce2c2344f6f9d57472bf002366cd4b61738499e94b11,
  0x8d709dd3a77574fcd87c1bfa3f43b219f18ef31e2bee1d20ec88b6b062da461f79beb4b54a2307991c1acf1d1c252abd69886c22222f05d13363e8580671a6817355a8b87267a476907f2c03909edd1aabe1a08fbf68bb5a88a9b4f98ec5d970f,
  0x8cec7ab8fb90cb9a60edf3e103af78d25e41c52163a47ee1fb4ee8c4e25a715190e129a70fc07deaef5408c4d8926c27c036b9c5a774d56355f024addd761082fb96d2c16b616163dba003f168c5514bad90435772790829f9fc2678d542583d9,
  0x57f14eb3ddb159c68ff4d5a6aad685d862079472e1d0e4a56df7311bfd0356970872f4a62d11d7bca941114fdabd7dd22b23b47449a725d71ddd0f9b153bba08e1c4a9a19d321b90495515fc74fcd0165acfb5fa99755ced0e95a84d3fb04af7,
  0x67e17705751c0f68ff7bcc63f9fc1e32b154113a5ec55cfb96007d774f5f74ef7d64998355a58bd409fc75d9694860c97b0073f64f452115fdda699c9eb83a515d965aebb22c6ed3165aacbe079c62e821c19efd131de290d44cd93c594126,
  0x8cf1f11ac825adf631e9a57d622bb5007613a2e172d7654fd99bee5c76047851861b7402a851d507534f43f7156587bbf181970bb6f18ba53c24b59de93fe85f6875da00cd7119117458a04429a30b7efe13f2b04d33082e2722897022c77afcb,
  0xf5c9b96eaf59f79d615fa9433a344d6a68bfd24b36856b6b60a96636403398ce51b638cbc6d576ce734f76a16d1752aa8e88b7a39717d580068b0fcae05b8c571a389211041e14b97df02af753b437dcf5dcf01490902374189dff3177e0b2f1,
  0x80f643d53be3e694280af6018496c081763fd3ee85a4bbfd3a46458102dee7d24c2c97ee040240e06b79fa4423106bbcfcf3e6ce48c9e756ee0884c9250d7e05ce458b2392e4c794558d4f8bf96b92f8f34df27a4478ba6f16d313f99a2f7325d,
  0xcec8a9516afcc040dcb8618547ef33fa9e98fb3d5f052aa8b180f893d097e0444b9e728d9ca98cb596adbeff781c9080d27f0706d39cfe7414483eb48612653a65f926a81bcae11153afb4c763fd59f114a64ac720f562be91090aadbcdcff5,
  0x40390c08ab6f0a8cd72ddda3d8e9736add1801e868f9e1727309c1830b9ff92b1eb268b8920747fec585282828a80316ae7eee4e80e94ddfe4679cc605b8f6a7b0819b6777b1b7ac5332d33025819fd4c6e2f4c922d667cbb422418da082982e,
  0x871913f9d31bffcb1b81b4dca403490875e5461137260898c225da8504f5102c3e9d666e0adba002a34278de4aa035ab4d685673bafe2a434a3984251411f35bde1ff44946f188daecda14f65d5b391d0b6a2fd13b718170df5eb4b1fa8ada991,
  0x8f4be1ffff2c99d85cb41f2d2a648578f1a93e859ef2873aea32747f2b46dde0c6aa025ce603e4354d1dfcd9198413fbe1b0e6ac1c5135407e900a2e356c9d38de7a627d861eaafe45b05b008018d33d23fee79a340a11d1c3e09440f4447936e,
  0x3b63b40db3ec6819984bb65efc8835636b43b9927bced6a9b1c00dad7db52e2b2f53fea0f3ac4936219958f1dac0353ed9cf1748d9e2e55b108fc3af2bfe1143fa3ab57a0e99dbf1f841c814f388eff50708b5b568eaf8948203d2caf8eea8ca,
  0x83ed0301350df9fe0cbb13f0eb29df6cd132748e4f0f47e812dcc9ab0e4eb79b83fe0ecf80aaa0ae18d251ea7957052a498c39ff3593da2dd8198dc1783b0d7977888c102a968e434071baee21869ff8ab5972c2cc353e6e9d87ae7b9c1b830c0,
  0x80c01e1a8518e0779ba31a45029a302b9cf7ddbd46d130a78ac5e98b1a2cf0bafa99a31d1ead0212b145f1feb89aa266d8d0a9e7f837cec781d75c0dd097b71c1dc23cd9048435767efd134f09f8d7f377c04be9084f5dcb5c505f9720d57e481,
  0xb5837e0b6244be42f4e8466b7ae3044fd379d46cafaa3d38d652705a55dc1f3a5542a16c615eff3a2ea3abf1e89cebcd12d819dababcde170485711c6d1396420ecb20b04dc3bba69b90cb2147bf002a7425d6d9dfd02849f19b1d8e966a1eda,
  0x43f6b95fa30eb976b496c7db7c90ceb1988ba215fe977b8a6bce0963a2ef3e3a9bed66b8000b6dffaa6134dc591d58358a9a666b8d7c91a1aeed23b898b45e44665ccc53ce97416371972612211abe9801fa518242e977b4bb9cbc16edd3c616,
  0x338ec65728a498d4f1baaab4ada2cc048ec0ea80f39a34b7eb0d7c9bce4fa8d3326dc0a6491382871d44a670a2bc69e1f0817dd4db59b8c6d8c4456847b6fd1fefe9f9262f6ee08dac652a7fdade4a4dcbc58c3be20547171085253b275cc26e,
  0x8a1252398a7c5467d75f8134f45f1408164641e885ad2ccebc9ca281a3dbf1fd083c0f3dc8c7f498ad6ba83a0131887102ce0454ff8f84a7d2c816e120e42c8df0b1021cefbec11f6cea6ec0ab83a5bc6d0982e6f3374eadacc966d13ec33782a,
  0x8e4ef28603a502216b7712c8cc99bd909ba857e5fa669bb4b6e7322f3e49469389e5fb0be3c10945c279b8df974afa1321e202448bee5540d517931cc1e2b75b153456954d616a84bfb0edd9053e7e46c3cb92fbf89d2830a16d738242571b3ac,
  0xf083c885d4d161e271e427ef8989a3c3b5618b97cbe140163fb3ef514a98fec8239a7d448607eca635acff3ede3a140d8817362f21ce4e6b2698fb6479ee96e33d134a161c0f779a0dd3fe6a8273586688f2a6d720e9c51b3a6708fd9dd3ff89,
  0x86c3d07dccec855a78a2a7a706638e7db7a5e548ec8beba04eaeb1601039b56566bf00cca2d149cd319c46594954c1541e7ac17b8e8726b0b30693d5484db36fb7e7516ff10c1b841c27190afccf0a979a381b80d4a56ebbaaeac8a4b21a3fe42,
  0x863f478695de9ddbe0bbf37a7087f5f6c815394bc95f7c8c2bbd837b13083d2d1e643ded52b7280cc680662fa0458d7e2ecee697c226fc0aba094bfdc66b530bbac425736a6cd43732c5d29b8e2f414d9f5a1886826c664253291a37689f84d4f,
  0x8d4e4adb455e034fe2415867eaf5f480c588a87322dca789205ad084ec6e56278343469f04dc16f3cc6d8aa53ff2a42e50cf4b1af53b4c9babc2d1d2b6fa3f90bc92535cec87745c3cd2950c8bea696becc624335ef20dd64905d3e7e76883456,
  0xc93e32785e1c38602bf30ed58da1cf7d6605ed22bbfe1a7a614650532a927fa1f8ac280ce1588604ec0ec27d2caa0d7a04a71422e8680bf53cc00644b83e1c6f8fd509c0d2d62b8e281d19bda59cea1b71496cfc62948c102339c0da4524c5a6,
  0x814e62d0d019f7225608e9a3bf1b8d0c5fbcc9e982f50ec0796639ed316a5a8324299fdd8868a6ba416ac3f8851c0c73642d8bd85c1ea0d4e5df7875ce6273e757f8a215f5743078119c6d9564eab8ba4210856b57fe48d05e24932942f4c3962,
  0xa4ddb0bdd7dd23062e3a7ecdc55b5e6b50a4336b1bf3e033c11337191dcb35fce63c3ad4572f073720c9381fe88b08d515a2327abceff2d6f874dc3bdd50e8b9fca699dded60b1d9611393c729477ea256ed94ed961e8f7a47d87def17137b2d,
  0xdc0d614dd4512344271ddcb4ead95c76ed3a6161c2d72d662da70516043c4d32a80b908b841751864940aa45cbd5062769c720bf431f8c6c44333c62bf960e839a0c0e111e9f88182fc6504af4ccb5f931795ab14b0e6a6c4ad825bc150fd413,
  0x82095565d5931a92501583d5ad4e0a2d4726d7e8d0020ac6a126ce5afe7c0733c14840ae8210bd6fe60108f364ee885374d1f0e484b69c01ce6508c9de9a599e24da9415c8b270ee620d73d27a58c7c0001018bfe21d356c38012c82ca8867431,
  0xaf05388c8321e92007289209046870013a399d958eb19d72615a6d8be3a9a6b2a24a33d5aeb813fdfe35c149b5964a852bc70cd1bb49f4c19d9e395da9aaf825e345f48e63400013b88675fb643ed52ca47a8a2bff3ea2d5df88481ee4a6c935,
  0x831f386402e39af633e64d1537e10c6f6c9c6337fc722aaee9ce0637d71c060b9408220ea65eed3c53d2d8a00282fcb7cc194dd03d25524d58cd8c27e5ba15f02588457209b8162876cad27b6b8ec91dd904e9bd48429e27739e58a18f5af909e,
  0x8bccbf2d42b013f34ac213a4dc4df26d2496ac694fff7196f6ccb98392dcfa3128d03ff18f03584eb55dfbcd9eda361dbf70230a0768648873bed8b037c9f2d34183dfc460b62a59e961afa71c7afdb5e2674839c182f3da47efb38218e9e2103,
  0x836b62e6aa38b507daa7e953f0a00cd17cc1bff0456b21dfbeff8a0164252d7ef0a73245b0d3b71dfe3e3686a7a56295567cd3c630a506df0d91ae8bd39c08000457d17d85dad50170802721e4fd2bfa195a5385c36784abe42cce9b5dd71c900,
  0x8572cedeaee40e6382310f0f3171e834371b6aff2e69eb70444c7df3ad206bc60323b4aa0bdc26b6f22d80d2c9a41f96e089aac0df9a537e4b9ada2b0282a15d24ce256c083d492566e2c813a638ce67ae13076578e65ecacd4b7569125e20697,
  0xf336180bff6fe787966fe403c2a90f97dc58993a2f0edff193c526f5e8a5ee1dce89b6deb8fcadb460fe851af0721106e7cfe495ed413b99f3a1bd07ffe0e6bfd3b55102094ab2edb70a47a2e71bf1398e1366c008892f0e4328873ab9e09f00,
  0x8af987ea45afc0b30492275bf118b5cc4cce97378f33cc41e93d375b5137db58d9e43ad5a5a33bc02246b4f0421ad5b0fabc78dd10b476c0483335535f9e1c8904863ce17f3d2c2072cd6b5f00fa25c28595d059292e192af64ce819e4c7fe3f2,
  0x4fbf412448c0bd870f5a435ab639dc0355b1a6e4f1ca13c099456a0e606568a403861ba9e391244fd9128c5e9a6b3d6a183b63402a07ecafb1c67a6d87aafa1ef27e4939c6c30422b9a81a1128c5c9755e615058eacf62f0563c86ae304734d2,
  0x20af13be1d2c7abbd9e7a4086da5eba47facda857c2f393fc7bdc529dd0bac8791ab71b1929ced3c52bcdc8dfe4ad6afbe5d0351de49ade9a7b98f96bcc4bbb30f4371bbe222126de4bbad9097781517d21a4c28936409491ebbdc72b647b15c,
  0x86dc10e960115b6190a7ef8f38236540d33e59ebe43caaa0c77b713361dd77f37392cbb4d0c5cbdd9f82b851c49c43690607ef1ba3574b5a7d87900e0863820fb7d184451dd1f35c19db1010a2521fecacb871aace7e073e7861338cd4421f0e9,
  0x87f5845b278e0e44b85234cd6f3d425f1368b9d40e6946363e663bcb07cabbaaf9576db4c7d2b83352a01ad37f24daa943de88b72349d419217e779d1d835ea88c3db6f74d59d397fc0c69d04ef4a1332937f639a43574ebdd859ee7a7b50ff02,
  0x46efec1ba3835b3062a5f8309798fef93dce07335f4c8e088b857a9b4114aacdac561ff583ed4451e7f80bac6df00f60a49589da93c0d71029e6a368927e234054fee05a4dfc0a8beabd2689feffd9858ab01b15fd8ec487dcdc4f3e04e22fe5,
  0x873cf1fb49e16191d08d594033918a7c4e840f74c5ce556faeb6805ecf4b546c5252046e16a55e57e5796cce10ed083259f165c82aa00b08b946d9565423f998f2f5744bc075f8d561edcd7a9084c7f02492550f59c7fdcc40b2b3197106941a5,
  0x1101606a9b2accebf7dd4beac6853f12e19a246646eeb6afd9fdcb7eee2a4f03f4d536e4cb81fdeecc484c9ad196e1676cc1fb7518ddbf91ddcb553ca18d21545b93453a3d3ba4ef5475d2651384f6699eb04aef6f3194a17a89088f982fc83f,
  0x84f9e0e239ba176634d8c499a693671f36268d87da6f3e9615475ff59057848507cb41ff61a704514055ed5230e877175c9d1e9f56883b38357290c9b8086bd424a920c3c72c84242094d13f258355b6595cacab3a4ea6057777252dc231d6bfd,
  0x9e06129e993304b5fb258bcc8b405627ca49c6c39ebc6d74646a423f1033acf8133034dc3f605e88a552a1b448702621e5264d15a597acd1d9ceb8512fc7f6d2633cd995e882a0e31fec0cc316f09fae9aeb90b9f1ed0ac39ee8e6a69151cd88,
  0xdce907f213892e83b74fdd7d635dab4bac8194b323a56768eb6808e7ca115bb17af2a9f9ffb25694e305ad912c9b5e50b51f5e2d0175a7dff1b9723e3ce9fbd1481151dca2f282c915d156579a061ab3ac1ad1f1e8160bd1399d6611585d37c2,
  0x5605e633a7c351a15444a95fb7b25d4b3a0e1e320a4a37cda0a8030a7b6c9f7a02274d97c2a57b514e5b0609dd50a340204462f44fa0480e51e006ecc3fd4e0bea65b81008d4bf1a75ff7a436e75d61709a1e93a74e8e25c8ff7932b6f197719,
  0x8069682d97eb594acebcb1af4e0dc634299f3ee9fe842a688451430eb2dd26046ed6713e2c6a109c124fc1e31e38cb43b48c81bc4cf33bcfd57750fc6e1241e37c20460b16802836ca0d37820ed834b2e492780f3b62f76393bbc14361338d154,
  0x86e16fe8e7ca27a26df077d2596a1d892fb3ff7546cf480a766a734c7d1ef0b22c688280678c483045105635d2267d858634381f868d4c227d3291ab1acf3be60d126cb61f7fb8817cf9d91338b425b29a60f8d976eba7835c1a08f68dbff2bad,
  0x8767130d2f66cac00dc5f32a6cea6d61d7d1644fce60bbdaf4d040310ef56ac592dc9ba61a9d8b0f2de6a92383f07cb2609bb91215809a188437a14ca94ccc4502200975aada96dc743aa2fd5ce2546d84ade2ee6d49826927a50b6c4dd79f6e6,
  0xe3d351647ca5bff24b9b8ab9fce9d3f9d12a5b0df6d167582c892c355693eb8f23ec3e5e1e5147bb4c26c6e80388ed90dd0375f50c9076d41b16d64f988352327e787c8e0d666da3685d9944fbf616751fc2bb04cb438c1349206cb719981fd5,
  0x7deb6b529c7e644ca91ae8126bcf31988f46c79a3e1b4432bb024a4de25f170e78dea729726854e85a846475593e7f281461c2970ef587a176f669bcae53675aeb3f33aca4cfca7ab205aadce731a1182ea31e62fa2808f5eeb83f39e2a9e7f6,
  0x660e946602edb6b4dc3151cc49939195daa269d5b889e1d682a2a6ad2fd40250e3312d3eb939d241a2c810adc2f4e68b9320bd5bae06c073f77c943253ddcdc26b35468ffd0d9e2b3f6267da5ea798b6fc06cfe1dc49eac356922e57d2ac5830,
  0x846c184b1a09f0adb567cfa0d5d9608416d99c40cdeb756492b8440b2861c9c2d788a29ffa32968174233cc3f3dc4a44521325a4f87392524db470cac1ec5421117be5cc4c3e07ccd7bab4ad78e813053d4b7ebebc8d01f21d91e670547177119,
  0x64963109867a567937d0b50bc61f9bef2d44daf316f33594c287b9c7086d726e2a99ddecc0d24dccdf44516faad8f8db0d94077105fe39c0600540aa3e0a8d4af048ff510b3a8e5f8774317168504b28333b487e220f91cbdc3d6fa0e1ef594c,
  0xb51f3adf6a787bd0920ae94672d6a0612a237ad4a6c4d3996901009ea1fba2ad6275d36f0220f357c77a2ba8091a99f6e457dcba70c128c554c18e62773d288b396016676681725914ebe455ae0cd63f7bf0bd011cc3303a1e8c923478631d84,
  0x22c18bac08f1078465072afc6a8779a0418817b2b4d3d2e0906a9ee9f4817e50809f3c8e0091c685d32b50e8dbca1392be4301f22ceb483122d0c56fd40a35044c5448f5c6b93bdff7b75caf648d859a4a4f0d2f52fe51b791f6474e8e2edcf6,
  0x369d8d76763e6db9bcdd26d2532fc72f01a36e5cc1d264f0cfbbd210adc39701cf9831fdc658b3f111ef4fdbe1754344ebe61898612e458c04013a02febfc2e34742af3eddf44ba2c2d2bc1cb6cdac77f9aee33891febce3b5057edf84f4f38a,
  0x8db4fa98a991df4a9a6a63d43edb21568b4889de549f1e425f3dd6b753476ea62c45029e2c2ec62b8318a0d0a22e2eb52f8a62fd07e73fa9ebe52f69dd2f6790936ea71e08ba78810f8c84cac2183626dd432c79da6dc72f76452b6f3394e3c4e,
  0x6d203e4ec5d8ddabaa0cfd332b943a62920261fb80dcb941bab421581f263cf31a88e1147fd722abceb0d17c4f9b92ab4db16104a0162175351671bfcd1ccdfd9707226e579052e47d0e47f23801524287f2b6038ca62e56bb639c6d38638b2,
  0x80d57e75512c6e799cdf519f85c1e41ad4ec8517a2106f998b580871faf0247503f992229793c900b8782bc52f918deb4c13ea0dc4f6d67e3d268dbd312a8ac711b3b34febbac69932593d94f4bd5034e17ea840eff35f2374e3577d762644404,
  0x81b80407c4b847df25e3f6c3988a7bf13d281f41f6acbf699ef4870797e2052de7dce357e2b1dde4f2add17f46a8188fd879b088908e5e4bc268acf829090de1e4fbb8498b0cfbdbc1b0607280cf5abb9cd06893ef3707e69e01f94e0317e23e5,
  0x83c9f693152f9f86b43d33aa39c0e599aa8b07340744e953c08a863bb0668a502cb04395e4e3cdcba13906e5d905050efbd61191d49f6d6189e4f127c54c166118e234da6efd855e411dcdbb533da52962ba2916657227991e2c9d0d9f44a5dfc,
  0x37c8e97445fb2d6930e7299de069cdd09d0ef61570da1bd0e1112abb4060cf12e31477aabf6f86bf6fac2fca1e07fd0acbb0f561e93df95ab8d79375d31027e23ad66149b44d51081ed020ec2baedf72e33a181b532129ec7a8aa5063dd57f52,
  0xe7af8815725d64384292179e1970cc4dbaf478f68532552cf5af9249b6937a1ac3ee054b942531671ccf132e34b12ad33bd3a2f4866c7c905ab417c3c7f68dc4ca4b7209a8a1af811fc6220bf801093634a3c16dc998e2da8c579942dfc0607c,
  0x8b3e882f975f66ae98fc9d7ec2c4cb3371675b28801a40b497c1a7ef2a965064ec408e9123c42c406bae09054160d9086d86389923c498d6969ea95acca2b2c785e159b6199e2b0ee5acd3b5dd492bfe6560a4eb2acb3ea6c3c2dc045bc808513,
  0x8ea2425d73d64e9e28a8fa90b434040293807bd1dcb2273617ce2392c5b68294550ff8b84928b4b994da4d4a01a6cf788d1c39a6954ce01898e8682e56ca2c16fc363b1ba5cf2d34e86b4f2e066a8ec42d7b7dc4ff576485d864a1ad7912976c5,
  0x8656bf59b64a8e9ae84e2352453d35f9e63e95495e49ac82337b7686baf53d1fb2c9b3662f1ac78505a5cce6f6bec5c102bda06c6a06a35b4c8ba38084cd40c386005367345528fffb15a87aed6ec9fd9d02f27fbd5ae91dbd6d07b783c4972e6,
  0x8f3d9ce4915cc6bc03daf6d12860f3f4089641c478bcf9271f301dcf2e9a478d5615261c4e548584c69ff3d2d4a9a28f968c7221f1dd7cfb70e2e6203a1637b25eb33ba64039942b915cfdf74f3114c5adfd0c563fc82677389011fefee249d1f,
  0x8dd7cc0a16367ea50cf7a399a4aa4360734759ebfe5e0a2b0e103c959051e0a9a57a93836198b5c37b3b2787b89b6dcbdf89f802ffc53aff716c6dbeb2e3be726a320191daabaa866132c3d042dc176ed54f66b3888ed610bde1839a9f4eb4299,
  0x2ae8334404948750c0814874be4bd2c2a07305f1a24e66346416323c897d11391728eb05f2b99f2c2d062a9daae3b10d18944eb8f34249f832d0b3e49e7d0dded3ca0796b8f4e2a2ac1c4452c1688c670d6350269bcae4aa758a9d10b9a58b45,
  0x878ba4a8ece5ca5e6bd4f07315dcf3c1c500c061805446c17b2f1278e5a2eddb3b42a1c508dc0909bfb63a67a54253eb02b807a9602ecfe61c2a52fdcb5848192b5280b37b081444807b32e00366e594f45ff87b56d32a8c3047aa94c4949c2ce,
  0x84643038c8f8db43ad6550aaeeefb5e66ff1b45ce3f132d185dd29ab6f345ece6598c92cca44e9f089a863f2aaf01cb1132e91f739bd251f379575801d5cacb43363ae0cafb95353323374961af29092055ee2f15359f10a70d58e9acf9418880,
  0x8b9f0a0328945ed59923d3c3e28754f59d3b03ba4219627da842f62fd6bb04f2fa40451143d8450f3c675c23cd48807f6c944ddb8e1e2e8e8839200d9f9f9b564644deccf47dccc9f15d77149c379134c24871d27aaeef5877393c33a34aa64a4,
  0x830f9f1f9952ba5daafa0db590c71307f0cbc349bf74406385dd5168998a991f1430e59a695b178dc59a445684849f8a4adfe798fbed11ad1f0a9a31d2f3adae40a4db5b6f387ac33b79b117a7bbc93389f31b62f230f265cd952148a1170d5fa,
  0xe4ec10448e622b660be677dd35cd98f82229ac5049aa4a76f5828a820d55834fa7f03964237576298a9922d21f3d22e20feb9b6fa578027e78aa3517567d5951a3f3d4544088f0ab98cd3eb276fe4091758381c340befe6ab9e9731fb171a03,
  0xacb500fe69fba4e7ffd963139359bb905f8dac97514cd1df4cb9784ccb77f00419640f7d98fafdf83617527947725abebeaf5509cae99b6a67b21f917ed547cd0b9e1c379c93ccf5a62ee47fd0bcc932f2c96c62aaa7d72a55b4f110622a11a1,
  0x8ebe4546cd1e95d8d86e9ef75d7b4f97e427068527d2277fdd9c7958c322685b5de878fcabfb2a7bfe4e534a2457d7761a284b813cbd4dcb230f986e32f5f3d781c862a2cbe0de4330de8a7327c1a124878e8a5e927a8c703c0e33874c2b717e8,
  0x886c74b07ad90f352304d47cf2577071fa45ded02a8d47829ea71d7f74a85a33107c3a04f526d94d23bf85aed7151c52a289e4bed36aa27dc66b44ce70246ee13a8d11ac22fab7981645161c7baf55e6214dfd3470f2033b9a518b00b970de207,
  0x38f5d8c9a2a947a01142ccf8872005bfd811f81b9f9a55cbdbff5eb2412a81f0d385bbed1f4b3b19fffa0a8529adb813cf367429aa95adbd8516e187420eeb9f55777090d070e95381581368aa1a95b004cc19ce040d65e9205629f8d4accc07,
  0x23f41d00fd8a400831ff0b5ae98a7dde3903c0fece6cb5f479e81f6b5fe451e5916518f36fbf9c818f2261bbfc0aab648caa2d9683c07cdf235da09d050bb57a0c561647ffa74963d13dbff41117fea6a64278947cae54b4240a293b8d6742f7,
  0x8cae3d0e7bfdebde9ec5b9689dd29e81829027b9c50b25e4414de7d0136fff40bcc5412df02f18f8f13a838aee7c82063bac344373a63bb1c4309788caed073262e4233b26d792c679017d2c2d432542c0bdd4a03fb8f89147e0a2e9647e12808,
  0xcd90177267f36df0757168f1a53450666c1666744c82dae36a1de7b10667ec7883b18bbe4c3591e3a6e234527a7d2276fc66cba139365333b0cf98b95deef86ef2668f78465469f9bc7389b6dbde5a0c839b382944b6144fa46de9c58c01b27e,
  0x899db1005a2f30c8a980bb4f5604ec4d363c7653d2b4f7790be61410d9bd539f5795c8983310ddec3a92568cd3811efb14ebd52a53a52e90c50efdc874ae69e61cd72680c43a8cc485ecaa0ddb68cb735b56642308043f2d0c753b6910efd08b1,
  0x8f0f0f759b901fbebccdb025754a5ef03e0f0c44ce79e98220c2c4dd270731dcbaaa78308bef554574d08865fde9ee1515febfbb14161301cfe52edfa465048b32bef69b8f4e9de89c04c0b43b5bf55b18168c4c6cc65928b8650013690c0cb97,
  0x8498b373fb044671c81c99f96a36eacb4a35c8d7f8563bb7f628584d5b1405be30b0ad5f7d266cb9851929a024b4c4f471997ed9d0899ab09b45d98ec631357882b39ff21913fddb191c48adfd7a6b81084b89bd9e7602ac3a2f6bd2774b09284,
  0xbee5a4cb015fd1c123be9104eaebae244356429bee6d1f963d1f8325d5f276baaea1158d3373d1523579a975a39889ffe1e42a7ebeb092147f553e3d0f9e546cde4e4e917cf5fa4d575c1eca9cb3c8731736738a9a1b46e46106a1d074c9b574,
  0x8d965417ff5d97787672ec9cbb8048ce807ebc064b5dc8ecb67ca120119b2da48fd1fae015b12814f7248a2db5a3ad086c50eb82d2cdc9df8b19cb660836e1e7ac4d5120a43545b2c0cd400adbe30a6e59aa4ceb5356ca551e29768eb7085be1,
  0xee498cca423f13674d17e51b1356c8afa2d6d671cec7abb83dc9d0322b766b291e5b6c19e07f89f904400df17a7a69eb02699561c6239ff6b6c8b2eff369c98cce55f367cfd20f7426b73dff6dbb8958b354d6ec39e6a9d1f5bef4100f9704cd
]

def xorBatch256P8 (idx : ℕ) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  xorBatchP8 (secpPows256P8.take 256) (bases12P8.getD idx 0)

def mkVecsGoP8 (B : ℕ) : ℕ → List (ℕ × ℕ) → List ℕ
  | _, [] => []
  | t, pt :: rest =>
      let v := ptBits512P8 pt
      let k := Nat.xor B (Nat.shiftLeft 1 t)
      Nat.lor 1 (Nat.lor (Nat.shiftLeft v 1) (Nat.shiftLeft k 513)) :: mkVecsGoP8 B (t + 1) rest

def vecs800P8 : List ℕ :=
  let b0 := bases12P8.getD 0 0
  let b1 := bases12P8.getD 1 0
  let b2 := bases12P8.getD 2 0
  let b3 := bases12P8.getD 3 0
  mkVecsGoP8 b0 0 (xorBatch256P8 0).2 ++
  mkVecsGoP8 b1 0 (xorBatch256P8 1).2 ++
  mkVecsGoP8 b2 0 (xorBatch256P8 2).2 ++
  mkVecsGoP8 b3 0 ((xorBatchP8 (secpPows256P8.take 32) b3).2)

def xorMaskSumP8 : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | v :: rest, w, acc =>
      let acc' := match Nat.land w 1 with | 0 => acc | _ => Nat.xor acc v
      xorMaskSumP8 rest (Nat.shiftRight w 1) acc'

def checkDuals800LoopP8 (vecs : List ℕ) : List ℕ → ℕ → Bool
  | [], j => decide (j = 256)
  | w :: ws, j =>
      (xorMaskSumP8 vecs w 0 == Nat.shiftLeft 1 (513 + j)) &&
      checkDuals800LoopP8 vecs ws (j + 1)

def checkDuals800P8 : Bool :=
  checkXorBatchP8 (secpPows256P8.take 256) (bases12P8.getD 0 0) (xorBatch256P8 0) &&
  checkXorBatchP8 (secpPows256P8.take 256) (bases12P8.getD 1 0) (xorBatch256P8 1) &&
  checkXorBatchP8 (secpPows256P8.take 256) (bases12P8.getD 2 0) (xorBatch256P8 2) &&
  checkXorBatchP8 (secpPows256P8.take 32) (bases12P8.getD 3 0) (xorBatchP8 (secpPows256P8.take 32) (bases12P8.getD 3 0)) &&
  checkDuals800LoopP8 vecs800P8 duals800P8 0

private theorem checkDuals800P8_ok : checkDuals800P8 = true := by decide +kernel

private theorem testBit_xorMaskSumP8 (pos : ℕ) :
    ∀ (L : List ℕ) (w acc : ℕ),
      (xorMaskSumP8 L w acc).testBit pos =
        (L.zipIdx.foldl (fun b p => if w.testBit p.2 then xor b (p.1.testBit pos) else b) (acc.testBit pos)) := by
  intro L
  have hgen : ∀ (L : List ℕ) (w acc : ℕ) (idx : ℕ),
      (xorMaskSumP8 L (Nat.shiftRight w idx) acc).testBit pos =
        (L.zipIdx idx).foldl (fun b p => if w.testBit p.2 then xor b (p.1.testBit pos) else b) (acc.testBit pos) := by
    intro L'
    induction L' with
    | nil => intro w acc idx; rfl
    | cons v rest ih =>
        intro w acc idx
        unfold xorMaskSumP8
        simp only [List.zipIdx_cons, List.foldl_cons]
        have hsh1 : Nat.shiftRight (Nat.shiftRight w idx) 1 = Nat.shiftRight w (idx + 1) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [testBit_shiftRight_p8, testBit_shiftRight_p8, testBit_shiftRight_p8]; congr 1; omega
        rw [hsh1, ih w _ (idx + 1)]
        congr 1
        rw [land_one_eq_ite_testBit0_p8, testBit_shiftRight_p8, zero_add]
        cases hw : w.testBit idx
        · simp
        · simp
  intro w acc
  have h := hgen L w acc 0
  have hsh0 : Nat.shiftRight w 0 = w := by
    apply Nat.eq_of_testBit_eq; intro k; rw [testBit_shiftRight_p8, add_zero]
  rw [hsh0] at h
  exact h

private def b2z2P8 (b : Bool) : ZMod 2 := cond b 1 0

private theorem b2z2P8_eq_ite (b : Bool) : b2z2P8 b = (if b then (1 : ZMod 2) else 0) := by
  cases b <;> rfl

private theorem foldl_xor_eq_sum_zmod2_p8 (L : List (ℕ × ℕ)) (w : ℕ) (pos : ℕ) :
    ∀ (init : Bool),
      b2z2P8 (L.foldl (fun b p => if w.testBit p.2 then xor b (p.1.testBit pos) else b) init) =
      b2z2P8 init +
        (L.map fun p => if w.testBit p.2 then b2z2P8 (p.1.testBit pos) else 0).sum := by
  induction L with
  | nil => intro init; simp
  | cons hd rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      cases hw : w.testBit hd.2
      · simp
      · simp only [↓reduceIte]
        have hxor : ∀ a b : Bool, b2z2P8 (xor a b) = b2z2P8 a + b2z2P8 b := by
          intro a b; cases a <;> cases b <;> decide
        rw [hxor, add_assoc]

/-- **Pure-Kernel 800-Point Exact GF(2) Dual Basis (`dual800_exact_orthogonality_p8`):**
There exist 800 verified uniquely-recovered scalars `ks : Fin 800 → ℕ` (all in `[2^256 - n, n)`)
and 256 dual weight vectors `W : Fin 256 → Fin 800 → ZMod 2` such that for every `j : Fin 256`:
1. `∑ t, W j t = 0` (annihilates constant `1`),
2. `∀ a : Fin 512, ∑ t, W j t * (encodeSecpPoint (ks t • G) (a+1)) = 0` (annihilates all 512 coord bits),
3. `∀ j' : Fin 256, ∑ t, W j t * (ks t).testBit j' = if j' = j then 1 else 0` (exact Kronecker delta)! -/
theorem dual800_exact_orthogonality_p8 :
    ∃ (ks : Fin 800 → ℕ) (W : Fin 256 → Fin 800 → ZMod 2),
      (∀ t : Fin 800, 2 ^ 256 - Secp256k1.n ≤ ks t ∧ ks t < Secp256k1.n) ∧
      (∀ j : Fin 256, (∑ t : Fin 800, W j t) = 0) ∧
      (∀ j : Fin 256, ∀ a : Fin 512,
        (∑ t : Fin 800, W j t * (if encodeSecpPoint ((ks t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ then (1 : ZMod 2) else 0)) = 0) ∧
      (∀ j j' : Fin 256,
        (∑ t : Fin 800, W j t * (if (ks t).testBit j'.val then (1 : ZMod 2) else 0)) =
          if j' = j then (1 : ZMod 2) else 0) := by
  have hok := checkDuals800P8_ok
  unfold checkDuals800P8 at hok
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨hb0_ok, hb1_ok⟩, hb2_ok⟩, hb3_ok⟩, hduals_ok⟩
  have hB0_mem : bases12P8.getD 0 0 ∈ bases12P8 := by decide
  have hB1_mem : bases12P8.getD 1 0 ∈ bases12P8 := by decide
  have hB2_mem : bases12P8.getD 2 0 ∈ bases12P8 := by decide
  have hB3_mem : bases12P8.getD 3 0 ∈ bases12P8 := by decide
  obtain ⟨hB0_lt, hB0_safe⟩ := bases12P8_mem_safe hB0_mem
  obtain ⟨hB1_lt, hB1_safe⟩ := bases12P8_mem_safe hB1_mem
  obtain ⟨hB2_lt, hB2_safe⟩ := bases12P8_mem_safe hB2_mem
  obtain ⟨hB3_lt, hB3_safe⟩ := bases12P8_mem_safe hB3_mem
  have hrep0 := xorBatchP8_represents hB0_lt (le_refl 256) hb0_ok
  have hrep1 := xorBatchP8_represents hB1_lt (le_refl 256) hb1_ok
  have hrep2 := xorBatchP8_represents hB2_lt (le_refl 256) hb2_ok
  have hrep3 := xorBatchP8_represents hB3_lt (by decide : 32 ≤ 256) hb3_ok
  let kAt : Fin 800 → ℕ := fun t =>
    if t.val < 256 then (bases12P8.getD 0 0) ^^^ 2 ^ t.val
    else if t.val < 512 then (bases12P8.getD 1 0) ^^^ 2 ^ (t.val - 256)
    else if t.val < 768 then (bases12P8.getD 2 0) ^^^ 2 ^ (t.val - 512)
    else (bases12P8.getD 3 0) ^^^ 2 ^ (t.val - 768)
  have hduals_len : duals800P8.length = 256 := by decide
  let W : Fin 256 → Fin 800 → ZMod 2 := fun j t =>
    if (duals800P8[j.val]'(by rw [hduals_len]; exact j.isLt)).testBit t.val then 1 else 0
  have hmk_len : ∀ (B : ℕ) (pts : List (ℕ × ℕ)) (t0 : ℕ),
      (mkVecsGoP8 B t0 pts).length = pts.length := by
    intro B pts; induction pts with
    | nil => intro _; rfl
    | cons _ _ ih => intro t0; simp [mkVecsGoP8, ih]
  have hvecs_len : vecs800P8.length = 800 := by
    unfold vecs800P8
    simp only [List.length_append, hmk_len, xorBatch256P8, hrep0.1, hrep1.1, hrep2.1, hrep3.1]
  have hmk_get : ∀ (B : ℕ) (pts : List (ℕ × ℕ)) (t0 i : ℕ) (hi : i < pts.length),
      (mkVecsGoP8 B t0 pts)[i]'(by rw [hmk_len]; exact hi) =
      Nat.lor 1 (Nat.lor (Nat.shiftLeft (ptBits512P8 pts[i]) 1) (Nat.shiftLeft (Nat.xor B (Nat.shiftLeft 1 (t0 + i))) 513)) := by
    intro B pts; induction pts with
    | nil => intro _ _ hi; simp at hi
    | cons pt rest ih =>
        intro t0 i hi; cases i with
        | zero => simp [mkVecsGoP8]
        | succ i =>
            simp only [mkVecsGoP8, List.getElem_cons_succ]
            rw [ih (t0 + 1) i (by simp at hi; omega), show t0 + 1 + i = t0 + (i + 1) by omega]
  have hvec_bits : ∀ (t : Fin 800),
      (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit 0 = true ∧
      (∀ a : Fin 512, (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit (a.val + 1) =
        encodeSecpPoint ((kAt t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩) ∧
      (∀ j' : Fin 256, (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit (513 + j'.val) =
        (kAt t).testBit j'.val) := by
    have hdecode : ∀ (B : ℕ) (pt : ℕ × ℕ) (idx : ℕ),
        pt.1 < Secp256k1.p → pt.2 < Secp256k1.p →
        (∃ hns : affCurve.Nonsingular (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p),
          (((B ^^^ 2 ^ idx : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen).1 =
            WeierstrassCurve.Affine.Point.some (pt.1 : ZMod Secp256k1.p) (pt.2 : ZMod Secp256k1.p) hns) →
        let v := Nat.lor 1 (Nat.lor (Nat.shiftLeft (ptBits512P8 pt) 1) (Nat.shiftLeft (Nat.xor B (Nat.shiftLeft 1 idx)) 513))
        v.testBit 0 = true ∧
        (∀ a : Fin 512, v.testBit (a.val + 1) = encodeSecpPoint (((B ^^^ 2 ^ idx : ℕ) : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩) ∧
        (∀ j' : Fin 256, v.testBit (513 + j'.val) = (B ^^^ 2 ^ idx).testBit j'.val) := by
      intro B pt idx hpx hpy ⟨hns, hpt⟩ v
      have hp : Secp256k1.p < 2 ^ 256 := by decide
      have hv512_lt : ptBits512P8 pt < 2 ^ 512 := by
        apply lt_two_pow_of_testBit_eq_false_p8; intro k hk
        unfold ptBits512P8; rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        have hx0 : pt.1.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_trans hpx hp) (Nat.pow_le_pow_right (by decide) (by omega)))
        have hy0 : pt.2.testBit (k - 256) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (lt_trans hpy hp) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hx0, hy0]
      have hxor_eq : Nat.xor B (Nat.shiftLeft 1 idx) = B ^^^ 2 ^ idx := by
        change B ^^^ (1 <<< idx) = B ^^^ 2 ^ idx; simp [Nat.shiftLeft_eq]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [v]; rw [testBit_lor_p8, testBit_one_p8]; rfl
      · intro a; dsimp only [v]
        rw [testBit_lor_p8, testBit_lor_p8, testBit_one_p8, decide_eq_false (by omega : a.val + 1 ≠ 0),
          Bool.false_or, testBit_shiftLeft_p8, testBit_shiftLeft_p8,
          decide_eq_true (by omega : 1 ≤ a.val + 1), Bool.true_and, Nat.add_sub_cancel,
          decide_eq_false (by omega : ¬ 513 ≤ a.val + 1), Bool.false_and, Bool.or_false]
        exact ptBits512P8_testBit hpx hpy hpt a
      · intro j'; dsimp only [v]
        rw [testBit_lor_p8, testBit_lor_p8, testBit_one_p8, decide_eq_false (by omega : 513 + j'.val ≠ 0),
          Bool.false_or, testBit_shiftLeft_p8, testBit_shiftLeft_p8,
          decide_eq_true (by omega : 513 ≤ 513 + j'.val), Bool.true_and, Nat.add_sub_cancel_left, hxor_eq]
        have h0 : (ptBits512P8 pt).testBit (513 + j'.val - 1) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv512_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h0, Bool.and_false, Bool.false_or]
    intro t
    have hL0 : (mkVecsGoP8 (bases12P8.getD 0 0) 0 (xorBatch256P8 0).2).length = 256 := by
      unfold xorBatch256P8; rw [hmk_len, hrep0.1]
    have hL1 : (mkVecsGoP8 (bases12P8.getD 1 0) 0 (xorBatch256P8 1).2).length = 256 := by
      unfold xorBatch256P8; rw [hmk_len, hrep1.1]
    have hL2 : (mkVecsGoP8 (bases12P8.getD 2 0) 0 (xorBatch256P8 2).2).length = 256 := by
      unfold xorBatch256P8; rw [hmk_len, hrep2.1]
    have hL3 : (mkVecsGoP8 (bases12P8.getD 3 0) 0 (xorBatchP8 (secpPows256P8.take 32) (bases12P8.getD 3 0)).2).length = 32 := by
      rw [hmk_len, hrep3.1]
    set B0 := mkVecsGoP8 (bases12P8.getD 0 0) 0 (xorBatch256P8 0).2
    set B1 := mkVecsGoP8 (bases12P8.getD 1 0) 0 (xorBatch256P8 1).2
    set B2 := mkVecsGoP8 (bases12P8.getD 2 0) 0 (xorBatch256P8 2).2
    set B3 := mkVecsGoP8 (bases12P8.getD 3 0) 0 (xorBatchP8 (secpPows256P8.take 32) (bases12P8.getD 3 0)).2
    have hvecs_eq : vecs800P8 = ((B0 ++ B1) ++ B2) ++ B3 := rfl
    have hL01 : (B0 ++ B1).length = 512 := by rw [List.length_append, hL0, hL1]
    have hL012 : ((B0 ++ B1) ++ B2).length = 768 := by rw [List.length_append, hL01, hL2]
    by_cases ht0 : t.val < 256
    · have hk : kAt t = (bases12P8.getD 0 0) ^^^ 2 ^ t.val := by simp [kAt, ht0]
      have hget : vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt) = B0[t.val]'(by omega) := by
        simp only [hvecs_eq]
        rw [List.getElem_append_left (by omega : t.val < ((B0 ++ B1) ++ B2).length),
            List.getElem_append_left (by omega : t.val < (B0 ++ B1).length),
            List.getElem_append_left (by omega : t.val < B0.length)]
      rw [hget, hk]
      dsimp only [B0]
      rw [hmk_get _ _ 0 t.val (by unfold xorBatch256P8; rw [hrep0.1]; exact ht0), zero_add]
      obtain ⟨hx, hy, hns, hpt⟩ := hrep0.2 t.val ht0
      exact hdecode _ _ t.val hx hy ⟨hns, hpt⟩
    · by_cases ht1 : t.val < 512
      · have hk : kAt t = (bases12P8.getD 1 0) ^^^ 2 ^ (t.val - 256) := by simp [kAt, ht0, ht1]
        have hget : vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt) = B1[t.val - 256]'(by omega) := by
          simp only [hvecs_eq]
          rw [List.getElem_append_left (by omega : t.val < ((B0 ++ B1) ++ B2).length),
              List.getElem_append_left (by omega : t.val < (B0 ++ B1).length),
              List.getElem_append_right (by omega : B0.length ≤ t.val)]
          simp only [hL0]
        rw [hget, hk]
        dsimp only [B1]
        rw [hmk_get _ _ 0 (t.val - 256) (by unfold xorBatch256P8; rw [hrep1.1]; omega), zero_add]
        obtain ⟨hx, hy, hns, hpt⟩ := hrep1.2 (t.val - 256) (by omega)
        exact hdecode _ _ (t.val - 256) hx hy ⟨hns, hpt⟩
      · by_cases ht2 : t.val < 768
        · have hk : kAt t = (bases12P8.getD 2 0) ^^^ 2 ^ (t.val - 512) := by simp [kAt, ht0, ht1, ht2]
          have hget : vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt) = B2[t.val - 512]'(by omega) := by
            simp only [hvecs_eq]
            rw [List.getElem_append_left (by omega : t.val < ((B0 ++ B1) ++ B2).length),
                List.getElem_append_right (by omega : (B0 ++ B1).length ≤ t.val)]
            simp only [hL01]
          rw [hget, hk]
          dsimp only [B2]
          rw [hmk_get _ _ 0 (t.val - 512) (by unfold xorBatch256P8; rw [hrep2.1]; omega), zero_add]
          obtain ⟨hx, hy, hns, hpt⟩ := hrep2.2 (t.val - 512) (by omega)
          exact hdecode _ _ (t.val - 512) hx hy ⟨hns, hpt⟩
        · have hk : kAt t = (bases12P8.getD 3 0) ^^^ 2 ^ (t.val - 768) := by simp [kAt, ht0, ht1, ht2]
          have hget : vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt) = B3[t.val - 768]'(by omega) := by
            simp only [hvecs_eq]
            rw [List.getElem_append_right (by omega : ((B0 ++ B1) ++ B2).length ≤ t.val)]
            simp only [hL012]
          rw [hget, hk]
          dsimp only [B3]
          rw [hmk_get _ _ 0 (t.val - 768) (by rw [hrep3.1]; omega), zero_add]
          obtain ⟨hx, hy, hns, hpt⟩ := hrep3.2 (t.val - 768) (by omega)
          exact hdecode _ _ (t.val - 768) hx hy ⟨hns, hpt⟩
  have hdual_eq : ∀ j : Fin 256,
      xorMaskSumP8 vecs800P8 (duals800P8[j.val]'(by rw [hduals_len]; exact j.isLt)) 0 = Nat.shiftLeft 1 (513 + j.val) := by
    have hloop : ∀ (L : List ℕ) (j0 : ℕ), checkDuals800LoopP8 vecs800P8 L j0 = true →
        ∀ (i : ℕ) (hi : i < L.length), xorMaskSumP8 vecs800P8 L[i] 0 = Nat.shiftLeft 1 (513 + (j0 + i)) := by
      intro L; induction L with
      | nil => intro _ _ _ hi; simp at hi
      | cons w ws ih =>
          intro j0 hok i hi
          unfold checkDuals800LoopP8 at hok
          rw [Bool.and_eq_true] at hok
          cases i with
          | zero => simpa [beq_iff_eq] using hok.1
          | succ i =>
              have h := ih (j0 + 1) hok.2 i (by simp at hi; omega)
              rw [show j0 + 1 + i = j0 + (i + 1) by omega] at h
              exact h
    intro j
    simpa using hloop duals800P8 0 hduals_ok j.val (by rw [hduals_len]; exact j.isLt)
  have hlist_sum_fin : ∀ (L : List (ZMod 2)) (n : ℕ) (hn : L.length = n),
      L.sum = ∑ t : Fin n, L[t.val]'(by rw [hn]; exact t.isLt) := by
    intro L n hn; subst hn
    induction L with
    | nil => simp
    | cons a rest ih =>
        have hsu := Fin.sum_univ_succ (f := fun t : Fin (rest.length + 1) => (a :: rest)[t.val]'t.isLt)
        rw [List.sum_cons]
        exact (congrArg (a + ·) ih).trans hsu.symm
  have hsum_pos : ∀ (j : Fin 256) (pos : ℕ),
      (∑ t : Fin 800, W j t * (if (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit pos then (1 : ZMod 2) else 0)) =
        if pos = 513 + j.val then (1 : ZMod 2) else 0 := by
    intro j pos
    have hbit := congrArg (fun z => z.testBit pos) (hdual_eq j)
    rw [testBit_xorMaskSumP8 pos vecs800P8 _ 0, testBit_shiftLeft_p8, testBit_one_p8, Nat.zero_testBit] at hbit
    have hrhs_bit : (decide (513 + j.val ≤ pos) && decide (pos - (513 + j.val) = 0)) = decide (pos = 513 + j.val) := by
      by_cases h : pos = 513 + j.val
      · simp [h]
      · simp [h]; omega
    rw [hrhs_bit] at hbit
    have hzm := foldl_xor_eq_sum_zmod2_p8 (vecs800P8.zipIdx) (duals800P8[j.val]'(by rw [hduals_len]; exact j.isLt)) pos false
    rw [hbit] at hzm
    simp only [b2z2P8, Bool.cond_false, zero_add] at hzm
    have hlhs : (∑ t : Fin 800, W j t * (if (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit pos then (1 : ZMod 2) else 0)) =
        (vecs800P8.zipIdx.map fun p => if (duals800P8[j.val]'(by rw [hduals_len]; exact j.isLt)).testBit p.2 then
          cond (p.1.testBit pos) (1 : ZMod 2) 0 else 0).sum := by
      rw [hlist_sum_fin _ 800 (by rw [List.length_map, List.length_zipIdx, hvecs_len])]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [List.getElem_map, List.getElem_zipIdx, zero_add, W]
      cases (duals800P8[j.val]'(by rw [hduals_len]; exact j.isLt)).testBit t.val <;>
        cases (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit pos <;> simp
    rw [hlhs, ← hzm]
    by_cases h : pos = 513 + j.val <;> simp [h]
  refine ⟨kAt, W, ?_, ?_, ?_, ?_⟩
  · intro t; dsimp only [kAt]
    by_cases h0 : t.val < 256
    · simp only [h0, ↓reduceIte]; exact hB0_safe t.val h0
    · by_cases h1 : t.val < 512
      · simp only [h0, h1, ↓reduceIte]; exact hB1_safe (t.val - 256) (by omega)
      · by_cases h2 : t.val < 768
        · simp only [h0, h1, h2, ↓reduceIte]; exact hB2_safe (t.val - 512) (by omega)
        · simp only [h0, h1, h2, ↓reduceIte]; exact hB3_safe (t.val - 768) (by omega)
  · intro j
    have h0 := hsum_pos j 0
    have hne : (0 : ℕ) ≠ 513 + j.val := by omega
    simp only [hne, ↓reduceIte] at h0
    have heq : (∑ t : Fin 800, W j t) =
        ∑ t : Fin 800, W j t * (if (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit 0 then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun t _ => by rw [(hvec_bits t).1]; simp
    exact heq.trans h0
  · intro j a
    have ha := hsum_pos j (a.val + 1)
    have hne : a.val + 1 ≠ 513 + j.val := by omega
    simp only [hne, ↓reduceIte] at ha
    have heq : (∑ t : Fin 800, W j t * (if encodeSecpPoint ((kAt t : ZMod Secp256k1.n) • Secp256k1.gen) ⟨a.val + 1, by omega⟩ then (1 : ZMod 2) else 0)) =
        ∑ t : Fin 800, W j t * (if (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit (a.val + 1) then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun t _ => by rw [(hvec_bits t).2.1 a]
    exact heq.trans ha
  · intro j j'
    have hj' := hsum_pos j (513 + j'.val)
    have hiff : 513 + j'.val = 513 + j.val ↔ j' = j := ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩
    simp only [hiff] at hj'
    have heq : (∑ t : Fin 800, W j t * (if (kAt t).testBit j'.val then (1 : ZMod 2) else 0)) =
        ∑ t : Fin 800, W j t * (if (vecs800P8[t.val]'(by rw [hvecs_len]; exact t.isLt)).testBit (513 + j'.val) then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun t _ => by rw [(hvec_bits t).2.2 j']
    exact heq.trans hj'

end RhoFloor.Push8CertPair3
