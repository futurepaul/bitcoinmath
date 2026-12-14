module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
public import RhoFloor.Frontier.Track38.BeyondDegreeCore
public import RhoFloor.Frontier.Track38.SecpCert12A

/-!
# Track 38 — Section 2 (`StripEngine`):
Shared Binary Modular Multiplication & Exact Soundness Engine
(`rectFace`, Euclidean `floorSum` Reciprocity & `fsRaw`, Strip Partition,
Threshold-Crossing Reciprocity, `rotMod`, `buildA`, `prefXor12`, `suffXorLoop`,
`oddMaskRev`, & Forced 2-Level `evalOddD12`)

100% pure-Mathlib4 Lean 4 formalization (`0` pre-existing `RhoFloor.*` imports;
zero custom recursion or heartbeat overrides; every public declaration depends
strictly on `[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RhoFloor.Frontier.Track38

open scoped BigOperators
open Finset

section Section2SharedEngine

/-! ### 2.1 Binary Utilities & `bitZ2` Helper Lemmas -/

lemma natToBits_eq_testBit (n a : ℕ) (i : Fin n) :
    natToBits n a i = a.testBit i.1 := by
  unfold natToBits
  rw [Nat.testBit_eq_decide_div_mod_eq]

lemma testBit_bitsVal {n : ℕ} (v : Fin n → Bool) (k : ℕ) :
    (bitsVal n v).testBit k = if hk : k < n then v ⟨k, hk⟩ else false := by
  by_cases hk : k < n
  · simp only [hk, ↓reduceDIte]
    have h := congrFun (natToBits_bitsVal n v) ⟨k, hk⟩
    rw [natToBits_eq_testBit] at h
    exact h
  · simp only [hk, ↓reduceDIte]
    have hlt : bitsVal n v < 2 ^ k :=
      lt_of_lt_of_le (bitsVal_lt n v) (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.testBit_lt_two_pow hlt

/-- Concatenate two `n`-bit Boolean vectors into a `(2n)`-bit vector. -/
def pairBits {n : ℕ} (vx vy : Fin n → Bool) : Fin (n + n) → Bool :=
  Fin.append vx vy

@[simp] lemma fstBits_pairBits {n : ℕ} (vx vy : Fin n → Bool) :
    fstBits (pairBits vx vy) = vx := by
  funext i; simp only [fstBits, pairBits, Fin.append_left]

@[simp] lemma sndBits_pairBits {n : ℕ} (vx vy : Fin n → Bool) :
    sndBits (pairBits vx vy) = vy := by
  funext j; simp only [sndBits, pairBits, Fin.append_right]

@[simp] lemma pairBits_fstBits_sndBits {n : ℕ} (z : Fin (n + n) → Bool) :
    pairBits (fstBits z) (sndBits z) = z := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i; simp only [pairBits, fstBits, Fin.append_left]
  · intro j; simp only [pairBits, sndBits, Fin.append_right]

def xVal {n : ℕ} (z : Fin (n + n) → Bool) : ℕ := bitsVal n (fstBits z)
def yVal {n : ℕ} (z : Fin (n + n) → Bool) : ℕ := bitsVal n (sndBits z)

lemma testBit_land (x y i : ℕ) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

lemma testBit_lor (x y i : ℕ) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

lemma testBit_xor' (x y i : ℕ) : (Nat.xor x y).testBit i = xor (x.testBit i) (y.testBit i) :=
  Nat.testBit_xor x y i

lemma testBit_shiftLeft' (x s k : ℕ) :
    (Nat.shiftLeft x s).testBit k = (decide (s ≤ k) && x.testBit (k - s)) :=
  Nat.testBit_shiftLeft x

lemma testBit_shiftRight' (x s k : ℕ) :
    (Nat.shiftRight x s).testBit k = x.testBit (s + k) :=
  Nat.testBit_shiftRight x

lemma shiftLeft_eq' (a s : ℕ) : Nat.shiftLeft a s = a * 2 ^ s :=
  Nat.shiftLeft_eq a s

lemma shiftRight_eq' (a s : ℕ) : Nat.shiftRight a s = a / 2 ^ s :=
  Nat.shiftRight_eq_div_pow a s

lemma land_one_is_mod (x : ℕ) : Nat.land x 1 = x % 2 :=
  Nat.and_one_is_mod x

lemma land_two_pow_sub_one_eq_mod (x n : ℕ) : Nat.land x (2 ^ n - 1) = x % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod x n

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_xor_assoc (a b c : ℕ) : Nat.xor (Nat.xor a b) c = Nat.xor a (Nat.xor b c) :=
  Nat.xor_assoc a b c
lemma nat_xor_self (a : ℕ) : Nat.xor a a = 0 := Nat.xor_self a
lemma nat_xor_zero (a : ℕ) : Nat.xor a 0 = a := Nat.xor_zero a

lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma nat_beq_false_mp {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro heq; subst heq; simp [Nat.beq_refl] at h

lemma add_eq_xor_of_land_zero : ∀ {a b : ℕ}, Nat.land a b = 0 → a + b = Nat.xor a b := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
      intro b hland
      by_cases hab : a = 0
      · subst hab; simp
      · have hbit0 : (a % 2 = 0 ∨ b % 2 = 0) := by
          have h0 := congrArg (fun n => n.testBit 0) hland
          rw [testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at h0
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
            rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
        have hland_div : Nat.land (a / 2) (b / 2) = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          have hk := congrArg (fun n => n.testBit (k + 1)) hland
          rw [testBit_land, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hk
          rw [testBit_land, Nat.zero_testBit]; exact hk
        have hlt : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero hab) (by omega)
        have hrec := ih (a / 2) hlt hland_div
        have hxor_div : Nat.xor a b = 2 * Nat.xor (a / 2) (b / 2) + (a % 2 + b % 2) := by
          apply Nat.eq_of_testBit_eq; intro k
          cases k with
          | zero =>
              rw [testBit_xor', Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
              rcases hbit0 with ha0 | hb0
              · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
                · simp [ha0, hb0]
                · simp [ha0, hb1]
              · rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
                · simp [hb0, ha0]
                · simp [hb0, ha1]
          | succ k' =>
              rw [testBit_xor', Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
              have hdiv2 : (2 * Nat.xor (a / 2) (b / 2) + (a % 2 + b % 2)) / 2 = Nat.xor (a / 2) (b / 2) := by
                have hlt2 : a % 2 + b % 2 < 2 := by
                  rcases hbit0 with ha0 | hb0 <;> omega
                rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt2, add_zero]
              rw [hdiv2, testBit_xor']
        have ha_dm := Nat.div_add_mod a 2
        have hb_dm := Nat.div_add_mod b 2
        omega

lemma add_eq_lor_of_land_zero {a b : ℕ} (h : Nat.land a b = 0) :
    a + b = Nat.lor a b := by
  have hxor : Nat.xor a b = Nat.lor a b := by
    apply Nat.eq_of_testBit_eq
    intro k
    have hk : (Nat.land a b).testBit k = false := by rw [h]; simp
    rw [testBit_land] at hk
    rw [testBit_xor', testBit_lor]
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  rw [← hxor]
  exact add_eq_xor_of_land_zero h

lemma bitZ2_eq_boolToZ2_testBit (a k : ℕ) : bitZ2 a k = boolToZ2 (a.testBit k) := by
  unfold bitZ2
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with h | h <;> simp [h]

lemma bitZ2_eq_div (a k : ℕ) : bitZ2 a k = ((a / 2 ^ k : ℕ) : ZMod 2) := by
  unfold bitZ2
  rw [ZMod.natCast_mod]

lemma natCast_z2_eq_bit0 (a : ℕ) : ((a : ℕ) : ZMod 2) = bitZ2 a 0 := by
  rw [bitZ2_eq_div]; simp

lemma bitZ2_lor_of_testBit_disjoint {a b k : ℕ} (h : a.testBit k = false ∨ b.testBit k = false) :
    bitZ2 (Nat.lor a b) k = bitZ2 a k + bitZ2 b k := by
  refine bitZ2_lor_of_disjoint a b k ?_
  rcases h with ha | hb
  · left; rw [bitZ2_eq_boolToZ2_testBit, ha]; rfl
  · right; rw [bitZ2_eq_boolToZ2_testBit, hb]; rfl

lemma bitZ2_two_pow_sub_one (n k : ℕ) :
    bitZ2 (2 ^ n - 1) k = if k < n then 1 else 0 := by
  rw [bitZ2_eq_boolToZ2_testBit, Nat.testBit_two_pow_sub_one]
  by_cases h : k < n <;> simp [h]

lemma bitZ2_one_shiftLeft (s k : ℕ) :
    bitZ2 (Nat.shiftLeft 1 s) k = if k = s then 1 else 0 := by
  rw [shiftLeft_eq', one_mul, bitZ2_eq_boolToZ2_testBit, Nat.testBit_two_pow]
  by_cases h : s = k
  · subst h; simp
  · have h' : k ≠ s := Ne.symm h
    simp [h, h']

lemma nat_lt_two_pow_of_testBit {a n : ℕ} (h : ∀ k, n ≤ k → a.testBit k = false) :
    a < 2 ^ n := by
  have heq : a = a % 2 ^ n := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, h k (Nat.le_of_not_lt hk)]
  rw [heq]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

lemma nat_lt_two_pow_of_bitZ2 {a n : ℕ} (h : ∀ k, n ≤ k → bitZ2 a k = 0) :
    a < 2 ^ n := by
  refine nat_lt_two_pow_of_testBit fun k hk => ?_
  have hb := h k hk
  rw [bitZ2_eq_boolToZ2_testBit] at hb
  cases ht : a.testBit k
  · rfl
  · simp [ht] at hb

lemma nat_eq_of_bitZ2_eq {a b : ℕ} (h : ∀ k, bitZ2 a k = bitZ2 b k) : a = b :=
  Nat.eq_of_testBit_eq fun k => boolToZ2_injective (by
    rw [← bitZ2_eq_boolToZ2_testBit, ← bitZ2_eq_boolToZ2_testBit]; exact h k)

lemma bitZ2_mod_two_pow {a m k : ℕ} (hk : k < m) :
    bitZ2 (a % 2 ^ m) k = bitZ2 a k := by
  rw [bitZ2_eq_boolToZ2_testBit, bitZ2_eq_boolToZ2_testBit, Nat.testBit_mod_two_pow]
  simp [hk]

/-! ### 2.2 Rectangular Coordinate Faces & Modular Multiplication Bijection -/

/-- Coordinate face with `x < 2^w` (`w` low bits free) and `y = baseY + submask(maskY)`. -/
def rectFace (n w baseY maskY : ℕ) : CoordFace (n + n) where
  base := pairBits (fun _ => false) (natToBits n baseY)
  free :=
    (Finset.univ.filter fun i : Fin n => i.1 < w).image (Fin.castAdd n) ∪
    (Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).image (Fin.natAdd n)

lemma rectFace_dim {n w baseY maskY : ℕ} (hw : w ≤ n) :
    (rectFace n w baseY maskY).dim =
      w + (Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).card := by
  unfold CoordFace.dim rectFace
  have hdisj : Disjoint
      ((Finset.univ.filter fun i : Fin n => i.1 < w).image (Fin.castAdd n))
      ((Finset.univ.filter fun j : Fin n => maskY.testBit j.1 = true).image (Fin.natAdd n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk1 with ⟨i, _, rfl⟩
    rcases hk2 with ⟨j, _, h⟩
    have := congrArg Fin.val h
    simp at this
    omega
  rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Fin.castAdd_injective n n),
      Finset.card_image_of_injective _ (Fin.natAdd_injective n n)]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin n => i.1 < w).card = (Finset.range w).card := by
    refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; exact hi
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk], rfl⟩
  rw [hcard, Finset.card_range]

lemma rectFace_mem_iff {n w baseY maskY : ℕ} (_hw : w ≤ n)
    (hBase : baseY < 2 ^ n) (hMask : maskY < 2 ^ n) (hDisj : Nat.land baseY maskY = 0)
    (z : Fin (n + n) → Bool) :
    z ∈ facePoints (rectFace n w baseY maskY) ↔
      xVal z < 2 ^ w ∧
      ∃ y' : ℕ, y' < 2 ^ n ∧ Nat.land y' maskY = y' ∧ yVal z = baseY + y' := by
  simp only [mem_facePoints_iff, Finset.mem_filter, Finset.mem_univ, true_and, rectFace, Finset.mem_union,
    Finset.mem_image, not_or, not_exists]
  constructor
  · intro hz
    have hx_bits : ∀ i : Fin n, ¬ i.1 < w → fstBits z i = false := by
      intro i hi
      have h1 := hz (Fin.castAdd n i)
      have heq := h1 ⟨fun k hk => hi (by have := congrArg Fin.val hk.2; simp at this; omega),
                      fun j hj => by have := congrArg Fin.val hj.2; simp at this; omega⟩
      simpa only [fstBits, pairBits, Fin.append_left] using heq
    have hx_lt : xVal z < 2 ^ w := by
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [xVal, testBit_bitsVal]
      by_cases hkn : k < n
      · simp only [hkn, ↓reduceDIte]
        exact hx_bits ⟨k, hkn⟩ (by dsimp; omega)
      · simp [hkn]
    have hy_bits : ∀ j : Fin n, maskY.testBit j.1 = false → sndBits z j = baseY.testBit j.1 := by
      intro j hj
      have h1 := hz (Fin.natAdd n j)
      have heq := h1 ⟨fun k hk => by have := congrArg Fin.val hk.2; simp at this; omega,
                      fun k hk => by
                        have hv : k = j := Fin.natAdd_injective n n hk.2
                        subst hv; rw [hj] at hk; exact absurd hk.1 (by decide)⟩
      simpa only [sndBits, pairBits, Fin.append_right, natToBits_eq_testBit] using heq
    refine ⟨hx_lt, Nat.land (yVal z) maskY, ?_, ?_, ?_⟩
    · refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [testBit_land, Nat.testBit_lt_two_pow (lt_of_lt_of_le hMask (Nat.pow_le_pow_right (by omega) hk))]
      simp
    · apply Nat.eq_of_testBit_eq
      intro k; simp
    · have hland0 : Nat.land baseY (Nat.land (yVal z) maskY) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        simp only [testBit_land, Nat.zero_testBit] at hd ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> simp_all
      rw [add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq
      intro k
      rw [testBit_lor, testBit_land]
      by_cases hkn : k < n
      · cases hm : maskY.testBit k
        · have hy := hy_bits ⟨k, hkn⟩ hm
          rw [yVal, testBit_bitsVal]; simp [hkn, hy]
        · have hb : baseY.testBit k = false := by
            have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
            rw [testBit_land, hm] at hd
            simpa using hd
          simp [hb]
      · have hyl : yVal z < 2 ^ k := lt_of_lt_of_le (bitsVal_lt n _) (Nat.pow_le_pow_right (by omega) (by omega))
        have hbl : baseY < 2 ^ k := lt_of_lt_of_le hBase (Nat.pow_le_pow_right (by omega) (by omega))
        simp [Nat.testBit_lt_two_pow hyl, Nat.testBit_lt_two_pow hbl]
  · rintro ⟨hx_lt, y', hy'_lt, hy'_sub, hy_eq⟩ k ⟨hk1, hk2⟩
    revert hk1 hk2
    refine Fin.addCases ?_ ?_ k
    · intro i hk1 _
      have hiw : ¬ i.1 < w := fun hi => hk1 i ⟨hi, rfl⟩
      have htb : (xVal z).testBit i.1 = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [xVal, testBit_bitsVal] at htb
      simp only [i.isLt, ↓reduceDIte] at htb
      simpa only [fstBits, pairBits, Fin.append_left] using htb
    · intro j _ hk2
      have hmj : maskY.testBit j.1 = false := by
        cases h : maskY.testBit j.1
        · rfl
        · exact absurd ⟨h, rfl⟩ (hk2 j)
      have hy'_tb : y'.testBit j.1 = false := by
        have := congrArg (fun t => t.testBit j.1) hy'_sub
        rw [testBit_land, hmj] at this
        simpa using this.symm
      have hland0 : Nat.land baseY y' = 0 := by
        apply Nat.eq_of_testBit_eq
        intro b
        have hd : (Nat.land baseY maskY).testBit b = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit b) hy'_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit b <;> cases h2 : maskY.testBit b <;> cases h3 : y'.testBit b <;> simp_all
      have hy_tb := congrArg (fun t => t.testBit j.1) hy_eq
      rw [yVal, testBit_bitsVal, add_eq_lor_of_land_zero hland0, testBit_lor, hy'_tb] at hy_tb
      simpa only [sndBits, pairBits, Fin.append_right, natToBits_eq_testBit, j.isLt, ↓reduceDIte, Bool.or_false] using hy_tb

/-- Exact bijection expressing `faceRow` on any `rectFace` as an explicit double sum over `x < 2^w` and submasks `y'`. -/
theorem faceRow_rectFace_modMulBits {n w baseY maskY p : ℕ} (hw : w ≤ n)
    (hBase : baseY < 2 ^ n) (hMask : maskY < 2 ^ n) (hDisj : Nat.land baseY maskY = 0)
    (b : Fin n) :
    faceRow (rectFace n w baseY maskY) (modMulBits n p) b =
      ∑ y' ∈ (Finset.range (2 ^ n)).filter (fun y' => Nat.land y' maskY = y'),
        ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * (baseY + y')) % p) b.1 := by
  unfold faceRow faceSum
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun z _ => (Nat.land (yVal z) maskY, xVal z)) ?_ ?_ ?_ ?_
  · intro z hz
    rw [rectFace_mem_iff hw hBase hMask hDisj] at hz
    rcases hz with ⟨hx_lt, y', hy'_lt, hy'_sub, hy_eq⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    have hland_eq : Nat.land (yVal z) maskY = y' := by
      have hland0 : Nat.land baseY y' = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy'_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
      rw [hy_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy'_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
    rw [hland_eq]
    exact ⟨⟨hy'_lt, hy'_sub⟩, hx_lt⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    rw [rectFace_mem_iff hw hBase hMask hDisj] at hz₁ hz₂
    rcases hz₁ with ⟨_, y₁, hy₁_lt, hy₁_sub, hy₁_eq⟩
    rcases hz₂ with ⟨_, y₂, hy₂_lt, hy₂_sub, hy₂_eq⟩
    have hx_eq : xVal z₁ = xVal z₂ := congrArg Prod.snd heq
    have hly_eq : Nat.land (yVal z₁) maskY = Nat.land (yVal z₂) maskY := congrArg Prod.fst heq
    have hy1_id : Nat.land (yVal z₁) maskY = y₁ := by
      have hland0 : Nat.land baseY y₁ = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy₁_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₁.testBit k <;> simp_all
      rw [hy₁_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy₁_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₁.testBit k <;> simp_all
    have hy2_id : Nat.land (yVal z₂) maskY = y₂ := by
      have hland0 : Nat.land baseY y₂ = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy₂_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₂.testBit k <;> simp_all
      rw [hy₂_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy₂_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y₂.testBit k <;> simp_all
    have hy_eq : yVal z₁ = yVal z₂ := by rw [hy₁_eq, hy₂_eq, ← hy1_id, ← hy2_id, hly_eq]
    have hL : fstBits z₁ = fstBits z₂ := by
      rw [← natToBits_bitsVal n (fstBits z₁), ← natToBits_bitsVal n (fstBits z₂)]
      exact congrArg (natToBits n) hx_eq
    have hR : sndBits z₁ = sndBits z₂ := by
      rw [← natToBits_bitsVal n (sndBits z₁), ← natToBits_bitsVal n (sndBits z₂)]
      exact congrArg (natToBits n) hy_eq
    rw [← pairBits_fstBits_sndBits z₁, ← pairBits_fstBits_sndBits z₂, hL, hR]
  · rintro ⟨y', x⟩ hmem
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hmem
    rcases hmem with ⟨⟨hy'_lt, hy'_sub⟩, hx_lt⟩
    have hx_n : x < 2 ^ n := lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by omega) hw)
    have hland0 : Nat.land baseY y' = 0 := by
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy'_sub
      simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
    have hsum_lt : baseY + y' < 2 ^ n := by
      rw [add_eq_lor_of_land_zero hland0]
      refine nat_lt_two_pow_of_testBit fun k hk => ?_
      rw [testBit_lor,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hBase (Nat.pow_le_pow_right (by omega) hk)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hy'_lt (Nat.pow_le_pow_right (by omega) hk))]
      rfl
    let z := pairBits (natToBits n x) (natToBits n (baseY + y'))
    have hxz : xVal z = x := by simp [xVal, z, bitsVal_natToBits hx_n]
    have hyz : yVal z = baseY + y' := by simp [yVal, z, bitsVal_natToBits hsum_lt]
    refine ⟨z, ?_, ?_⟩
    · rw [rectFace_mem_iff hw hBase hMask hDisj]
      exact ⟨by rwa [hxz], y', hy'_lt, hy'_sub, hyz⟩
    · ext
      · dsimp
        rw [hyz, add_eq_lor_of_land_zero hland0]
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy'_sub
        simp only [testBit_land] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
      · exact hxz
  · intro z hz
    rw [rectFace_mem_iff hw hBase hMask hDisj] at hz
    rcases hz with ⟨_, y', _, hy'_sub, hy_eq⟩
    have hland_eq : Nat.land (yVal z) maskY = y' := by
      have hland0 : Nat.land baseY y' = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
        have hs := congrArg (fun t => t.testBit k) hy'_sub
        simp only [testBit_land, Nat.zero_testBit] at hd hs ⊢
        cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
      rw [hy_eq, add_eq_lor_of_land_zero hland0]
      apply Nat.eq_of_testBit_eq; intro k
      have hd : (Nat.land baseY maskY).testBit k = false := by rw [hDisj]; simp
      have hs := congrArg (fun t => t.testBit k) hy'_sub
      simp only [testBit_land, testBit_lor] at hd hs ⊢
      cases h1 : baseY.testBit k <;> cases h2 : maskY.testBit k <;> cases h3 : y'.testBit k <;> simp_all
    simp only [modMulBits, boolToZ2_natToBits]
    change bitZ2 (xVal z * yVal z % p) b.1 = bitZ2 (xVal z * (baseY + Nat.land (yVal z) maskY) % p) b.1
    rw [hland_eq, ← hy_eq]

/-! ### 2.3 Euclidean Floor Sum Reciprocity & `fsRaw` Soundness -/

def floorSum (n m a b : ℕ) : ℕ :=
  ∑ x ∈ Finset.range n, (a * x + b) / m

lemma sum_range_eq_mul_pred_div_two (n : ℕ) :
    ∑ x ∈ Finset.range n, x = n * (n - 1) / 2 := by
  have h2 : 2 * ∑ x ∈ Finset.range n, x = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Nat.add_sub_cancel]
        cases k with
        | zero => simp
        | succ k' =>
            rw [Nat.add_sub_cancel]
            ring
  rw [← h2, Nat.mul_div_right _ (by omega)]

lemma floorSum_reduce (n m a b : ℕ) (hm : 0 < m) :
    floorSum n m a b = (a / m) * (n * (n - 1) / 2) + (b / m) * n + floorSum n m (a % m) (b % m) := by
  unfold floorSum
  have hterm : ∀ x : ℕ,
      (a * x + b) / m = (a / m) * x + (b / m) + ((a % m) * x + b % m) / m := by
    intro x
    have ha : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
    have hb : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
    have heq : a * x + b = ((a % m) * x + b % m) + m * ((a / m) * x + b / m) := by
      conv_lhs => rw [ha, hb]
      ring
    rw [heq, Nat.add_mul_div_left _ _ hm, add_comm]
  calc ∑ x ∈ Finset.range n, (a * x + b) / m
      = ∑ x ∈ Finset.range n, ((a / m) * x + (b / m) + ((a % m) * x + b % m) / m) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = (∑ x ∈ Finset.range n, (a / m) * x) + (∑ _x ∈ Finset.range n, (b / m)) +
          ∑ x ∈ Finset.range n, ((a % m) * x + b % m) / m := by
        simp [Finset.sum_add_distrib]
    _ = (a / m) * (n * (n - 1) / 2) + (b / m) * n +
          ∑ x ∈ Finset.range n, ((a % m) * x + b % m) / m := by
        rw [← Finset.mul_sum, sum_range_eq_mul_pred_div_two, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm n (b / m)]

/-- Exact lattice-point reciprocity for `floorSum`. -/
theorem floorSum_recip {n m a b : ℕ} (ha : a < m) (hb : b < m) :
    floorSum n m a b = floorSum ((n * a + b) / m) a m ((n * a + b) % m) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hdiv : b / m = 0 := Nat.div_eq_of_lt hb
    simp [floorSum, hdiv]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have hm_pos : 0 < m := lt_trans ha_pos ha
    set t := n * a + b
    set N' := t / m
    set b' := t % m
    have ht : N' * m + b' = n * a + b := by
      have := Nat.div_add_mod t m
      rw [mul_comm] at this
      exact this
    have hL : floorSum n m a b =
        ((Finset.range n ×ˢ Finset.range N').filter fun p => m * (p.2 + 1) ≤ a * p.1 + b).card := by
      unfold floorSum
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_range] at hx
      have hq_le : (a * x + b) / m ≤ N' := by
        refine Nat.div_le_div_right ?_
        have : a * x ≤ (n - 1) * a := by
          rw [mul_comm a x]; exact Nat.mul_le_mul_right a (by omega)
        have : a * x + b ≤ n * a + b := by nlinarith
        exact this
      have hset : (Finset.range N').filter (fun y => m * (y + 1) ≤ a * x + b) =
          Finset.range ((a * x + b) / m) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨_, hle⟩
          have hdiv := Nat.div_le_div_right (c := m) hle
          rw [Nat.mul_div_right _ hm_pos] at hdiv
          omega
        · intro hy
          refine ⟨lt_of_lt_of_le hy hq_le, ?_⟩
          have h1 : y + 1 ≤ (a * x + b) / m := by omega
          calc m * (y + 1) ≤ m * ((a * x + b) / m) := Nat.mul_le_mul_left m h1
            _ ≤ a * x + b := Nat.mul_div_le _ _
      rw [← Finset.card_filter, hset, Finset.card_range]
    have hR : floorSum N' a m b' =
        ((Finset.range n ×ˢ Finset.range N').filter fun p => m * (p.2 + 1) ≤ a * p.1 + b).card := by
      unfold floorSum
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_bij (fun y _ => N' - 1 - y) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_range] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ h; simp only [Finset.mem_range] at hy₁ hy₂; omega
      · intro y hy; simp only [Finset.mem_range] at hy
        exact ⟨N' - 1 - y, by simp; omega, by omega⟩
      · intro y hy
        simp only [Finset.mem_range] at hy
        have hq_le : (m * y + b') / a ≤ n := by
          have hN' : 1 ≤ N' := by omega
          have hNm : m * (N' - 1) + m = N' * m := by
            have : (N' - 1) + 1 = N' := by omega
            calc m * (N' - 1) + m = m * ((N' - 1) + 1) := by ring
              _ = m * N' := by rw [this]
              _ = N' * m := mul_comm m N'
          have hmy : m * y ≤ m * (N' - 1) := Nat.mul_le_mul_left m (by omega)
          have hlt3 : m * y + b' < n * a := by omega
          exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul ha_pos).mpr (by linarith))
        have hsum_rev : (∑ x ∈ Finset.range n, if m * (N' - 1 - y + 1) ≤ a * x + b then 1 else 0) =
            (∑ x' ∈ Finset.range n, if a * (x' + 1) ≤ m * y + b' then 1 else 0) := by
          refine Finset.sum_bij (fun x _ => n - 1 - x) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
          · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_range] at hx₁ hx₂; omega
          · intro x' hx'; simp only [Finset.mem_range] at hx'
            exact ⟨n - 1 - x', by simp; omega, by omega⟩
          · intro x hx
            simp only [Finset.mem_range] at hx
            have hiff : m * (N' - 1 - y + 1) ≤ a * x + b ↔ a * (n - 1 - x + 1) ≤ m * y + b' := by
              have h1 : N' - 1 - y + 1 = N' - y := by omega
              have h2 : n - 1 - x + 1 = n - x := by omega
              rw [h1, h2]
              have hm1 : m * (N' - y) + m * y = N' * m := by
                have : (N' - y) + y = N' := by omega
                nlinarith
              have ha1 : a * (n - x) + a * x = n * a := by
                have : (n - x) + x = n := by omega
                nlinarith
              omega
            simp [hiff]
        rw [hsum_rev, ← Finset.card_filter]
        have hset : (Finset.range n).filter (fun x' => a * (x' + 1) ≤ m * y + b') =
            Finset.range ((m * y + b') / a) := by
          ext x'
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨_, hle⟩
            have hdiv := Nat.div_le_div_right (c := a) hle
            rw [Nat.mul_div_right _ ha_pos] at hdiv
            omega
          · intro hx'
            refine ⟨lt_of_lt_of_le hx' hq_le, ?_⟩
            have h1 : x' + 1 ≤ (m * y + b') / a := by omega
            calc a * (x' + 1) ≤ a * ((m * y + b') / a) := Nat.mul_le_mul_left a h1
              _ ≤ m * y + b' := Nat.mul_div_le _ _
        rw [hset, Finset.card_range]
    rw [hL, hR]

private lemma two_mul_mod_lt {a m : ℕ} (ha : 0 < a) (ham : a < m) : 2 * (m % a) < m := by
  by_cases h : 2 * a ≤ m
  · have := Nat.mod_lt m ha; omega
  · have hq : m / a = 1 := by
      have h1 : 1 ≤ m / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
      have h2 : m / a < 2 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
      omega
    have := Nat.div_add_mod m a
    rw [hq] at this
    omega

lemma shiftLeft_one_eq (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  rw [shiftLeft_eq', one_mul]

lemma ctzLoop_spec :
    ∀ (fuel a e0 : ℕ), 0 < a → a < 2 ^ fuel →
      let e := SecpCert12.ctzLoop fuel a e0
      e0 ≤ e ∧ e - e0 < fuel ∧ 2 ^ (e - e0) ∣ a ∧ (a / 2 ^ (e - e0)) % 2 = 1
  | 0, a, _, ha, hlt => by simp at hlt; omega
  | f + 1, a, e0, ha, hlt => by
      unfold SecpCert12.ctzLoop
      rw [land_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
      · have hbe : Nat.beq (a % 2) 1 = false := by rw [h0]; rfl
        simp only [hbe, Bool.cond_false, show Nat.shiftRight a 1 = a / 2 by rw [shiftRight_eq']; rfl]
        have ha2_lt : a / 2 < 2 ^ f := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [pow_succ] at hlt; linarith)
        obtain ⟨hge, hlt', hdvd, hodd⟩ := ctzLoop_spec f (a / 2) (e0 + 1) (by omega) ha2_lt
        set e := SecpCert12.ctzLoop f (a / 2) (e0 + 1)
        have he_sub : e - e0 = (e - (e0 + 1)) + 1 := by omega
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [he_sub, pow_succ]
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have ha2 : a = 2 * (a / 2) := by omega
          conv_lhs => rw [ha2, hq]
          ring
        · rw [he_sub, pow_succ, mul_comm _ 2, ← Nat.div_div_eq_div_mul]; exact hodd
      · have hbe : Nat.beq (a % 2) 1 = true := by rw [h1]; rfl
        simp only [hbe, Bool.cond_true, Nat.sub_self, pow_zero, Nat.div_one]
        exact ⟨le_refl _, by omega, one_dvd a, h1⟩

private lemma fsRaw_succ_zero (f m a b s : ℕ) :
    SecpCert12.fsRaw (f + 1) 0 m a b s = s := rfl

private lemma fsRaw_succ_ne_zero {f n m a b s : ℕ} (hn : n ≠ 0) :
    SecpCert12.fsRaw (f + 1) n m a b s =
      SecpCert12.fsRaw f ((n * (a % m) + b % m) / m) (a % m) m ((n * (a % m) + b % m) % m)
        (Nat.xor s (Nat.xor (Nat.land ((a / m) * (n * (n - 1) / 2)) 1) (Nat.land ((b / m) * n) 1))) := by
  conv_lhs => unfold SecpCert12.fsRaw
  rw [nat_beq_false hn, Bool.cond_false]
  have hsh : Nat.shiftRight (Nat.mul n (Nat.sub n 1)) 1 = n * (n - 1) / 2 := by
    rw [shiftRight_eq']; rfl
  rw [hsh]; rfl

/-- Exact soundness of `SecpCert12.fsRaw`. -/
theorem fsRaw_sound :
    ∀ (fuel : ℕ) (n m a b s : ℕ), 0 < m → 2 ≤ fuel → a % m < 2 ^ (fuel / 2) →
      ((SecpCert12.fsRaw fuel n m a b s : ℕ) : ZMod 2) =
        ((s : ℕ) : ZMod 2) + ((floorSum n m a b : ℕ) : ZMod 2) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
      intro n m a b s hm hfuel hlt
      cases fuel with
      | zero => omega
      | succ f1 =>
          by_cases hn0 : n = 0
          · subst hn0; rw [fsRaw_succ_zero]; simp [floorSum]
          · rw [fsRaw_succ_ne_zero hn0]
            set q := a / m
            set a' := a % m
            set r := b / m
            set b' := b % m
            set s' := Nat.xor s (Nat.xor (Nat.land (q * (n * (n - 1) / 2)) 1) (Nat.land (r * n) 1))
            set t := n * a' + b'
            have hs'_z2 : ((s' : ℕ) : ZMod 2) =
                ((s : ℕ) : ZMod 2) + ((q * (n * (n - 1) / 2) + r * n : ℕ) : ZMod 2) := by
              rw [natCast_z2_eq_bit0 s']
              simp only [s', bitZ2_xor, bitZ2_land]
              have h1 : bitZ2 1 0 = 1 := by decide
              rw [h1, mul_one, mul_one,
                  ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0]
              push_cast; ring
            have hred := floorSum_reduce n m a b hm
            have hrec := floorSum_recip (n := n) (Nat.mod_lt a hm) (Nat.mod_lt b hm)
            by_cases ha'0 : a' = 0
            · have ht_div : t / m = 0 := by
                have hb' : b' < m := Nat.mod_lt b hm
                have : t = b' := by simp [t, ha'0]
                rw [this]; exact Nat.div_eq_of_lt hb'
              cases f1 with
              | zero => omega
              | succ f2 =>
                  rw [ht_div, fsRaw_succ_zero, hs'_z2]
                  have hfs0 : floorSum n m a' b' = 0 := by
                    rw [hrec, show a % m = 0 from ha'0, show n * 0 + b % m = b % m by omega,
                        Nat.div_eq_of_lt (Nat.mod_lt b hm)]
                    simp [floorSum]
                  rw [hred, hfs0, add_zero]
            · have ha'_pos : 0 < a' := Nat.pos_of_ne_zero ha'0
              cases f1 with
              | zero => omega
              | succ f2 =>
                  set n1 := t / m
                  set b1 := t % m
                  by_cases hn1 : n1 = 0
                  · rw [hn1, fsRaw_succ_zero, hs'_z2]
                    have hfs0 : floorSum n m a' b' = 0 := by
                      rw [hrec]; change floorSum n1 a' m b1 = 0; rw [hn1]; simp [floorSum]
                    rw [hred, hfs0, add_zero]
                  · rw [fsRaw_succ_ne_zero hn1]
                    set q1 := m / a'
                    set a1' := m % a'
                    set r1 := b1 / a'
                    set b1' := b1 % a'
                    set s1' := Nat.xor s' (Nat.xor (Nat.land (q1 * (n1 * (n1 - 1) / 2)) 1) (Nat.land (r1 * n1) 1))
                    set t1 := n1 * a1' + b1'
                    have hs1'_z2 : ((s1' : ℕ) : ZMod 2) =
                        ((s' : ℕ) : ZMod 2) + ((q1 * (n1 * (n1 - 1) / 2) + r1 * n1 : ℕ) : ZMod 2) := by
                      rw [natCast_z2_eq_bit0 s1']
                      simp only [s1', bitZ2_xor, bitZ2_land]
                      have h1 : bitZ2 1 0 = 1 := by decide
                      rw [h1, mul_one, mul_one,
                          ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0, ← natCast_z2_eq_bit0]
                      push_cast; ring
                    have hred1 := floorSum_reduce n1 a' m b1 ha'_pos
                    have hrec1 := floorSum_recip (n := n1) (Nat.mod_lt m ha'_pos) (Nat.mod_lt b1 ha'_pos)
                    by_cases ha1'0 : a1' = 0
                    · have ht1_div : t1 / a' = 0 := by
                        have : t1 = b1' := by simp [t1, ha1'0]
                        rw [this]; exact Nat.div_eq_of_lt (Nat.mod_lt b1 ha'_pos)
                      have hfs1 : floorSum n1 a' a1' b1' = 0 := by
                        rw [hrec1, show m % a' = 0 from ha1'0, show n1 * 0 + b1 % a' = b1 % a' by omega,
                            Nat.div_eq_of_lt (Nat.mod_lt b1 ha'_pos)]
                        simp [floorSum]
                      have hstep : floorSum n1 a' m b1 = q1 * (n1 * (n1 - 1) / 2) + r1 * n1 := by
                        rw [hred1, hfs1, add_zero]
                      cases f2 with
                      | zero =>
                          simp only [SecpCert12.fsRaw, hs1'_z2, hs'_z2]
                          rw [hred, hrec]
                          change ((s : ℕ) : ZMod 2) + _ + _ =
                            ((s : ℕ) : ZMod 2) + ((q * (n * (n - 1) / 2) + r * n + floorSum n1 a' m b1 : ℕ) : ZMod 2)
                          rw [hstep]; push_cast; ring
                      | succ f3 =>
                          rw [ht1_div, fsRaw_succ_zero, hs1'_z2, hs'_z2, hred, hrec]
                          change ((s : ℕ) : ZMod 2) + _ + _ =
                            ((s : ℕ) : ZMod 2) + ((q * (n * (n - 1) / 2) + r * n + floorSum n1 a' m b1 : ℕ) : ZMod 2)
                          rw [hstep]; push_cast; ring
                    · have ha1'_pos : 0 < a1' := Nat.pos_of_ne_zero ha1'0
                      have ha1'_lt : a1' < a' := Nat.mod_lt m ha'_pos
                      have h2half : 2 * (a' % a1') < a' := two_mul_mod_lt ha1'_pos ha1'_lt
                      have hf2_ge2 : 2 ≤ f2 := by
                        by_contra hlt2
                        have hpow : (f2 + 1 + 1) / 2 ≤ 1 := by omega
                        have h2le : 2 ^ ((f2 + 1 + 1) / 2) ≤ 2 := by
                          calc 2 ^ ((f2 + 1 + 1) / 2) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hpow
                            _ = 2 := by norm_num
                        omega
                      have hlt_next : a' % a1' < 2 ^ (f2 / 2) := by
                        have hpow : (f2 + 1 + 1) / 2 = f2 / 2 + 1 := by omega
                        have hpow2 : 2 ^ ((f2 + 1 + 1) / 2) = 2 * 2 ^ (f2 / 2) := by
                          rw [hpow, pow_succ]; ring
                        omega
                      have hih := ih f2 (by omega) (t1 / a') a1' a' (t1 % a') s1'
                        ha1'_pos hf2_ge2 hlt_next
                      rw [hih, hs1'_z2, hs'_z2, hred, hrec]
                      change ((s : ℕ) : ZMod 2) + _ + _ + ((floorSum (t1 / a') a1' a' (t1 % a') : ℕ) : ZMod 2) =
                        ((s : ℕ) : ZMod 2) +
                        ((q * (n * (n - 1) / 2) + r * n + floorSum n1 a' m b1 : ℕ) : ZMod 2)
                      rw [hred1, hrec1]
                      change _ = ((s : ℕ) : ZMod 2) +
                        ((q * (n * (n - 1) / 2) + r * n +
                          (q1 * (n1 * (n1 - 1) / 2) + r1 * n1 + floorSum (t1 / a') a1' a' (t1 % a')) : ℕ) : ZMod 2)
                      push_cast; ring

lemma bit0_mod_odd_sum {p w y : ℕ} (hp_odd : p % 2 = 1) (hw : 2 ≤ w) :
    (∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % p) 0) =
      ((floorSum (2 ^ w) p y 0 : ℕ) : ZMod 2) := by
  have hterm : ∀ x : ℕ, bitZ2 ((x * y) % p) 0 = ((x * y : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2) := by
    intro x
    rw [← natCast_z2_eq_bit0]
    have hdm : p * ((x * y) / p) + (x * y) % p = x * y := Nat.div_add_mod (x * y) p
    have hz : ((p : ℕ) : ZMod 2) * (((x * y) / p : ℕ) : ZMod 2) + (((x * y) % p : ℕ) : ZMod 2) =
        ((x * y : ℕ) : ZMod 2) := by
      have := congrArg (fun k : ℕ => (k : ZMod 2)) hdm
      simpa [Nat.cast_add, Nat.cast_mul] using this
    have hp1 : ((p : ℕ) : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, hp_odd]; rfl
    rw [hp1, one_mul] at hz
    have hadd := congrArg (fun u => u + (((x * y) / p : ℕ) : ZMod 2)) hz
    calc (((x * y) % p : ℕ) : ZMod 2)
        = (((x * y) / p : ℕ) : ZMod 2) + (((x * y) % p : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2) := by
          rw [add_comm (((x * y) / p : ℕ) : ZMod 2) (((x * y) % p : ℕ) : ZMod 2), add_assoc, z2_add_self, add_zero]
      _ = ((x * y : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2) := hadd
  calc ∑ x ∈ Finset.range (2 ^ w), bitZ2 ((x * y) % p) 0
      = ∑ x ∈ Finset.range (2 ^ w), (((x * y : ℕ) : ZMod 2) + (((x * y) / p : ℕ) : ZMod 2)) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = (∑ x ∈ Finset.range (2 ^ w), ((x : ℕ) : ZMod 2) * ((y : ℕ) : ZMod 2)) +
          ∑ x ∈ Finset.range (2 ^ w), (((y * x + 0) / p : ℕ) : ZMod 2) := by
        rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun x _ => by push_cast; rfl
        · refine Finset.sum_congr rfl fun x _ => by rw [mul_comm, add_zero]
    _ = ((floorSum (2 ^ w) p y 0 : ℕ) : ZMod 2) := by
        rw [← Finset.sum_mul]
        have hsumx : (∑ x ∈ Finset.range (2 ^ w), ((x : ℕ) : ZMod 2)) = 0 := by
          rw [← Nat.cast_sum, sum_range_eq_mul_pred_div_two]
          rw [ZMod.natCast_eq_zero_iff]
          have h2 : 2 ^ w = 4 * 2 ^ (w - 2) := by
            have : w = (w - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          rw [h2]
          have hdiv : 4 * 2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1) / 2 =
              2 * (2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1)) := by
            have : 4 * 2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1) =
                2 * (2 * (2 ^ (w - 2) * (4 * 2 ^ (w - 2) - 1))) := by ring
            rw [this, Nat.mul_div_right _ (by omega)]
          rw [hdiv]
          exact dvd_mul_right 2 _
        rw [hsumx, zero_mul, zero_add]
        simp [floorSum, Nat.cast_sum]

/-! ### 2.4 Strip Partition & Threshold-Crossing Reciprocity -/

/-- Exact strip partition of `x ∈ [0, L)` by constant quotient `j = (x * y) / p`. -/
theorem strip_partition_sum {p y L b : ℕ} (hp : 0 < p) (hy : 0 < y) (hL : 0 < L) :
    let J := (y * (L - 1)) / p + 1
    let lo : ℕ → ℕ := fun j => (j * p + y - 1) / y
    let hi : ℕ → ℕ := fun j => min L (lo (j + 1))
    (∑ x ∈ Finset.range L, bitZ2 ((x * y) % p) b) =
      ∑ j ∈ Finset.range J,
        ∑ i ∈ Finset.range (hi j - lo j), bitZ2 ((y * lo j - j * p) + y * i) b := by
  intro J lo hi
  have hlo_iff : ∀ j x : ℕ, j * p ≤ x * y ↔ lo j ≤ x := by
    intro j x
    dsimp only [lo]
    constructor
    · intro h
      have hxy : (x + 1) * y = x * y + y := by ring
      have h1 : j * p + y - 1 < (x + 1) * y := by omega
      have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
      omega
    · intro h
      have h1 : lo j * y ≤ x * y := Nat.mul_le_mul_right y h
      have hdm : y * ((j * p + y - 1) / y) + (j * p + y - 1) % y = j * p + y - 1 :=
        Nat.div_add_mod _ y
      have hmod : (j * p + y - 1) % y < y := Nat.mod_lt _ hy
      dsimp only [lo] at h1
      rw [mul_comm y _] at hdm
      omega
  have hstrip_iff : ∀ j x : ℕ, x < L → ((x * y) / p = j ↔ lo j ≤ x ∧ x < hi j) := by
    intro j x hx
    dsimp only [hi]
    rw [lt_min_iff]
    constructor
    · intro hq
      have h1 : j * p ≤ x * y := by rw [← hq, mul_comm]; exact Nat.mul_div_le _ _
      have h2 : x * y < (j + 1) * p := by
        have := Nat.lt_mul_div_succ (x * y) hp
        rw [hq] at this; nlinarith
      exact ⟨(hlo_iff j x).mp h1, hx, by by_contra hge; push Not at hge; have := (hlo_iff (j + 1) x).mpr hge; omega⟩
    · rintro ⟨h1, _, h2⟩
      have hge : j * p ≤ x * y := (hlo_iff j x).mpr h1
      have hlt : x * y < (j + 1) * p := by
        by_contra hge2; push Not at hge2; have := (hlo_iff (j + 1) x).mp hge2; omega
      have hq1 : j ≤ (x * y) / p := (Nat.le_div_iff_mul_le hp).mpr hge
      have hq2 : (x * y) / p < j + 1 := (Nat.div_lt_iff_lt_mul hp).mpr hlt
      omega
  have hmaps : ∀ x ∈ Finset.range L, (x * y) / p ∈ Finset.range J := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    dsimp only [J]
    have hle : x * y ≤ y * (L - 1) := by
      rw [mul_comm x y]; exact Nat.mul_le_mul_left y (by omega)
    have := Nat.div_le_div_right (c := p) hle
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_bij (fun x _ => x - lo j) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    have hst := (hstrip_iff j x hx.1).mp hx.2
    omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 := (hstrip_iff j x₁ hx₁.1).mp hx₁.2
    have h2 := (hstrip_iff j x₂ hx₂.1).mp hx₂.2
    omega
  · intro i hi_mem
    simp only [Finset.mem_range] at hi_mem
    have hltL : lo j + i < L := by
      have : lo j + i < hi j := by omega
      dsimp only [hi] at this
      exact lt_of_lt_of_le this (min_le_left _ _)
    refine ⟨lo j + i, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hltL, (hstrip_iff j (lo j + i) hltL).mpr ⟨by omega, by omega⟩⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hst := (hstrip_iff j x hx.1).mp hx.2
    have hge : j * p ≤ lo j * y := (hlo_iff j (lo j)).mpr (le_refl _)
    have hdm : p * ((x * y) / p) + (x * y) % p = x * y := Nat.div_add_mod (x * y) p
    rw [hx.2] at hdm
    have heq : (x * y) % p = (y * lo j - j * p) + y * (x - lo j) := by
      have hxlo : lo j + (x - lo j) = x := by omega
      have hmul : y * lo j + y * (x - lo j) = x * y := by
        rw [← mul_add, hxlo, mul_comm]
      rw [mul_comm (lo j) y] at hge
      rw [mul_comm p j] at hdm
      omega
    rw [heq]

/-- Unified threshold-crossing reciprocity. -/
theorem threshold_reciprocity {N y v M b : ℕ} (hy : 0 < y) (hv : v < y)
    (hUp : 0 < N → v + y * (N - 1) ≤ M) (hNext : M < v + y * N) :
    (∑ i ∈ Finset.range N, bitZ2 (v + y * i) b) =
      ((N : ℕ) : ZMod 2) * ((M / 2 ^ b : ℕ) : ZMod 2) +
        ∑ t ∈ Finset.Icc 1 (M / 2 ^ b), (((t * 2 ^ b + y - 1 - v) / y : ℕ) : ZMod 2) := by
  set h := 2 ^ b
  have hh : 0 < h := Nat.two_pow_pos b
  set Z := M / h
  have hnat : (∑ i ∈ Finset.range N, (v + y * i) / h) +
      (∑ t ∈ Finset.Icc 1 Z, (t * h + y - 1 - v) / y) = N * Z := by
    have hL : ∑ i ∈ Finset.range N, (v + y * i) / h =
        ((Finset.range N ×ˢ Finset.Icc 1 Z).filter fun p => p.2 * h ≤ v + y * p.1).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hNpos : 0 < N := by omega
      have hleM : v + y * i ≤ M := by
        have : y * i ≤ y * (N - 1) := Nat.mul_le_mul_left y (by omega)
        have := hUp hNpos; omega
      have hq_le : (v + y * i) / h ≤ Z := Nat.div_le_div_right hleM
      have hset : (Finset.Icc 1 Z).filter (fun t => t * h ≤ v + y * i) =
          Finset.Icc 1 ((v + y * i) / h) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, _⟩, hle⟩
          exact ⟨h1, (Nat.le_div_iff_mul_le hh).mpr hle⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, le_trans h2 hq_le⟩, (Nat.le_div_iff_mul_le hh).mp h2⟩
      rw [← Finset.card_filter, hset, Nat.card_Icc]
      rfl
    have hR : ((Finset.range N ×ˢ Finset.Icc 1 Z).filter fun p => p.2 * h ≤ v + y * p.1).card +
        (∑ t ∈ Finset.Icc 1 Z, (t * h + y - 1 - v) / y) = N * Z := by
      rw [Finset.card_filter, Finset.sum_product_right, ← Finset.sum_add_distrib]
      have hterm : ∀ t ∈ Finset.Icc 1 Z,
          (∑ i ∈ Finset.range N, if t * h ≤ v + y * i then 1 else 0) +
            (t * h + y - 1 - v) / y = N := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have hth_le : t * h ≤ M := by
          calc t * h ≤ Z * h := Nat.mul_le_mul_right h ht.2
            _ ≤ M := Nat.div_mul_le_self M h
        have hth_lt : t * h < v + y * N := lt_of_le_of_lt hth_le hNext
        set imin := (t * h + y - 1 - v) / y
        have himin_le : imin ≤ N := by
          dsimp only [imin]
          have hNy : (N + 1) * y = y * N + y := by ring
          have h1 : t * h + y - 1 - v < (N + 1) * y := by omega
          have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
          omega
        have hiff : ∀ i : ℕ, t * h ≤ v + y * i ↔ imin ≤ i := by
          intro i
          dsimp only [imin]
          constructor
          · intro hle
            have hiy : (i + 1) * y = y * i + y := by ring
            have h1 : t * h + y - 1 - v < (i + 1) * y := by omega
            have h2 := (Nat.div_lt_iff_lt_mul hy).mpr h1
            omega
          · intro hge
            have hdm := Nat.div_add_mod (t * h + y - 1 - v) y
            have hmod := Nat.mod_lt (t * h + y - 1 - v) hy
            have hmul : ((t * h + y - 1 - v) / y) * y ≤ i * y := Nat.mul_le_mul_right y hge
            have hth1 : 1 ≤ t * h := Nat.mul_pos (by omega) hh
            rw [mul_comm ((t * h + y - 1 - v) / y) y, mul_comm i y] at hmul
            omega
        rw [← Finset.card_filter]
        have hset : (Finset.range N).filter (fun i => t * h ≤ v + y * i) = Finset.Ico imin N := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hiff]; tauto
        rw [hset, Nat.card_Ico]; omega
      calc ∑ t ∈ Finset.Icc 1 Z,
              ((∑ i ∈ Finset.range N, if t * h ≤ v + y * i then 1 else 0) + (t * h + y - 1 - v) / y)
          = ∑ _t ∈ Finset.Icc 1 Z, N := Finset.sum_congr rfl hterm
        _ = N * Z := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]; congr 1
    omega
  have hz := congrArg (fun k : ℕ => (k : ZMod 2)) hnat
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at hz
  have hLHS : (∑ i ∈ Finset.range N, bitZ2 (v + y * i) b) =
      ∑ i ∈ Finset.range N, (((v + y * i) / h : ℕ) : ZMod 2) :=
    Finset.sum_congr rfl fun i _ => bitZ2_eq_div (v + y * i) b
  rw [hLHS]
  have hadd := congrArg (fun u => u + ∑ t ∈ Finset.Icc 1 Z, (((t * h + y - 1 - v) / y : ℕ) : ZMod 2)) hz
  rw [add_assoc, z2_add_self, add_zero] at hadd
  exact hadd

lemma quot_split {y v m : ℕ} (hy : 0 < y) (hv : v < y) :
    (m + y - 1 - v) / y = m / y + if v < m % y then 1 else 0 := by
  have hdm : y * (m / y) + m % y = m := Nat.div_add_mod m y
  have hmod : m % y < y := Nat.mod_lt m hy
  have hre : m + y - 1 - v = y * (m / y) + (m % y + y - 1 - v) := by omega
  rw [hre, Nat.mul_add_div hy]
  congr 1
  by_cases hlt : v < m % y
  · simp only [hlt, ↓reduceIte]
    have h1 : m % y + y - 1 - v = y + (m % y - 1 - v) := by omega
    rw [h1, Nat.add_div_left _ hy]
    have hlt2 : m % y - 1 - v < y := by omega
    simp [Nat.div_eq_of_lt hlt2]
  · simp only [hlt, ↓reduceIte]
    exact Nat.div_eq_of_lt (by omega)

lemma quot_split_odd_mod2 {y v t b : ℕ} (hy_odd : y % 2 = 1) (hv : v < y) (hb : 1 ≤ b) :
    (((t * 2 ^ b + y - 1 - v) / y : ℕ) : ZMod 2) =
      (((t * 2 ^ b) % y : ℕ) : ZMod 2) + if v < (t * 2 ^ b) % y then 1 else 0 := by
  have hy : 0 < y := by omega
  rw [quot_split hy hv]
  have hdm : y * ((t * 2 ^ b) / y) + (t * 2 ^ b) % y = t * 2 ^ b := Nat.div_add_mod _ y
  have heven : ((t * 2 ^ b : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    have h2 : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_right h2 t
  have hy1 : ((y : ℕ) : ZMod 2) = 1 := by rw [← ZMod.natCast_mod, hy_odd]; rfl
  have hz := congrArg (fun k : ℕ => (k : ZMod 2)) hdm
  simp only [Nat.cast_add, Nat.cast_mul, hy1, one_mul, heven] at hz
  have hq : (((t * 2 ^ b) / y : ℕ) : ZMod 2) = (((t * 2 ^ b) % y : ℕ) : ZMod 2) := by
    have h := congrArg (fun u => u + (((t * 2 ^ b) % y : ℕ) : ZMod 2)) hz
    rw [add_assoc, z2_add_self, add_zero, zero_add] at h
    exact h
  push_cast
  rw [hq]

/-! ### 2.5 Soundness of `rotMod`, `buildA`, `prefXor12`, `suffXorLoop`, `oddMaskRev`, & `evalOddD12` -/

lemma rotMod_lt {y X s : ℕ} (_hy : 0 < y) (hX : X < 2 ^ y) (hs : s < y) :
    SecpCert12.rotMod y (2 ^ y - 1) X s < 2 ^ y := by
  refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
  unfold SecpCert12.rotMod
  rw [bitZ2_xor, bitZ2_land, bitZ2_two_pow_sub_one, bitZ2_shiftRight, bitZ2_shiftLeft, bitZ2_shiftLeft]
  have hnotlt : ¬ k < y := Nat.not_lt_of_ge hk
  simp only [hnotlt, ↓reduceIte, mul_zero, zero_add]
  have hsle : s ≤ k + y := by omega
  simp only [hsle, ↓reduceIte]
  exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))

lemma bitZ2_rotMod {y X s k : ℕ} (hX : X < 2 ^ y) (hs : s < y) (hk : k < y) :
    bitZ2 (SecpCert12.rotMod y (2 ^ y - 1) X s) k = bitZ2 X ((k + y - s) % y) := by
  unfold SecpCert12.rotMod
  rw [bitZ2_xor, bitZ2_land, bitZ2_two_pow_sub_one, bitZ2_shiftRight, bitZ2_shiftLeft, bitZ2_shiftLeft]
  simp only [hk, ↓reduceIte, mul_one]
  have hsle2 : s ≤ k + y := by omega
  simp only [hsle2, ↓reduceIte]
  by_cases hsk : s ≤ k
  · simp only [hsk, ↓reduceIte]
    have hhi : bitZ2 X (k + y - s) = 0 :=
      bitZ2_eq_zero_of_lt (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) (by omega)))
    have hmod : (k + y - s) % y = k - s := by
      have : k + y - s = (k - s) + y := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hhi, add_zero, hmod]
  · simp only [hsk, ↓reduceIte, zero_add]
    have hmod : (k + y - s) % y = k + y - s := Nat.mod_eq_of_lt (by omega)
    rw [hmod]

lemma buildA_spec :
    ∀ (fuel y c k : ℕ), 0 < y → c < y → k < 2 ^ fuel →
      SecpCert12.buildA fuel y (2 ^ y - 1) c k < 2 ^ y ∧
      ∀ v < y, bitZ2 (SecpCert12.buildA fuel y (2 ^ y - 1) c k) v =
        ∑ j ∈ Finset.range k, if (j * c) % y = v then (1 : ZMod 2) else 0
  | 0, y, _, k, _, _, hk => by
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨Nat.two_pow_pos y, fun v _ => by simp [SecpCert12.buildA, bitZ2_zero]⟩
  | fuel + 1, y, c, k, hy, hc, hk => by
      unfold SecpCert12.buildA
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨Nat.two_pow_pos y, fun v _ => by simp [bitZ2_zero]⟩
      · have hbeq : Nat.beq k 0 = false := nat_beq_false hk0
        simp only [hbeq, Bool.cond_false]
        set half := Nat.shiftRight k 1
        have hhalf_eq : half = k / 2 := by dsimp only [half]; rw [shiftRight_eq']; rfl
        have hhalf_lt : half < 2 ^ fuel := by
          rw [hhalf_eq]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [pow_succ] at hk; linarith)
        obtain ⟨hA0_lt, hA0_bit⟩ := buildA_spec fuel y c half hy hc hhalf_lt
        set A0 := SecpCert12.buildA fuel y (2 ^ y - 1) c half
        set sh := Nat.mod (Nat.mul half c) y
        have hsh_lt : sh < y := Nat.mod_lt _ hy
        have hrot_lt : SecpCert12.rotMod y (2 ^ y - 1) A0 sh < 2 ^ y := rotMod_lt hy hA0_lt hsh_lt
        set A1 := Nat.xor A0 (SecpCert12.rotMod y (2 ^ y - 1) A0 sh)
        have hA1_lt : A1 < 2 ^ y := by
          refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
          rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hA0_lt (Nat.pow_le_pow_right (by omega) hb)),
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (Nat.pow_le_pow_right (by omega) hb)), add_zero]
        have hA1_bit : ∀ v < y, bitZ2 A1 v =
            ∑ j ∈ Finset.range (2 * half), if (j * c) % y = v then (1 : ZMod 2) else 0 := by
          intro v hv
          rw [bitZ2_xor, hA0_bit v hv, bitZ2_rotMod hA0_lt hsh_lt hv,
              hA0_bit _ (Nat.mod_lt _ hy)]
          have hsplit : Finset.range (2 * half) =
              Finset.range half ∪ Finset.Ico half (2 * half) := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range half) (Finset.Ico half (2 * half)) := by
            rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
          rw [hsplit, Finset.sum_union hdisj]
          congr 1
          refine Finset.sum_bij (fun j _ => j + half) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
            exact ⟨j - half, by omega, by omega⟩
          · intro j _
            have hiff : (j * c) % y = (v + y - sh) % y ↔ ((j + half) * c) % y = v := by
              have hadd : (j + half) * c = j * c + half * c := by ring
              rw [hadd]
              constructor
              · intro heq
                have h1 : (j * c + half * c) % y = ((j * c) % y + sh) % y := by
                  dsimp only [sh]; rw [nat_mod_eq, nat_mul_eq, Nat.add_mod]
                rw [h1, heq]
                have h2 : ((v + y - sh) % y + sh) % y = ((v + y - sh) + sh) % y := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [h2, show v + y - sh + sh = v + y by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
              · intro heq
                have h1 : ((j * c) % y + sh) % y = v := by
                  rw [← heq]; dsimp only [sh]; rw [nat_mod_eq, nat_mul_eq, ← Nat.add_mod]
                set r1 := (j * c) % y
                have hr1 : r1 < y := Nat.mod_lt _ hy
                by_cases hle : r1 + sh < y
                · rw [Nat.mod_eq_of_lt hle] at h1
                  have : v + y - sh = r1 + y := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr1]
                · have hsub : (r1 + sh) % y = r1 + sh - y := by
                    have hrew : r1 + sh = (r1 + sh - y) + y := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hsub] at h1
                  have : v + y - sh = r1 := by omega
                  rw [this, Nat.mod_eq_of_lt hr1]
            simp [hiff]
        have hland1 : Nat.land k 1 = k % 2 := land_one_is_mod k
        by_cases hodd : k % 2 = 1
        · have hbe : Nat.beq (Nat.land k 1) 1 = true := by rw [hland1, hodd]; rfl
          simp only [hbe, Bool.cond_true]
          have h2h : 2 * half = k - 1 := by rw [hhalf_eq]; omega
          have hpos_last : Nat.mod (Nat.mul (Nat.sub k 1) c) y < y := Nat.mod_lt _ hy
          refine ⟨?_, fun v hv => ?_⟩
          · refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
            rw [bitZ2_xor, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hA1_lt (Nat.pow_le_pow_right (by omega) hb)),
                bitZ2_one_shiftLeft, nat_mod_eq, nat_mul_eq, nat_sub_eq]
            rw [nat_mod_eq, nat_mul_eq, nat_sub_eq] at hpos_last
            have hne : b ≠ ((k - 1) * c) % y := by omega
            simp [hne]
          · rw [bitZ2_xor, hA1_bit v hv, bitZ2_one_shiftLeft, h2h, nat_mod_eq, nat_mul_eq, nat_sub_eq]
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk_eq, Finset.sum_range_succ]
            congr 1
            by_cases hEq : ((k - 1) * c) % y = v
            · simp [hEq]
            · have hne : v ≠ ((k - 1) * c) % y := Ne.symm hEq
              simp [hEq, hne]
        · have hev : k % 2 = 0 := by omega
          have hbe : Nat.beq (Nat.land k 1) 1 = false := by rw [hland1, hev]; rfl
          simp only [hbe, Bool.cond_false]
          have h2h : 2 * half = k := by rw [hhalf_eq]; omega
          exact ⟨hA1_lt, fun v hv => by rw [hA1_bit v hv, h2h]⟩

lemma prefXorLoop_spec {y : ℕ} (hy : 0 < y) :
    ∀ (steps : ℕ) (sh p : ℕ), p < 2 ^ y →
      SecpCert12.prefXorLoop (2 ^ y - 1) steps sh p < 2 ^ y ∧
      ∀ v < y, bitZ2 (SecpCert12.prefXorLoop (2 ^ y - 1) steps sh p) v =
        ∑ d ∈ Finset.range (2 ^ steps), if d * sh ≤ v then bitZ2 p (v - d * sh) else 0
  | 0, _, p, hp => ⟨hp, fun v _ => by simp [SecpCert12.prefXorLoop]⟩
  | steps + 1, sh, p, hp => by
      unfold SecpCert12.prefXorLoop
      set p' := Nat.land (Nat.xor p (Nat.shiftLeft p sh)) (2 ^ y - 1)
      have hp'_lt : p' < 2 ^ y := by
        refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
        rw [bitZ2_land, bitZ2_two_pow_sub_one]
        have : ¬ b < y := Nat.not_lt_of_ge hb
        simp [this]
      obtain ⟨hlt, hbit⟩ := prefXorLoop_spec hy steps (Nat.shiftLeft sh 1) p' hp'_lt
      refine ⟨hlt, fun v hv => ?_⟩
      rw [hbit v hv]
      have hsh2 : Nat.shiftLeft sh 1 = 2 * sh := by rw [shiftLeft_eq']; ring
      rw [hsh2]
      have hsplit : ∑ d ∈ Finset.range (2 ^ (steps + 1)),
            (if d * sh ≤ v then bitZ2 p (v - d * sh) else 0) =
          (∑ d ∈ Finset.range (2 ^ steps), if (2 * d) * sh ≤ v then bitZ2 p (v - (2 * d) * sh) else 0) +
          (∑ d ∈ Finset.range (2 ^ steps), if (2 * d + 1) * sh ≤ v then bitZ2 p (v - (2 * d + 1) * sh) else 0) := by
        have hpow : 2 ^ (steps + 1) = 2 * 2 ^ steps := by rw [pow_succ]; ring
        rw [hpow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * 2 ^ steps)) (fun d => d % 2 = 0)]
        congr 1
        · refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
          · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
          · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
          · intro d hd; simp only [Finset.mem_range] at hd
            exact ⟨2 * d, by simp; omega, by omega⟩
          · intro d hd; simp only [Finset.mem_filter] at hd
            have : 2 * (d / 2) = d := by omega
            rw [this]
        · refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
          · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
          · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
          · intro d hd; simp only [Finset.mem_range] at hd
            exact ⟨2 * d + 1, by simp; omega, by omega⟩
          · intro d hd; simp only [Finset.mem_filter] at hd
            have : 2 * (d / 2) + 1 = d := by omega
            rw [this]
      rw [hsplit, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hmul : d * (2 * sh) = (2 * d) * sh := by ring
      rw [hmul]
      by_cases h1 : (2 * d) * sh ≤ v
      · have hlt_v : v - (2 * d) * sh < y := by omega
        simp only [h1, ↓reduceIte, p', bitZ2_land, bitZ2_two_pow_sub_one, hlt_v, mul_one,
          bitZ2_xor, bitZ2_shiftLeft]
        by_cases h2 : sh ≤ v - (2 * d) * sh
        · have h2' : (2 * d + 1) * sh ≤ v := by
            have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
            omega
          have hsub : v - (2 * d) * sh - sh = v - (2 * d + 1) * sh := by
            have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
            omega
          simp [h2, h2', hsub]
        · have h2' : ¬ (2 * d + 1) * sh ≤ v := by
            have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
            omega
          simp [h2, h2']
      · have h2' : ¬ (2 * d + 1) * sh ≤ v := by
          have : (2 * d + 1) * sh = (2 * d) * sh + sh := by ring
          omega
        simp [h1, h2']

lemma prefXor12_spec {y A : ℕ} (hy : 0 < y) (hy12 : y ≤ 4096) :
    SecpCert12.prefXor12 (2 ^ y - 1) A < 2 ^ y ∧
    ∀ v < y, bitZ2 (SecpCert12.prefXor12 (2 ^ y - 1) A) v = ∑ w ∈ Finset.range v, bitZ2 A w := by
  unfold SecpCert12.prefXor12
  set p0 := Nat.land (Nat.shiftLeft A 1) (2 ^ y - 1)
  have hp0_lt : p0 < 2 ^ y := by
    refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
    rw [bitZ2_land, bitZ2_two_pow_sub_one]
    have : ¬ b < y := Nat.not_lt_of_ge hb
    simp [this]
  obtain ⟨hlt, hbit⟩ := prefXorLoop_spec hy 12 1 p0 hp0_lt
  refine ⟨hlt, fun v hv => ?_⟩
  rw [hbit v hv]
  have h4096 : 2 ^ 12 = 4096 := by norm_num
  rw [h4096]
  have hsum : (∑ d ∈ Finset.range 4096, if d * 1 ≤ v then bitZ2 p0 (v - d * 1) else 0) =
      ∑ d ∈ Finset.range v, bitZ2 A (v - 1 - d) := by
    have hfilt : (∑ d ∈ Finset.range 4096, if d * 1 ≤ v then bitZ2 p0 (v - d * 1) else 0) =
        ∑ d ∈ Finset.range (v + 1), bitZ2 p0 (v - d) := by
      rw [← Finset.sum_filter]
      have hset : (Finset.range 4096).filter (fun d => d * 1 ≤ v) = Finset.range (v + 1) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_range, mul_one]; omega
      rw [hset]
      refine Finset.sum_congr rfl fun d _ => by simp
    rw [hfilt, Finset.sum_range_succ]
    have hlast : bitZ2 p0 (v - v) = 0 := by
      rw [Nat.sub_self]; dsimp only [p0]; rw [bitZ2_land, bitZ2_shiftLeft]; simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_range] at hd
    have hltv : v - d < y := by omega
    have h1le : 1 ≤ v - d := by omega
    dsimp only [p0]
    rw [bitZ2_land, bitZ2_two_pow_sub_one, bitZ2_shiftLeft]
    simp [hltv, h1le, Nat.sub_sub, add_comm]
  rw [hsum]
  refine Finset.sum_bij (fun d _ => v - 1 - d) ?_ ?_ ?_ ?_
  · intro d hd; simp only [Finset.mem_range] at hd ⊢; omega
  · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_range] at hd₁ hd₂; omega
  · intro w hw; simp only [Finset.mem_range] at hw
    exact ⟨v - 1 - w, by simp; omega, by omega⟩
  · intro _ _; rfl

lemma suffXorLoop_spec :
    ∀ (steps : ℕ) (sh p : ℕ) (v : ℕ),
      bitZ2 (SecpCert12.suffXorLoop steps sh p) v =
        ∑ d ∈ Finset.range (2 ^ steps), bitZ2 p (v + d * sh)
  | 0, _, p, v => by simp [SecpCert12.suffXorLoop]
  | steps + 1, sh, p, v => by
      unfold SecpCert12.suffXorLoop
      rw [suffXorLoop_spec steps (Nat.shiftLeft sh 1) (Nat.xor p (Nat.shiftRight p sh)) v]
      have hsh2 : Nat.shiftLeft sh 1 = 2 * sh := by rw [shiftLeft_eq']; ring
      rw [hsh2]
      have hpow : 2 ^ (steps + 1) = 2 * 2 ^ steps := by rw [pow_succ]; ring
      rw [hpow, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * 2 ^ steps)) (fun d => d % 2 = 0)]
      have hE : (∑ d ∈ (Finset.range (2 * 2 ^ steps)).filter (fun d => d % 2 = 0), bitZ2 p (v + d * sh)) =
          ∑ d ∈ Finset.range (2 ^ steps), bitZ2 p (v + d * (2 * sh)) := by
        refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
        · intro d hd; simp only [Finset.mem_range] at hd
          exact ⟨2 * d, by simp; omega, by omega⟩
        · intro d hd; simp only [Finset.mem_filter] at hd
          have : d * sh = (d / 2) * (2 * sh) := by
            have hd2 : d = 2 * (d / 2) := by omega
            conv_lhs => rw [hd2]
            ring
          rw [this]
      have hO : (∑ d ∈ (Finset.range (2 * 2 ^ steps)).filter (fun d => ¬ d % 2 = 0), bitZ2 p (v + d * sh)) =
          ∑ d ∈ Finset.range (2 ^ steps), bitZ2 p (v + d * (2 * sh) + sh) := by
        refine Finset.sum_bij (fun d _ => d / 2) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd ⊢; omega
        · intro d₁ hd₁ d₂ hd₂ h; simp only [Finset.mem_filter] at hd₁ hd₂; omega
        · intro d hd; simp only [Finset.mem_range] at hd
          exact ⟨2 * d + 1, by simp; omega, by omega⟩
        · intro d hd; simp only [Finset.mem_filter] at hd
          have : d * sh = (d / 2) * (2 * sh) + sh := by
            have hd1 : d = 2 * (d / 2) + 1 := by omega
            conv_lhs => rw [hd1]
            ring
          rw [this, add_assoc]
      rw [hE, hO, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [bitZ2_xor, bitZ2_shiftRight]

lemma suffXorNo0_buildA_spec {steps fuel y p k : ℕ} (hy : 0 < y) (hyS : y ≤ 2 ^ steps)
    (hk : k < 2 ^ fuel) :
    let mask := 2 ^ y - 1
    let Arev := SecpCert12.buildA fuel y mask (p % y) k
    let raw := SecpCert12.suffXorLoop steps 1 (Nat.shiftRight Arev 1)
    let P0 := cond (Nat.beq (Nat.land Arev 1) 1) (Nat.xor raw mask) raw
    let Pc := Nat.land P0 (Nat.xor mask 1)
    Pc < 2 ^ y ∧ bitZ2 Pc 0 = 0 ∧
    ∀ r < y, bitZ2 Pc ((y - r) % y) =
      ∑ j ∈ Finset.range k, if (j * ((y - p % y) % y)) % y < r then (1 : ZMod 2) else 0 := by
  intro mask Arev raw P0 Pc
  obtain ⟨hA_lt, hA_bit⟩ := buildA_spec fuel y (p % y) k hy (Nat.mod_lt p hy) hk
  have hPc_lt : Pc < 2 ^ y := by
    refine nat_lt_two_pow_of_bitZ2 fun b hb => ?_
    rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
    have hnot : ¬ b < y := Nat.not_lt_of_ge hb
    have h1 : bitZ2 1 b = 0 := by
      have : 1 < 2 ^ b := by
        have : 1 ≤ b := by omega
        calc 1 < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) this
      exact bitZ2_eq_zero_of_lt this
    simp [hnot, h1]
  have hPc_0 : bitZ2 Pc 0 = 0 := by
    rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
    have h1 : bitZ2 1 0 = 1 := by decide
    simp [hy, h1]
  refine ⟨hPc_lt, hPc_0, fun r hr => ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp [Nat.mod_self, hPc_0]
  · have hv_eq : (y - r) % y = y - r := Nat.mod_eq_of_lt (by omega)
    set v := y - r
    have hv_pos : 0 < v := by omega
    have hv_lt : v < y := by omega
    rw [hv_eq]
    have hmask_v : bitZ2 (Nat.xor mask 1) v = 1 := by
      rw [bitZ2_xor, bitZ2_two_pow_sub_one]
      have h1 : bitZ2 1 v = 0 := by
        have : 1 < 2 ^ v := by
          calc 1 < 2 ^ 1 := by norm_num
            _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv_pos
        exact bitZ2_eq_zero_of_lt this
      simp [hv_lt, h1]
    have hbit_P0 : bitZ2 P0 v = bitZ2 raw v + bitZ2 Arev 0 := by
      dsimp only [P0]
      have hland1 : Nat.land Arev 1 = Arev % 2 := land_one_is_mod Arev
      rcases Nat.mod_two_eq_zero_or_one Arev with h0 | h1
      · have hb : Nat.beq (Nat.land Arev 1) 1 = false := by rw [hland1, h0]; rfl
        have ha0 : bitZ2 Arev 0 = 0 := by
          rw [bitZ2_eq_div]; simp [ZMod.natCast_eq_zero_iff, Nat.dvd_of_mod_eq_zero h0]
        simp only [hb, Bool.cond_false, ha0, add_zero]
      · have hb : Nat.beq (Nat.land Arev 1) 1 = true := by rw [hland1, h1]; rfl
        have ha0 : bitZ2 Arev 0 = 1 := by
          rw [bitZ2_eq_div, pow_zero, Nat.div_one, ← ZMod.natCast_mod, h1]; rfl
        simp only [hb, Bool.cond_true, bitZ2_xor, mask, bitZ2_two_pow_sub_one, hv_lt, ↓reduceIte, ha0]
    rw [bitZ2_land, hmask_v, mul_one, hbit_P0]
    have hraw : bitZ2 raw v = ∑ w ∈ Finset.Ioo v y, bitZ2 Arev w := by
      dsimp only [raw]
      rw [suffXorLoop_spec]
      have hsum : (∑ d ∈ Finset.range (2 ^ steps), bitZ2 (Nat.shiftRight Arev 1) (v + d * 1)) =
          ∑ d ∈ Finset.range (y - 1 - v), bitZ2 Arev (v + 1 + d) := by
        have hsub : y - 1 - v ≤ 2 ^ steps := by omega
        have hsplit : Finset.range (2 ^ steps) =
            Finset.range (y - 1 - v) ∪ Finset.Ico (y - 1 - v) (2 ^ steps) := by
          ext d; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (y - 1 - v)) (Finset.Ico (y - 1 - v) (2 ^ steps)) := by
          rw [Finset.disjoint_left]; intro d h1 h2; simp at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ d ∈ Finset.Ico (y - 1 - v) (2 ^ steps),
            bitZ2 (Nat.shiftRight Arev 1) (v + d * 1) = 0 := by
          refine Finset.sum_eq_zero fun d hd => ?_
          simp only [Finset.mem_Ico] at hd
          rw [bitZ2_shiftRight]
          exact bitZ2_eq_zero_of_lt (lt_of_lt_of_le hA_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun d _ => by rw [bitZ2_shiftRight]; congr 1; omega
      rw [hsum]
      refine Finset.sum_bij (fun d _ => v + 1 + d) ?_ ?_ ?_ ?_
      · intro d hd; simp only [Finset.mem_range, Finset.mem_Ioo] at hd ⊢; omega
      · intro d₁ _ d₂ _ h; omega
      · intro w hw; simp only [Finset.mem_Ioo, Finset.mem_range] at hw ⊢
        exact ⟨w - v - 1, by omega, by omega⟩
      · intro _ _; rfl
    rw [hraw, hA_bit 0 hy]
    have hsum_A : ∑ w ∈ Finset.Ioo v y, bitZ2 Arev w =
        ∑ j ∈ Finset.range k, ∑ w ∈ Finset.Ioo v y,
          if (j * (p % y)) % y = w then (1 : ZMod 2) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => by
        simp only [Finset.mem_Ioo] at hw
        exact hA_bit w hw.2
    rw [hsum_A, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    set wj := (j * (p % y)) % y
    set vj := (j * ((y - p % y) % y)) % y
    have hwj_lt : wj < y := Nat.mod_lt _ hy
    have hvj_lt : vj < y := Nat.mod_lt _ hy
    have hsum_mod : (vj + wj) % y = 0 := by
      dsimp only [vj, wj]
      rw [← Nat.add_mod, ← mul_add]
      have hc : (y - p % y) % y + p % y = y ∨ (y - p % y) % y + p % y = 0 := by
        by_cases h0 : p % y = 0
        · right; simp [h0]
        · left
          have hmod_lt : p % y < y := Nat.mod_lt p hy
          have hlt : y - p % y < y := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
      rcases hc with hc | hc <;> simp [hc]
    have hIoo_val : (∑ w ∈ Finset.Ioo v y, if wj = w then (1 : ZMod 2) else 0) =
        if v < wj then 1 else 0 := by
      by_cases hlt : v < wj
      · simp only [hlt, ↓reduceIte]
        rw [Finset.sum_eq_single wj]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_Ioo.mpr ⟨hlt, hwj_lt⟩) hnot
      · simp only [hlt, ↓reduceIte]
        refine Finset.sum_eq_zero fun w hw => ?_
        simp only [Finset.mem_Ioo] at hw
        have hne : wj ≠ w := by omega
        simp [hne]
    rw [hIoo_val]
    by_cases hvj0 : vj = 0
    · have hwj0 : wj = 0 := by
        rw [hvj0, zero_add, Nat.mod_eq_of_lt hwj_lt] at hsum_mod; exact hsum_mod
      have hnot : ¬ v < 0 := Nat.not_lt_zero v
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      simp [hvj0, hwj0, hnot, hrpos]
    · have hwj_eq : wj = y - vj := by
        have hle : vj + wj < 2 * y := by omega
        have hpos : 0 < vj + wj := by omega
        have hdvd : y ∣ vj + wj := Nat.dvd_of_mod_eq_zero hsum_mod
        obtain ⟨m, hm⟩ := hdvd
        have hm1 : m = 1 := by
          have : 0 < m := by nlinarith
          have : m < 2 := by nlinarith
          omega
        rw [hm1, mul_one] at hm
        omega
      have hwj_ne0 : wj ≠ 0 := by omega
      have hiff : v < wj ↔ vj < r := by omega
      simp [hwj_ne0, hiff]

lemma oddMaskRev_spec {u : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u) :
    SecpCert12.oddMaskRev u < 2 ^ u ∧
    bitZ2 (SecpCert12.oddMaskRev u) 0 = 0 ∧
    ∀ r < u, bitZ2 (SecpCert12.oddMaskRev u) ((u - r) % u) = ((r : ℕ) : ZMod 2) := by
  have hform : ∀ m : ℕ,
      let u := 2 * m + 3
      SecpCert12.oddMaskRev u < 2 ^ u ∧
      ∀ k : ℕ, bitZ2 (SecpCert12.oddMaskRev u) k = if 0 < k ∧ k < u ∧ k % 2 = 0 then 1 else 0 := by
    intro m
    induction m with
    | zero =>
        have hval : SecpCert12.oddMaskRev 3 = 4 := by decide
        refine ⟨by rw [hval]; norm_num, fun k => ?_⟩
        rw [hval]
        match k with
        | 0 => decide
        | 1 => decide
        | 2 => decide
        | k' + 3 =>
            have hlt : 4 < 2 ^ (k' + 3) := by
              calc 4 < 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (k' + 3) := Nat.pow_le_pow_right (by omega) (by omega)
            simp [bitZ2_eq_zero_of_lt hlt]
    | succ m ih =>
        obtain ⟨ih_lt, ih_bit⟩ := ih
        have hstep : SecpCert12.oddMaskRev (2 * (m + 1) + 3) =
            SecpCert12.oddMaskRev (2 * m + 3) + 2 ^ (2 * m + 4) := by
          unfold SecpCert12.oddMaskRev
          simp only [shiftLeft_eq', one_mul]
          have hpow1 : 2 ^ (2 * (m + 1) + 3) = 4 * 2 ^ (2 * m + 3) := by
            have : 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by omega
            rw [this, pow_add]; ring
          have hdvd : 3 ∣ (2 ^ (2 * m + 3) - 2) := by
            have hmod : 2 ^ (2 * m + 3) % 3 = 2 := by
              clear ih_lt ih_bit hpow1
              induction m with
              | zero => norm_num
              | succ k ihk =>
                  have : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
                  rw [this, pow_add, Nat.mul_mod, ihk]; norm_num
            omega
          obtain ⟨q, hq⟩ := hdvd
          have hpow_ge : 2 ≤ 2 ^ (2 * m + 3) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (2 * m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ (2 * (m + 1) + 3) - 2 = 3 * (q + 2 ^ (2 * m + 3)) := by
            rw [hpow1]
            have : 4 * 2 ^ (2 * m + 3) - 2 = (2 ^ (2 * m + 3) - 2) + 3 * 2 ^ (2 * m + 3) := by omega
            rw [this, hq]; ring
          rw [nat_sub_eq, nat_sub_eq, nat_div_eq, nat_div_eq, hq, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
          have : 2 ^ (2 * m + 4) = 2 ^ (2 * m + 3) * 2 := by rw [pow_succ]
          rw [this]; ring
        have hlt_new : SecpCert12.oddMaskRev (2 * (m + 1) + 3) < 2 ^ (2 * (m + 1) + 3) := by
          rw [hstep]
          have h1 : 2 ^ (2 * m + 3) ≤ 2 ^ (2 * m + 4) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : 2 ^ (2 * (m + 1) + 3) = 2 ^ (2 * m + 4) + 2 ^ (2 * m + 4) := by
            have : 2 * (m + 1) + 3 = (2 * m + 4) + 1 := by omega
            rw [this, pow_succ]; ring
          omega
        refine ⟨hlt_new, fun k => ?_⟩
        rw [hstep]
        have hdisj : Nat.land (SecpCert12.oddMaskRev (2 * m + 3)) (2 ^ (2 * m + 4)) = 0 := by
          apply Nat.eq_of_testBit_eq; intro b
          rw [testBit_land, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hb : 2 * m + 4 = b
          · subst hb
            have hlt : SecpCert12.oddMaskRev (2 * m + 3) < 2 ^ (2 * m + 4) :=
              lt_of_lt_of_le ih_lt (Nat.pow_le_pow_right (by omega) (by omega))
            simp [Nat.testBit_lt_two_pow hlt]
          · simp [hb]
        rw [add_eq_lor_of_land_zero hdisj]
        have hlor : bitZ2 (Nat.lor (SecpCert12.oddMaskRev (2 * m + 3)) (2 ^ (2 * m + 4))) k =
            bitZ2 (SecpCert12.oddMaskRev (2 * m + 3)) k + bitZ2 (2 ^ (2 * m + 4)) k := by
          refine bitZ2_lor_of_testBit_disjoint ?_
          by_cases hk : 2 * m + 4 = k
          · left; subst hk
            exact Nat.testBit_lt_two_pow (lt_of_lt_of_le ih_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          · right; rw [Nat.testBit_two_pow]; simp [hk]
        rw [hlor, ih_bit k]
        have hpow_tb : bitZ2 (2 ^ (2 * m + 4)) k = if k = 2 * m + 4 then 1 else 0 := by
          have := bitZ2_one_shiftLeft (2 * m + 4) k
          rw [shiftLeft_eq', one_mul] at this
          exact this
        rw [hpow_tb]
        by_cases hk : k = 2 * m + 4
        · subst hk; simp; omega
        · simp only [hk, ↓reduceIte, add_zero]
          have hiff : (0 < k ∧ k < 2 * m + 3 ∧ k % 2 = 0) ↔ (0 < k ∧ k < 2 * (m + 1) + 3 ∧ k % 2 = 0) := by omega
          simp [hiff]
  obtain ⟨hlt, hbit⟩ := hform ((u - 3) / 2)
  have hu_eq : 2 * ((u - 3) / 2) + 3 = u := by omega
  rw [hu_eq] at hlt hbit
  refine ⟨hlt, by rw [hbit 0]; simp, fun r hr => ?_⟩
  rw [hbit ((u - r) % u)]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · have hmod : (u - r) % u = u - r := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hpos : 0 < u - r := by omega
    have hlt' : u - r < u := by omega
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · have hne : ¬ (u - r) % 2 = 0 := by omega
      simp only [hpos, hlt', hne, and_false, ↓reduceIte]
      symm; rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
    · have hev : (u - r) % 2 = 0 := by omega
      simp only [hpos, hlt', hev, and_self, ↓reduceIte]
      rw [← ZMod.natCast_mod, h1]; rfl

/-! ### 2.6 Equivalence of Forced 2-Level `evalOddD12` with Plain `evalOddDLoop` & Exact Soundness -/

/-- Unforced step-by-step reference loop for `SecpCert12.evalOddD1`. -/
def evalOddDLoop (u mask inv2 Z Dinit lenOdd : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, ans => ans
  | i + 1, hm, D, zPrev, ans =>
      let r := SecpCert12.evalOddD1 u mask inv2 Z Dinit lenOdd (i + 1) hm D zPrev ans
      evalOddDLoop u mask inv2 Z Dinit lenOdd i r.1 r.2.1 r.2.2.1 r.2.2.2

/-- Plain 4-tuple accumulator running `cnt` steps of `evalOddD1` starting from `iPos`. -/
private def evalOddDStepN (u mask inv2 Z Dinit lenOdd : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, _, hm, D, zPrev, ans => (hm, D, zPrev, ans)
  | cnt + 1, iPos, hm, D, zPrev, ans =>
      let r := SecpCert12.evalOddD1 u mask inv2 Z Dinit lenOdd iPos hm D zPrev ans
      evalOddDStepN u mask inv2 Z Dinit lenOdd cnt (iPos - 1) r.1 r.2.1 r.2.2.1 r.2.2.2

private lemma evalOddDChunk_eq_stepN (u mask inv2 Z Dinit lenOdd : ℕ) :
    ∀ cnt iPos hm D zPrev ans,
      SecpCert12.evalOddDChunk u mask inv2 Z Dinit lenOdd cnt iPos hm D zPrev ans =
        evalOddDStepN u mask inv2 Z Dinit lenOdd cnt iPos hm D zPrev ans
  | 0, _, _, _, _, _ => rfl
  | cnt + 1, iPos, hm, D, zPrev, ans => by
      unfold SecpCert12.evalOddDChunk evalOddDStepN
      simp only [SecpCert12.seqNat_eq]
      exact evalOddDChunk_eq_stepN u mask inv2 Z Dinit lenOdd cnt (iPos - 1) _ _ _ _

private lemma evalOddDStepN_add (u mask inv2 Z Dinit lenOdd : ℕ) :
    ∀ a b iPos hm D zPrev ans,
      evalOddDStepN u mask inv2 Z Dinit lenOdd (a + b) iPos hm D zPrev ans =
        let r := evalOddDStepN u mask inv2 Z Dinit lenOdd a iPos hm D zPrev ans
        evalOddDStepN u mask inv2 Z Dinit lenOdd b (iPos - a) r.1 r.2.1 r.2.2.1 r.2.2.2
  | 0, b, iPos, hm, D, zPrev, ans => by simp [evalOddDStepN]
  | a + 1, b, iPos, hm, D, zPrev, ans => by
      have hsucc : (a + 1) + b = (a + b) + 1 := by omega
      rw [hsucc]
      simp only [evalOddDStepN]
      rw [evalOddDStepN_add u mask inv2 Z Dinit lenOdd a b (iPos - 1) _ _ _ _]
      have hi : iPos - 1 - a = iPos - (a + 1) := by omega
      rw [hi]

private lemma evalOddDStepN_snd3_eq_loop (u mask inv2 Z Dinit lenOdd : ℕ) :
    ∀ n hm D zPrev ans,
      (evalOddDStepN u mask inv2 Z Dinit lenOdd n n hm D zPrev ans).2.2.2 =
        evalOddDLoop u mask inv2 Z Dinit lenOdd n hm D zPrev ans
  | 0, _, _, _, _ => rfl
  | n + 1, hm, D, zPrev, ans => by
      unfold evalOddDStepN evalOddDLoop
      dsimp only
      rw [Nat.add_sub_cancel]
      exact evalOddDStepN_snd3_eq_loop u mask inv2 Z Dinit lenOdd n _ _ _ _

private lemma evalOddDOuter_eq_loop (u mask inv2 Z Dinit lenOdd : ℕ) :
    ∀ blocks hm D zPrev ans,
      SecpCert12.evalOddDOuter u mask inv2 Z Dinit lenOdd blocks (16 * blocks) hm D zPrev ans =
        evalOddDLoop u mask inv2 Z Dinit lenOdd (16 * blocks) hm D zPrev ans
  | 0, hm, D, zPrev, ans => rfl
  | blocks + 1, hm, D, zPrev, ans => by
      unfold SecpCert12.evalOddDOuter
      dsimp only
      simp only [SecpCert12.seqNat_eq]
      have hsub : Nat.sub (16 * (blocks + 1)) 16 = 16 * blocks := by change 16 * (blocks + 1) - 16 = 16 * blocks; omega
      rw [hsub, evalOddDChunk_eq_stepN, evalOddDOuter_eq_loop u mask inv2 Z Dinit lenOdd blocks]
      rw [← evalOddDStepN_snd3_eq_loop, ← evalOddDStepN_snd3_eq_loop]
      have hadd : 16 * (blocks + 1) = 16 + 16 * blocks := by omega
      rw [hadd, evalOddDStepN_add]
      dsimp only
      have hsub2 : 16 + 16 * blocks - 16 = 16 * blocks := by omega
      rw [hsub2]

lemma evalOddD12_eq_loop (u Z Dinit nBits lenOdd : ℕ) (hu : u ≠ 1) :
    SecpCert12.evalOddD12 u Z Dinit nBits lenOdd =
      evalOddDLoop u (2 ^ u - 1) ((u + 1) / 2) Z Dinit lenOdd (nBits - 1)
        (2 ^ (nBits - 1) % u) Dinit 0 0 := by
  unfold SecpCert12.evalOddD12
  rw [nat_beq_false hu, Bool.cond_false]
  dsimp only
  have hmask : Nat.sub (Nat.shiftLeft 1 u) 1 = 2 ^ u - 1 := by rw [shiftLeft_eq', one_mul]; rfl
  have hinv : Nat.shiftRight (Nat.add u 1) 1 = (u + 1) / 2 := by rw [shiftRight_eq']; rfl
  have hhm : Nat.mod (Nat.shiftLeft 1 (Nat.sub nBits 1)) u = 2 ^ (nBits - 1) % u := by
    rw [shiftLeft_eq', one_mul]; rfl
  rw [hmask, hinv, hhm]
  set steps := nBits - 1
  have hdiv : steps - steps % 16 = 16 * (steps / 16) := by
    have := Nat.div_add_mod steps 16; omega
  have hsum : steps = steps % 16 + 16 * (steps / 16) := by
    have := Nat.div_add_mod steps 16; omega
  change SecpCert12.evalOddDOuter u (2 ^ u - 1) ((u + 1) / 2) Z Dinit lenOdd
    (steps / 16) (steps - steps % 16) _ _ _ _ = _
  rw [hdiv, evalOddDOuter_eq_loop, ← evalOddDStepN_snd3_eq_loop, evalOddDChunk_eq_stepN,
      ← evalOddDStepN_snd3_eq_loop]
  conv_rhs => rw [hsum]
  rw [evalOddDStepN_add]
  dsimp only
  have hsub2 : steps % 16 + 16 * (steps / 16) - steps % 16 = 16 * (steps / 16) := by omega
  rw [hsub2, ← hsum]; rfl

/-- Core invariant of the zero-parity top-down `D`-vector recurrence (`evalOddDLoop`). -/
theorem evalOddDLoop_spec {u Z Dinit lenOdd : ℕ} (hu_odd : u % 2 = 1) (hu3 : 3 ≤ u)
    (hD_lt : Dinit < 2 ^ u) (hD_0 : bitZ2 Dinit 0 = 0) (hLen : lenOdd ≤ 1) :
    let mask := 2 ^ u - 1
    let inv2 := (u + 1) / 2
    ∀ (i hm D zPrev ans : ℕ),
      hm = 2 ^ i % u →
      D < 2 ^ u →
      (∀ k < u, bitZ2 D k = ∑ t ∈ Finset.range (zPrev + 1), bitZ2 Dinit ((k + u - (t * 2 ^ (i + 1)) % u) % u)) →
      zPrev = Z / 2 ^ (i + 1) →
      (∀ b, b ≤ i → bitZ2 ans b = 0) →
      ∀ b, (b ≤ i →
        bitZ2 (evalOddDLoop u mask inv2 Z Dinit lenOdd i hm D zPrev ans) b =
          if b = 0 then 0
          else ((lenOdd : ℕ) : ZMod 2) * ((Z / 2 ^ b : ℕ) : ZMod 2) +
            ∑ t ∈ Finset.Icc 1 (Z / 2 ^ b), bitZ2 Dinit ((u - (t * 2 ^ b) % u) % u)) ∧
        (i < b → bitZ2 (evalOddDLoop u mask inv2 Z Dinit lenOdd i hm D zPrev ans) b = bitZ2 ans b) := by
  intro mask inv2 i
  have hu : 0 < u := by omega
  have hinv2 : (2 * inv2) % u = 1 := by
    have : 2 * inv2 = u + 1 := by dsimp [inv2]; omega
    rw [this, show u + 1 = 1 + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  induction i with
  | zero =>
      intro hm D zPrev ans _ _ _ _ hans0 b
      unfold evalOddDLoop
      refine ⟨fun hb => ?_, fun _ => rfl⟩
      have hb0 : b = 0 := by omega
      subst hb0
      simp [hans0 0 (le_refl 0)]
  | succ i ih =>
      intro hm D zPrev ans hhm hD_cur hD_spec hzPrev hans0
      unfold evalOddDLoop SecpCert12.evalOddD1
      dsimp only
      set iPos := i + 1
      have hiPos : iPos = i + 1 := rfl
      have hhm_lt : hm < u := by rw [hhm]; exact Nat.mod_lt _ hu
      have hhm_next : Nat.mod (Nat.mul hm inv2) u = 2 ^ i % u := by
        have h1 : (hm * inv2) % u = (2 ^ (i + 1) * inv2) % u := by
          rw [hhm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h2 : 2 ^ (i + 1) * inv2 = 2 ^ i * (2 * inv2) := by rw [pow_succ]; ring
        change (hm * inv2) % u = 2 ^ i % u
        rw [h1, h2, Nat.mul_mod, hinv2, mul_one, Nat.mod_mod]
      have hd_eq : Nat.land (Nat.shiftRight Z iPos) 1 = (Z / 2 ^ (i + 1)) % 2 := by
        rw [land_one_is_mod, shiftRight_eq']
      have hZ_split : Z / 2 ^ (i + 1) = 2 * zPrev + (Z / 2 ^ (i + 1)) % 2 := by
        have hdiv : Z / 2 ^ (i + 2) = (Z / 2 ^ (i + 1)) / 2 := by
          rw [Nat.div_div_eq_div_mul, ← pow_succ]
        rw [hzPrev, show i + 1 + 1 = i + 2 by omega, hdiv]
        have := Nat.div_add_mod (Z / 2 ^ (i + 1)) 2
        omega
      have hstep_full : ∀ k < u,
          bitZ2 (Nat.xor D (SecpCert12.rotMod u mask D hm)) k =
            ∑ t ∈ Finset.range (2 * zPrev + 2), bitZ2 Dinit ((k + u - (t * 2 ^ (i + 1)) % u) % u) := by
        intro k hk
        rw [bitZ2_xor, hD_spec k hk, bitZ2_rotMod hD_cur hhm_lt hk, hD_spec _ (Nat.mod_lt _ hu)]
        have h2 : 2 * zPrev + 2 = 2 * (zPrev + 1) := by ring
        rw [h2, ← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * (zPrev + 1))) (fun t => t % 2 = 0)]
        congr 1
        · refine Finset.sum_bij (fun t _ => 2 * t) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
          · intro t₁ _ t₂ _ h; omega
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
            exact ⟨t / 2, by omega, by omega⟩
          · intro t _
            have hmul : t * 2 ^ (i + 1 + 1) = (2 * t) * 2 ^ (i + 1) := by rw [pow_succ]; ring
            rw [hmul]
        · refine Finset.sum_bij (fun t _ => 2 * t + 1) ?_ ?_ ?_ ?_
          · intro t ht; simp only [Finset.mem_range, Finset.mem_filter] at ht ⊢; omega
          · intro t₁ _ t₂ _ h; omega
          · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
            exact ⟨t / 2, by omega, by omega⟩
          · intro t _
            congr 1
            have hmul : (2 * t + 1) * 2 ^ (i + 1) = t * 2 ^ (i + 1 + 1) + 2 ^ (i + 1) := by
              rw [pow_succ]; ring
            rw [hmul]
            set A := (t * 2 ^ (i + 1 + 1)) % u
            set B := 2 ^ (i + 1) % u
            have hA : A < u := Nat.mod_lt _ hu
            have hB : B < u := Nat.mod_lt _ hu
            have hAB : (t * 2 ^ (i + 1 + 1) + 2 ^ (i + 1)) % u = (A + B) % u := Nat.add_mod _ _ u
            rw [hAB, hhm]
            have hmod_sub : ∀ x y' : ℕ, x < u → y' < u →
                ((k + u - x) % u + u - y') % u = (k + u - (x + y') % u) % u := by
              intro x y' hx hy'
              by_cases hkx : x ≤ k
              · have h1 : (k + u - x) % u = k - x := by
                  rw [show k + u - x = (k - x) + u by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                by_cases hxy : x + y' < u
                · rw [Nat.mod_eq_of_lt hxy]
                  by_cases hkxy : x + y' ≤ k
                  · rw [show k - x + u - y' = (k - (x + y')) + u by omega,
                        show k + u - (x + y') = (k - (x + y')) + u by omega]
                  · rw [show k - x + u - y' = k + u - (x + y') by omega]
                · have hxy_mod : (x + y') % u = x + y' - u := by
                    have hrew : x + y' = (x + y' - u) + u := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hxy_mod]
                  rw [show k + u - (x + y' - u) = (k - x + u - y') + u by omega, Nat.add_mod_right]
              · have h1 : (k + u - x) % u = k + u - x := Nat.mod_eq_of_lt (by omega)
                rw [h1]
                by_cases hxy : x + y' < u
                · rw [Nat.mod_eq_of_lt hxy]
                  rw [show k + u - x + u - y' = (k + u - (x + y')) + u by omega, Nat.add_mod_right]
                · have hxy_mod : (x + y') % u = x + y' - u := by
                    have hrew : x + y' = (x + y' - u) + u := by omega
                    conv_lhs => rw [hrew]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [hxy_mod]
                  by_cases hle2 : x + y' - u ≤ k
                  · rw [show k + u - x + u - y' = (k - (x + y' - u)) + u by omega,
                        show k + u - (x + y' - u) = (k - (x + y' - u)) + u by omega]
                  · rw [show k + u - x + u - y' = k + u - (x + y' - u) by omega]
            rw [add_comm A B]
            exact hmod_sub B A hB hA
      have hrot_lt : SecpCert12.rotMod u mask D hm < 2 ^ u := rotMod_lt hu hD_cur hhm_lt
      rcases Nat.mod_two_eq_zero_or_one (Z / 2 ^ (i + 1)) with hd0 | hd1
      · have hbd : Nat.beq (Nat.land (Nat.shiftRight Z iPos) 1) 1 = false := by rw [hd_eq, hd0]; rfl
        simp only [hbd, Bool.cond_false]
        have hZ_even : Z / 2 ^ (i + 1) = 2 * zPrev := by omega
        by_cases hz0 : zPrev = 0
        · have hbz : Nat.beq zPrev 0 = true := by rw [hz0]; rfl
          simp only [hbz, Bool.cond_true]
          have hZ0 : Z / 2 ^ (i + 1) = 0 := by omega
          have hD0_nat : Nat.land Dinit 1 = 0 := by
            rw [land_one_is_mod]
            have h0 : ((Dinit : ℕ) : ZMod 2) = 0 := by rw [natCast_z2_eq_bit0, hD_0]
            have hd2 : 2 ∣ Dinit := (ZMod.natCast_eq_zero_iff Dinit 2).mp h0
            exact Nat.mod_eq_zero_of_dvd hd2
          have hans_eq : Nat.lor ans (Nat.shiftLeft (Nat.land Dinit 1) iPos) = ans := by
            rw [hD0_nat]; simp
          rw [hans_eq]
          have hih := ih (Nat.mod (Nat.mul hm inv2) u) Dinit 0 ans hhm_next hD_lt
            (fun k hk => by simp [Nat.mod_eq_of_lt hk]) hZ0.symm (fun b hb => hans0 b (by omega))
          intro b
          constructor
          · intro hb
            by_cases hbi : b ≤ i
            · exact (hih b).1 hbi
            · have hbe : b = i + 1 := by omega
              subst hbe
              rw [(hih (i + 1)).2 (by omega), hans0 (i + 1) (le_refl _), hZ0]
              simp
          · intro hb; exact (hih b).2 (by omega)
        · have hbz : Nat.beq zPrev 0 = false := nat_beq_false hz0
          simp only [hbz, Bool.cond_false]
          set ex := Nat.mod (Nat.mul (Nat.add (Nat.shiftLeft zPrev 1) 1) hm) u
          have hex_lt : ex < u := Nat.mod_lt _ hu
          have hex_eq : ex = ((2 * zPrev + 1) * 2 ^ (i + 1)) % u := by
            dsimp only [ex]
            rw [nat_mod_eq, nat_mul_eq, nat_add_eq, shiftLeft_eq', pow_one, mul_comm zPrev 2,
                hhm, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          set Dnew := Nat.xor (Nat.xor D (SecpCert12.rotMod u mask D hm)) (SecpCert12.rotMod u mask Dinit ex)
          have hDnew_lt : Dnew < 2 ^ u := by
            refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
            rw [bitZ2_xor, bitZ2_xor,
                bitZ2_eq_zero_of_lt (lt_of_lt_of_le hD_cur (Nat.pow_le_pow_right (by omega) hk)),
                bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (Nat.pow_le_pow_right (by omega) hk)),
                bitZ2_eq_zero_of_lt (lt_of_lt_of_le (rotMod_lt hu hD_lt hex_lt) (Nat.pow_le_pow_right (by omega) hk))]
            simp
          have hDnew_spec : ∀ k < u, bitZ2 Dnew k =
              ∑ t ∈ Finset.range (2 * zPrev + 1), bitZ2 Dinit ((k + u - (t * 2 ^ (i + 1)) % u) % u) := by
            intro k hk
            rw [bitZ2_xor, hstep_full k hk, bitZ2_rotMod hD_lt hex_lt hk, hex_eq,
                show 2 * zPrev + 2 = (2 * zPrev + 1) + 1 by omega, Finset.sum_range_succ,
                add_assoc, z2_add_self, add_zero]
          set zNew := Nat.shiftLeft zPrev 1
          have hzNew : zNew = Z / 2 ^ (i + 1) := by dsimp only [zNew]; rw [shiftLeft_eq', hZ_even]; ring
          set bitI := Nat.land Dnew 1
          set ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
          have hbitI_lt2 : bitI < 2 := by
            dsimp only [bitI]; rw [land_one_is_mod]; exact Nat.mod_lt _ (by omega)
          have hans'_bit : ∀ b, bitZ2 ans' b = if b = i + 1 then bitZ2 Dnew 0 else bitZ2 ans b := by
            intro b
            have hdisj : ans.testBit b = false ∨ (Nat.shiftLeft bitI iPos).testBit b = false := by
              by_cases hbi : b = i + 1
              · left
                have := hans0 b (by omega)
                rw [bitZ2_eq_boolToZ2_testBit] at this
                cases h : ans.testBit b
                · rfl
                · simp [h] at this
              · right
                rw [testBit_shiftLeft']
                by_cases hge : iPos ≤ b
                · simp only [hge, decide_true, Bool.true_and]
                  have hlt_pow : bitI < 2 ^ (b - iPos) :=
                    calc bitI < 2 ^ 1 := hbitI_lt2
                      _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
                  exact Nat.testBit_lt_two_pow hlt_pow
                · simp [hge]
            rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
            by_cases hbi : b = i + 1
            · subst hbi
              simp only [hiPos, le_refl, ↓reduceIte, Nat.sub_self, hans0 (i + 1) (le_refl _), zero_add]
              rw [bitZ2_land]
              have h1 : bitZ2 1 0 = 1 := by decide
              rw [h1, mul_one]
            · simp only [hbi, ↓reduceIte]
              by_cases hge : iPos ≤ b
              · simp only [hge, ↓reduceIte]
                have hlt : bitI < 2 ^ (b - iPos) :=
                  calc bitI < 2 ^ 1 := hbitI_lt2
                    _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
                rw [bitZ2_eq_zero_of_lt hlt, add_zero]
              · simp [hge]
          have hz2 : zNew = 2 * zPrev := by
            dsimp only [zNew]; rw [shiftLeft_eq', pow_one, mul_comm]
          have hih := ih (Nat.mod (Nat.mul hm inv2) u) Dnew zNew ans' hhm_next hDnew_lt
            (by rw [hz2]; exact hDnew_spec) hzNew
            (fun b hb => by
              rw [hans'_bit b]
              have hne : b ≠ i + 1 := by omega
              simp only [hne, ↓reduceIte]
              exact hans0 b (by omega))
          intro b
          constructor
          · intro hb
            by_cases hbi : b ≤ i
            · exact (hih b).1 hbi
            · have hbe : b = i + 1 := by omega
              subst hbe
              rw [(hih (i + 1)).2 (by omega), hans'_bit (i + 1)]
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hDnew_spec 0 hu]
              have hZ_cast : ((Z / 2 ^ (i + 1) : ℕ) : ZMod 2) = 0 := by
                rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero hd0
              rw [hZ_cast, mul_zero, zero_add, hZ_even]
              have hsplit0 : Finset.range (2 * zPrev + 1) = insert 0 (Finset.Icc 1 (2 * zPrev)) := by
                ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hsplit0, Finset.sum_insert (by simp)]
              simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, hD_0, zero_add]
          · intro hb
            rw [(hih b).2 (by omega), hans'_bit b]
            have hne : b ≠ i + 1 := by omega
            simp [hne]
      · have hbd : Nat.beq (Nat.land (Nat.shiftRight Z iPos) 1) 1 = true := by rw [hd_eq, hd1]; rfl
        simp only [hbd, Bool.cond_true]
        have hZ_odd : Z / 2 ^ (i + 1) = 2 * zPrev + 1 := by omega
        set Dnew := Nat.xor D (SecpCert12.rotMod u mask D hm)
        have hDnew_lt : Dnew < 2 ^ u := by
          refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor,
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le hD_cur (Nat.pow_le_pow_right (by omega) hk)),
              bitZ2_eq_zero_of_lt (lt_of_lt_of_le hrot_lt (Nat.pow_le_pow_right (by omega) hk)), add_zero]
        set zNew := Nat.lor (Nat.shiftLeft zPrev 1) 1
        have hzNew : zNew = 2 * zPrev + 1 := by
          have hdisj : Nat.land (Nat.shiftLeft zPrev 1) 1 = 0 := by
            rw [land_one_is_mod, shiftLeft_eq']; omega
          dsimp only [zNew]
          rw [← add_eq_lor_of_land_zero hdisj, shiftLeft_eq']; ring
        have hzNew_eq : zNew = Z / 2 ^ (i + 1) := by rw [hzNew, hZ_odd]
        set bitI := Nat.xor (Nat.land Dnew 1) lenOdd
        have hbitI_lt2 : bitI < 2 := by
          change bitI < 2 ^ 1
          refine nat_lt_two_pow_of_bitZ2 fun k hk => ?_
          rw [bitZ2_xor, bitZ2_land]
          have h1 : bitZ2 1 k = 0 := bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk))
          have h2 : bitZ2 lenOdd k = 0 := bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by omega : lenOdd < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hk))
          simp [h1, h2]
        set ans' := Nat.lor ans (Nat.shiftLeft bitI iPos)
        have hans'_bit : ∀ b, bitZ2 ans' b =
            if b = i + 1 then bitZ2 Dnew 0 + ((lenOdd : ℕ) : ZMod 2) else bitZ2 ans b := by
          intro b
          have hdisj : ans.testBit b = false ∨ (Nat.shiftLeft bitI iPos).testBit b = false := by
            by_cases hbi : b = i + 1
            · left
              have := hans0 b (by omega)
              rw [bitZ2_eq_boolToZ2_testBit] at this
              cases h : ans.testBit b
              · rfl
              · simp [h] at this
            · right
              rw [testBit_shiftLeft']
              by_cases hge : iPos ≤ b
              · simp only [hge, decide_true, Bool.true_and]
                have hlt_pow : bitI < 2 ^ (b - iPos) :=
                  calc bitI < 2 ^ 1 := hbitI_lt2
                    _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
                exact Nat.testBit_lt_two_pow hlt_pow
              · simp [hge]
          rw [bitZ2_lor_of_testBit_disjoint hdisj, bitZ2_shiftLeft]
          by_cases hbi : b = i + 1
          · subst hbi
            simp only [hiPos, le_refl, ↓reduceIte, Nat.sub_self, hans0 (i + 1) (le_refl _), zero_add]
            rw [bitZ2_xor, bitZ2_land, ← natCast_z2_eq_bit0 lenOdd]
            have h1 : bitZ2 1 0 = 1 := by decide
            rw [h1, mul_one]
          · simp only [hbi, ↓reduceIte]
            by_cases hge : iPos ≤ b
            · simp only [hge, ↓reduceIte]
              have hlt : bitI < 2 ^ (b - iPos) :=
                calc bitI < 2 ^ 1 := hbitI_lt2
                  _ ≤ 2 ^ (b - iPos) := Nat.pow_le_pow_right (by norm_num) (by omega)
              rw [bitZ2_eq_zero_of_lt hlt, add_zero]
            · simp [hge]
        have hih := ih (Nat.mod (Nat.mul hm inv2) u) Dnew zNew ans' hhm_next hDnew_lt
          (by simpa [hzNew] using hstep_full) hzNew_eq
          (fun b hb => by
            rw [hans'_bit b]
            have hne : b ≠ i + 1 := by omega
            simp only [hne, ↓reduceIte]
            exact hans0 b (by omega))
        intro b
        constructor
        · intro hb
          by_cases hbi : b ≤ i
          · exact (hih b).1 hbi
          · have hbe : b = i + 1 := by omega
            subst hbe
            rw [(hih (i + 1)).2 (by omega), hans'_bit (i + 1)]
            simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hstep_full 0 hu]
            have hZ_cast : ((Z / 2 ^ (i + 1) : ℕ) : ZMod 2) = 1 := by
              rw [← ZMod.natCast_mod, hd1]; rfl
            rw [hZ_cast, mul_one, hZ_odd, add_comm]
            congr 1
            have hsplit0 : Finset.range (2 * zPrev + 2) = insert 0 (Finset.Icc 1 (2 * zPrev + 1)) := by
              ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsplit0, Finset.sum_insert (by simp)]
            simp only [zero_mul, Nat.zero_mod, Nat.sub_zero, Nat.mod_self, hD_0, zero_add]
        · intro hb
          rw [(hih b).2 (by omega), hans'_bit b]
          have hne : b ≠ i + 1 := by omega
          simp [hne]

/-- Exact soundness of `SecpCert12.evalOddD12`. -/
theorem evalOddD12_sound {u Z Dinit nBits lenOdd : ℕ} (hu_odd : u % 2 = 1) (hn : 1 ≤ nBits)
    (hZ : Z < 2 ^ nBits) (hD_lt : Dinit < 2 ^ u) (hD_0 : bitZ2 Dinit 0 = 0) (hLen : lenOdd ≤ 1) :
    (bitZ2 (SecpCert12.evalOddD12 u Z Dinit nBits lenOdd) 0 = 0) ∧
    (∀ b, nBits ≤ b → bitZ2 (SecpCert12.evalOddD12 u Z Dinit nBits lenOdd) b = 0) ∧
    (∀ b, 1 ≤ b → b < nBits →
      bitZ2 (SecpCert12.evalOddD12 u Z Dinit nBits lenOdd) b =
        ((lenOdd : ℕ) : ZMod 2) * ((Z / 2 ^ b : ℕ) : ZMod 2) +
          ∑ t ∈ Finset.Icc 1 (Z / 2 ^ b), bitZ2 Dinit ((u - (t * 2 ^ b) % u) % u)) := by
  by_cases hu1 : u = 1
  · subst hu1
    unfold SecpCert12.evalOddD12
    simp only [Nat.beq_refl, Bool.cond_true]
    have hD0_sum : ∀ b, ∑ t ∈ Finset.Icc 1 (Z / 2 ^ b), bitZ2 Dinit ((1 - (t * 2 ^ b) % 1) % 1) = 0 := by
      intro b; refine Finset.sum_eq_zero fun t _ => by simp only [Nat.mod_one, Nat.sub_zero, hD_0]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLen with rfl | rfl
    · simp only [nat_beq_false (by omega : 0 ≠ 1), Bool.cond_false]
      exact ⟨bitZ2_zero 0, fun b _ => bitZ2_zero b, fun b _ _ => by simp [bitZ2_zero, hD0_sum]⟩
    · simp only [Nat.beq_refl, Bool.cond_true]
      have hmask : Nat.sub (Nat.shiftLeft 1 nBits) 1 = 2 ^ nBits - 1 := by rw [shiftLeft_eq', one_mul]; rfl
      rw [hmask]
      refine ⟨?_, fun b hb => ?_, fun b hb1 hbn => ?_⟩
      · rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
        have h1 : bitZ2 1 0 = 1 := by decide
        have h0 : 0 < nBits := by omega
        simp [h0, h1]
      · rw [bitZ2_land, bitZ2_eq_zero_of_lt (lt_of_lt_of_le hZ (Nat.pow_le_pow_right (by omega) hb)), zero_mul]
      · rw [bitZ2_land, bitZ2_xor, bitZ2_two_pow_sub_one]
        have h1 : bitZ2 1 b = 0 := bitZ2_eq_zero_of_lt (lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) hb1))
        simp only [hbn, ↓reduceIte, h1, add_zero, mul_one, hD0_sum, Nat.cast_one, one_mul]
        exact bitZ2_eq_div Z b
  · have hu3 : 3 ≤ u := by omega
    rw [evalOddD12_eq_loop u Z Dinit nBits lenOdd hu1]
    have hz0 : (0 : ℕ) = Z / 2 ^ (nBits - 1 + 1) := by
      rw [show nBits - 1 + 1 = nBits by omega, Nat.div_eq_of_lt hZ]
    have hspec := evalOddDLoop_spec hu_odd hu3 hD_lt hD_0 hLen (nBits - 1)
      (2 ^ (nBits - 1) % u) Dinit 0 0 rfl hD_lt
      (fun k hk => by simp [Nat.mod_eq_of_lt hk]) hz0 (fun _ _ => bitZ2_zero _)
    refine ⟨?_, fun b hb => ?_, fun b hb1 hbn => ?_⟩
    · have h0 := (hspec 0).1 (Nat.zero_le _)
      simpa using h0
    · have hhi := (hspec b).2 (by omega)
      simpa [bitZ2_zero] using hhi
    · have hmid := (hspec b).1 (by omega)
      have hb0 : b ≠ 0 := by omega
      simpa [hb0] using hmid

end Section2SharedEngine

end RhoFloor.Frontier.Track38
