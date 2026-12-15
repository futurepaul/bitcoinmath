module

public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin

@[expose] public section
namespace RhoFloor.Track73.Oracle

abbrev TT := BitVec 16

/-- A 65536-bit column contains one Boolean value per possible input. -/
def ones (k : ℕ) := (1 <<< (2^k) : ℕ) - 1

def column (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let v := column i k
    (v % 2^(2^k)) ||| ((if i = k then ones k else v) <<< (2^k))

theorem ones_bit (k j : ℕ) : (ones k).testBit j = decide (j < 2^k) := by
  rw [ones,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]

theorem column_bit (i k j : ℕ) (h : j < 2^k) :
    (column i k).testBit j = j.testBit i := by
  induction k generalizing j with
  | zero =>
    have he : j = 0 := by simpa using h
    simp [he,column]
  | succ k ih =>
    rw [pow_succ] at h
    simp only [column,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases hj : j < 2^k
    · simp [hj,show ¬ j ≥ 2^k by omega,ih j hj]
    have he : j-2^k < 2^k := by omega
    have ht : 2^k + (j-2^k) = j := by omega
    simp only [decide_eq_false hj, Bool.false_and,Bool.false_or,
      decide_eq_true (show j ≥ 2^k by omega),Bool.true_and]
    split
    · next eq =>
        subst i
        rw [ones_bit,decide_eq_true he]
        exact (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega)
          (by rw [pow_succ]; omega)).symm
    rw [ih _ he]
    by_cases hl : i < k
    · exact (Nat.testBit_two_pow_add_gt hl (j-2^k)).symm.trans (by rw [ht])
    have hlt : j < 2^i := h.trans_le (by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hlt,Nat.testBit_lt_two_pow (by omega)]

def read (s : ℕ) (x : TT) := s.testBit x.toNat
def allBits := ones 16
def pin (i : ℕ) := column i 16

theorem read_pin (x : TT) (i : ℕ) (hi : i < 16) : read (pin i) x = x[i] := by
  rw [read,pin,column_bit _ _ _ x.isLt,BitVec.getElem_eq_testBit_toNat]

theorem read_lsb (x : TT) (i : ℕ) : read (pin i) x = x.getLsbD i := by
  exact column_bit i 16 x.toNat x.isLt

theorem read_full (x : TT) : read allBits x = true := by
  rw [read,allBits,ones_bit]; exact decide_eq_true x.isLt

theorem read_xor (a b : ℕ) (x : TT) : read (a ^^^ b) x = (read a x ^^ read b x) :=
  Nat.testBit_xor ..
theorem read_and (a b : ℕ) (x : TT) : read (a &&& b) x = (read a x && read b x) :=
  Nat.testBit_and ..
theorem read_or (a b : ℕ) (x : TT) : read (a ||| b) x = (read a x || read b x) :=
  Nat.testBit_or ..
def flip (a : ℕ) := a ^^^ allBits
theorem read_flip (a : ℕ) (x : TT) : read (flip a) x = !read a x := by
  rw [flip,read_xor,read_full,Bool.xor_true]

theorem zero_check (x : TT) {s : ℕ} (h : s = 0) : read s x = false := by simp [h,read]
theorem full_check (x : TT) {s : ℕ} (h : s = allBits) : read s x = true := by rw [h,read_full]

theorem eq_check (x : TT) {s t : ℕ} (h : s = t) : read s x = read t x := by rw [h]
