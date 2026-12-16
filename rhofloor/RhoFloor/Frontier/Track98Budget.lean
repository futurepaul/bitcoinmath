module

public import RhoFloor.Frontier.Track67Program
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RhoFloor.Track98
open Finset

def description (n s : ℕ) := s*(2*n+s+1)+n+s+1
def budget (n s : ℕ) := description n s + description n n + 1
def capacity (n a : ℕ) := max (128*a) (4096*n^2)
def keyLength (n a w : ℕ) := (2*a+3)*capacity n a*w

theorem description_exact (n s : ℕ) :
    (∑ i ∈ range s, 2*(n+i+1)) + (n+s+1) = description n s := by
  induction s with
  | zero => simp [description]
  | succ s ih =>
    rw [sum_range_succ]
    unfold description at *
    nlinarith

theorem enumeration {n s : ℕ} (hn : 0 < n) (hs : n ≤ s) :
    s^2 ≤ description n s ∧ description n s ≤ 7*s^2 ∧
    s^2 ≤ budget n s ∧ budget n s ≤ 15*s^2 ∧
    2^(s^2) ≤ (2:ℕ)^description n s ∧ 2^description n s ≤ (2:ℕ)^(7*s^2) := by
  have h : n^2 ≤ s^2 := Nat.pow_le_pow_left hs _
  have j : s ≤ s^2 := by nlinarith
  have lo : s^2 ≤ description n s := by unfold description; nlinarith
  have hi : description n s ≤ 7*s^2 := by unfold description; nlinarith
  refine ⟨lo,hi,lo.trans (by unfold budget; omega),?_,Nat.pow_le_pow_right (by decide) lo,
    Nat.pow_le_pow_right (by decide) hi⟩
  unfold budget description
  nlinarith

theorem triple_capacity {a n : ℕ} (ha : 0 < a) :
    2*a+3 ≤ 20*a ∧ 32*a ≤ capacity n a := by unfold capacity; omega

theorem key_growth {n s w : ℕ} (hn : 0 < n) (hs : n ≤ s) (hw : n ≤ 2*w) (hu : w ≤ 2*n) :
    128*n*s^4 ≤ keyLength n (budget n s) w ∧
    keyLength n (budget n s) w ≤ 270336*n*s^4 := by
  obtain ⟨_,_,l,u,_⟩ := enumeration hn hs
  have p : 1 ≤ s^2 := by nlinarith
  have a : 128*s^2 ≤ capacity n (budget n s) := by unfold capacity; omega
  have b : capacity n (budget n s) ≤ 4096*s^2 := by
    have := Nat.pow_le_pow_left hs 2
    unfold capacity
    omega
  constructor
  · calc
      _ = (s^2*(128*s^2))*n := by ring
      _ ≤ (s^2*(128*s^2))*(2*w) := Nat.mul_le_mul_left _ hw
      _ = (2*s^2)*(128*s^2)*w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) a)
  · calc
      _ ≤ (33*s^2)*(4096*s^2)*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) b) hu
      _ = _ := by ring

theorem rejection_factor :
    (1 - (0.49:ℚ)/2)/0.8 + 0.001/0.8^2 = 0.9453125 ∧ (0.9453125:ℚ) < 1 := by norm_num

theorem rejection_recurrence (p : ℕ → ℚ) (start : p 0 ≤ 1) (single : p 1 ≤ 0.8)
    (step : ∀ i, p (i+2) ≤ (1-0.49/2)*p (i+1) + 0.001*p i) (m : ℕ) :
    p m ≤ 0.8^m := by
  induction m using Nat.twoStepInduction with
  | zero => simpa using start
  | one => simpa using single
  | more i h g =>
    apply (step i).trans
    rw [pow_succ] at g
    rw [pow_succ, pow_succ]
    linarith [show (0:ℚ) ≤ 0.8^i by positivity]

theorem error_lists {a : ℕ} (ha : 0 < a) :
    ∑ j ∈ range (a/4+1), (16*a).choose j < 2^(2*a) := by
  let S := ∑ j ∈ range (a/4+1), (16*a).choose j
  have h : S*64^(16*a-a/4) ≤ 65^(16*a) := by
    unfold S
    rw [show 65 = 1+64 by rfl, add_pow,sum_mul]
    refine le_trans (b := ∑ j ∈ range (a/4+1), 1^j * 64^(16*a-j) * (16*a).choose j)
      (sum_le_sum ?_) (sum_le_sum_of_subset (range_mono (by omega)))
    intro i hi
    have := mem_range.mp hi
    rw [one_pow,one_mul,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have b : (65:ℕ)^64 < 2^8 * 64^63 := by decide
  have t : (S*64^(16*a-a/4))^4 < (2^(2*a)*64^(16*a-a/4))^4 := by
    calc
      _ ≤ (65^(16*a))^4 := Nat.pow_le_pow_left h _
      _ = (65^64)^a := by rw [← pow_mul,← pow_mul]; congr 1; omega
      _ < (2^8 * 64^63)^a := Nat.pow_lt_pow_left b ha.ne'
      _ ≤ _ := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! fail
  exact t.not_ge (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ fail) _)

def pairRank (x y : ℕ) := y.choose 2 + x

theorem pair_interval {x y m : ℕ} (h : x < y) (k : y < m) : pairRank x y < m.choose 2 := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose 2 k)
  rw [Nat.choose_succ_succ, show Nat.succ 1 = 2 by rfl, Nat.choose_one_right, pairRank]
  omega

theorem pair_bijection (m t : ℕ) (ht : t < m.choose 2) :
    ∃! p : ℕ × ℕ, p.1 < p.2 ∧ p.2 < m ∧ pairRank p.1 p.2 = t := by
  have ex : ∃ x y, x < y ∧ y < m ∧ pairRank x y = t := by
    induction m with
    | zero => simp at ht
    | succ m ih =>
      by_cases h : t < m.choose 2
      · obtain ⟨x,y,u,v,e⟩ := ih h
        exact ⟨x,y,u,by omega,e⟩
      rw [Nat.choose_succ_succ, show Nat.succ 1 = 2 by rfl,Nat.choose_one_right] at ht
      exact ⟨t-m.choose 2,m,by omega,by omega,by unfold pairRank; omega⟩
  obtain ⟨x,y,h,k,rfl⟩ := ex
  refine ⟨(x,y),⟨h,k,rfl⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,_,e⟩
  change u < v at hu
  change pairRank u v = pairRank x y at e
  rcases lt_trichotomy v y with l|rfl|g
  · have := pair_interval hu l
    unfold pairRank at *
    omega
  · unfold pairRank at e
    rw [Nat.add_left_cancel e]
  · have := pair_interval h g
    unfold pairRank at *
    omega

theorem pair_width {x y n : ℕ} (h : x < y) (k : y < 2^n) :
    pairRank x y < 2^(2*n-1) := by
  apply lt_of_lt_of_le (pair_interval h k)
  rw [Nat.choose_two_right]
  have b := Nat.mul_le_mul_left (2^n) (Nat.sub_le (2^n) 1)
  rw [← pow_add] at b
  have g : 2^(n+n) ≤ (2:ℕ)^(2*n-1+1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at g
  omega

theorem heavy_saving {n a header record cap raw L : ℕ}
    (cut : 16*a ≤ cap*n) (cost : 4*record + 4 ≤ n) (hdr : header ≤ 2*a)
    (lossless : raw + cap*(n/2) = L) :
    header + cap*record + raw + 2*a ≤ L := by
  have h := Nat.mul_le_mul_left cap (show n+4*record ≤ 4*(n/2) by omega)
  rw [mul_add,← mul_assoc,← mul_assoc] at h
  nlinarith

theorem few_saving {a cap lost err extra raw L : ℕ} (ha : 0 < a)
    (h : 4*cap ≤ a) (k : lost ≤ cap) (j : err ≤ a/4) (hdr : extra ≤ 6*a)
    (lengths : raw + (8*a-lost-err) = L) :
    7*a < 8*a-lost-err ∧ 16*a-cap-a/4 ≤ 16*a-lost-err ∧ raw + extra + a ≤ L := by
  omega

theorem budget_witness :
    let n := 4096
    let a := budget n n
    let cap := (16*a+n-1)/n
    let L := keyLength n a n
    2*a+3 ≤ 20*a ∧ 4*cap ≤ a ∧ 16*a ≤ cap*n ∧ 4*100+4 ≤ n ∧
    description n n + 2*n*(32+1)+n+2 ≤ 2*a ∧ 32*a ≤ 2^32 ∧ cap*(n/2) ≤ L := by
  decide +kernel

end RhoFloor.Track98
