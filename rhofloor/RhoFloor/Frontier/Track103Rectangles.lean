module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace RhoFloor.Track103
open Finset Real Filter Topology

def shape (k : ℝ) := k+1+1/(4*k)

theorem fixed_shape {k : ℝ} (hk : 1 ≤ k) : ¬k+1 ≤ k ∧
    (2*k+1)^2/(4*k) = shape k ∧ k+1 < shape k := by
  have p : 0 < k := by linarith
  unfold shape
  exact ⟨by linarith,by field_simp; ring,lt_add_of_pos_right _ (by positivity)⟩

theorem dense_fiber {a r : ℕ} (h : a ≤ r) (j : ℕ) :
    (∑ i ∈ range j, a*r*a^(j-i-1)*r^i) ≤ j*a*r^j := by
  calc
    _ ≤ ∑ _i ∈ range j, a*r^j := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h (j-i-1)))).trans
      apply le_of_eq
      rw [mul_assoc a,mul_assoc a,← pow_succ',← pow_add,show j-i-1+1+i = j by omega]
    _ = _ := by simp [mul_assoc]

theorem copies_absolute {g uses copies pins sources unused vertices wires : ℕ}
    (fan : uses ≤ 2*g) (copy : copies ≤ uses) (const : sources ≤ uses)
    (output : pins ≤ g) (spare : unused ≤ 2*g)
    (tables : vertices ≤ g+copies+pins+sources+unused) (legs : wires ≤ 3*vertices) :
    vertices+wires ≤ 100*g := by omega

def rankBill (R : ℕ → ℕ → ℕ) (b k : ℕ) : ℕ := max (R b k) ⌈(b:ℝ)^shape k⌉₊

def denseBill (q b k r : ℕ) : ℝ :=
  (3*(Nat.clog b q:ℝ)*(b:ℝ)^(k+1)+2)*(r:ℝ)^(Nat.clog b q)/(q:ℝ)^(k+1)

theorem padding_range {q b : ℕ} (hq : 16 ≤ q) (hb : 2 ≤ b) :
    q ≤ b^Nat.clog b q ∧ b^Nat.clog b q < b*q := by
  have p := Nat.clog_pos (by omega : 1 < b) (by omega : 1 < q)
  refine ⟨Nat.le_pow_clog hb q,?_⟩
  have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self b (show 1 < q by omega))
    (show 0 < b by omega)
  rwa [← pow_succ',show (Nat.clog b q).pred + 1 = Nat.clog b q by rw [Nat.pred_eq_sub_one]; omega] at h

theorem fixed_budget {q b k r : ℕ} {ε : ℝ} (hq : 16 ≤ q) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (he : 0 < ε) (rank : (r:ℝ) ≤ (b:ℝ)^(shape k + ε)) :
    denseBill q b k r ≤ (3*(Nat.clog b q:ℝ)*(b:ℝ)^(k+1)+2) *
      (b:ℝ)^(shape k+ε) * (q:ℝ)^(1/(4*(k:ℝ))+ε) := by
  have pb : 0 < (b:ℝ) := by positivity
  have pq : 0 < (q:ℝ) := by positivity
  have p : 0 ≤ shape k + ε := by unfold shape; positivity
  have pad : (b:ℝ)^Nat.clog b q ≤ b*(q:ℝ) := by exact_mod_cast (padding_range hq hb).2.le
  have u := pow_le_pow_left₀ (Nat.cast_nonneg r) rank (Nat.clog b q)
  rw [← rpow_mul_natCast pb.le,mul_comm,rpow_natCast_mul pb.le] at u
  have v := u.trans (rpow_le_rpow (by positivity) pad p)
  rw [mul_rpow pb.le pq.le,show shape k+ε = (↑(k+1 : ℕ):ℝ)+(1/(4*k)+ε) by
    unfold shape; push_cast; ring,rpow_add pq,rpow_natCast] at v
  unfold denseBill
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left v (by positivity)).trans_eq
  rw [show shape k+ε = (↑(k+1 : ℕ):ℝ)+(1/(4*k)+ε) by unfold shape; push_cast; ring]
  ring

theorem aspect_threshold {q : ℕ} {k α : ℝ} (hq : 16 ≤ q) (hk : 0 < k) (ha : 0 < α) :
    let W := logb 2 q
    (2:ℝ)^(W/(4*k)) < W^α ↔ W/(4*α*logb 2 W) < k := by
  intro W
  have p : 1 < W := by
    have h : (2:ℝ)^2 ≤ q := by exact_mod_cast (show 2^2 ≤ q by omega)
    have r := (le_logb_iff_rpow_le (b := 2) (x := 2) (by norm_num)
      (by positivity : (0:ℝ) < q)).mpr (by rw [rpow_two]; exact h)
    unfold W; linarith
  have t := logb_pos (by norm_num : (1:ℝ) < 2) p
  have w : 0 < W := by linarith
  rw [← not_le,← logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity),not_le,
    logb_rpow (by norm_num) (by norm_num),div_lt_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  unfold logb
  rw [log_rpow w]
  ring_nf

theorem am_gm_bill {k W : ℝ} (hk : 0 < k) (hw : 0 ≤ W) :
    1 + √W ≤ k+1+W/(4*k) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2*k-√W),sq_sqrt hw]

theorem dense_obstruction {q b k r : ℕ} (hq : 16 ≤ q) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (bill : (b:ℝ)^shape k ≤ r) :
    1 + √(logb 2 q) ≤ logb 2 (denseBill q b k r) := by
  have pq : 0 < (q:ℝ) := by positivity
  have pb : 0 < (b:ℝ) := by positivity
  have pk : 0 < (k:ℝ) := by positivity
  have pr := (rpow_pos_of_pos pb _).trans_le bill
  have two : (1:ℝ) < 2 := by norm_num
  let j := Nat.clog b q
  have pj : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.clog_pos hb (show 1 < q by omega)
  have p := (logb_le_logb two (by positivity) pr).mpr bill
  have e : logb 2 ((b:ℝ)^shape k) = shape k * logb 2 b := by
    unfold logb; rw [log_rpow pb]; ring
  rw [e] at p
  have lbs : 1 ≤ logb 2 b := (le_logb_iff_rpow_le two pb).mpr (by rw [rpow_one]; exact_mod_cast hb)
  have pad := (logb_le_logb two pq (show 0 < (b:ℝ)^j by positivity)).mpr
    (by exact_mod_cast (padding_range hq hb).1)
  rw [logb_pow] at pad
  have v : shape k * logb 2 q ≤ j * logb 2 r := by
    have hs : 0 ≤ shape k := by unfold shape; positivity
    linarith only [mul_le_mul_of_nonneg_left pad hs,
      mul_le_mul_of_nonneg_left p (Nat.cast_nonneg j : (0:ℝ) ≤ _)]
  have d := (logb_le_logb two (show 0 < (b:ℝ)^(k+1) by positivity)
    (show 0 < 3*(j:ℝ)*(b:ℝ)^(k+1)+2 by positivity : (0:ℝ) < _)).mpr
    (by linarith only [show 0 ≤ (b:ℝ)^(k+1) by positivity,mul_le_mul_of_nonneg_right pj (show 0 ≤ (b:ℝ)^(k+1) by positivity)])
  have c := am_gm_bill pk (logb_nonneg two (show 1 ≤ (q:ℝ) by exact_mod_cast (show 1 ≤ q by omega)))
  rw [logb_pow] at d
  unfold denseBill
  rw [logb_div (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_pow,logb_pow]
  unfold shape at v
  unfold j at *
  push_cast at *
  rw [div_eq_mul_one_div (logb 2 q)] at c
  linarith only [d,c,v,mul_le_mul_of_nonneg_left lbs (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem rectangular_example :
    Nat.clog 2 16 = 4 ∧ 2^2 ≤ (8:ℕ) ∧ denseBill 16 2 1 8 = 800 ∧
    (8:ℕ)^4 ≥ 2^9 := by
  have h : Nat.clog 2 16 = 4 := by decide
  norm_num [denseBill,h]

end RhoFloor.Track103
