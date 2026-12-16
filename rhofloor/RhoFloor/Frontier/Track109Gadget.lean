module
public import RhoFloor.Frontier.Track109Width
public import RhoFloor.Frontier.Track109Information

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real

-- The payment at shift l, averaged over colorings. One exact bucket
-- match is certain. All unequal bucket names collide with probability 1/K.
def payment (K T l : ℕ) :=
  ∑ j ∈ range (T+1), (100/101:ℝ)^j * (if j = l then 1 else 1/(K:ℝ))

theorem bucket_bounds (K T l : ℕ) (pos : 0 < K) (v δ : ℝ)
    (box : (100/101:ℝ)^l ≤ v ∧ v ≤ 1.01^2*(100/101:ℝ)^l)
    (trunc : (100/101:ℝ)^T ≤ δ) :
    v/1.01^2-δ ≤ payment K T l ∧ payment K T l ≤ v+101/K := by
  let a := (100/101:ℝ)
  have ap : 0 < a := by unfold a; norm_num
  have nn (j) : 0 ≤ a^j * (if j = l then 1 else 1/(K:ℝ)) := by
    split <;> positivity
  constructor
  · have z : v/1.01^2 ≤ a^l := (div_le_iff₀' (by norm_num)).mpr box.2
    by_cases h : l ≤ T
    · have low := single_le_sum (fun i _ => nn i) (mem_range.mpr (Nat.lt_succ_of_le h))
      simp only [ite_true,mul_one] at low
      exact le_trans (by linarith [show 0 ≤ δ from (pow_pos ap T).le.trans trunc]) low
    have b : a^l ≤ a^T := pow_le_pow_of_le_one ap.le (by unfold a; norm_num) (by omega)
    exact le_trans (sub_nonpos.mpr (z.trans (b.trans trunc))) (sum_nonneg (fun i _ => nn i))
  · have per (j : ℕ) : a^j*(if j = l then 1 else 1/(K:ℝ)) ≤
        (if j = l then a^l else 0) + a^j*(1/K) := by
      split
      next h => subst j; rw [mul_one]; exact le_add_of_nonneg_right (by positivity)
      next => simp
    have u := sum_le_sum (s := range (T+1)) fun j _ => per j
    rw [sum_add_distrib,sum_ite_eq',← sum_mul] at u
    have geom : ∑ i ∈ range (T+1), a^i ≤ 101 := by
      have eq := geom_sum_mul a (T+1)
      unfold a at *
      linarith [show 0 ≤ (100/101:ℝ)^(T+1) by positivity]
    apply u.trans
    apply add_le_add
    · split; exact box.1; exact (pow_pos ap l).le.trans box.1
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right geom (by positivity)

variable {J : Type} [Fintype J]

theorem rectangle_sum (w A B : J → ℝ) (hw : ∀ j, 0 ≤ w j) {r L d : ℕ}
    (bill : ∑ j, w j ≤ 10100000*(r:ℝ)^2)
    (approx : ∀ j, 0.999*B j ≤ A j ∧ A j ≤ 1.001*B j + 2^(d+1)/2^L)
    (low : r^4 ≤ 2^L)
    (slack : (10100000*((2:ℝ)^(d+1)/2^L))^2*2^L ≤ 0.001^2) :
    0.999*(∑ j, w j*B j) ≤ ∑ j, w j*A j ∧
      ∑ j, w j*A j ≤ 1.001*(∑ j, w j*B j) + 0.001 := by
  have err := aggregate_error (r := (r:ℝ)) (by exact_mod_cast low) slack
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (approx j).1 (hw j)
  · apply (sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (approx j).2 (hw j)).trans
    simp only [mul_add,sum_add_distrib,← sum_mul]
    refine add_le_add ?_ ((mul_le_mul_of_nonneg_right bill (by positivity)).trans err)
    rw [mul_sum]
    exact sum_le_sum fun _ _ => le_of_eq (mul_left_comm ..)

theorem two_witness_bound (w A B C D : J → ℝ) (hw : ∀ j, 0 ≤ w j) {r L d : ℕ}
    (bill : ∑ j, w j ≤ 10100000*(r:ℝ)^2)
    (one : ∀ j, 0.999*B j ≤ A j ∧ A j ≤ 1.001*B j + 2^(d+1)/2^L)
    (two : ∀ j, 0.999*D j ≤ C j ∧ C j ≤ 1.001*D j + 2^(d+1)/2^L)
    (slack : (10100000*((2:ℝ)^(d+1)/2^L))^2*2^L ≤ 0.001^2)
    (rounded : 1/1.01^2-0.001 ≤ ∑ j, w j*A j)
    (double : ∑ j, w j*C j ≤ 1.00101)
    (hold : ∀ j, 1.8*B j ≤ D j) :
    2^L < r^4 := by
  by_contra! low
  have a := rounded.trans (rectangle_sum w A B hw bill one low slack).2
  have b := (rectangle_sum w C D hw bill two low slack).1.trans double
  have c : 1.8*(∑ j, w j*B j) ≤ ∑ j, w j*D j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hold j) (hw j)
  have bad := normalization_gap (p := 1) (by linarith only [a]) b c
  norm_num at bad

theorem normalized_boundary {p : J → ℝ} (law : Law p) (L : ℕ)
    (test : ∀ S : Finset J, #S ≤ 2^(L/4) → ∃ a b : ℝ,
      (∑ i ∈ S, p i)/1.01^2 - 0.001 - 0.001 ≤ 1.001*a ∧
      0.999*b ≤ 1.00101 ∧ 1.8*a ≤ b) :
    0.4*((L/4 : ℕ):ℝ)*log 2 ≤ entropy p := by
  apply small_sets_entropy law
  intro S h
  obtain ⟨a,b,x,y,z⟩ := test S h
  exact normalization_gap x y z

theorem gadget_scale (h m L w r : ℕ) (large : 2 ≤ h) (pack : m < 2*(h+1)^13)
    (len : h*Nat.log 2 h ≤ 4*(L+1)) (rank : 2^L < r^4)
    (cut : r ≤ 2^(3*(w+1))) :
    m < 2*(48*(w+1)+1)^13 ∧ h*Nat.log 2 h ≤ 48*(w+1) := by
  have cap : h*Nat.log 2 h ≤ 48*(w+1) := by
    have := two_witness_transfer w L r rank cut
    omega
  have le : 1 ≤ Nat.log 2 h := Nat.le_log_of_pow_le (by decide) large
  have hw := (Nat.le_mul_of_pos_right h le).trans cap
  exact ⟨pack.trans_le (by gcongr),cap⟩

end RhoFloor.Track109
