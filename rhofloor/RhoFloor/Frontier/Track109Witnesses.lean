module
public import RhoFloor.Frontier.Track109Rectangles

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Real
open scoped Classical

-- The integer bucket names may be arbitrarily far apart.
theorem color_rectangles {X Y : Type} (i : X → ℤ) (j : Y → ℤ)
    {K : ℕ} (color : ℤ → Fin K) (t : ℤ) (x : X) (y : Y) :
    (∑ c : Fin K, (if color (i x) = c then (1:ℝ) else 0) *
      (if color (-j y-t) = c then (1:ℝ) else 0)) =
      if color (i x) = color (-j y-t) then 1 else 0 := by
  simp [eq_comm]

theorem color_mass (r T : ℕ) :
    let K := 100000*r
    (∑ _ : Fin r, ∑ _ : Fin K, ∑ t ∈ range (T+1), (100/101:ℝ)^t) ≤ 10100000*(r:ℝ)^2 := by
  intro K
  have geom : ∑ t ∈ range (T+1), (100/101:ℝ)^t ≤ 101 := by
    have h := geom_sum_mul (100/101:ℝ) (T+1)
    linarith [show 0 ≤ (100/101:ℝ)^(T+1) by positivity]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left geom
    (by positivity : 0 ≤ (K:ℝ))) (by positivity : 0 ≤ (r:ℝ))).trans_eq
  unfold K
  push_cast
  ring

theorem color_rounding {I : Type} [Fintype I] [Nonempty I]
    (prod pay : I → ℝ)
    (lo : ∀ i, prod i/1.01^2 - 1/(1000*Fintype.card I) ≤ pay i)
    (hi : ∀ i, pay i ≤ prod i+101/(100000*Fintype.card I)) :
    (∑ i, prod i)/1.01^2-0.001 ≤ ∑ i, pay i ∧
    (∑ i, pay i) ≤ (∑ i, prod i)+0.00101 := by
  have ne : (Fintype.card I:ℝ) ≠ 0 := by positivity
  constructor
  · apply le_trans _ (sum_le_sum (s := univ) fun i _ => lo i)
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    simp only [div_eq_mul_inv,← sum_mul]
    field_simp
    linarith
  · apply (sum_le_sum (s := univ) fun i _ => hi i).trans
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    linarith

theorem density_slice {h L s : ℝ} (hh : 0 < h)
    (size : 12*s*h ≤ 2*L) (logBudget : L ≤ h*h/4) : s ≤ h/10 := by
  nlinarith

theorem aggregate_error {r loss budget : ℝ}
    (lowRank : r^4 ≤ budget)
    (dilute : (10100000*loss)^2*budget ≤ (0.001:ℝ)^2) :
    10100000*r^2*loss ≤ 0.001 := by
  have u := mul_le_mul_of_nonneg_left lowRank (sq_nonneg (10100000*loss))
  nlinarith only [u,dilute]

variable {I J : Type} [Fintype I] [Fintype J]

-- A term that survives a new hit outside its read set cannot also
-- collect the contribution from a singleton in the opposite bank.
theorem retain_term (A B : Finset I) (a b : I → ℝ) (c : I → I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i j, 0 ≤ c i j)
    (za : ∀ i ∉ A, a i = 0) (zb : ∀ j ∉ B, b j = 0)
    (left : ∀ i j, j ∉ B → c i j = a i) (right : ∀ i j, i ∉ A → c i j = b j)
    (sa : 10*#A ≤ Fintype.card I) (sb : 10*#B ≤ Fintype.card I) :
    0.9*Fintype.card I*((∑ i, a i)+(∑ j, b j)) ≤ ∑ i, ∑ j, c i j := by
  have pay (i j) : (if j ∈ B then 0 else a i) + (if i ∈ A then 0 else b j) ≤ c i j := by
    split_ifs with h k k
    · simpa using hc i j
    · simp [right i j k]
    · simp [left i j h]
    · simp [za i k,zb j h,hc]
  have tot := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => pay i j
  simp only [sum_add_distrib] at tot
  rw [sum_comm (f := fun i j => if i ∈ A then 0 else b j)] at tot
  have rem (s : Finset I) (z : ℝ) : (∑ i, if i ∈ s then 0 else z) =
      ((Fintype.card I:ℝ)-#s)*z := by
    rw [show (∑ i, if i ∈ s then 0 else z) = ∑ _i ∈ sᶜ, z by
      rw [show sᶜ = univ.filter (fun i => i ∉ s) by ext; simp,sum_filter]; simp,
      sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ _)]
  simp_rw [rem,← mul_sum] at tot
  apply le_trans _ tot
  rw [mul_add]
  have ua : (10:ℝ)*#A ≤ Fintype.card I := by exact_mod_cast sa
  have ub : (10:ℝ)*#B ≤ Fintype.card I := by exact_mod_cast sb
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun i _ => ha i))
    (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun i _ => hb i))

theorem junta_contradiction [Nonempty I] (a b : J → I → ℝ) (c : J → I → I → ℝ)
    (retention : ∀ k, 0.9*Fintype.card I*((∑ i, a k i)+(∑ j, b k j)) ≤ ∑ i, ∑ j, c k i j)
    (singleA : ∀ i, 0.96 ≤ ∑ k, a k i) (singleB : ∀ i, 0.96 ≤ ∑ k, b k i)
    (double : ∀ i j, ∑ k, c k i j ≤ 1.02) : False := by
  have s := sum_le_sum (s := univ) fun k _ => retention k
  rw [← mul_sum,sum_add_distrib,sum_comm (f := a),sum_comm (f := b)] at s
  have la := sum_le_sum (s := univ) fun i _ => singleA i
  have lb := sum_le_sum (s := univ) fun i _ => singleB i
  have up := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => double i j
  simp_rw [sum_comm (s := univ (α := I)) (t := univ (α := J))] at up
  simp only [sum_const,card_univ,nsmul_eq_mul] at la lb up
  have m := mul_le_mul_of_nonneg_left (add_le_add la lb)
    (by positivity : 0 ≤ 0.9*(Fintype.card I:ℝ))
  nlinarith [show 0 < (Fintype.card I:ℝ)^2 by positivity]

theorem normalization_gap {p single double : ℝ}
    (one : p/1.01^2 - 0.001 - 0.001 ≤ 1.001*single)
    (two : 0.999*double ≤ 1.00101) (pay : 1.8*single ≤ double) :
    p ≤ 0.6 := by norm_num at *; linarith

theorem completion_rank {r L d : ℕ} {p s t : ℝ}
    (many : 1 ≤ p)
    (slack : (10100000*((2:ℝ)^(d+1)/2^L))^2 * 2^L ≤ 0.001^2)
    (approx : 10100000*(r:ℝ)^2*(2^(d+1)/2^L) ≤ 0.001 →
      p/1.01^2 - 0.001 - 0.001 ≤ 1.001*s ∧ 0.999*t ≤ 1.00101 ∧ 1.8*s ≤ t) :
    2^L < r^4 := by
  by_contra! h
  have e := aggregate_error (r := (r:ℝ))
    (by exact_mod_cast h) slack
  obtain ⟨a,b,c⟩ := approx e
  linarith [normalization_gap a b c]

end RhoFloor.Track109
