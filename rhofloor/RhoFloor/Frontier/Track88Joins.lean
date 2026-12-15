module

public import RhoFloor.Frontier.Track88Degree

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open scoped BigOperators Polynomial
open Polynomial

variable {m n : ℕ}

theorem score_walsh (G : Cube m → ℝ) (Q : Cube n → Cube m) :
    ∑ x, G (Q x) = ∑ a, hat G a * ∑ x, chi a (Q x) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (inversion ..).symm

theorem dense_powering {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (φ : K →+ F) {b : K} (hb : φ b = 1) (t : Finset (Fin m)) :
    let v := 𝔼 s, sign (∑ i ∈ t, powering m φ (s : K × K) i)
    let z : ℝ := if t = ∅ then 1 else 0
    z ≤ v ∧ v ≤ z + ((m-1 : ℕ) : ℝ) / Fintype.card K := by
  dsimp only
  by_cases he : t = ∅
  · simp [he]; positivity
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hn : testPoly K t ≠ 0 := by
    intro hz
    have hc := congrArg (fun f : K[X] => f.coeff i.val) hz
    simp [testPoly,coeff_X_pow,Fin.val_inj,hi] at hc
  have hs : (univ.filter fun x : K => (testPoly K t).eval x = 0) ⊆
      (testPoly K t).roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (mem_filter.mp hx).2)
  have hd : (testPoly K t).natDegree ≤ m-1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    rw [natDegree_X_pow]; omega
  rw [product_mean,ite_eq_right he,zero_add]
  simp_rw [powering_mean φ hb t]
  rw [expect_eq_sum_div_card,sum_boole,card_univ]
  have h := (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd))
  exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)⟩

variable {ι : Type} [DecidableEq ι]

def coeff (g : Finset ι → ℝ) (s : Finset ι) :=
  ∑ t ∈ s.powerset, (-1:ℝ)^(s.card-t.card) * g t

theorem coeff_step (g : Finset ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    coeff g (insert i s) = coeff (fun t => g (insert i t)) s - coeff g s := by
  unfold coeff
  rw [sum_powerset_insert hi,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  have sub := mem_powerset.mp ht
  rw [card_insert_of_notMem hi,card_insert_of_notMem (mt (@sub i) hi),
    Nat.succ_sub_succ_eq_sub, Nat.succ_sub (card_le_card sub),pow_succ]
  ring

theorem join_inversion (g : Finset ι → ℝ) (s : Finset ι) :
    ∑ t ∈ s.powerset, coeff g t = g s := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [coeff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi]
    have he := sum_congr (s₁ := s.powerset) rfl fun t ht =>
      coeff_step g (mt (fun h : i ∈ t => mem_powerset.mp ht h) hi)
    rw [he,sum_sub_distrib,ih,ih]; ring

theorem join_norm (g : Finset ι → ℝ) (hg : ∀ t, |g t - 1/2| ≤ 1/2) (s : Finset ι) :
    ∑ t ∈ s.powerset, (if t = ∅ then 0 else |coeff g t|) ≤ (3^s.card-1)/2 := by
  have bound (f : Finset ι → ℝ) (a : ℝ) (h : ∀ t, |f t| ≤ a) (u : Finset ι) :
      |coeff f u| ≤ 2^u.card*a := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa using sum_le_sum (s := u.powerset) (fun t _ => show
      |(-1:ℝ)^(u.card-t.card)*f t| ≤ a by simpa [abs_mul] using h t)
  have single (u : Finset ι) (hu : u ≠ ∅) : |coeff g u| ≤ 2^u.card/2 := by
    induction u using Finset.induction_on with
    | empty => contradiction
    | @insert i v hi _ =>
      rw [coeff_step g hi,card_insert_of_notMem hi,pow_succ]
      have e : coeff (fun t => g (insert i t)) v - coeff g v =
          coeff (fun t => g (insert i t)-g t) v := by
        simp [coeff,mul_sub,sum_sub_distrib]
      rw [e]
      have h (t) : |g (insert i t)-g t| ≤ 1 := by
        have a := abs_le.mp (hg (insert i t))
        have b := abs_le.mp (hg t)
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      linarith [bound _ _ h v]
  have mass : ∑ u ∈ s.powerset, (2:ℝ)^u.card = 3^s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i v hi ih =>
      rw [sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ]
      have e := sum_congr (s₁ := v.powerset) rfl fun t ht =>
        congrArg (fun k => (2:ℝ)^k) (card_insert_of_notMem (mt (fun h : i ∈ t => mem_powerset.mp ht h) hi))
      simp only [e,pow_succ,← sum_mul,ih]
      ring
  rw [← mass]
  have one : (1 : ℝ) = ∑ t ∈ s.powerset, if t = ∅ then (1:ℝ) else 0 := by simp
  rw [one,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_le_sum
  intro t _
  split
  next e => simp [e]
  next h => simpa [div_eq_mul_inv] using single t h

theorem hybrid_error (s : Finset ι) (g A B : Finset ι → ℝ)
    (hg : ∀ t, |g t - 1/2| ≤ 1/2) {η : ℝ} (hn : 0 ≤ η) (he : A ∅ = B ∅)
    (herr : ∀ t ∈ s.powerset, |A t - B t| ≤ η) :
    |(∑ t ∈ s.powerset, coeff g t * A t) - ∑ t ∈ s.powerset, coeff g t * B t| ≤
      (3^s.card-1)/2 * η := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (join_norm g hg s) hn))
  rw [sum_mul]
  apply sum_le_sum
  intro t ht
  rw [← mul_sub,abs_mul]
  split
  next e => simp [e,he]
  next => exact mul_le_mul_of_nonneg_left (herr t ht) (abs_nonneg _)

theorem three_joins (η : ℝ) : (2:ℕ)^3-1 = 7 ∧ (3^3-1)/2 * η = 13*η := by
  constructor
  · decide
  · ring

end RhoFloor.Track88
