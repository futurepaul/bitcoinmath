module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n t : ℕ}

def toss (p : ℝ) (x : Cube n) := ∏ i, if x i = 0 then p else 1-p

theorem marginal (p : ℝ) (s : Finset (Fin n)) :
    ∑ x : Cube n, (if ∀ i ∈ s, x i = 0 then toss p x else 0) = p^s.card := by
  let f (i : Fin n) (a : F) := if i ∈ s ∧ a ≠ 0 then (0:ℝ) else if a = 0 then p else 1-p
  have e (x : Cube n) : (if ∀ i ∈ s, x i = 0 then toss p x else 0) = ∏ i, f i (x i) := by
    split
    next h =>
      refine prod_congr rfl fun i _ => ?_
      unfold f
      rw [ite_eq_right (show ¬(i ∈ s ∧ x i ≠ 0) from fun he => he.2 (h _ he.1))]
    next h =>
      push Not at h
      obtain ⟨i,hi,hx⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f,hi,hx])).symm
  have m (i : Fin n) : ∑ a, f i a = if i ∈ s then p else 1 := by
    rw [show (univ : Finset F) = {0,1} by decide,sum_pair (by decide : (0:F) ≠ 1)]
    by_cases h : i ∈ s <;> simp [f,h]
  simp_rw [e,← Fintype.prod_sum (κ := fun _ => F) f,m]
  rw [← prod_filter]
  simp

def trial (x : Cube n) := univ.filter fun i => x i ≠ 0

def misses (E : Fin t → Finset (Fin n)) (x : Cube n) :=
  univ.filter fun j => ∀ i ∈ E j, x i = 0

theorem alteration_mean (p : ℝ) (E : Fin t → Finset (Fin n)) (h : ∀ j, (E j).card = 3) :
    ∑ x : Cube n, toss p x*((trial x).card + ((misses E x).card : ℝ)) =
      (1-p)*n+t*p^3 := by
  have all : ∑ x : Cube n, toss p x = 1 := by simpa using marginal p (∅ : Finset (Fin n))
  have e (x : Cube n) : ((trial x).card : ℝ) =
      ∑ i, if x i ≠ 0 then (1:ℝ) else 0 := by rw [sum_boole]; rfl
  have m (x : Cube n) : ((misses E x).card : ℝ) =
      ∑ j, if ∀ i ∈ E j, x i = 0 then (1:ℝ) else 0 := by simp [misses,sum_boole]
  have a (i : Fin n) : (∑ x : Cube n, if x i ≠ 0 then (toss p x) else 0) = 1-p := by
    have g := marginal p ({i} : Finset (Fin n))
    simp only [mem_singleton,forall_eq,card_singleton,pow_one] at g
    conv_rhs => rw [← all,← g,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by by_cases he : x i = 0 <;> simp [he,g]
  simp only [e,m,mul_add,mul_sum,mul_ite,mul_one,mul_zero,sum_add_distrib]
  rw [sum_comm,sum_comm (s := (univ : Finset (Cube n)))]
  simp_rw [a,marginal p,h]
  simp [mul_comm]; ring

theorem hitting_set (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (E : Fin t → Finset (Fin n))
    (h : ∀ j, (E j).card = 3) :
    ∃ H : Finset (Fin n), (∀ j, ∃ i ∈ H, i ∈ E j) ∧ (H.card : ℝ) ≤ (1-p)*n+t*p^3 := by
  have he : ∃ x : Cube n, ((trial x).card : ℝ)+(misses E x).card ≤ (1-p)*n+t*p^3 := by
    have all : ∑ x : Cube n, toss p x = 1 := by simpa using marginal p (∅ : Finset (Fin n))
    have pos (x : Cube n) : 0 ≤ toss p x := prod_nonneg fun _ _ => by split <;> linarith
    by_contra! hn
    have lt : (∑ x : Cube n, toss p x*((1-p)*n+t*p^3)) <
        ∑ x : Cube n, toss p x*((trial x).card+((misses E x).card : ℝ)) := by
      apply sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hn x).le (pos x))
      obtain ⟨x,hx,hx'⟩ := exists_ne_zero_of_sum_ne_zero (all.trans_ne one_ne_zero)
      exact ⟨x,hx,mul_lt_mul_of_pos_left (hn x) (lt_of_le_of_ne (pos x) hx'.symm)⟩
    rw [← sum_mul,all,one_mul,alteration_mean p E h] at lt
    exact lt_irrefl _ lt
  obtain ⟨x,hx⟩ := he
  choose a ha using fun j => card_pos.mp (show 0 < (E j).card by rw [h]; decide)
  refine ⟨trial x ∪ (misses E x).image a,?_,le_trans ?_ hx⟩
  · intro j
    by_cases m : j ∈ misses E x
    · exact ⟨a j,mem_union_right _ (mem_image_of_mem a m),ha j⟩
    simp [misses] at m
    obtain ⟨i,hi,he⟩ := m
    exact ⟨i,mem_union_left _ (by simp [trial,he]),hi⟩
  exact_mod_cast (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem grouped_parity (head : Fin t → Fin n) (H : Finset (Fin n)) (h : ∀ j, head j ∈ H)
    (x : Cube n) (c q : Cube t) :
    (∑ j, (x (head j)+c j)*q j) =
      (∑ i ∈ H, x i * ∑ j with head j = i, q j) + ∑ j, c j*q j := by
  simp_rw [add_mul,sum_add_distrib]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s := univ) (fun j _ => h j)]
  exact sum_congr rfl fun i _ => by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem density_certificate :
    (0.52:ℚ)*4.26*(1+(3/8)^3)+5/8 = 2.9570171875 ∧ (2.9570171875:ℚ) < 3 := by
  norm_num

theorem retained_cost {N m g : ℕ} (hd : 100*m ≤ 426*N) (ht : 100*t ≤ 52*m)
    (hg : (g:ℚ) ≤ (1-3/8)*N+t*(3/8)^3) :
    t+g ≤ 3*N := by
  have h1 : 100*(m:ℚ) ≤ 426*N := by exact_mod_cast hd
  have h2 : 100*(t:ℚ) ≤ 52*m := by exact_mod_cast ht
  have e : (t:ℚ)+g ≤ 3*N := by linarith [show 0 ≤ (N:ℚ) by positivity]
  exact_mod_cast e

theorem limiting_curve (D : ℝ) (h : 2/3 ≤ D) :
    let r := Real.sqrt (3*D/2)
    let f := fun p : ℝ => D/2*(1+p^3)+1-p
    0 ≤ 1/r ∧ 1/r ≤ 1 ∧ f (1/r) = D/2+1-2/(3*r) ∧
      ∀ p, 0 ≤ p → f (1/r) ≤ f p := by
  intro r f
  have hr : 1 ≤ r := (Real.one_le_sqrt.mpr (by linarith))
  have e : D = 2*r^2/3 := by unfold r; rw [Real.sq_sqrt (by linarith)]; ring
  have hp : 0 < r := by linarith
  refine ⟨by positivity,(div_le_iff₀ hp).mpr (by linarith),?_,?_⟩
  · change D/2*(1+(1/r)^3)+1-1/r = _
    rw [e]; field_simp; ring
  intro p hp'
  have eq : f p - f (1/r) = (p*r-1)^2*(p*r+2)/(3*r) := by
    unfold f
    rw [e]; field_simp; ring
  exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ (p*r-1)^2*(p*r+2)/(3*r)))

end RhoFloor.Track95
