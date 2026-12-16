module
public import RhoFloor.Frontier.Track109Ranks
public import RhoFloor.Frontier.Track109Width

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset Matrix
open scoped Classical

variable {A B I J Ω K : Type} [Fintype A] [Fintype B] [Fintype Ω]

/-- Reindex each internal assignment by boundary, left and right bits.
The two factors can each be products of any number of local tables. -/
theorem cut_product [Field K] (k : ℕ) (split : Ω ≃ (Fin k → Bool) × A × B)
    (M : Matrix I J K) (L : I → (Fin k → Bool) → A → K)
    (R : J → (Fin k → Bool) → B → K)
    (eq : ∀ i j, M i j = ∑ x, L i (split x).1 (split x).2.1 * R j (split x).1 (split x).2.2) :
    Factors K k M := by
  refine ⟨of (fun i z => ∑ a, L i z a),of (fun z j => ∑ b, R j z b),?_⟩
  ext i j
  rw [eq,split.sum_comp (fun x => L i x.1 x.2.1 * R j x.1 x.2.2)]
  simp only [Fintype.sum_prod_type,Matrix.mul_apply,of_apply,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_comm

theorem positive_completion (n k : ℕ) (L R : (Fin k → Bool) → Strings → ℝ)
    (pos : ∀ z x, 0 ≤ L z x ∧ 0 ≤ R z x)
    (zero : ∀ x y, x.length = n → y.length = n → hits x y = 1 → ∑ z, L z x * R z y = 0)
    (one : ∀ x y, x.length = n → y.length = n → hits x y = 0 → ∑ z, L z x * R z y = 1) :
    3^n ≤ 2^k * 2^n := by
  let u := fun z x => decide (0 < L z x)
  let v := fun z x => decide (0 < R z x)
  have h (x y : Strings) (z) := mul_nonneg (pos z x).1 (pos z y).2
  have avoid (z) (_ : z ∈ univ) (x y) (hx : List.length x = n)
      (hy : List.length y = n) (e : hits x y = 1) : (u z x && v z y) = false := by
    by_contra! t
    obtain ⟨a,b⟩ : 0 < L z x ∧ 0 < R z y := by simpa [u,v] using t
    exact (zero x y hx hy e).not_gt
      ((mul_pos a b).trans_le (single_le_sum (fun i _ => h x y i) (mem_univ z)))
  have cover (x y) (hx : List.length x = n) (hy : List.length y = n) (e : hits x y = 0) :
      1 ≤ ∑ z, area (u z) (v z) x y := by
    have positive := (show (0:ℝ) < 1 by norm_num).trans_eq (one x y hx hy e).symm
    obtain ⟨z,mem,g⟩ := (sum_pos_iff_of_nonneg (fun z _ => h x y z)).mp positive
    have a := pos_of_mul_pos_left g (pos z y).2
    have b := pos_of_mul_pos_right g (pos z x).1
    apply le_trans _ (single_le_sum (s := univ) (f := fun i => area (u i) (v i) x y)
      (fun _ _ => Nat.zero_le _) mem)
    simp [area,u,v,a,b]
  simpa using unique_completion univ n u v avoid cover

/-- Sum the payments of singleton transcripts that survive a second mark.
Neighbours list all eligible second cells, including the opposite-bank case. -/
theorem query_payment [Fintype I] [Fintype J] (weight : I → J → ℝ)
    (live : I → J → Finset I) (D : ℕ)
    (nn : ∀ i j, 0 ≤ weight i j) (unit : ∀ i, ∑ j, weight i j = 1)
    (size : ∀ i j, D ≤ #(live i j)) :
    (Fintype.card I : ℝ)*D ≤
      ∑ i, ∑ z, ∑ j, if z ∈ live i j then weight i j else 0 := by
  have per (i) : (D:ℝ) ≤ ∑ z, ∑ j, if z ∈ live i j then weight i j else 0 := by
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    calc
      (D:ℝ) = ∑ j, D*weight i j := by rw [← mul_sum,unit,mul_one]
      _ ≤ _ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast size i j) (nn i j)
  simpa using sum_le_sum (s := univ) fun i _ => per i

theorem singleton_depth [Fintype I] [Fintype J] (weight : I → J → ℝ)
    (live : I → J → Finset I) {m q : ℕ} (count : Fintype.card I = m) (many : 2 ≤ m)
    (nn : ∀ i j, 0 ≤ weight i j) (unit : ∀ i, ∑ j, weight i j = 1)
    (size : ∀ i j, m-q ≤ #(live i j))
    (avoid : ∀ i j, i ∉ live i j)
    (pairs : ∀ i z, i ≠ z →
      (∑ j, if z ∈ live i j then weight i j else 0) +
      (∑ j, if i ∈ live z j then weight z j else 0) ≤ 1) : (m+2)/2 ≤ q := by
  let a := fun i z => ∑ j, if z ∈ live i j then weight i j else 0
  have pay : (m:ℝ)*(m-q:ℕ) ≤ ∑ i, ∑ z, a i z := by
    rw [← count] at *
    exact query_payment weight live _ nn unit size
  have pair (i z) : a i z + a z i ≤ if i = z then 0 else 1 := by
    split
    next e => subst z; simp [a,avoid]
    next ne => exact pairs i z ne
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun z _ => pair i z
  have row (i : I) : ∑ z, (if i = z then (0:ℝ) else 1) = (m:ℝ)-1 := by
    have e (z : I) : (if i = z then (0:ℝ) else 1) = 1 - (if i = z then 1 else 0) := by split <;> norm_num
    simp [e,sum_sub_distrib,count]
  simp only [row,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,count] at h
  rw [sum_comm (f := fun i z => a z i)] at h
  have p : m*(m-q)*2 ≤ m*(m-1) := by
    have z : (m:ℝ)*(m-q:ℕ)*2 ≤ m*(m-1:ℕ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast
      linarith
    exact_mod_cast z
  apply query_depth many
  rw [Nat.choose_two_right]
  omega

end RhoFloor.Track109
