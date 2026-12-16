module

public import RhoFloor.Frontier.Track88Transfer

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

def digit (x : F) : ℤ := if x = 0 then 0 else 1
def paritySign (x : F) : ℤ := 1 - 2*digit x

variable {D : ℕ} {I J : Type}

def mon (x : Cube D) (s : Finset (Fin D)) := ∏ i ∈ s, digit (x i)
def masks (D p : ℕ) := (univ : Finset (Fin D)).powerset.filter (fun s => s.card < p)

theorem character_prod (x y : Cube D) :
    paritySign (dot x y) = ∏ i, (1 + (-2)*digit (x i)*digit (y i)) := by
  unfold dot
  generalize (univ : Finset (Fin D)) = s
  induction s using Finset.induction_on with
  | empty => simp [paritySign,digit]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,← ih]
    exact (show ∀ a b c : F, paritySign (a*b+c) =
      (1 + (-2)*digit a*digit b)*paritySign c by decide) _ _ _

theorem arbitrary_phase {n k : ℕ} (l : Cube n → F) (r : Cube k → F)
    (f : Cube n → Cube k) (g : Cube k → Cube n) (a : Cube n) (b : Cube k) :
    paritySign (l a+r b+dot (f a) b+dot a (g b)) =
      paritySign (l a)*paritySign (r b)*
        paritySign (dot (Fin.append (f a) a) (Fin.append b (g b))) := by
  have e : dot (Fin.append (f a) a) (Fin.append b (g b)) = dot (f a) b + dot a (g b) := by
    simp [dot,Fin.sum_univ_add]
  rw [e]
  exact (show ∀ i j x y : F, paritySign (i+j+x+y) =
    paritySign i * paritySign j * paritySign (x+y) by decide) _ _ _ _

private theorem expand_pair (x y : Cube D) :
    paritySign (dot x y) =
      ∑ s ∈ (univ : Finset (Fin D)).powerset, (-2:ℤ)^s.card * mon x s * mon y s := by
  rw [character_prod,prod_one_add]
  simp only [prod_mul_distrib,prod_const,mon]

def bucket (A : Finset I) (B : Finset J) (a : I → ℤ) (b : J → ℤ)
    (u : I → Cube D) (v : J → Cube D) :=
  ∑ i ∈ A, ∑ j ∈ B, a i*b j*paritySign (dot (u i) (v j))

def moments (A : Finset I) (B : Finset J) (a : I → ℤ) (b : J → ℤ)
    (u : I → Cube D) (v : J → Cube D) (s : Finset (Fin D)) :=
  (-2:ℤ)^s.card * (∑ i ∈ A, a i*mon (u i) s) * (∑ j ∈ B, b j*mon (v j) s)

theorem bucket_exact (A : Finset I) (B : Finset J) (a : I → ℤ) (b : J → ℤ)
    (u : I → Cube D) (v : J → Cube D) :
    bucket A B a b u v = ∑ s ∈ (univ : Finset (Fin D)).powerset, moments A B a b u v s := by
  unfold bucket
  simp_rw [expand_pair,mul_sum]
  rw [sum_comm]
  -- Move the monomial index to the front, then factor the two local sums.
  simp_rw [sum_comm (s := A) (t := (univ : Finset (Fin D)).powerset)]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  simp only [moments,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem bucket_mod (A : Finset I) (B : Finset J) (a : I → ℤ) (b : J → ℤ)
    (u : I → Cube D) (v : J → Cube D) (k : ℕ) :
    bucket A B a b u v ≡ ∑ s ∈ masks D (2*k+2), moments A B a b u v s [ZMOD 2^(2*k+2)] := by
  rw [bucket_exact,masks,sum_filter,Int.modEq_iff_dvd,← sum_sub_distrib]
  apply dvd_sum
  intro s _
  split
  · simp
  next h =>
    rw [zero_sub,dvd_neg]
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_left
    exact dvd_trans (pow_dvd_pow_of_dvd (by decide : (2:ℤ) ∣ -2) _)
      (pow_dvd_pow _ (le_of_not_gt h))

theorem bucket_bound (A : Finset I) (B : Finset J) (a : I → ℤ) (b : J → ℤ)
    (u : I → Cube D) (v : J → Cube D) (k : ℕ)
    (ha : ∀ i ∈ A, |a i| ≤ 1) (hb : ∀ j ∈ B, |b j| ≤ 1)
    (hA : A.card ≤ 2^k) (hB : B.card ≤ 2^k) :
    |bucket A B a b u v| ≤ 2^(2*k) := by
  have h (x : F) : |paritySign x| = 1 := by revert x; decide
  refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ _i ∈ A, ∑ _j ∈ B, (1:ℤ)) ?_ ?_)
  · refine sum_le_sum fun i hi => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul,h,mul_one,abs_mul]
    exact (mul_le_mul_of_nonneg_right (ha i hi) (abs_nonneg _)).trans (by simpa using hb j hj)
  simp only [sum_const,nsmul_eq_mul,mul_one,two_mul,pow_add]
  exact_mod_cast Nat.mul_le_mul hA hB

theorem centered_unique (k : ℕ) (x y : ℤ) (hx : |x| ≤ 2^(2*k)) (hy : |y| < 2^(2*k+1))
    (h : x ≡ y [ZMOD 2^(2*k+2)]) : x = y := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp h)
  rw [pow_add,pow_one] at hy
  rw [pow_add]
  rw [abs_le] at hx
  rw [abs_lt] at hy
  have hp : (0:ℤ) < 2^(2*k) := by positivity
  norm_num
  omega

end RhoFloor.Track95
