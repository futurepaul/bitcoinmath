module

public import RhoFloor.Frontier.Track66SwappedSum
public import RhoFloor.Frontier.Track66BallIndicator
public import RhoFloor.Frontier.Track66Kikuchi
public import Mathlib.Algebra.MvPolynomial.Degrees
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60 MvPolynomial

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
    simp [sign,show (1:Bit)+1=0 by decide]

def gold (x : Dial 5) := sign (x 0*x 1 + x 2 + x 3 + x 4)
def restrictOne (y : Dial 4) : Dial 5 := Fin.cons 1 y
def parity (y : Dial 4) := ∏ i, sign (y i)

theorem gold_restrict (y : Dial 4) : gold (restrictOne y) = parity y := by
  change sign (1*y 0 + y 1 + y 2 + y 3) = _
  rw [one_mul, sign_add, sign_add, sign_add, parity]
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, prod_empty, mul_one, mul_assoc]
  rfl

private theorem missing (s : Fin 5 →₀ ℕ) (h : s.sum (fun _ n => n) ≤ 3) :
    ∃ i : Fin 4, i.succ ∉ s.support := by
  by_contra! ht
  have hc : s.support.card ≤ 3 := by
    apply le_trans _ h
    simpa [Finsupp.sum] using (sum_le_sum (s := s.support) (f := fun _ => 1) (g := fun i => s i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  have hs : univ.image (Fin.succ (n := 4)) ⊆ s.support := by
    rintro _ h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ht i
  have hh := (card_le_card hs).trans hc
  rw [card_image_of_injective _ (Fin.succ_injective _), card_univ, Fintype.card_fin] at hh
  omega

private theorem cancel_monomial (s : Fin 5 →₀ ℕ) (a : ℝ) (i : Fin 4) (hi : i.succ ∉ s.support) :
    ∑ y : Dial 4, parity y * eval (sign ∘ restrictOne y) (monomial s a) = 0 := by
  let e := Equiv.addRight (Pi.single i 1 : Dial 4)
  have hg (y : Dial 4) (j) (hj : j ≠ i) : e y j = y j := by
    simp [e, hj]
  have hp (y : Dial 4) : parity (e y) = -parity y := by
    have h1 : sign (e y i) = -sign (y i) := by
      change sign (y i + (Pi.single i 1 : Dial 4) i) = _
      rw [Pi.single_eq_same, sign_add, show sign 1 = -1 by simp [sign], mul_neg_one]
    unfold parity
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j => sign (y j)) (mem_univ i),
      h1, neg_mul]
    congr 2
    exact prod_congr rfl fun j hj => by rw [hg y j (mem_erase.mp hj).1]
  have hm (y : Dial 4) : eval (sign ∘ restrictOne (e y)) (monomial s a) =
      eval (sign ∘ restrictOne y) (monomial s a) := by
    rw [eval_monomial, eval_monomial]
    congr 1
    apply Finsupp.prod_congr
    intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hn : j ≠ i := by rintro rfl; contradiction
      simp [restrictOne, hg y j hn]
  have he := Equiv.sum_comp e (fun y => parity y * eval (sign ∘ restrictOne y) (monomial s a))
  simp only [hp,hm,neg_mul,sum_neg_distrib] at he
  linarith only [he]

theorem goldreich5_orthogonal (P : MvPolynomial (Fin 5) ℝ) (hd : P.totalDegree ≤ 3) :
    ∑ y : Dial 4, parity y * eval (sign ∘ restrictOne y) P = 0 := by
  rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro s hs
  obtain ⟨i,hi⟩ := missing s ((le_totalDegree hs).trans hd)
  exact cancel_monomial s _ i hi

theorem goldreich5_no_deg3_ptf (P : MvPolynomial (Fin 5) ℝ) (hd : P.totalDegree ≤ 3) :
    (∃ x : Dial 5, x 0 = 1 ∧ gold x * eval (sign ∘ x) P ≤ 0) ∧
    1 ≤ univ.sup' univ_nonempty (fun x : Dial 5 => |gold x - eval (sign ∘ x) P|) := by
  obtain ⟨y,_,hy⟩ := exists_le_of_sum_le (g := fun _ => (0:ℝ)) univ_nonempty
    ((goldreich5_orthogonal P hd).trans (by simp)).le
  rw [← gold_restrict] at hy
  refine ⟨⟨restrictOne y,rfl,hy⟩,?_⟩
  apply le_trans _ (le_sup' _ (mem_univ (restrictOne y)))
  unfold gold sign at hy ⊢
  split at hy <;> rename_i hh <;> simp only [hh, ↓reduceIte] <;>
    first | exact le_trans (by linarith) (le_abs_self _) | exact le_trans (by linarith) (neg_le_abs _)

def bitReal (a : Bit) : ℝ := if a = 0 then 0 else 1

theorem goldreich5_oneSided_sandwich_le (a b c d e γ : Bit) (σ : ℝ) (hs : σ^2 = 1) :
    let T := σ * sign γ * sign c * sign d * sign e
    let g := σ * sign (a*b+c+d+e+γ)
    g ≤ T + 2 * bitReal a * bitReal b ∧
      g ≤ -T + 2 * (1 - bitReal a * bitReal b) := by
  intro T g
  have ht : T^2 = 1 := by simp [T,mul_pow,sign_sq,hs]
  have hg : g = T * sign (a*b) := by
    simp only [g,T,sign_add]
    ring
  rw [hg]
  rcases sq_eq_one_iff.mp ht with ht|ht <;> rcases bit_cases a with rfl|rfl <;>
    rcases bit_cases b with rfl|rfl <;> norm_num [ht,sign,bitReal]

theorem goldreich5_middle_band {N : ℕ} (T B : Fin N → ℝ)
    (hs : ∀ i, 1 ≤ T i + 2*B i ∧ 1 ≤ -T i + 2*(1-B i))
    (ht : |∑ i, T i| < (N:ℝ)/4) :
    3*(N:ℝ)/8 ≤ ∑ i, B i ∧ ∑ i, B i ≤ 5*(N:ℝ)/8 := by
  have hl := sum_le_sum (s := univ) fun i _ => (hs i).1
  have hu := sum_le_sum (s := univ) fun i _ => (hs i).2
  simp only [sum_add_distrib, sum_neg_distrib, ← Finset.mul_sum, sum_sub_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hl hu
  constructor <;> linarith only [hl,hu,(abs_lt.mp ht).1,(abs_lt.mp ht).2]
