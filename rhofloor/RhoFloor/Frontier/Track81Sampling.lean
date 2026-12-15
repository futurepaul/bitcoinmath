module

public import RhoFloor.Frontier.Track81Bernstein
public import RhoFloor.Frontier.Track81Decode

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

def enumerate : Fin 16 ≃ Four where
  toFun i := input i.val
  invFun x := ⟨encode x, (show ∀ y : Four, encode y < 16 by decide +kernel) x⟩
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def binomial (t : ℚ) (b : Bool) := if b then t else 1-t

private theorem expand_layers (p : ℕ) (t : ℚ) :
    (∑ x : Four, sign (table p x) * ∏ i, binomial t (x i)) = (controls p).atPoint t / 12 := by
  rw [← Equiv.sum_comp enumerate]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Fin.prod_univ_four,← add_assoc]
  change sign (p.testBit 0) * ((1-t) * (1-t) * (1-t) * (1-t)) +
    sign (p.testBit 1) * (t * (1-t) * (1-t) * (1-t)) +
    sign (p.testBit 2) * ((1-t) * t * (1-t) * (1-t)) +
    sign (p.testBit 3) * (t * t * (1-t) * (1-t)) +
    sign (p.testBit 4) * ((1-t) * (1-t) * t * (1-t)) +
    sign (p.testBit 5) * (t * (1-t) * t * (1-t)) +
    sign (p.testBit 6) * ((1-t) * t * t * (1-t)) +
    sign (p.testBit 7) * (t * t * t * (1-t)) +
    sign (p.testBit 8) * ((1-t) * (1-t) * (1-t) * t) +
    sign (p.testBit 9) * (t * (1-t) * (1-t) * t) +
    sign (p.testBit 10) * ((1-t) * t * (1-t) * t) +
    sign (p.testBit 11) * (t * t * (1-t) * t) +
    sign (p.testBit 12) * ((1-t) * (1-t) * t * t) +
    sign (p.testBit 13) * (t * (1-t) * t * t) +
    sign (p.testBit 14) * ((1-t) * t * t * t) +
    sign (p.testBit 15) * (t * t * t * t) + 0 = _
  simp only [Polygon.atPoint,controls,Int.cast_add,Int.cast_mul,signed_cast,Int.cast_one]
  push_cast
  ring

variable {M : Type} [Fintype M]

def countVal (x : Cube M) (b : Bool) := ∑ i, if x i = b then (1:ℚ) else 0

theorem samples (x : Cube M) (f : Four → ℚ) :
    (∑ w : Fin 4 → M, f (x ∘ w)) = ∑ s, f s * ∏ i, countVal x (s i) := by
  let D (s : Four) (i : Fin 4) (j : M) := if x j = s i then (1:ℚ) else 0
  have eq (s : Four) (w : Fin 4 → M) :
      (∏ i, D s i (w i)) = if x ∘ w = s then 1 else 0 := by
    split
    · rename_i h; subst s; simp [D]
    rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have e (s : Four) : (∏ i, countVal x (s i)) = ∑ w : Fin 4 → M, ∏ i, D s i (w i) :=
    Fintype.prod_sum (D s)
  simp_rw [e,Finset.mul_sum,eq,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s := (univ : Finset Four))]
  simp

variable [Nonempty M]

theorem law_of_four (x : Cube M) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ p,
      (∑ w : Fin 4 → M, sign (table p (x ∘ w))) =
        (Fintype.card (Fin 4 → M):ℚ) * ((controls p).atPoint t / 12) := by
  let n : ℚ := Fintype.card M
  have hn : 0 < n := by unfold n; positivity
  have h (b) : 0 ≤ countVal x b := by unfold countVal; apply sum_nonneg; intros; split <;> norm_num
  have total : countVal x false + countVal x true = n := by
    unfold countVal; rw [← sum_add_distrib]
    have e (i) : (if x i = false then (1:ℚ) else 0) + (if x i = true then 1 else 0) = 1 := by
      cases x i <;> simp
    simp [e,n]
  let t := countVal x true / n
  refine ⟨t,div_nonneg (h _) hn.le,(div_le_one hn).mpr (by linarith only [total,h false]),?_⟩
  have he (b) : countVal x b = n * binomial t b := by
    cases b <;> simp only [binomial,Bool.false_eq_true,ite_false,ite_true,t,mul_sub,mul_one,
      mul_div_cancel₀ _ hn.ne']; linarith only [total]
  intro p
  rw [samples x (fun s => sign (table p s)),← expand_layers,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  simp only [he,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_fun,Nat.cast_pow,n]
  ring
