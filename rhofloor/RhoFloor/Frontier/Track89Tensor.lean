module

public import RhoFloor.Frontier.Track89Extension
public import RhoFloor.Frontier.Track89Frame

@[expose] public section
namespace RhoFloor.Track89

open Finset
noncomputable section

variable {I X : Type} [Fintype I] [Fintype X]

def average (p f : X → ℝ) := ∑ x, p x * f x

def tensor (p : X → ℝ) (x : I → X) := ∏ i, p (x i)

theorem average_nonneg (p f : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ average p f := sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)

section
variable [DecidableEq I]

theorem tensor_split (p : X → ℝ) (f : I → X → ℝ) :
    average (tensor p) (fun x : I → X => ∏ i, f i (x i)) = ∏ i, average p (f i) := by
  classical
  simp only [average,tensor,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : I => X) (fun i x => p x * f i x)).symm

theorem tensor_one (p : X → ℝ) (h : ∑ x, p x = 1) :
    ∑ x : I → X, tensor p x = 1 := by
  simpa [average,h] using tensor_split p (fun _ : I => fun _ => 1)

theorem tensor_eval (p f : X → ℝ) (h : ∑ x, p x = 1) (i : I) :
    average (tensor p) (fun x => f (x i)) = average p f := by
  classical
  let F := fun j : I => fun x : X => if i = j then f x else 1
  have a (x : I → X) : (∏ j, F j (x j)) = f (x i) :=
    Fintype.prod_ite_eq i (fun j => f (x j))
  have b (j) : average p (F j) = if i = j then average p f else 1 := by
    by_cases e : i = j <;> simp [average,F,e,h]
  simpa only [a,b,Fintype.prod_ite_eq] using tensor_split p F

theorem tensor_zero (p f g h : X → ℝ) (i j k : I) (hij : i ≠ j) (hik : i ≠ k)
    (hf : average p f = 0) :
    average (tensor p) (fun x => f (x i)*g (x j)*h (x k)) = 0 := by
  classical
  let F := fun l : I => fun x : X => (if i = l then f x else 1)*
    (if j = l then g x else 1)*(if k = l then h x else 1)
  have e (x : I → X) : (∏ l, F l (x l)) = f (x i)*g (x j)*h (x k) := by
    simp only [F,prod_mul_distrib,Fintype.prod_ite_eq]
  have hi : average p (F i) = 0 := by simpa [F,Ne.symm hij,Ne.symm hik] using hf
  have hs := tensor_split p F
  simp only [e] at hs
  rw [hs]
  exact prod_eq_zero (mem_univ i) hi
end

theorem probability_budget (p f g : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (hf : ∀ x, f x ^ 2 = 1) (hg : ∀ x, g x ^ 2 = 1) (hz : average p f = 0)
    (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    0 ≤ 1+a*average p g + b*average p (fun x => f x*g x) := by
  have e := average_nonneg p (fun x => (1+a*g x)*(1+a*b*f x)) hp (by
    intro x
    apply mul_nonneg
    · rcases sq_eq_one_iff.mp (show (a*g x)^2 = 1 by rw [mul_pow,ha,hg,one_mul]) with h|h <;> linarith
    rcases sq_eq_one_iff.mp (show (a*b*f x)^2 = 1 by simp [mul_pow,ha,hb,hf]) with h|h <;> linarith)
  have eq (x) : p x*((1+a*g x)*(1+a*b*f x)) =
      p x+a*(p x*g x)+b*(p x*(f x*g x))+a*b*(p x*f x) := by
    linear_combination p x*b*f x*g x*ha
  simp only [average,eq,sum_add_distrib,← mul_sum,hn] at e
  unfold average at hz ⊢
  rwa [hz,mul_zero,add_zero] at e

theorem affine_psd (p : X → ℝ) (h : ∀ x, 0 ≤ p x) (z : I → X → ℝ) (c : ℝ) (a : I → ℝ) :
    0 ≤ average p (fun x => (c + ∑ i, a i*z i x)^2) :=
  average_nonneg _ _ h (fun _ => sq_nonneg _)
