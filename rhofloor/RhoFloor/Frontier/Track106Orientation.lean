module
public import RhoFloor.Frontier.Track106Cuts

@[expose] public section
noncomputable section
namespace RhoFloor.Track106
open Finset Real

variable {n : ℕ}

abbrev Signs (n : ℕ) := Fin n → Bool

def avg (f : Signs n → ℝ) := (∑ x, f x)/(2:ℝ)^n

def fixSign (f : Signs (n+1) → ℝ) (b : Bool) : Signs n → ℝ := fun x => f (Fin.cons b x)

def ChangesFour (f : Signs n → ℝ) : Prop :=
  ∀ x y i, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 4

theorem avg_split (f : Signs (n+1) → ℝ) :
    avg f = (avg (fixSign f true) + avg (fixSign f false))/2 := by
  unfold avg
  rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)) f,Fintype.sum_prod_type,
    Fintype.sum_bool,pow_succ,← add_div,div_div]
  rfl

theorem sign_gap (f : Signs (n+1) → ℝ) (h : ChangesFour f) :
    |avg (fixSign f true) - avg (fixSign f false)| ≤ 4 := by
  unfold avg
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^n),div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  have t (x : Signs n) : |fixSign f true x - fixSign f false x| ≤ 4 := by
    apply h _ _ 0
    intro i hi
    cases i using Fin.cases
    · contradiction
    simp
  simpa [Signs,mul_comm] using sum_le_sum (s := univ) fun x _ => t x

theorem sign_mgf (f : Signs n → ℝ) (h : ChangesFour f) (t : ℝ) :
    avg (fun x => exp (t*(avg f-f x))) ≤ exp (2*n*t^2) := by
  induction n with
  | zero => simp [avg,Signs]
  | succ n ih =>
    let g := fixSign f
    have sub (b : Bool) : ChangesFour (g b) := by
      intro x y i agree
      apply h _ _ i.succ
      intro j hj
      cases j using Fin.cases
      · simp
      simp only [Fin.cons_succ]
      exact agree _ (fun e => hj (congrArg Fin.succ e))
    have branch (b : Bool) :
        avg (fixSign (fun x => exp (t*(avg f-f x))) b) ≤
          exp (t*(avg f-avg (g b))) * exp (2*n*t^2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (ih _ (sub b)) (exp_pos _).le)
      unfold avg
      rw [← mul_div_assoc,mul_sum]
      apply le_of_eq
      congr 1
      apply sum_congr rfl
      intro x _
      rw [← exp_add]
      unfold g fixSign
      dsimp only
      apply congrArg Real.exp; ring
    rw [avg_split]
    apply le_trans (div_le_div_of_nonneg_right (add_le_add (branch true) (branch false)) (by norm_num))
    rw [← add_mul,mul_div_right_comm]
    have e := fair_increment (avg (g true)) (avg (g false)) (-t) (sign_gap f h)
    have a : avg f = (avg (g true)+avg (g false))/2 := avg_split f
    rw [neg_sq,← a] at e
    simp only [neg_mul,← mul_neg,neg_sub] at e
    apply (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans
    rw [← exp_add]; push_cast; exact le_of_eq (by congr 1; ring)

theorem orientation_tail (f : Signs n → ℝ) (h : ChangesFour f) (hn : 0 < n)
    (u : ℝ) (hu : 0 ≤ u) :
    avg (fun x => if f x < avg f-u then 1 else 0) ≤ exp (-(u^2)/(8*n)) := by
  let t := u/(4*n)
  have ht : 0 ≤ t := by unfold t; positivity
  apply le_of_mul_le_mul_right _ (exp_pos (t*u))
  rw [← exp_add,show -(u^2)/(8*n)+t*u = 2*n*t^2 by unfold t; field_simp; ring]
  apply le_trans _ (sign_mgf f h t)
  unfold avg
  rw [div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  split
  · rw [one_mul,exp_le_exp]; exact mul_le_mul_of_nonneg_left (by linarith) ht
  rw [zero_mul]; exact (exp_pos _).le

theorem simultaneous_flattening {I : Type} [Fintype I] (f : I → Signs n → ℝ)
    (h : ∀ i, ChangesFour (f i)) (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u)
    (mean : ∀ i, 2*u ≤ avg (f i))
    (few : (Fintype.card I : ℝ) * exp (-(u^2)/(8*n)) < 1) :
    ∃ x, ∀ i, u ≤ f i x := by
  have a := simultaneous_choice (fun _ : Signs n => 1/(2:ℝ)^n) (fun _ => by positivity)
    (by simp [Signs]) (fun i x => f i x < avg (f i)-u) (fun _ => exp (-(u^2)/(8*n)))
    (fun i => by
      have e := orientation_tail _ (h i) hn u hu
      unfold avg at e
      simpa only [avg,sum_div,ite_div,zero_div] using e)
    (by simpa using few)
  obtain ⟨x,hx⟩ := a
  exact ⟨x,fun i => by linarith [mean i,le_of_not_gt (hx i)]⟩

def imbalance (x : Signs n) := ∑ i, if x i then (1:ℝ) else -1

theorem sign_moments (n : ℕ) :
    avg (fun x : Signs n => imbalance x ^ 2) = n ∧
    avg (fun x : Signs n => imbalance x ^ 4) = 3*(n:ℝ)^2 - 2*n := by
  induction n with
  | zero => simp [avg,imbalance]
  | succ n ih =>
    have pair (k : ℕ) :
        avg (fun x : Signs (n+1) => imbalance x ^ k) =
        avg (fun x : Signs n => ((imbalance x+1)^k+(imbalance x-1)^k)/2) := by
      rw [avg_split]
      unfold avg
      rw [← add_div,← sum_add_distrib,div_right_comm, sum_div]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      simp [fixSign,imbalance,Fin.sum_univ_succ,sub_eq_add_neg,add_comm]
    rw [pair 2,pair 4]
    simp_rw [(sign_step _ 1).1,(sign_step _ 1).2]
    have e : (∑ _ : Signs n, (1:ℝ)) = 2^n := by simp [Signs]
    unfold avg at *
    obtain ⟨a,b⟩ := ih
    simp only [one_pow,mul_one,sum_add_distrib,e,← mul_sum,add_div,div_self (by positivity : (2:ℝ)^n ≠ 0),
      mul_div_assoc,a,b]
    push_cast
    constructor <;> ring

theorem sign_absolute (hn : 0 < n) :
    √((n:ℝ)/3) ≤ avg (fun x : Signs n => |imbalance x|) := by
  let f := fun x : Signs n => |imbalance x|
  have nf (x) : 0 ≤ f x := abs_nonneg _
  have second : avg (fun x => f x ^ 2) = n := by simpa [f] using (sign_moments n).1
  have four : avg (fun x => f x ^ 4) = 3*(n:ℝ)^2-2*n := by
    simpa [f,show ∀ x : ℝ, |x|^4 = x^4 from fun x => by
      rw [show 4 = 2*2 by rfl,pow_mul,sq_abs,pow_mul]] using (sign_moments n).2
  have cs (a b : Signs n → ℝ) :
      avg (fun x => a x * b x)^2 ≤ avg (fun x => a x^2) * avg (fun x => b x^2) := by
    unfold avg
    rw [div_pow,div_mul_div_comm,← pow_two]
    exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ a b) (by positivity)
  have a := cs (fun x => √(f x)) (fun x => √(f x)*f x)
  have eq (x) : √(f x)*(√(f x)*f x) = f x^2 := by rw [← mul_assoc,← pow_two,sq_sqrt (nf x),pow_two]
  simp_rw [eq,second,mul_pow,sq_sqrt (nf _),show ∀ t : ℝ, t*t^2 = t^3 from fun t => by ring] at a
  have b := cs f (fun x => f x^2)
  simp_rw [second,show ∀ t : ℝ, t*t^2 = t^3 from fun t => by ring,
    show ∀ t : ℝ, (t^2)^2 = t^4 from fun t => by ring,four] at b
  have nn : 0 ≤ avg f := div_nonneg (sum_nonneg fun i _ => nf i) (by positivity)
  exact fourth_moment (by positivity) nn
    (div_nonneg (sum_nonneg fun i _ => pow_nonneg (nf i) 3) (by positivity)) a b (by linarith)

theorem cubic_tail {N M u : ℝ} (hn : 0 < N) (hm : 0 < M)
    (edges : 2*(n:ℝ) = 3*N) (half : u = N/(2*√(6*M))) :
    exp (-(u^2)/(8*n)) = exp (-N/(288*M)) := by
  rw [half,div_pow,mul_pow,sq_sqrt (by positivity),show (n:ℝ) = 3*N/2 by linarith]
  congr 1
  field_simp
  ring

end RhoFloor.Track106
