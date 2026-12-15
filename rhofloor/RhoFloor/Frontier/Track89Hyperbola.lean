module

public import RhoFloor.Frontier.Track89Tensor

@[expose] public section
namespace RhoFloor.Track89

open Finset
noncomputable section

abbrev Slot (r : ℕ) := Fin (2*r-3)
abbrev Address (n : ℕ) := (Option (Fin n) × Option (Fin n))
abbrev Wire (n r : ℕ) := Slot r × Address n
abbrev Seed (n : ℕ) :=
  (Fin n → Bool) × (Fin n → Bool) × (Fin n × Fin n → Bool)

variable {n r : ℕ}

def coin (p : ℝ) (b : Bool) := if b then p else 1-p

def seedWeight (x : Seed n) := tensor (coin (2/3)) x.1 * tensor (coin (3/4)) x.2.1 *
  tensor (coin (1/2)) x.2.2

theorem seed_normal : ∑ x : Seed n, seedWeight x = 1 := by
  have h (p : ℝ) : ∑ b, coin p b = 1 := by simp [coin]
  simp only [Fintype.sum_prod_type,seedWeight,← mul_sum,tensor_one _ (h _),mul_one]

theorem seed_pos (x : Seed n) : 0 ≤ seedWeight x := by
  have a (p : ℝ) (h : 0 ≤ p) (g : p ≤ 1) (b : Bool) : 0 ≤ coin p b := by
    cases b <;> simp [coin,h,g]
  exact mul_nonneg (mul_nonneg
    (prod_nonneg (fun _ _ => a _ (by norm_num) (by norm_num) _))
    (prod_nonneg (fun _ _ => a _ (by norm_num) (by norm_num) _)))
    (prod_nonneg (fun _ _ => a _ (by norm_num) (by norm_num) _))

def privateIndex (k : Slot r) : Prop := 0 < k.val ∧ k.val+1 < 2*r-3 ∧ k.val%2 = 0

def isMask (a : Wire n r) := a.2.1.isSome ∧ a.2.2.isSome

def spinValue (a : Wire n r) (x : Seed n) : ℝ := by
  classical
  exact if (match a.2 with
    | (some i,some j) =>
      if privateIndex a.1 then x.2.2 (i,j) else x.1 i && x.2.1 j
    | (some i,none) => x.1 i
    | (none,some j) => x.2.1 j
    | (none,none) => false) then -1 else 1

theorem spin_unit (a : Wire n r) (x : Seed n) : spinValue a x ^ 2 = 1 := by
  unfold spinValue
  split <;> norm_num

theorem seed_factor (f : (Fin n → Bool) → ℝ) (g : (Fin n → Bool) → ℝ)
    (h : (Fin n × Fin n → Bool) → ℝ) :
    average seedWeight (fun x : Seed n => f x.1*g x.2.1*h x.2.2) =
      average (tensor (coin (2/3))) f * average (tensor (coin (3/4))) g *
        average (tensor (coin (1/2))) h := by
  rw [mul_assoc]
  simp only [average,seedWeight,Fintype.sum_prod_type,sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  ring

theorem mask_fair (a : Wire n r) (ha : isMask a) :
    average seedWeight (spinValue a) = 0 := by
  classical
  obtain ⟨k,(_|i),(_|j)⟩ := a <;> simp [isMask] at ha
  let f (b : Bool) : ℝ := if b then 1 else 0
  have hc (p : ℝ) : ∑ b, coin p b = 1 := by simp [coin]
  have ht (p : ℝ) : average (coin p) f = p := by simp [average,f,coin]
  have lemmaBit (a b : Bool) : (if a && b then -1 else 1 : ℝ) = 1-2*(f a*f b) := by
    cases a <;> cases b <;> norm_num [f]
  have sub (g : Seed n → ℝ) (hg : average seedWeight g = 1/2) :
      average seedWeight (fun x => 1-2*g x) = 0 := by
    simp only [average,mul_sub,mul_one,mul_left_comm _ (2:ℝ),sum_sub_distrib,← mul_sum,
      seed_normal] at hg ⊢
    linarith
  by_cases hk : privateIndex k
  · have e : spinValue ((k,some i,some j) : Wire n r) =
        fun x => 1-2*(1*1*f (x.2.2 (i,j))) := by
      funext x
      simp [spinValue,hk]
      cases x.2.2 (i,j) <;> norm_num [f]
    rw [e]
    apply sub
    rw [seed_factor (fun _ => 1) (fun _ => 1) (fun x => f (x (i,j))),
      tensor_eval _ _ (hc _) _,ht]
    simp [average,tensor_one _ (hc _)]
  have e : spinValue ((k,some i,some j) : Wire n r) =
      fun x => 1-2*(f (x.1 i)*f (x.2.1 j)*1) := by
    funext x
    simpa [spinValue,hk] using lemmaBit (x.1 i) (x.2.1 j)
  rw [e]
  apply sub
  rw [seed_factor (fun x => f (x i)) (fun x => f (x j)) (fun _ => 1),
    tensor_eval _ _ (hc _) _,tensor_eval _ _ (hc _) _,ht,ht]
  norm_num [average,tensor_one _ (hc _)]
