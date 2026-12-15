module

public import RhoFloor.Frontier.Track88Truncation
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {B : ℕ}

def charBlock (a x : Block) : ℂ := if (a ∩ x).card % 2 = 0 then 1 else -1

def blockSum (f : Block → ℂ) (a : Block) := ∑ x, f x * charBlock a x

def singletons : Finset Block := powersetCard 1 univ

theorem singleton_zero {a : Block} (ha : a ∈ singletons) :
    blockSum (fun x => phase x - adjust x) a = 0 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp ha).2
  rw [← cancel_singleton i]
  unfold blockSum singletonSum
  apply sum_congr (by ext; simp)
  intro x _
  by_cases h : i ∈ x
  · rw [charBlock,inter_eq_left.mpr (singleton_subset_iff.mpr h)]
    simp [h]
  · have e : {i} ∩ x = (∅ : Block) := by ext y; by_cases hy : y = i <;> simp [hy,h]
    simp [charBlock,e,h]

theorem trimmed_transform (t : ℕ) (a : Fin B → Block) (H G : Block → ℂ) :
    ∑ x : Fin B → Block, trimmed t (H ∘ x) (G ∘ x) * ∏ i, charBlock (a i) (x i) =
      trimmed t (blockSum H ∘ a) (blockSum G ∘ a) := by
  unfold trimmed
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  let f := fun (i : Fin B) => if i ∈ s then H else G
  have partition (v w : Fin B → ℂ) :
      (∏ i, if i ∈ s then v i else w i) = (∏ i ∈ s, v i)*∏ i ∈ univ \ s, w i := by
    rw [prod_ite,filter_mem_eq_inter,univ_inter]
    have e : (univ.filter fun i => i ∉ s) = univ \ s := by ext; simp
    rw [e]
  simp_rw [← partition]
  have e := tensor_sum f (fun i => charBlock (a i))
  simpa [f,ite_apply,blockSum,ite_mul,sum_ite_irrel] using e

theorem truncated_support (t : ℕ) (a : Fin B → Block)
    (ha : t < (univ.filter fun i => a i ∈ singletons).card) :
    (∑ x : Fin B → Block, trimmed t (adjust ∘ x) ((fun y => phase y-adjust y) ∘ x) *
      ∏ i, charBlock (a i) (x i)) = 0 := by
  rw [trimmed_transform]
  exact singleton_support _ _ _ _ ha (fun _ hi => singleton_zero (mem_filter.mp hi).2)

theorem candidate_budget (B t r : ℕ) (ht : (t:ℝ) ≤ 15/16 * deleted * B) :
    (2:ℝ)^r * (univ.filter (fun x : Fin B → Block =>
      (univ.filter fun i => x i ∈ singletons).card ≤ t)).card ≤
      (2:ℝ)^(75*B+r) * Real.exp (-(75*B)/(2:ℝ)^84) := by
  have hc : singletons.card = 75 := by simp [singletons]
  rw [mask_count B t singletons hc,pow_add,mul_comm ((2:ℝ)^(75*B)) (2^r),mul_assoc]
  have h := markov_masks B t deleted (by unfold deleted; positivity) (by norm_num [deleted]) ht
  rw [neg_mul,neg_div,saved_bits,← neg_div] at h
  gcongr

theorem root_filter (j : ℕ) : (1 + 2*(root3^j).re)/3 = if j%3 = 0 then (1:ℝ) else 0 := by
  have e : root3^3 = 1 := by
    linear_combination (root3-1) * phase_norms.2.2.2
  have eq : root3^j = root3^(j%3) := by
    conv_lhs => rw [← Nat.mod_add_div j 3,pow_add,pow_mul,e,one_pow,mul_one]
  rw [eq]
  have h : j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 := by omega
  have k := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rcases h with h|h|h <;> norm_num [h,sq,root3]
  nlinarith

end RhoFloor.Track88
