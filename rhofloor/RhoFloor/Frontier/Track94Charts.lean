module

public import RhoFloor.Frontier.Track94Dual

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Submodule
variable {n m w d : ℕ} {I : Type}

theorem product_grade (s : Finset I) (a : I → Word (Cube n)) (g : I → ℕ)
    (h : ∀ i, a i ∈ inputs n ^ g i) :
    ∏ i ∈ s, a i ∈ inputs n ^ (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [one_le.mp]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,pow_add]
    exact mul_mem_mul (h i) ih

theorem affine_substitution (u : Cube n → Cube m) (hu : ∀ i, (fun x => u x i) ∈ inputs n)
    {a : Word (Cube m)} (ha : a ∈ inputs m ^ d) : a ∘ u ∈ inputs n ^ d := by
  refine degree_induction (C := fun f => f ∘ u ∈ inputs n ^ d) ha (zero_mem _)
    (fun _ _ => add_mem) ?_
  intro s hs
  have h := product_grade s (fun i x => u x i) (fun _ => 1) (fun i => by simpa using hu i)
  apply pow_up (aff_one _) (show (∑ _i ∈ s, 1 : ℕ) ≤ d by simpa using hs)
  have eq : mon (coords id) s ∘ u = ∏ i ∈ s, fun x => u x i := by
    funext x
    simp [coords]
  rw [eq]
  exact h

/-- One chart per label. The prefix includes the chart's fixed shift. -/
theorem chart_test (label : Cube n → I) (u : Cube n → Cube m)
    (hu : ∀ i, (fun x => u x i) ∈ inputs n)
    (x : Cube n) (S : Set (Cube n)) (h : ∀ y ∈ S, label y = label x →
      (onesAt (u y)).card ≤ w ∧ (u x = u y → x = y))
    (mask : Word (Cube n)) (deg : mask ∈ inputs n ^ d)
    (value : ∀ y, mask y = if label y = label x then 1 else 0) :
    ∃ f ∈ inputs n ^ (w+d), ∀ y ∈ S, f y = if x = y then 1 else 0 := by
  obtain ⟨a,ha,e⟩ := ball_delta (u x) w
  refine ⟨(a ∘ u)*mask,by rw [pow_add]; exact mul_mem_mul (affine_substitution u hu ha) deg,?_⟩
  intro y hy
  by_cases eq : label y = label x
  · obtain ⟨le,inj⟩ := h y hy eq
    simp only [Pi.mul_apply,Function.comp_apply,value,ite_eq_left eq,mul_one,e _ le]
    simp only [show u x = u y ↔ x = y from ⟨inj,congrArg u⟩]
  have ne : x ≠ y := by rintro rfl; contradiction
  simp [value,eq,ne]

theorem local_grades (T : Finset (Cube n)) (g : Cube n → ℕ)
    (full : span B (Set.range fun i : T => column d i.val) = ⊤)
    (late : ∀ x ∈ T, g x = n)
    (early : ∀ x, g x < d → ∃ a ∈ inputs n ^ g x,
      ∀ y, g y ≤ g x → a y = if x = y then 1 else 0)
    (x : Cube n) :
    ∃ a ∈ inputs n ^ g x, ∀ y, g y ≤ g x → a y = if x = y then 1 else 0 := by
  by_cases top : n ≤ g x
  · obtain ⟨a,ha,e⟩ := ball_delta x n
    exact ⟨a,pow_up (aff_one _) top ha,fun y _ => e y (by
      simpa using (onesAt y).card_le_univ)⟩
  rcases lt_or_ge (g x) d with l|l
  · exact early x l
  obtain ⟨a,ha,e⟩ := rm_surjective T full (fun y => if x = y then 1 else 0)
  exact ⟨a,pow_up (aff_one _) l ha,fun y hy => e y (fun h => top ((late y h).symm.le.trans hy))⟩

variable [Fintype I]

theorem tensor_delta {V : Type} (blocks : Cube n → I → V) (inj : Function.Injective blocks)
    (x : Cube n) (g : I → V → ℕ) (a : I → Word (Cube n))
    (deg : ∀ i, a i ∈ inputs n ^ g i (blocks x i))
    (diag : ∀ i, a i x = 1)
    (off : ∀ i y, blocks x i ≠ blocks y i → g i (blocks y i) ≤ g i (blocks x i) → a i y = 0) :
    let G := fun z => ∑ i, g i (blocks z i)
    (∏ i, a i) ∈ inputs n ^ G x ∧ (∏ i, a i) x = 1 ∧
      ∀ y, y ≠ x → G y ≤ G x → (∏ i, a i) y = 0 := by
  refine ⟨product_grade _ _ _ deg,by simp [diag],?_⟩
  intro y hy le
  rw [Finset.prod_apply]
  by_contra nz
  have strict (i) (h : blocks x i ≠ blocks y i) : g i (blocks x i) < g i (blocks y i) :=
    lt_of_not_ge fun e => nz (prod_eq_zero (mem_univ i) (off i y h e))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (inj.ne hy.symm)
  exact (not_lt.mpr le) (sum_lt_sum (fun j _ => by
    by_cases h : blocks x j = blocks y j
    · rw [h]
    exact (strict j h).le) ⟨i,mem_univ _,strict i hi⟩)

theorem first_one (c : I → Cube n → ℕ) (x : Cube n) (a : I → Word (Cube n))
    (deg : ∀ i, a i ∈ inputs n ^ d) (one : ∀ i, a i x = 1)
    (lead : ∀ i y, c i y < c i x → a i y = 0) :
    (∏ i, a i) ∈ inputs n ^ (Fintype.card I*d) ∧ (∏ i, a i) x = 1 ∧
      ∀ y, (∑ i, c i y) < ∑ i, c i x → (∏ i, a i) y = 0 := by
  refine ⟨by simpa using product_grade univ a (fun _ => d) deg,by simp [one],?_⟩
  intro y h
  rw [Finset.prod_apply]
  by_contra nz
  exact (not_le.mpr h) (sum_le_sum fun i _ => le_of_not_gt fun lt =>
    nz (prod_eq_zero (mem_univ i) (lead i y lt)))

end RhoFloor.Track94
