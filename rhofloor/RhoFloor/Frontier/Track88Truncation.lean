module

public import RhoFloor.Frontier.Track88Block

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

variable {B : ℕ}

def trimmed (t : ℕ) (H G : Fin B → ℂ) :=
  ∑ s ∈ (univ : Finset (Fin B)).powerset with s.card ≤ t,
    (∏ i ∈ s, H i) * ∏ i ∈ univ \ s, G i

theorem trim_error (x : Fin B → Block) (t : ℕ) (ht : 15/16 * deleted * B ≤ (t:ℝ)+1) :
    ‖(∏ i, phase (x i)) - trimmed t (fun i => adjust (x i))
      (fun i => phase (x i)-adjust (x i))‖ ≤ Real.exp (-deleted * B / 24) := by
  let H := fun i => adjust (x i)
  let G := fun i => phase (x i) - H i
  let term := fun s : Finset (Fin B) => (∏ i ∈ s, H i) * ∏ i ∈ univ \ s, G i
  have e : (∏ i, phase (x i)) = ∑ s ∈ univ.powerset, term s := by
    simpa [term,H,G,add_sub_cancel] using prod_add H G univ
  rw [e,← sum_filter_add_sum_filter_not univ.powerset (fun s => s.card ≤ t) term]
  unfold trimmed
  rw [add_sub_cancel_left]
  refine (norm_sum_le ..).trans (le_trans ?_ (discard_error B t ht))
  let f := fun j => correction^j*(1+correction)^(B-j)
  have h : (∑ s ∈ (univ : Finset (Fin B)).powerset with ¬s.card ≤ t, f s.card) =
      ∑ j ∈ range (B+1) with t < j,
        (B.choose j : ℝ)*correction^j*(1+correction)^(B-j) := by
    rw [sum_filter,sum_powerset_apply_card (fun j => if ¬j ≤ t then f j else 0),sum_filter]
    simp [nsmul_eq_mul,f,mul_assoc]
  rw [← h]
  refine sum_le_sum fun s _ => ?_
  unfold term f
  rw [norm_mul,norm_prod,norm_prod]
  have hs := prod_le_prod₀ (s := univ \ s) (fun i _ => norm_nonneg (G i))
    (fun i _ => (adjust_bound (x i)).2)
  simpa [H,(fun i => (adjust_bound (x i)).1),card_sdiff_of_subset (subset_univ s)] using
    mul_le_mul_of_nonneg_left hs (pow_nonneg (by unfold correction; positivity) s.card)

theorem singleton_support (H G : Fin B → ℂ) (t : ℕ) (A : Finset (Fin B))
    (ha : t < A.card) (hz : ∀ i ∈ A, G i = 0) : trimmed t H G = 0 := by
  unfold trimmed
  apply sum_eq_zero
  intro s hs
  have h : ¬ A ⊆ s := fun he => ha.not_ge ((card_le_card he).trans (mem_filter.mp hs).2)
  obtain ⟨i,hi,hni⟩ := not_subset.mp h
  rw [prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i,hni⟩) (hz i hi),mul_zero]

theorem tensor_sum {X : Type} [Fintype X] (f w : Fin B → X → ℂ) :
    ∑ x : Fin B → X, (∏ i, f i (x i)) * ∏ i, w i (x i) =
    ∏ i, ∑ y, f i y * w i y := by
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ => X) (fun i y => f i y * w i y)).symm

theorem mask_count (B t : ℕ) (A : Finset Block) (ha : A.card = 75) :
    ((univ.filter (fun x : Fin B → Block => (univ.filter fun i => x i ∈ A).card ≤ t)).card : ℝ)
      = (2:ℝ)^(75*B) * binLower B t deleted := by
  let hits := fun x : Fin B → Block => univ.filter fun i => x i ∈ A
  let mass := fun j => deleted^j*(1-deleted)^(B-j)
  have fiber (s : Finset (Fin B)) :
      (∑ x, if hits x = s then (1:ℝ) else 0) = (2:ℝ)^(75*B)*mass s.card := by
    let test := fun (i : Fin B) (y : Block) =>
      if (y ∈ A ↔ i ∈ s) then (1:ℝ) else 0
    have fact (x : Fin B → Block) :
        (if hits x = s then (1:ℝ) else 0) = ∏ i, test i (x i) := by
      split
      next e =>
        symm
        apply prod_eq_one
        intro i _
        simp [test,← e,hits]
      next ne =>
        have h : ¬ ∀ i, (x i ∈ A ↔ i ∈ s) := by
          intro h
          exact ne (by ext i; simp [hits,h i])
        obtain ⟨i,hi⟩ := not_forall.mp h
        exact (prod_eq_zero (mem_univ i) (by simp [test,hi])).symm
    have each (i : Fin B) : (∑ y, test i y) =
        (2:ℝ)^75 * (if i ∈ s then deleted else 1-deleted) := by
      by_cases h : i ∈ s
      · simp [test,h,ha,deleted]; norm_num
      · have c : (univ.filter fun y : Block => y ∉ A) = univ \ A := by ext; simp
        have e (y) : test i y = if y ∉ A then 1 else 0 := by simp [test,h]
        simp_rw [e]
        rw [sum_boole,c,card_sdiff_of_subset (subset_univ A),ha,card_univ]
        norm_num [h,Block,deleted]
    simp_rw [fact,← Fintype.prod_sum (κ := fun _ => Block) test,each]
    rw [prod_mul_distrib,prod_ite]
    have hc : (univ.filter fun i => i ∉ s) = univ \ s := by ext; simp
    simp [mass,hc,card_sdiff_of_subset (subset_univ s),pow_mul]
  have eq (x : Fin B → Block) : (if (hits x).card ≤ t then (1:ℝ) else 0) =
      ∑ s ∈ univ.powerset, if s.card ≤ t then (if hits x = s then (1:ℝ) else 0) else 0 := by
    rw [sum_eq_single (hits x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  rw [← sum_boole]
  change (∑ x, if (hits x).card ≤ t then (1:ℝ) else 0) = _
  simp_rw [eq]
  rw [sum_comm]
  simp_rw [← ite_sum_zero,fiber]
  rw [sum_powerset_apply_card (fun j => if j ≤ t then (2:ℝ)^(75*B)*mass j else 0)]
  simp [binLower,mass,sum_filter,mul_sum,nsmul_eq_mul,mul_comm,mul_assoc,mul_left_comm]

end RhoFloor.Track88
