module

public import RhoFloor.Frontier.Track67Cleanup
public import Mathlib.Data.Finset.Interval

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

open Submodule
variable {n d : ℕ}

def onesAt (x : Cube n) := univ.filter fun i => x i = 1

theorem support_eq (x y : Cube n) : onesAt x = onesAt y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg onesAt⟩
  funext i
  have e : i ∈ onesAt x ↔ i ∈ onesAt y := by rw [h]
  simp [onesAt] at e
  rcases bit (x i) with hx|hx <;> rcases bit (y i) with hy|hy <;> simp_all

theorem interval_delta (I K : Finset (Fin n)) :
    ∑ _ ∈ Icc I K, (1:B) = if I = K then 1 else 0 := by
  by_cases h : I ⊆ K
  · rw [sum_const,nsmul_eq_mul,mul_one,card_Icc_finset h,Nat.cast_pow,Nat.cast_ofNat]
    by_cases he : I = K
    · simp [he]
    have lt := card_lt_card (show I ⊂ K from ⟨h,fun e => he (Subset.antisymm h e)⟩)
    rw [ite_eq_right he,show (2:B) = 0 by decide,zero_pow (by omega)]
  rw [Icc_eq_empty_iff.mpr h,sum_empty,ite_eq_right (by rintro rfl; exact h (Subset.rfl))]

theorem mon_eval (J : Finset (Fin n)) (x : Cube n) :
    mon (coords id) J x = if J ⊆ onesAt x then 1 else 0 := by
  rw [mon_apply]
  split
  · next h => exact prod_eq_one fun i hi => (mem_filter.mp (h hi)).2
  next h =>
    obtain ⟨i,hi,no⟩ := not_subset.mp h
    exact prod_eq_zero hi ((bit (x i)).resolve_right fun e => no (mem_filter.mpr ⟨mem_univ _,e⟩))

theorem ball_delta (x : Cube n) (w : ℕ) :
    ∃ a ∈ inputs n ^ w, ∀ y, (onesAt y).card ≤ w → a y = if x = y then 1 else 0 := by
  let S := univ.filter fun J : Finset (Fin n) => onesAt x ⊆ J ∧ J.card ≤ w
  refine ⟨∑ J ∈ S, mon (coords id) J, sum_mem fun J h => mon_mem _ (mem_filter.mp h).2.2,?_⟩
  intro y hy
  simp only [Finset.sum_apply,mon_eval,← sum_filter]
  have e : S.filter (fun J => J ⊆ onesAt y) = Icc (onesAt x) (onesAt y) := by
    ext J
    simp only [S,mem_filter,mem_univ,true_and,mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(card_le_card h.2).trans hy⟩,h.2⟩⟩
  simp only [e,interval_delta,support_eq]

/-- Checks indexed by high monomials are lower-face sums. -/
abbrev High (n d : ℕ) := {J : Finset (Fin n) // d < J.card}

def column (d : ℕ) (x : Cube n) : Word (High n d) :=
  fun J => if onesAt x ⊆ J.val then 1 else 0

theorem face_check (J : High n d) :
    (fun x : Cube n => column d x J) ∈ inputs n ^ (n-J.val.card) := by
  let v (i : Fin n) : Word (Cube n) := 1 + coords id i
  have eq : (fun x : Cube n => column d x J) = mon v J.valᶜ := by
    funext x
    rw [mon_apply]
    unfold column
    split
    · next h =>
      symm
      apply prod_eq_one
      intro i hi
      have e := (bit (x i)).resolve_right fun e =>
        mem_compl.mp hi (h (mem_filter.mpr ⟨mem_univ _,e⟩))
      simp [v,coords,e]
    next h =>
      obtain ⟨i,hi,hj⟩ := not_subset.mp h
      exact (prod_eq_zero (mem_compl.mpr hj) (by simp [v,coords,(mem_filter.mp hi).2])).symm
  rw [eq]
  exact pow_mono (aff_le (aff_one _) (fun i => add_mem (one_le.mp (aff_one _)) (aff_mem _ i))) _
    (mon_mem v (by rw [card_compl, Fintype.card_fin]))

theorem dual_criterion (f : Word (Cube n)) :
    f ∈ inputs n ^ d ↔ ∑ x, f x • column d x = 0 := by
  constructor
  · intro h
    funext J
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    have hd := J.property
    have hc := J.val.card_le_univ
    rw [Fintype.card_fin] at hc
    exact low_moment h (face_check J) (by rw [Fintype.card_fin]; omega)
  intro h
  let a (J : Finset (Fin n)) := ∑ x : Cube n, f x * (if onesAt x ⊆ J then 1 else 0)
  have eq : f = ∑ J, a J • mon (coords id) J := by
    funext y
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a,mon_eval,sum_mul]
    rw [sum_comm]
    symm
    have eval (x : Cube n) :
        ∑ J : Finset (Fin n), f x * (if onesAt x ⊆ J then 1 else 0) *
          (if J ⊆ onesAt y then 1 else 0) = if x = y then f x else 0 := by
      simp only [mul_assoc,← mul_sum]
      have e : ∀ J : Finset (Fin n), (if onesAt x ⊆ J then (1:B) else 0) *
          (if J ⊆ onesAt y then 1 else 0) = if J ∈ Icc (onesAt x) (onesAt y) then 1 else 0 := by
        intro J
        by_cases h₁ : onesAt x ⊆ J <;> by_cases h₂ : J ⊆ onesAt y <;> simp [h₁,h₂]
      simp_rw [e]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,interval_delta]
      simp [support_eq]
    simp_rw [eval]
    simp
  rw [eq]
  apply sum_mem
  intro J _
  by_cases hJ : J.card ≤ d
  · exact smul_mem _ _ (mon_mem _ hJ)
  have hz : a J = 0 := by
    simpa [a,column,Finset.sum_apply] using congrFun h ⟨J,lt_of_not_ge hJ⟩
  simp [hz]

theorem rm_surjective (T : Finset (Cube n))
    (full : span B (Set.range fun i : T => column d i.val) = ⊤)
    (f : Word (Cube n)) :
    ∃ g ∈ inputs n ^ d, ∀ x ∉ T, g x = f x := by
  have mem : (∑ x, f x • column d x) ∈ span B (Set.range fun i : T => column d i.val) :=
    by rw [full]; exact mem_top
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun B).mp mem
  let u (x : Cube n) := if h : x ∈ T then c ⟨x,h⟩ else 0
  refine ⟨f-u,(dual_criterion _).mpr ?_,fun x hx => by simp [u,hx]⟩
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,sub_eq_zero]
  rw [← hc,← sum_subset (subset_univ T) (f := fun x => u x • column d x)
    (fun x _ hx => by simp [u,hx]),← T.sum_attach]
  apply sum_congr rfl
  intro i _
  simp [u]

end RhoFloor.Track94
