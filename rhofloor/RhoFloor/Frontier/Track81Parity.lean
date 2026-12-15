module

public import RhoFloor.Frontier.Track81Signs

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

/-- The linear span of juntas on at most d coordinates, i.e. multilinear
degree at most d on the Boolean cube. -/
inductive Degree {I : Type} (d : ℕ) : (Cube I → ℚ) → Prop
  | small (S : Finset I) (f : Cube I → ℚ) (h : S.card ≤ d)
      (e : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : Degree d f
  | add {f g} : Degree d f → Degree d g → Degree d (fun x => f x + g x)

theorem degree_mul {I : Type} {f g : Cube I → ℚ} {a b : ℕ}
    (hf : Degree a f) (hg : Degree b g) : Degree (a+b) (fun x => f x*g x) := by
  classical
  induction hf with
  | add _ _ ih il => simpa only [add_mul] using Degree.add ih il
  | small S f hs he =>
    induction hg with
    | add _ _ ih il => simpa only [mul_add] using Degree.add ih il
    | small T g ht hk =>
      refine Degree.small (S ∪ T) _ ((card_union_le ..).trans (Nat.add_le_add hs ht)) ?_
      intro x y h
      rw [he x y (fun i hi => h i (mem_union_left _ hi)),
        hk x y (fun i hi => h i (mem_union_right _ hi))]

variable {I : Type} [Fintype I] [DecidableEq I]

def bentSign (x : Cube (I × Bool)) :=
  ∏ i, sign (x (i,false) && x (i,true))

def bentTest (x : Cube (I × Bool)) :=
  ∏ i, (1 + sign (x (i,false)) + sign (x (i,true)))

omit [DecidableEq I] in
theorem cycle_upper :
    Degree (Fintype.card I) (bentTest (I := I)) ∧
    ∀ x : Cube (I × Bool), 1 ≤ bentSign x * bentTest x := by
  classical
  constructor
  · suffices h : ∀ S : Finset I, Degree S.card (fun x : Cube (I × Bool) =>
        ∏ i ∈ S, (1+sign (x (i,false))+sign (x (i,true)))) by
      simpa only [card_univ] using! h univ
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      exact Degree.small ∅ _ (by simp) (by intros; rfl)
    | @insert i S hi ih =>
      have he (b : Bool) : Degree 1 (fun x : Cube (I × Bool) => sign (x (i,b))) :=
        Degree.small {(i,b)} _ (by simp) (fun x y h => congrArg sign (h _ (by simp)))
      have hc : Degree 1 (fun _ : Cube (I × Bool) => 1) :=
        Degree.small ∅ _ (by simp) (by intros; rfl)
      simp only [card_insert_of_notMem hi,prod_insert hi,add_comm S.card 1]
      exact degree_mul ((hc.add (he false)).add (he true)) ih
  intro x
  unfold bentSign bentTest
  rw [← prod_mul_distrib]
  exact one_le_prod₀ (fun i _ => show 1 ≤ sign (x (i,false) && x (i,true)) *
    (1+sign (x (i,false))+sign (x (i,true))) from
      (show ∀ a b : Bool, 1 ≤ sign (a && b) * (1+sign a+sign b) by decide +kernel) _ _)

def reflectBit (i : I) : Equiv.Perm (Cube I) :=
  Function.Involutive.toPerm (fun x j => if j = i then !x j else x j) (by
    intro x; funext j; by_cases h : j = i <;> simp [h])

def duplicate (x : Cube I) : Cube (I × Bool) := fun p => x p.1

private theorem opposite_parity (x : Cube I) (i : I) :
    bentSign (duplicate (reflectBit i x)) = -bentSign (duplicate x) := by
  have he (y : Cube I) : bentSign (duplicate y) = ∏ j, sign (y j) := by simp [bentSign,duplicate]
  rw [he,he,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => sign (x j)) (mem_univ i)]
  have eq : sign (reflectBit i x i) = -sign (x i) := by
    change sign (if i = i then !x i else x i) = _
    cases x i <;> norm_num [sign]
  rw [eq,neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => by
    change sign (if j = i then !x j else x j) = _
    rw [ite_eq_right (mem_erase.mp hj).1]

private theorem cancellation {d : ℕ} (hd : d < Fintype.card I)
    {q : Cube (I × Bool) → ℚ} (h : Degree d q) :
    ∑ x : Cube I, bentSign (duplicate x) * q (duplicate x) = 0 := by
  induction h with
  | add _ _ ih il => simp only [mul_add,sum_add_distrib,ih,il,add_zero]
  | small S f hs he =>
    have hh : (S.image Prod.fst).card < (univ : Finset I).card := by
      rw [card_univ]; exact card_image_le.trans_lt (hs.trans_lt hd)
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card hh
    let g x := bentSign (duplicate x) * f (duplicate x)
    have eq (x) : g (reflectBit i x) = -g x := by
      have e : f (duplicate (reflectBit i x)) = f (duplicate x) := by
        apply he
        intro j hj
        have hn : j.1 ≠ i := fun h => hi (mem_image.mpr ⟨j,hj,h⟩)
        exact ite_eq_right hn
      unfold g; rw [e,opposite_parity,neg_mul]
    have hv := Equiv.sum_comp (reflectBit i) g
    simp only [eq,sum_neg_distrib] at hv
    change ∑ x, g x = 0
    linarith

theorem cycle_lower {d : ℕ} {q : Cube (I × Bool) → ℚ} (h : Degree d q)
    (hm : ∀ x, 1 ≤ bentSign x * q x) : Fintype.card I ≤ d := by
  by_contra! hd
  have he := sum_le_sum (s := univ) fun x => fun _ => hm (duplicate x)
  rw [cancellation hd h,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  exact not_lt.mpr he (by positivity)

theorem cycle_threshold (m N L : ℕ) (h : 2 ≤ L) :
    (m^3)^L ≤ (N^2)^L ↔ m^3 ≤ N^2 := by
  constructor
  · intro he; by_contra! hn
    exact not_lt.mpr he (Nat.pow_lt_pow_left hn (by omega))
  exact fun he => Nat.pow_le_pow_left he _
