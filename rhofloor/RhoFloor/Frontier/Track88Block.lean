module

public import RhoFloor.Frontier.Track88Tail
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
namespace RhoFloor.Track88
open RhoFloor.Track74 Finset

open Real

abbrev Block := Finset (Fin 75)

def root3 : ℂ := ⟨-1/2,√3/2⟩

theorem phase_norms : ‖root3‖ = 1 ∧ ‖1+root3‖ = 1 ∧ ‖1-root3‖ = √3 ∧
    root3^2 + root3 + 1 = 0 := by
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have e : √3/2*(√3/2) = 3/4 := by nlinarith
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [Complex.norm_def,Complex.normSq_apply,root3,e]
  · norm_num [Complex.norm_def,Complex.normSq_apply,root3,e]
  · norm_num [Complex.norm_def,Complex.normSq_apply,root3,e]
  · apply Complex.ext <;> norm_num [root3,sq,e]
    ring

def singletonSum (f : Block → ℂ) (i : Fin 75) :=
  ∑ s ∈ (univ : Block).powerset, if i ∈ s then -f s else f s

def majoritySign (s : Block) : ℂ := if s.card ≤ 37 then 1 else -1

def phase (s : Block) := root3 ^ s.card

theorem pair_singleton (f : Block → ℂ) (i : Fin 75) :
    singletonSum f i = ∑ s ∈ (univ.erase i).powerset, (f s - f (insert i s)) := by
  unfold singletonSum
  conv_lhs => rw [← insert_erase (mem_univ i),sum_powerset_insert (notMem_erase i univ)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hi : i ∉ s := fun h => notMem_erase i univ (mem_powerset.mp hs h)
  simp [hi,sub_eq_add_neg]

theorem majority_singleton (i : Fin 75) :
    singletonSum majoritySign i = 2 * (Nat.choose 74 37 : ℂ) := by
  rw [pair_singleton]
  have h : (univ.erase i).card = 74 := by simp
  have e := sum_congr (s₁ := (univ.erase i).powerset) rfl (fun s hs => show
      majoritySign s - majoritySign (insert i s) = (if s.card = 37 then (2:ℂ) else 0) by
    have hi : i ∉ s := fun h => notMem_erase i univ (mem_powerset.mp hs h)
    unfold majoritySign
    rw [card_insert_of_notMem hi]
    split_ifs <;> first | omega | norm_num)
  rw [e,sum_powerset_apply_card (fun k => if k = 37 then (2:ℂ) else 0),h]
  simp [nsmul_eq_mul,mul_comm]

theorem phase_singleton (i : Fin 75) :
    singletonSum phase i = (1+root3)^74*(1-root3) := by
  rw [pair_singleton]
  have h : (univ.erase i).card = 74 := by simp
  have e : (1+root3)^74 = ∑ s ∈ (univ.erase i).powerset, root3^s.card := by
    simpa [h] using prod_one_add (f := fun _ => root3) (univ.erase i)
  rw [e,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  have hi : i ∉ s := fun h => notMem_erase i univ (mem_powerset.mp hs h)
  rw [phase,phase,card_insert_of_notMem hi,pow_succ]
  ring

def adjust (s : Block) :=
  ((1+root3)^74*(1-root3)/(2 * (Nat.choose 74 37 : ℂ))) * majoritySign s

theorem cancel_singleton (i : Fin 75) :
    singletonSum (fun s => phase s - adjust s) i = 0 := by
  let a := (1+root3)^74*(1-root3)/(2 * (Nat.choose 74 37 : ℂ))
  have e : singletonSum (fun s => phase s - adjust s) i =
      singletonSum phase i - a * singletonSum majoritySign i := by
    unfold singletonSum
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    unfold adjust
    split <;> simp [a,sub_eq_add_neg,add_comm]
  rw [e,phase_singleton,majority_singleton]
  unfold a
  rw [div_mul_cancel₀ _ (by rw [central75.1]; norm_num),sub_self]

theorem adjust_bound (s : Block) :
    ‖adjust s‖ = correction ∧ ‖phase s - adjust s‖ ≤ 1 + correction := by
  have e : ‖adjust s‖ = correction := by
    have h : ‖majoritySign s‖ = 1 := by unfold majoritySign; split <;> simp
    simp [adjust,norm_pow,h,phase_norms.2.1,phase_norms.2.2.1,correction]
  exact ⟨e,(norm_sub_le ..).trans_eq (by simp [phase,norm_pow,phase_norms.1,e])⟩

end RhoFloor.Track88
