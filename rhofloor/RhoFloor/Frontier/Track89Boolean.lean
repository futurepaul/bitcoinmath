module

public import RhoFloor.Frontier.Track89Exactness
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
namespace RhoFloor.Track89
open MvPolynomial Finset
noncomputable section

variable {σ : Type} [DecidableEq σ]

def coefficient (f : Finset σ → Bit) (S : Finset σ) := ∑ T ∈ S.powerset, f T

def point (S : Finset σ) (x : σ) : Bit := if x ∈ S then 1 else 0

def evalBits (p : Polynomial σ) (S : Finset σ) := eval (point S) p

omit [DecidableEq σ] in
theorem coeff_add (f g : Finset σ → Bit) (S : Finset σ) :
    coefficient (f+g) S = coefficient f S + coefficient g S := by
  simp [coefficient,sum_add_distrib]

omit [DecidableEq σ] in
theorem coeff_sum {I : Type} (A : Finset I) (f : I → Finset σ → Bit) (S) :
    coefficient (fun T => ∑ i ∈ A, f i T) S = ∑ i ∈ A, coefficient (f i) S := sum_comm

theorem coeff_surj [Fintype σ] : Function.Surjective (coefficient (σ := σ)) := by
  apply Finite.surjective_of_injective
  intro f g h
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he := congrFun h S
    unfold coefficient at he
    have hs : S ∈ S.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ hs,← sum_erase_add _ g hs] at he
    have hh : ∑ T ∈ S.powerset.erase S, f T = ∑ T ∈ S.powerset.erase S, g T :=
      sum_congr rfl fun T hT => ih T (Finset.ssubset_iff_subset_ne.mpr
        ⟨mem_powerset.mp (mem_erase.mp hT).2,(mem_erase.mp hT).1⟩)
    rw [hh] at he
    exact add_left_cancel he

theorem coeff_bit (x : σ) (f : Finset σ → Bit) (S : Finset σ) :
    coefficient (fun T => point T x * f T) S =
      if x ∈ S then coefficient f S + coefficient f (S.erase x) else 0 := by
  split
  · rename_i hx
    have hz (T) (ht : T ∈ (S.erase x).powerset) : point T x = 0 := by
      have h : x ∉ T := fun h => notMem_erase _ _ ((mem_powerset.mp ht) h)
      simp [point,h]
    unfold coefficient
    rw [← insert_erase hx,sum_powerset_insert (notMem_erase x S),
      sum_powerset_insert (notMem_erase x S),erase_insert (notMem_erase x S)]
    rw [sum_eq_zero (fun T h => by rw [hz T h,zero_mul])]
    simp only [point,mem_insert_self,ite_true,one_mul,zero_add]
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rename_i hx
  apply sum_eq_zero
  intro T ht
  have h : x ∉ T := fun h => hx ((mem_powerset.mp ht) h)
  simp [point,h]

theorem coeff_independent (f : Finset σ → Bit) (S : Finset σ) (x : σ) (hx : x ∈ S)
    (h : ∀ T, f (insert x T) = f T) : coefficient f S = 0 := by
  unfold coefficient
  rw [← insert_erase hx,sum_powerset_insert (notMem_erase x S)]
  simp only [h,CharTwo.add_self_eq_zero]

theorem coeff_degree (p : Polynomial σ) (S : Finset σ) (h : p.totalDegree < S.card) :
    coefficient (evalBits p) S = 0 := by
  have e : evalBits p = fun T => ∑ d ∈ p.support, evalBits (monomial d (p.coeff d)) T := by
    funext T
    exact (congrArg (eval (point T)) (as_sum p)).trans (map_sum _ _ _)
  rw [e,coeff_sum]
  apply sum_eq_zero
  intro d hd
  have hb : d.support.card ≤ d.sum (fun _ n => n) := by
    calc
      _ = ∑ _i ∈ d.support, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card
    (hb.trans_lt ((le_totalDegree hd).trans_lt h))
  apply coeff_independent _ _ x hx
  intro T
  simp only [evalBits,eval_monomial,Finsupp.prod]
  congr 1
  apply prod_congr rfl
  intro i hi
  have hn : i ≠ x := fun e => hout (e ▸ hi)
  simp [point,hn]

theorem coeff_constant (c : Bit) (S : Finset σ) (h : 0 < S.card) :
    coefficient (fun _ => c) S = 0 := by
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact coeff_independent _ _ x hx fun _ => rfl
