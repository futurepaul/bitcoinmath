module

public import RhoFloor.Frontier.Track61WireProducts

@[expose] public section

namespace RhoFloor.Track61
noncomputable section
open Module Submodule Finset Equiv RhoFloor.Track58

variable {V : Type} [AddCommGroup V] {d r A : ℕ}

variable {n k s : ℕ}

theorem pullback_RM {U : Type} [AddCommGroup U] (e : U →+ V)
    {f : BoolFn V} (hf : f ∈ RM V d) : (fun x => f (e x)) ∈ RM U d := by
  induction d generalizing f with
  | zero =>
    intro y x
    change f (e x) = f (e 0)
    rw [map_zero]
    exact hf Fin.elim0 _
  | succ d ih =>
    rw [rm_succ]
    intro a
    have he : diff a (fun x => f (e x)) = fun x => diff (e a) f (e x) := by
      funext x; simp
    rw [he]
    exact ih (rm_succ.mp hf _)

def zeroHead (n : ℕ) : Cube n →+ Cube (n+1) where
  toFun := fun x => (Fin.consEquiv (fun _ : Fin (n+1) => Bit)) (0,x)
  map_zero' := by funext i; cases i using Fin.cases <;> simp [Fin.consEquiv]
  map_add' := by intros; funext i; cases i using Fin.cases <;> simp [Fin.consEquiv]

theorem sum_as_difference (f : BoolFn (Cube (n+1))) :
    ∑ x, f x = ∑ x : Cube n, diff (Fin.cons 1 0) f (zeroHead n x) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bit)
  rw [← e.sum_comp f,Fintype.sum_prod_type,
    show (univ : Finset Bit) = {0,1} by decide,sum_pair (by decide : (0:Bit) ≠ 1),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have h : zeroHead n x + Fin.cons 1 0 = e (1,x) := by
    change Fin.cons 0 x + (Fin.cons 1 0 : Cube (n+1)) = Fin.cons 1 x
    funext i; cases i using Fin.cases <;> simp
  rw [diff_apply,h,sub_eq_add_neg,ZMod.neg_eq_self_mod_two,add_comm]
  rfl

theorem low_even (f : BoolFn (Cube (n+1))) (hf : f ∈ RM _ n) : ∑ x, f x = 0 := by
  rw [sum_as_difference]
  induction n with
  | zero =>
    apply sum_eq_zero
    intro i _
    rw [diff_apply,show ∀ x, f x = f 0 from fun x => hf Fin.elim0 x,
      show f (zeroHead 0 i) = f 0 from hf Fin.elim0 _,sub_self]
  | succ n ih =>
    have h := pullback_RM (zeroHead (n+1)) (rm_succ.mp hf (Fin.cons 1 0))
    rw [sum_as_difference]
    exact ih _ h

theorem parity_barrier (hn : 1 ≤ n) (f : BoolFn (Cube n)) (hf : f ∈ RM _ (n-1)) :
    ∑ x, f x = 0 := by
  cases n with
  | zero => omega
  | succ n => exact low_even _ hf

theorem mask_high (hn : 4 ≤ n) (p q : Fin k → Cube n) (j : Fin k) (hne : p j ≠ q j) :
    mask p q j ∉ RM _ (n-2) := by
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  let f : BoolFn (Cube n) := fun x => x i
  have hf : f ∈ RM _ 1 := by intro y x; simp [cube,f]
  have he := parity_barrier (by omega : 1 ≤ n) f (RM_mono (by omega) hf)
  have hp := RM_mul hf h
  rw [show 1+(n-2) = n-1 by omega] at hp
  have hz := parity_barrier (by omega) _ hp
  simp only [mask,mul_add,Pi.one_apply,mul_one,Pi.add_apply,Pi.mul_apply,
    sum_add_distrib,he,zero_add] at hz
  simp [delta,Pi.single_apply] at hz
  exact hi (by simpa [f,ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left hz)

theorem zero_capacity (C : Circuit V) [Fintype V] (hd : 2 ≤ d) (hc : C.mcSize + 2 ≤ d) :
    wires C.gates ≤ RM V (d-1) := by
  have h := wireSpace_degreeCapacity_le C hd
  rw [Nat.sub_eq_zero_of_le hc] at h
  have he := capacity_eq (d := d) (wires C.gates)
  rw [Nat.eq_zero_of_le_zero h,zero_add] at he
  exact inf_eq_left.mp (eq_of_le_of_finrank_le inf_le_left he.ge)

theorem teleportation_suffix_killed_by_degCapacity (hn : 4 ≤ n) (hs : s ≤ n-1)
    (hk : 1 ≤ k) (f : BoolFn (Cube n)) (p q : Fin k → Cube n)
    (hp : ZeroPairs f p q) (caseSplit : 2 ≤ k ∨ (weight f : Bit) = 0)
    (C : Circuit (Cube n)) (hc : C.mcSize ≤ s-k) :
    ¬ (state f p 0 ∈ wires C.gates ∧ ∀ j, mask p q j ∈ wires C.gates) := by
  rintro ⟨hv,hm⟩
  by_cases h : 2 ≤ k
  · let j : Fin k := ⟨0,hk⟩
    have hl := zero_capacity C (by omega : 2 ≤ n-1) (by omega)
    rw [Nat.sub_sub] at hl
    exact mask_high hn p q j (hp.sep j j) (hl (hm j))
  have hw := caseSplit.resolve_left h
  have h1 : k = 1 := by omega
  subst k
  have hl := zero_capacity C (by omega : 2 ≤ n) (by omega)
  have hz := parity_barrier (by omega) _ (hl hv)
  simp [state,delta,Pi.single_apply,sum_add_distrib,sum_weight f,hw] at hz

end
end RhoFloor.Track61
