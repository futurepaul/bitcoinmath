module
public import RhoFloor.Frontier.Track115

@[expose] public section
namespace RhoFloor.Track119
open Finset Module Track105 Track114 Track115
open scoped Classical
noncomputable section

variable {V : Type} [AddCommGroup V] [Module Bit V]

/-- A witness for the top derivative, including the case of a nonzero constant. -/
def Leading (d : ℕ) (f : V → Bit) := Degree d f ∧
  match d with
  | 0 => f ≠ 0
  | j+1 => ¬ Degree j f

omit [Module Bit V] in
theorem leading_drop {d : ℕ} {f : V → Bit} (top : Leading (d+1) f) :
    ∃ v, Leading d (derivBit f v) := by
  have h := (degree_step d _).mp top.1
  cases d with
  | zero =>
    by_contra! e
    apply top.2
    rw [degree_base]
    intro x y
    have p : derivBit f (x-y) = 0 := by
      by_contra ne
      exact e _ ⟨h _,ne⟩
    have q := congrFun p y
    simpa [derivBit,sub_eq_zero] using q
  | succ d =>
    have q : ¬ Degree (d+1) f := top.2
    rw [degree_step] at q
    push Not at q
    obtain ⟨v,ne⟩ := q
    exact ⟨v,h _,ne⟩

/-- Outside coefficients are determined without a coordinate choice. A linear
difference vanishing on the pivot directions commutes with each derivative. -/
theorem pivot_directions {d : ℕ} {f : V → Bit} (top : Leading d f) :
    ∃ u : Fin d → V, ∀ L : Dual Bit V, (∀ i, L (u i) = 0) →
      Degree d (fun x => f x*L x) → L = 0 := by
  induction d generalizing f with
  | zero =>
    refine ⟨Fin.elim0,fun L _ deg => ?_⟩
    have ne : f 0 ≠ 0 := by
      intro h
      exact top.2 (funext fun x => ((degree_base _).mp top.1 x 0).trans h)
    apply LinearMap.ext
    intro x
    have e := (degree_base _).mp deg x 0
    rw [(degree_base _).mp top.1 x 0,map_zero,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left ne
  | succ d ih =>
    obtain ⟨v,dv⟩ := leading_drop top
    obtain ⟨u,p⟩ := ih dv
    refine ⟨Fin.cons v u,fun L vanish deg => p L (fun i => ?_) ?_⟩
    · simpa using vanish i.succ
    have a : L v = 0 := by simpa using vanish 0
    convert (degree_step d _).mp deg v using 1
    funext x
    simp [derivBit,map_add,a,sub_mul]

theorem affine_collision {d : ℕ} {f : V → Bit} (top : Leading d f)
    (B target : V → Bit) (s : Finset (Dual Bit V))
    (agrees : ∀ L ∈ s, Degree d (fun x => f x*(B x+L x)+target x)) :
    s.card ≤ 2^d := by
  obtain ⟨u,h⟩ := pivot_directions top
  have key : Set.InjOn (fun L : Dual Bit V => fun i => L (u i)) (s : Set (Dual Bit V)) := by
    intro L hl R hr same
    have e (i) : L (u i) = R (u i) := congrFun same i
    have z : L+R = 0 := by
      refine h _ (fun i => by simp [e,bit_cancel]) ?_
      convert degree_sum _ _ _ (agrees L hl) (agrees R hr) using 1
      funext x
      simp only [LinearMap.add_apply]
      linear_combination -(bit_cancel (f x*B x)) - (bit_cancel (target x))
    have r : R+R = 0 := LinearMap.ext fun x => bit_cancel (R x)
    exact add_right_cancel (z.trans r.symm)
  have c := card_le_card_of_injOn _ (fun _ _ => mem_univ _) key
  simpa [Bit,ZMod.card] using c

theorem affine_target_mass {n d : ℕ} {f : Cube n → Bit} (top : Leading d f)
    (B target : Cube n → Bit) (s : Finset (Dual Bit (Cube n)))
    (agrees : ∀ L ∈ s, Degree d (fun x => f x*(B x+L x)+target x)) (fit : d ≤ n) :
    s.card*2^(n-d) ≤ 2^n := by
  apply (Nat.mul_le_mul_right _ (affine_collision top B target s agrees)).trans
  rw [← pow_add,Nat.add_sub_of_le fit]

end
end RhoFloor.Track119
