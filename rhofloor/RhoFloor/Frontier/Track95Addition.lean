module

public import RhoFloor.Frontier.Track95Capacity

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {V : Type} [AddCommGroup V]

/-- w carry products from weighted input pairs, one per step. -/
def ripple (a b : ℕ → F) (c : F) (w : ℕ) :=
  Nat.rec (motive := fun _ => (ℕ → F) → (ℕ → F) → F → F)
    (fun u v z => u 0+v 0+z)
    (fun _ tail u v z => tail (fun j => u (j+1)) (fun j => v (j+1))
      (carryStep (u 0) (v 0) z)) w a b c

private theorem ripple_succ (a b : ℕ → F) (c : F) (w : ℕ) :
    ripple a b c (w+1) =
      ripple (fun j => a (j+1)) (fun j => b (j+1)) (carryStep (a 0) (b 0) c) w := rfl

theorem ripple_chain (w : ℕ) (a b : ℕ → V → F) (c : V → F)
    (ha : ∀ i, Deg 1 (a i)) (hb : ∀ i, Deg 1 (b i)) (hc : Deg 1 c) :
    Chain V w 1 (fun x => ripple (fun i => a i x) (fun i => b i x) (c x) w) := by
  induction w generalizing V with
  | zero => exact ((ha 0).add (hb 0)).add hc
  | succ w ih =>
    let c' := fun x : V × F => c x.1 + x.2
    have lin : ∀ x y : V × F, (x+y).1 = x.1+y.1 := fun _ _ => rfl
    refine ⟨fun x => (a 0 x+c x)*(b 0 x+c x),_,
      ((ha 0).add hc).mul ((hb 0).add hc),
      ih (fun i x => a (i+1) x.1) (fun i x => b (i+1) x.1) c'
        (fun i => (ha _).pre Prod.fst lin) (fun i => (hb _).pre Prod.fst lin)
        ((hc.pre Prod.fst lin).add (Deg.linear (fun _ _ => rfl))),fun x => ?_⟩
    rfl

theorem ripple_eval (a b : ℕ → F) (i w : ℕ) :
    ripple (fun j => a (i+j)) (fun j => b (i+j)) (carry a b i) w =
      a (i+w)+b (i+w)+carry a b (i+w) := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [ripple_succ]
    simpa only [Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
      show carry a b (i+1) = carryStep (a i) (b i) (carry a b i) by rfl] using ih (i+1)

theorem addition_optimal (w : ℕ) :
    Chain _ w 1 (high w) ∧ ∀ s, Chain _ s 1 (high w) → w ≤ s := by
  refine ⟨?_,fun _ h => addition_minimum h⟩
  have e : high w = fun x => ripple x.1 x.2 0 w := by
    funext x
    simpa only [high,zero_add,show carry x.1 x.2 0 = 0 by rfl] using (ripple_eval x.1 x.2 0 w).symm
  rw [e]
  exact ripple_chain (V := (ℕ → F) × (ℕ → F)) w (fun i x => x.1 i) (fun i x => x.2 i) (fun _ => 0)
    (fun _ => Deg.linear fun _ _ => rfl) (fun _ => Deg.linear fun _ _ => rfl) (.const ..)

end RhoFloor.Track95
