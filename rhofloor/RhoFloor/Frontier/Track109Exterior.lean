module
public import RhoFloor.Frontier.Track109Separators
public import RhoFloor.Frontier.Track103Exterior

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset
open scoped Classical

theorem cluster_payment {I : Type} [Fintype I] (cross minority : I → ℕ)
    (old rounded : ℕ) (paths : ∀ i, minority i ≤ cross i)
    (change : rounded ≤ old + ∑ i, minority i) :
    rounded ≤ old + ∑ i, cross i :=
  change.trans (Nat.add_le_add_left (sum_le_sum fun i _ => paths i) _)

theorem every_cut {a s n old inside : ℕ} (ha : a ≤ n) (hs : s ≤ n)
    (rounded : min s (n-s)+(s-a)+(a-s) ≤ old+inside) :
    min a (n-a) ≤ old+inside := by omega

theorem separate_tests {I : Type} [Fintype I] (cross minority : I → ℕ)
    (old rounded a s n test : ℕ) (ha : a ≤ n) (hs : s ≤ n)
    (paths : ∀ i, minority i ≤ cross i) (change : rounded ≤ old + ∑ i, minority i)
    (expand : min s (n-s)+(s-a)+(a-s) ≤ rounded)
    (capacity : test ≤ min a (n-a)) :
    test ≤ old+∑ i, cross i :=
  capacity.trans (every_cut ha hs (expand.trans (cluster_payment cross minority old rounded paths change)))

def consistency {X T : Type} (valid : X → T → Prop) (x : X) (t : T) : ℝ :=
  if valid x t then 1 else 0

theorem trace_realization {X Y T : Type} [Fintype T] [DecidableEq Y] (valid : X → T → Prop)
    (decode : X → T → Y) (run : X → T) (unique : ∀ x t, valid x t ↔ t = run x)
    (x : X) (y : Y) :
    (∀ t, 0 ≤ consistency valid x t) ∧
    (∑ t, consistency valid x t * consistency (fun z r => decode z r = y) x t) =
      (if decode x (run x) = y then 1 else 0) := by
  constructor
  · intro t; unfold consistency; split <;> norm_num
  · rw [sum_eq_single (run x)]
    · unfold consistency; simp only [unique,ite_true,one_mul]; split_ifs <;> rfl
    · intro t _ h; simp [consistency,unique,h]
    · simp

theorem fourier_price {I Z T A : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype A] (σ : I → Equiv.Perm I)
    (valid : I → (I → Bool) → A → Prop)
    (out : I → (I → Bool) → A → (I → Bool)) (run : I → (I → Bool) → A)
    (trace : ∀ a x b, valid a x b ↔ b = run a x)
    (shift : ∀ a x, out a x (run a x) = fun i => x (σ i a))
    (x y : I → Z) (d : Z → Z → ℝ) (nonneg : ∀ a b, 0 ≤ d a b)
    (length : ℝ)
    (price : ∀ a, (∀ u v,
      (∑ t, consistency (valid a) u t * consistency (fun z r => out a z r = v) u t) =
      if (fun i => u (σ i a)) = v then 1 else 0) →
      ∑ i, d (x i) (y (σ i a)) ≤ length) :
    ∃ j, ∀ (s : Finset I) (cost : T → (I → Z) → ℝ) (t : T),
      cost t (fun _ => y j) ≤ 0 →
      (∀ (f : I → Z) i, cost t (Function.update f i (x i)) ≤ cost t f + d (x i) (f i)) →
      cost t (fun i => if i ∈ s then x i else y j) ≤ length := by
  apply Track103.exterior_ceiling σ x y d nonneg
  intro a
  apply price a
  intro u v
  rw [(trace_realization (valid a) (out a) (run a) (trace a) u v).2,shift]

theorem translation_example :
    ∀ a x y : Bool,
      (∑ i : Bool, consistency (fun u r => r = xor u a) x i *
        consistency (fun (_ : Bool) r => r = y) x i) =
          if xor x a = y then 1 else 0 := by
  intro a x y
  exact (trace_realization (fun u r => r = xor u a) (fun _ r => r)
    (fun u => xor u a) (by simp) x y).2

end RhoFloor.Track109
