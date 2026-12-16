module
public import RhoFloor.Frontier.Track108Base

@[expose] public section
namespace RhoFloor.Track108
open Finset Module Track105
open scoped Classical
noncomputable section

def miss (x y : Bool) : ℕ := if x = y then 0 else 1

theorem two_copies : ∀ f u v prediction : Bool,
    miss prediction f ≤ miss u f + miss v f + (if prediction then miss u true else miss v false) := by
  unfold miss
  decide

theorem shared_failure : ∀ f u v prediction : Bool,
    miss prediction f ≤ (if u = f ∧ v = f then 0 else 1) +
      (if prediction then miss u true else miss v false) := by
  unfold miss
  decide

theorem perfect_extension : ∀ f : Bool,
    miss f f + miss f f + (if f then miss f true else miss f false) = 0 := by decide

theorem universal_selector {X : Type} [Fintype X] [Nonempty X] (target u v choose : X → Bool)
    (cost : X → ℕ) (forces : ∀ x, (if u x = target x ∧ v x = target x then 0 else 1)+
      (if choose x then miss (u x) true else miss (v x) false) ≤ cost x)
    (small : Finset X) (extract : 7*(Fintype.card X-small.card) ≤
      16*∑ x, miss (choose x) (target x)) (budget : 4*∑ x, cost x < Fintype.card X) :
    3*Fintype.card X < 7*small.card := by
  have h := sum_le_sum (s := univ) fun x _ =>
    (shared_failure (target x) (u x) (v x) (choose x)).trans (forces x)
  omega

theorem small_leaf_mass (U large small : ℝ) (total : large+small = 1)
    (unbiased : 7*large/16 ≤ U) (pass : U < 1/4) : 3/7 < small := by linarith

theorem padded_leaves (r N k overhead leaves : ℕ) (pad : N ≤ r+overhead)
    (force : 3*2^r < 7*(leaves*2^k)) : 2^N < leaves*2^(k+overhead+2) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) pad
  rw [pow_add] at h
  have e : 2^r < leaves*2^k*4 := by omega
  apply h.trans_lt
  apply (Nat.mul_lt_mul_of_pos_right e (by positivity : 0 < 2^overhead)).trans_eq
  rw [pow_add,pow_add]
  ring

/-- This argument fixes one accepting proof and transcript. No uniformity
across proposed proof strings is needed. -/
theorem query_obstruction {X : Type} [Fintype X] (queries : Finset X)
    (accept : (X → Bool) → Prop) (honest : accept (fun _ => false))
    (replay : ∀ f g, accept f → (∀ x ∈ queries, g x = f x) → accept g)
    (sound : ∀ f, Fintype.card X ≤ 2*#{x | f x} → ¬accept f) :
    Fintype.card X < 2*queries.card := by
  by_contra! few
  let g := fun x => decide (x ∉ queries)
  have fill : accept g := replay _ g honest (by intro x hx; simp [g,hx])
  apply sound g _ fill
  rw [show univ.filter (fun x => g x = true) = univ \ queries by ext; simp [g],
    card_sdiff_of_subset (subset_univ _),card_univ]
  omega

end
end RhoFloor.Track108
