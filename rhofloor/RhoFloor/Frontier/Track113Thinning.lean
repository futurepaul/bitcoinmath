module
-- Shared finite lemmas adapted from Track 109. See the Track 113 proof draft.
public import RhoFloor.Frontier.Track113Moments

@[expose] public section
noncomputable section
namespace RhoFloor.Track113

open Finset Real
open scoped Classical

theorem one_seed {S X : Type} [Fintype S] [Fintype X] {n : ℕ}
    (size : Fintype.card X ≤ 2^n) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1)
    (bad : X → S → Prop) [∀ x s, Decidable (bad x s)]
    (prob : ∀ x, ∑ s, (if bad x s then q s else 0) ≤ (1/2:ℝ)^(2*(n+1))) :
    ∃ s, ∀ x, ¬bad x s := by
  by_contra! fail
  have lo : 1 ≤ ∑ s, ∑ x, if bad x s then q s else 0 := by
    rw [← unit]
    apply sum_le_sum
    intro s _
    obtain ⟨x,hx⟩ := fail s
    simpa only [ite_eq_left hx] using single_le_sum (s := univ)
      (f := fun x => if bad x s then q s else 0)
      (fun x _ => by split; exact hq s; exact le_rfl) (mem_univ x)
  rw [sum_comm] at lo
  have hi := lo.trans (sum_le_sum (fun x _ => prob x))
  rw [sum_const,card_univ,nsmul_eq_mul,one_div,inv_pow,← div_eq_mul_inv,
    le_div_iff₀ (by positivity),one_mul] at hi
  have : 2^(2*(n+1)) ≤ Fintype.card X := by exact_mod_cast hi
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show n < 2*(n+1) by omega)).not_ge
    (this.trans size)

def tickets {T : Type} [Fintype T] (x : T → Bool) := ∑ i, (x i).toNat

theorem linear_ambiguity {X T : Type} [Fintype X] [Fintype T] {n width : ℕ}
    (size : Fintype.card X ≤ 2^n) (yes : X → Prop) (p : X → T → ℝ)
    (q : (Fin width → Bool) → ℝ) (pick : X → (Fin width → Bool) → T → Bool)
    (hq : ∀ s, 0 ≤ q s) (unit : ∑ s, q s = 1) (hp : ∀ x i, 0 ≤ p x i ∧ p x i ≤ 1)
    (wise : ∀ x, Matches (2*(n+1)) (p x) q (pick x))
    (zeros : ∀ x, ¬yes x → ∀ s, tickets (pick x s) = 0)
    {η D : ℝ} (he : 0 < η) (small : η ≤ 1/10) (hd : 0 < D)
    (scale : 1024*(2*((n : ℝ)+1)) ≤ η^2*D) (ceil : η^2*D ≤ 2048*(2*((n : ℝ)+1)))
    (near : ∀ x, yes x → |(∑ i, p x i)-D| ≤ η*D/4) :
    ∃ s : Fin width → Bool, ∀ x,
      (¬yes x → tickets (pick x s) = 0) ∧
      (yes x → 0 < tickets (pick x s) ∧ |(tickets (pick x s) : ℝ)-D| ≤ η*D ∧
        η^2 * tickets (pick x s) ≤ 8192*((n:ℝ)+1)) := by
  let bad := fun x s => yes x ∧ η*D/2 ≤ |dev (p x) (pick x s)|
  have ed : η*D ≤ D := mul_le_of_le_one_left hd.le (by linarith)
  have big : 1024*(2*((n:ℝ)+1)) ≤ D :=
    scale.trans (mul_le_of_le_one_left hd.le (by nlinarith))
  have prob (x) : ∑ s, (if bad x s then q s else 0) ≤ (1/2:ℝ)^(2*(n+1)) := by
    by_cases hx : yes x
    · obtain ⟨l,r⟩ := abs_le.mp (near _ hx)
      have m : ((n+1 : ℕ) : ℝ) ≤ ∑ i, p x i := by push_cast; linarith
      have b := thinning_tail (hp x) hq (Nat.succ_pos n) m (wise x) he hd
        (by linarith) (by push_cast; exact scale)
      simpa [tail,bad,hx] using b.1.trans b.2.le
    simp [bad,hx]
  obtain ⟨s,ok⟩ := one_seed size q hq unit bad prob
  refine ⟨s,fun x => ⟨fun hx => zeros _ hx _,fun hx => ?_⟩⟩
  have h : |dev (p x) (pick x s)| < η*D/2 := lt_of_not_ge fun ge => ok x ⟨hx,ge⟩
  have t : dev (p x) (pick x s) = (tickets (pick x s):ℝ) - ∑ i, p x i := by
    simp [dev,tickets,sum_sub_distrib]
  rw [t] at h
  obtain ⟨l,r⟩ := abs_lt.mp h
  obtain ⟨a,b⟩ := abs_le.mp (near x hx)
  have pos : (0:ℝ) < tickets (pick x s) := by linarith
  refine ⟨by exact_mod_cast pos,abs_le.mpr ⟨by nlinarith,by nlinarith⟩,?_⟩
  have up : (tickets (pick x s):ℝ) ≤ 2*D := by linarith
  linarith [mul_le_mul_of_nonneg_left up (sq_nonneg η)]

theorem polynomial_seed (n names denom : ℕ) :
    2*(n+1)*max names denom + (max names denom)^3 ≤
      3*(n+names+denom+1)^3 := by
  let b := n+names+denom+1
  have h : max names denom ≤ b := by unfold b; omega
  have k : n+1 ≤ b := by unfold b; omega
  have j : 1 ≤ b := by unfold b; omega
  calc
    _ ≤ 2*b*b*b + b^3 := by
      calc
        _ ≤ 2*b*b + b^3 := by gcongr
        _ ≤ _ := by gcongr; exact Nat.le_mul_of_pos_right _ j
    _ = _ := by unfold b; ring

theorem single_selection_example (m : ℕ) :
    let p := fun _ : Fin m => (1:ℝ)
    let q := mass p
    Matches (2*m) p q id ∧ tickets (fun _ : Fin m => true) = m := by
  refine ⟨by intro f g; simp only [id_eq]; congr 1; ext; simp,?_⟩
  simp [tickets]

end RhoFloor.Track113
