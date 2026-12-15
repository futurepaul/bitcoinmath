module

public import RhoFloor.Frontier.Track74Helper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace RhoFloor.Track74
open Finset

variable {V : Type} [AddCommGroup V] {h : ℕ}

private theorem eq_zero (a b : F) : a+b = 0 ↔ b = a := by revert a b; decide

/-- The fiber above a satisfying input has exactly one auxiliary assignment.
There are h gate equations and one equation for all terminal products. -/
theorem tseitin {p : V → F} (hp : Helpers h p) :
    ∃ (Q : Fin (h+1) → V × Cube h → F) (w : V → Cube h),
      (∀ i, Deg 2 (Q i)) ∧
      ∀ x y, (∀ i, Q i (x,y) = 0) ↔ p x = 1 ∧ y = w x := by
  induction hp with
  | @done V _ q hq =>
    refine ⟨fun _ z => 1 + q z.1, fun _ => 0, fun _ => ?_, ?_⟩
    · exact (Deg.const 1 2).add (hq.degree.pre Prod.fst (fun _ _ => rfl))
    · intro x y
      simp [eq_zero, Subsingleton.elim y 0]
  | @gate V _ a b h g ha hb _ ih =>
    obtain ⟨Q,w,hd,he⟩ := ih
    let t (z : V × Cube (h+1)) : (V × F) × Cube h := ((z.1,z.2 0),Fin.tail z.2)
    let p (x : V) := a x * b x
    let e (z : V × Cube (h+1)) := p z.1 + z.2 0
    refine ⟨Fin.cons e (fun i z => Q i (t z)), fun x => Fin.cons (p x) (w (x,p x)), ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ((ha.mul hb).pre Prod.fst (fun _ _ => rfl)).add
          ((Deg.linear (f := fun z : V × Cube (h+1) => z.2 0) (fun _ _ => rfl)).mono (by decide))
      | succ j =>
        rw [Fin.cons_succ]; exact (hd j).pre t (fun _ _ => rfl)
    · intro x y
      rw [Fin.forall_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, e, t, eq_zero, he]
      constructor
      · rintro ⟨hy, hg, hw⟩
        rw [hy] at hg hw
        exact ⟨hg, by rw [← hw, ← hy, Fin.cons_self_tail]⟩
      · rintro ⟨hg,rfl⟩
        exact ⟨by simp,by simpa [p] using hg,by simp⟩

theorem mq_variables (n h : ℕ) (c : ℝ) (he : (h : ℝ) = c*n) :
    Fintype.card (Cube n × Cube h) = 2^(n+h) ∧ ((n+h : ℕ) : ℝ) = (1+c)*n := by
  rw [Fintype.card_prod, cube_size, cube_size, pow_add, Nat.cast_add, he]
  exact ⟨rfl, by ring⟩

theorem mq_cutoff (γ c n : ℝ) (hγ : 0 < γ) (hn : 0 < n) :
    (2:ℝ) ^ (γ * ((1+c)*n)) < 2 ^ n ↔ c < 1/γ - 1 := by
  rw [Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ) < 2), ← mul_assoc,
    mul_lt_iff_lt_one_left hn, lt_sub_iff_add_lt, lt_div_iff₀ hγ, add_comm c, mul_comm γ]

theorem mq_numbers :
    (1:ℝ)/0.8765 - 1 < 0.45 ∧ (1:ℝ)/0.8040 - 1 < 0.45 ∧
    (1:ℝ)/0.6943 - 1 < 0.45 ∧ (0.45:ℝ) < 1 := by norm_num

inductive Tree
  | leaf
  | fork (l r : Tree)

def Tree.nodes : Tree → ℕ
  | .leaf => 0
  | .fork l r => l.nodes + r.nodes + 1

def Tree.depth : Tree → ℕ
  | .leaf => 0
  | .fork l r => max l.depth r.depth + 1

theorem Tree.capacity (t : Tree) (k : ℕ) (h : t.depth ≤ k) : t.nodes + 1 ≤ 2^k := by
  induction t generalizing k with
  | leaf => exact Nat.one_le_pow _ _ (by decide)
  | fork l r a b =>
    cases k with
    | zero => simp [depth] at h
    | succ k =>
      simp only [depth, Nat.add_le_add_iff_right, max_le_iff] at h
      have := a k h.1
      have := b k h.2
      rw [nodes, pow_succ]; omega

theorem checkpoint (k : ℕ) (hk : 1 ≤ k) (c : ℝ) :
    ((1 - 1/(2:ℝ)^(k+1))*(1+c/(2^k-1)) < 1 ↔ c < (2^k-1)/(2^(k+1)-1)) ∧
    ((2:ℝ)^k-1)/(2^(k+1)-1) < 1/2 := by
  rw [pow_succ]
  have h : 1 < (2:ℝ)^k := one_lt_pow₀ (by norm_num) (by omega)
  have ha : 0 < (2:ℝ)^k - 1 := by linarith
  have hb : 0 < (2:ℝ)^k * 2 - 1 := by linarith
  constructor
  · rw [lt_div_iff₀ hb]
    field_simp
    constructor <;> intro hh <;> linarith
  · rw [div_lt_iff₀ hb]; linarith

theorem verifier_gap (v n : ℝ) (hv : 1 < v) (hn : 0 < n) :
    10*n < (3*3+v)*n := by nlinarith

end RhoFloor.Track74
