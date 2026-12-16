module
public import RhoFloor.Frontier.Track110Guess
public import RhoFloor.Frontier.Track110Mass

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

/-- Each fork bisects the formal input fiber. Its size k is retained on
a forced edge. At depth s the measured cardinality is the actual fiber. -/
inductive MaskTree {X : Type} [DecidableEq X] (m f u size : X → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Finset X → Prop where
  | leaf (x) :
      MaskTree m f u size 0 (size x) (m x) (f x) (u x) {x}
  | forced {n k a b c L} (w : ℕ) (child : MaskTree m f u size n k (a+1) (b+1) (c+w) L) :
      MaskTree m f u size (n+1) k a b c L
  | fork {n k a b c L R} (w : ℕ) (kind : w = 0 ∨ w = 1) (disjoint : Disjoint L R)
      (left : MaskTree m f u size n k (a+w) b (c+w) L)
      (right : MaskTree m f u size n k (a+w) b c R) :
      MaskTree m f u size (n+1) (2*k) a b c (L ∪ R)

def weightAt (φ : ℝ) (m f u : ℕ) := (2/φ)^m * φ^f / φ^u

theorem scan_weight {X : Type} [DecidableEq X] (m f u size : X → ℕ) (φ : ℝ)
    (pos : 1 ≤ φ) (gold : 1 + 1/φ ≤ φ) {n k a b c : ℕ} {P : Finset X}
    (tree : MaskTree m f u size n k a b c P) :
    (∑ x ∈ P, weightAt φ (m x) (f x) (u x)) ≤ 2^n * weightAt φ a b c := by
  have hp : 0 < φ := by linarith
  induction tree with
  | leaf => simp
  | @forced n k a b c L w _ ih =>
    apply ih.trans
    unfold weightAt
    rw [pow_add φ c w,pow_succ,pow_succ,pow_succ]

    calc
      _ ≤ 2^n * ((2/φ)^a * (2/φ) * (φ^b * φ) / φ^c) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ pos)
      _ = _ := by field_simp
  | @fork n k a b c L R w kind disjoint _ _ ih jh =>
    rw [sum_union disjoint]
    apply (add_le_add ih jh).trans
    rcases kind with rfl|rfl
    · simp only [add_zero,pow_succ]; linarith
    unfold weightAt
    rw [pow_succ,pow_succ,pow_succ]
    convert mul_le_mul_of_nonneg_left gold (show 0 ≤ 2^n*((2/φ)^a*φ^b/φ^c)*(2/φ) by positivity) using 1 <;>
      field_simp; ring

theorem scan_dimension {X : Type} [DecidableEq X] (m f u size : X → ℕ) {n k a b c : ℕ} {P : Finset X}
    (tree : MaskTree m f u size n k a b c P) (start : k = 2^(n+b)) :
    ∀ x ∈ P, size x = 2^(f x) := by
  induction tree with
  | leaf x => simpa using start
  | @forced n k a b c L w _ ih => exact ih (by rw [start]; congr 1; omega)
  | @fork n k a b c L R w _ _ _ _ ih jh =>
    rw [show n+1+b = n+b+1 by omega,pow_succ'] at start
    have e := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) start
    intro x hx
    exact (mem_union.mp hx).elim (ih e x) (jh e x)

theorem weighted_masks {X : Type} [DecidableEq X] (m f u size : X → ℕ) (s : ℕ) (P : Finset X)
    (tree : MaskTree m f u size s (2^s) 0 0 0 P)
    (free : ∀ x ∈ P, 2^(u x) ≤ size x) :
    (∑ x ∈ P, ((161804/200000:ℝ)⁻¹)^(m x)) ≤ 2^s := by
  have mass := scan_weight m f u size (161804/100000) (by norm_num) (by norm_num) tree
  simp only [weightAt,pow_zero,mul_one,div_one] at mass
  apply le_trans _ mass
  apply sum_le_sum
  intro x hx
  have bound := free x hx
  rw [scan_dimension m f u size tree rfl x hx] at bound
  have h := (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp bound
  rw [show (161804/200000:ℝ)⁻¹ = 2/(161804/100000) by norm_num,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by positivity)

theorem raw_crossing (s r : ℝ) :
    min (2*r) (s-973*r/10000) ≤ 20000*s/20973 ∧
    (20973*r = 10000*s → 2*r = s-973*r/10000) := by
  rw [min_le_iff]
  constructor
  · by_cases h : 20973*r ≤ 10000*s
    · left; linarith
    right; linarith
  intro; linarith

end
end RhoFloor.Track110
