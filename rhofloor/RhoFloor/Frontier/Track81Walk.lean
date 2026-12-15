module

public import RhoFloor.Frontier.Track81Signs

@[expose] public section
namespace RhoFloor.Track81
open Track73 Track73.Atlas
noncomputable section

open Finset

/-- A rational transfer matrix. Edges are directed. A label records the change
of Fourier character on traversing one edge. -/
structure Walk (J V E : Type) where
  next : E → V
  row : V → E → ℚ
  change : E → Finset J → Finset J
  label : E → Finset J

variable {J V E : Type} [Fintype E] (A : Walk J V E)

def paths (h : Kernel J) (x : Vec V) : ℕ → Finset J → V → ℚ
  | 0,S,u => h S * x u
  | n+1,S,u => ∑ e, A.row u e * paths h x n (A.change e S) (A.next e)

def walkTrace [Fintype V] [DecidableEq V] (p : ℕ) : Potential J :=
  fun h => ∑ v, paths A h (unitV v) p ∅ v

private theorem paths_split (x : Vec V) (n : ℕ) (S : Finset J) (u : V) :
    Splits (fun h => paths A h x n S u) := by
  induction n generalizing S u with
  | zero =>
    intro a b c h; simp only [paths,← add_mul,h,mul_assoc]
  | succ n ih =>
    simp only [paths]
    apply split_sum
    intro e _ a b c h
    rw [← mul_add,ih _ _ a b c h]; ring

theorem trace_splits [Fintype V] [DecidableEq V] (p : ℕ) :
    Splits (walkTrace A p) :=
  split_sum _ _ (fun _ _ => paths_split A _ _ _ _)

variable [DecidableEq J]

/-- A fresh edge introduces at least one new label. An edge meeting the
current set can cancel at most two labels. -/
structure Sparse (p : ℕ) (r : ℚ) : Prop where
  scale : 0 < r
  small : r ≤ 1
  width : ∀ e S, (A.change e S).card ≤ S.card + 2
  loss : ∀ e S, S.card ≤ (A.change e S).card + 2
  fresh : ∀ e S, Disjoint S (A.label e) → S.card + 1 ≤ (A.change e S).card
  total : ∀ u, ∑ e, |A.row u e| ≤ 1
  load : ∀ u j, (2*p : ℕ) * (∑ e, if j ∈ A.label e then |A.row u e| else 0) ≤ r^3

omit [DecidableEq J] in
private theorem split_cost [DecidableEq J] {p : ℕ} {r : ℚ} (h : Sparse A p r)
    (S : Finset J) (hs : S.card ≤ 2*p) (u : V) :
    ∑ e, (if Disjoint S (A.label e) then 0 else |A.row u e|) ≤ r^3 := by
  have hr := h.scale
  rcases Nat.eq_zero_or_pos (2*p) with he|he
  · have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs.trans_eq he))
    simp [hz]; positivity
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < ((2*p : ℕ):ℚ) by exact_mod_cast he)
  calc
    _ ≤ ((2*p : ℕ):ℚ) * ∑ e, ∑ j ∈ S, if j ∈ A.label e then |A.row u e| else 0 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro e _
      split
      · apply sum_nonneg; intro i _; split <;> simp
      next h' =>
        obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp h'
        simpa only [ite_eq_left hj'] using single_le_sum
          (f := fun j => if j ∈ A.label e then |A.row u e| else 0)
          (fun i _ => by split <;> simp) hj
    _ ≤ ∑ _j ∈ S, r^3 := by
      rw [sum_comm,Finset.mul_sum]
      exact sum_le_sum fun j _ => h.load u j
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

private theorem row_estimate {p : ℕ} {r : ℚ} (h : Sparse A p r)
    (S : Finset J) (hs : S.card ≤ 2*p) (u : V) :
    ∑ e, |A.row u e| * r^(A.change e S).card ≤ 2*r * r^S.card := by
  have hr := h.scale
  apply le_of_mul_le_mul_right _ (show 0 < r^2 by positivity)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ e, (|A.row u e| * (r^3*r^S.card) +
        (if Disjoint S (A.label e) then 0 else |A.row u e|) * r^S.card) := by
      apply sum_le_sum
      intro e _
      rw [mul_assoc,← pow_add]
      split
      · next hd =>
        rw [zero_mul,add_zero,← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h.small
          (by have := h.fresh e S hd; omega)) (abs_nonneg _)
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h.small (h.loss e S)) (abs_nonneg _))
    _ ≤ _ := by
      rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      linarith only [mul_le_mul_of_nonneg_right (h.total u) (show 0 ≤ r^3*r^S.card by positivity),
        mul_le_mul_of_nonneg_right (split_cost A h S hs u) (show 0 ≤ r^S.card by positivity)]

theorem path_estimate {p : ℕ} {r : ℚ} (h : Sparse A p r)
    (x : Vec V) (hx : ∀ u, |x u| ≤ 1) (n : ℕ) (S : Finset J) (u : V)
    (hs : S.card + 2*n ≤ 2*p) :
    |paths A (initial J) x n S u| ≤ (2*r)^n * r^S.card := by
  have hr := h.scale
  induction n generalizing S u with
  | zero =>
    by_cases he : S = ∅
    · simpa [initial,paths,he] using hx u
    simp [initial,paths,he]; positivity
  | succ n ih =>
    rw [paths]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ e, (2*r)^n * (|A.row u e| * r^(A.change e S).card) := by
        apply sum_le_sum
        intro e _
        rw [abs_mul,mul_left_comm ((2*r)^n)]
        exact mul_le_mul_of_nonneg_left (ih _ _ (by have := h.width e S; omega)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum,pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (row_estimate A h _ (by omega) _) (by positivity)

theorem trace_budget [Fintype V] [DecidableEq V] {p : ℕ} {r : ℚ} (h : Sparse A p r) :
    walkTrace A p (initial J) ≤ Fintype.card V * (2*r)^p := by
  unfold walkTrace
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun v _ => (le_abs_self _).trans ?_
  simpa only [card_empty,pow_zero,mul_one] using path_estimate A h (unitV v)
    (fun u => by simp [unitV,Pi.single_apply]; split <;> simp) p ∅ v (by simp)
