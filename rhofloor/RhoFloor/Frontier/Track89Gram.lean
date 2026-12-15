module

public import RhoFloor.Frontier.Track89Dual
public import RhoFloor.Frontier.Track89Radius

@[expose] public section
namespace RhoFloor.Track89
open Matrix Finset
noncomputable section

def integerEv (E : ℕ → ℤ) (p : Terms) := (p.map (fun t => t.2*E t.1)).sum

theorem scale_ev (E : ℕ → ℤ) (d : ℝ) (p : Terms) :
    ev (fun x => (E x : ℝ)/d) p = (integerEv E p : ℝ)/d := by
  induction p with
  | nil => simp [ev,integerEv]
  | cons a p ih =>
    change (a.2:ℝ)*((E a.1:ℝ)/d) + ev (fun x => (E x:ℝ)/d) p = ((a.2 * E a.1 + integerEv E p : ℤ) : ℝ) / d
    rw [ih,Int.cast_add,Int.cast_mul,add_div,mul_div_assoc]

def score (f : ℕ → ℝ) (p : Terms) := (p.map fun t => t.2*f t.1).sum

private theorem list_sum_swap {α : Type} {d : ℕ} (l : List α) (f : α → Fin d → ℝ) :
    (l.map (fun a => ∑ k, f a k)).sum = ∑ k, (l.map (fun a => f a k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem gram_positive {n d : ℕ} (E : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (w : Fin d → ℝ)
    (hw : ∀ k, 0 ≤ w k)
    (he : ∀ a b, a ≤ 4*n+n*n → b ≤ 4*n+n*n →
      E (tag a ||| tag b) = ∑ k, w k * g a k * g b k) : wirePSD n E := by
  rintro ⟨c,p⟩ hp
  have valid (x) (hx : x ∈ p) : x.1 ≤ 4*n+n*n := of_decide_eq_true (List.all_eq_true.mp hp x hx)
  have calcRow (x) (hx : x ∈ p) :
      ev E (p.map (fun y => (tag x.1 ||| tag y.1,(c:ℤ)*x.2*y.2))) =
        ∑ k, (c:ℝ)*w k*score (fun i => g i k) p * (x.2*g x.1 k) := by
    unfold ev score
    rw [List.map_map]
    simp only [← List.sum_map_mul_left,← List.sum_map_mul_right]
    rw [← list_sum_swap]
    congr 1
    apply List.map_congr_left
    intro y hy
    simp only [Function.comp_apply,Int.cast_mul,Int.cast_natCast,he _ _ (valid x hx) (valid y hy),
      Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have sumRows (l : Terms) (hl : ∀ x ∈ l, x ∈ p) :
      ev E (l.flatMap fun x => p.map (fun y => (tag x.1 ||| tag y.1,(c:ℤ)*x.2*y.2))) =
      ∑ k, (c:ℝ)*w k*score (fun i => g i k) p * score (fun i => g i k) l := by
    induction l with
    | nil => simp [ev,score]
    | cons x l ih =>
      rw [List.flatMap_cons,ev_append,calcRow x (hl x (by simp)),ih (fun y hy => hl y (by simp [hy]))]
      simp only [score,List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
  change 0 ≤ ev E (p.flatMap fun x => p.map (fun y => (tag x.1 ||| tag y.1,(c:ℤ)*x.2*y.2)))
  rw [sumRows p (fun _ h => h)]
  apply sum_nonneg
  intro k _
  rw [mul_assoc,← pow_two]
  exact mul_nonneg (mul_nonneg (by positivity) (hw k)) (sq_nonneg _)

def zDot (d : ℕ) (g : ℕ → ℕ → ℤ) (w : ℕ → ℤ) (a b : ℕ) :=
  ((List.range d).map fun k => w k * g a k * g b k).sum

theorem zDot_real (d : ℕ) (g : ℕ → ℕ → ℤ) (w : ℕ → ℤ) (a b : ℕ) (D : ℝ) :
    (zDot d g w a b : ℝ) / D =
      ∑ k : Fin d, ((w k : ℝ)/D)*(g a k : ℝ)*(g b k : ℝ) := by
  unfold zDot
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range,
    Int.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro k _
  push_cast
  ring

theorem gram_rank {d n : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (w : Fin d → ℝ) (L : Matrix (Fin d) (Fin n) ℝ)
    (he : L*X = 1) (hw : ∀ k, w k ≠ 0) :
    (X * diagonal w * Xᵀ).rank = d := by
  have h : L * (X * diagonal w * Xᵀ) * Lᵀ = diagonal w := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,
      Matrix.mul_assoc,← transpose_mul,he,transpose_one,Matrix.mul_one]
  have hd : (diagonal w).rank = d := by simp [rank_diagonal,hw]
  apply le_antisymm
  · exact (rank_mul_le_left _ _).trans (rank_le_width _)
  calc
    d = _ := hd.symm
    _ = _ := congrArg Matrix.rank h.symm
    _ ≤ _ := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
