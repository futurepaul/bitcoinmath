module

public import RhoFloor.Frontier.Track93Energy

@[expose] public section
noncomputable section
namespace RhoFloor.Track93
open Track67 Finset Submodule

variable {I : Type} [Fintype I] {q : I → ℝ}

theorem avg_mono (hq : prob q) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    avg q f ≤ avg q g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hq.1 i)

theorem avg_const (hq : prob q) (c : ℝ) : avg q (fun _ => c) = c := by
  rw [avg,← sum_mul,hq.2,one_mul]

theorem avg_add (q f g : I → ℝ) :
    avg q (fun i => f i + g i) = avg q f + avg q g := by
  simp [avg,mul_add,sum_add_distrib]

def sigma (q : I → ℝ) := ∑ i, q i ^ 2

theorem square_mass (q : I → ℝ) : avg q q = sigma q := by simp [avg,sigma,sq]

variable {n : ℕ} [DecidableEq I]

def hit {A : Type} [DecidableEq A] (x y : A) : ℝ := if x = y then 1 else 0

theorem hit_avg (q : I → ℝ) (x : I) : avg q (hit x) = q x := by
  simp [avg,hit]

omit [DecidableEq I] in
theorem four_term_cs (x : I → Cube n) (hx : Function.Injective x) (q : I → ℝ) (v : Cube n) :
    (avg q fun i => avg q fun j => hit v (x i + x j)) ≤ sigma q := by
  classical
  have row (i : I) : (∑ j, hit v (x i + x j)) ≤ 1 := by
    by_cases h : ∃ j, v = x i + x j
    · obtain ⟨j,rfl⟩ := h
      simp [hit,hx.eq_iff]
    simp [hit,not_exists.mp h]
  have bd : ∑ i, ∑ j, q i^2 * hit v (x i + x j) ≤ sigma q := by
    simp_rw [← mul_sum]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (row i)
  have bd' : ∑ i, ∑ j, q j^2 * hit v (x i + x j) ≤ sigma q := by
    rw [sum_comm]
    simpa only [add_comm (x _) (x _)] using bd
  have h : 2 * (avg q fun i => avg q fun j => hit v (x i + x j)) ≤
      (∑ i, ∑ j, q i^2 * hit v (x i + x j)) + (∑ i, ∑ j, q j^2 * hit v (x i + x j)) := by
    simp only [avg,mul_sum,← sum_add_distrib]
    apply sum_le_sum; intro i _
    apply sum_le_sum; intro j _
    have pos : 0 ≤ hit v (x i + x j) := by unfold hit; split <;> norm_num
    linarith only [mul_nonneg (sq_nonneg (q i-q j)) pos]
  linarith

def six (d : I → I → ℝ) (i j k l : I) :=
  d i j + d i k + d i l + d j k + d j l + d k l

omit [Fintype I] in
theorem draw_point (x : I → Cube n) {d : I → I → ℝ}
    (tri : ∀ i j k, d i j + d i k + d j k ≤ 2)
    (ind : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      x i + x j ≠ x k + x l → six d i j k l ≤ 3) (i j k l : I) :
    six d i j k l ≤ 3 + hit i j + hit i k + hit i l + hit j k + hit j l + hit k l +
      hit (x i + x j) (x k + x l) := by
  have bound : six d i j k l ≤ 4 := by
    unfold six
    linarith only [tri i j k,tri i j l,tri i k l,tri j k l]
  have pos {A : Type} [DecidableEq A] (a b : A) : 0 ≤ hit a b := by
    unfold hit; split <;> norm_num
  have each := And.intro (pos i j) (And.intro (pos i k) (And.intro (pos i l)
    (And.intro (pos j k) (And.intro (pos j l) (And.intro (pos k l) (pos (x i+x j) (x k+x l)))))))
  have eq {A : Type} [DecidableEq A] {a b : A} (h : a = b) : hit a b = 1 := by simp [hit,h]
  by_cases e : i = j
  · linarith only [each,bound,eq e]
  by_cases f : i = k
  · linarith only [each,bound,eq f]
  by_cases g : i = l
  · linarith only [each,bound,eq g]
  by_cases h : j = k
  · linarith only [each,bound,eq h]
  by_cases a : j = l
  · linarith only [each,bound,eq a]
  by_cases b : k = l
  · linarith only [each,bound,eq b]
  by_cases c : x i + x j = x k + x l
  · linarith only [each,bound,eq c]
  linarith only [each,ind i j k l e f g h a b c]

theorem four_draw (x : I → Cube n) (hx : Function.Injective x) {d : I → I → ℝ}
    (tri : ∀ i j k, d i j + d i k + d j k ≤ 2)
    (ind : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      x i + x j ≠ x k + x l → six d i j k l ≤ 3)
    (hq : prob q) : 6 * energy d q ≤ 3 + 7*sigma q := by
  have h := avg_mono hq fun i => avg_mono hq fun j => avg_mono hq fun k =>
    avg_mono hq fun l => draw_point x tri ind i j k l
  have c := avg_mono hq fun i => avg_mono hq fun j => four_term_cs x hx q (x i+x j)
  unfold six at h
  simp only [avg_add,avg_const hq,hit_avg,square_mass] at h c
  unfold energy
  linarith

theorem combined_bound {E α σ : ℝ} (matching : E ≤ (1 + α - σ)/2)
    (draw : 6*E ≤ 3+7*σ) : E ≤ 1/2 + 7*α/20 := by linarith

end RhoFloor.Track93
