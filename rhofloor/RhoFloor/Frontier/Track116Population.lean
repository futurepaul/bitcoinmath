module
public import RhoFloor.Frontier.Track116Tails

@[expose] public section
noncomputable section
namespace RhoFloor.Track116
open Finset Track112
open scoped Classical

-- T k is P(X > k). Conditioning on the first child leaves a sum of
-- powers of q for the second child. This is a finite convolution.
def envelope (p T : ℕ → ℝ) (q : ℝ) (k : ℕ) :=
  (T k+p k) + ∑ i ∈ range k, p i*q^(k-i)

theorem envelope_step (p T : ℕ → ℝ) (q : ℝ) (k : ℕ)
    (diff : T (k+1)+p (k+1) = T k) :
    envelope p T q (k+1) = q*envelope p T q k + (1-q)*T k := by
  unfold envelope
  rw [diff,sum_range_succ]
  have e : (∑ i ∈ range k, p i*q^(k+1-i)) = q*∑ i ∈ range k, p i*q^(k-i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by
      rw [show k+1-i = k-i+1 by have := mem_range.mp hi; omega,pow_succ]; ring
  rw [e,show k+1-k = 1 by omega]
  ring

theorem child_convolution (p T : ℕ → ℝ) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (prob : ∀ i, 0 ≤ p i) (total : T 0+p 0 = 1)
    (diff : ∀ k, T (k+1)+p (k+1) = T k)
    (geom : ∀ k, T k ≤ q^(k+1)) (k : ℕ) :
    T k+p k+(∑ i ∈ range k, p i*T (k-i-1)) ≤ doubleTail q k := by
  have bound (n) : envelope p T q n ≤ doubleTail q n := by
    induction n with
    | zero => simp [envelope,doubleTail,total]
    | succ n ih =>
      rw [envelope_step p T q n (diff n)]
      apply (add_le_add (mul_le_mul_of_nonneg_left ih lo)
        (mul_le_mul_of_nonneg_left (geom n) (sub_nonneg.mpr hi))).trans
      unfold doubleTail
      rw [pow_succ]
      push_cast
      exact le_of_eq (by ring)
  apply le_trans _ (bound k)
  unfold envelope
  exact add_le_add_right (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    ((geom (k-i-1)).trans_eq (by rw [show k-i-1+1 = k-i by have := mem_range.mp hi; omega]))
    (prob i)) _

def pairTail (p T : ℕ → ℝ) (k : ℕ) :=
  T k+p k+∑ i ∈ range k, p i*T (k-i-1)

theorem finite_population (h : ℕ) (pos : 0 < h) (p T : ℕ → ℕ → ℝ)
    (base : ∀ k, T h k = 0) (prob : ∀ m i, 0 ≤ p m i)
    (total : ∀ m, T m 0+p m 0 = 1)
    (diff : ∀ m k, T m (k+1)+p m (k+1) = T m k)
    (uniform : ∀ m ≥ h, ∀ k,
      T (m+1) k = (m*T m k+pairTail (p m) (T m) k)/(m+1:ℝ))
    (m : ℕ) (large : h ≤ m) (k : ℕ) : T m k ≤ (1-(h:ℝ)/m)^(k+1) := by
  refine geometric_population h pos T base ?_ m large k
  intro j hj i ih
  have jp : (0:ℝ) < j := by exact_mod_cast pos.trans_le hj
  have low : 0 ≤ 1-(h:ℝ)/j := sub_nonneg.mpr ((div_le_one jp).mpr (by exact_mod_cast hj))
  rw [uniform _ hj]
  exact div_le_div_of_nonneg_right (add_le_add_right
    (child_convolution _ _ _ low (sub_le_self _ (by positivity)) (prob j) (total j)
      (diff j) ih i) _) (by positivity)

theorem two_children (X : Type) [Fintype X] (a b cone : X → ℕ) (H h : ℕ)
    (positive : h < H) (embed : ∀ x, cone x ≤ h+1+a x+b x) (q : ℝ)
    (aTail : ∀ k, (#{x | k ≤ a x}:ℝ) ≤ q^k*Fintype.card X)
    (bTail : ∀ k, (#{x | k ≤ b x}:ℝ) ≤ q^k*Fintype.card X) :
    (#{x | H < cone x}:ℝ) ≤ 2*q^((H-h)/2)*Fintype.card X := by
  let k := (H-h)/2
  have sub : univ.filter (fun x => H < cone x) ⊆
      univ.filter (fun x => k ≤ a x) ∪ univ.filter (fun x => k ≤ b x) := by
    intro x hx
    have := (mem_filter.mp hx).2
    have := embed x
    simp only [mem_union,mem_filter,mem_univ,true_and]
    unfold k
    omega
  have le := (card_le_card sub).trans (card_union_le ..)
  have e : (#{x | H < cone x}:ℝ) ≤ (#{x | k ≤ a x}:ℝ) + (#{x | k ≤ b x}:ℝ) := by exact_mod_cast le
  exact e.trans ((add_le_add (aTail k) (bTail k)).trans (by unfold k; linarith))

end RhoFloor.Track116
