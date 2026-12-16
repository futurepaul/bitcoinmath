module
public import RhoFloor.Frontier.Track109Witnesses

@[expose] public section
noncomputable section
namespace RhoFloor.Track109

open Finset
open scoped Classical

-- Minimize total distance to the bags of the marked leaves.
theorem centroid {B X : Type} [Fintype B] [Nonempty B] [Fintype X]
    (dist : B → X → ℕ) (branch : B → B → Finset X) (adj : B → B → Prop)
    (near : ∀ a b, adj a b → ∀ x ∈ branch a b, dist b x + 1 = dist a x)
    (far : ∀ a b, adj a b → ∀ x ∉ branch a b, dist b x ≤ dist a x + 1) :
    ∃ a, ∀ b, adj a b → 2*#(branch a b) ≤ Fintype.card X := by
  obtain ⟨a,_,h⟩ := exists_min_image univ (fun b => ∑ x, dist b x) univ_nonempty
  refine ⟨a,fun b edge => ?_⟩
  have point (x) : dist b x + (if x ∈ branch a b then 2 else 0) ≤ dist a x + 1 := by
    split
    next hx => have := near a b edge x hx; omega
    next hx => simpa using far a b edge x hx
  have tot := sum_le_sum (s := univ) fun x _ => point x
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    smul_eq_mul] at tot
  have u := h b (mem_univ _)
  omega

theorem balance {B : Type} (s : Finset B) (w : B → ℕ) {N : ℕ}
    (cap : ∀ i ∈ s, 2*w i ≤ N) (many : N ≤ 4*∑ i ∈ s, w i) :
    ∃ t ⊆ s, N ≤ 4*∑ i ∈ t, w i ∧ 2*∑ i ∈ t, w i ≤ N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,many,by simp⟩
  | @insert i s hi ih =>
    have b := cap i (mem_insert_self ..)
    by_cases big : N ≤ 4*w i
    · exact ⟨{i},singleton_subset_iff.mpr (mem_insert_self ..),by simpa,by simpa⟩
    by_cases enough : N ≤ 4*∑ j ∈ s, w j
    · obtain ⟨t,sub,l,r⟩ := ih (fun j hj => cap j (mem_insert_of_mem hj)) enough
      exact ⟨t,sub.trans (subset_insert ..),l,r⟩
    exact ⟨_,Subset.rfl,many,by rw [sum_insert hi]; omega⟩

theorem separator_wires {B : Type} (bag : Finset B) (ports : B → ℕ) (w : ℕ)
    (size : #bag ≤ w+1) (degree : ∀ i ∈ bag, ports i ≤ 3) :
    ∑ i ∈ bag, ports i ≤ 3*(w+1) := by
  have h := sum_le_card_nsmul _ _ _ degree
  rw [smul_eq_mul] at h
  exact h.trans (by omega)

theorem greedy_matching (N edges picked : ℕ) (expands : N ≤ 64*edges)
    (blocked : edges ≤ 2*65*64*picked) : N ≤ 532480*picked := by omega

theorem exponential_transfer (w m r : ℕ) (res : 3^m ≤ r*2^m)
    (cut : r ≤ 2^(3*(w+1))) : m ≤ 6*(w+1) := by
  have h := Nat.pow_le_pow_left (res.trans (Nat.mul_le_mul_right _ cut)) 2
  rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,← pow_add] at h
  have small : 2^(3*m) ≤ 3^(m*2) := by
    rw [pow_mul,mul_comm m,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  by_contra! bad
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (show 3*(w+1)*2+m*2 < 3*m by omega)).not_ge (small.trans h)

theorem two_witness_transfer (w L r : ℕ) (rank : 2^L < r^4)
    (cut : r ≤ 2^(3*(w+1))) : L < 12*(w+1) := by
  have h := rank.trans_le (Nat.pow_le_pow_left cut 4)
  rw [← pow_mul] at h
  by_contra! bad
  exact h.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

theorem log_width_barrier (L w V C d : ℕ) (low : L < 12*(w+1))
    (layout : w+1 ≤ C*Nat.log 2 (2+V)) (size : d*(12*C) ≤ L) :
    2^d < V+2 := by
  have : d < Nat.log 2 (2+V) := by
    by_contra! h
    nlinarith
  apply (Nat.pow_lt_pow_right (by decide : 1 < 2) this).trans_le
  rw [add_comm V]
  exact Nat.pow_log_le_self 2 (by omega)

def signedHits (c : ℕ) : ℤ := c - (c.choose 2 : ℤ)
theorem signed_stream (c : ℕ) (promise : c ≤ 2) :
    signedHits c = (if c = 0 then 0 else 1) ∧
    (c ≤ 1 → (1:ℤ)-c = if c = 0 then 1 else 0) := by
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl|rfl|rfl <;> decide

theorem two_unique (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
    signedHits (a+b) = if a = 1 ∨ b = 1 then 1 else 0 := by
  rw [(signed_stream _ (by omega : a+b ≤ 2)).1]
  split_ifs <;> omega

def scan (x : ℕ → Bool) (i : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) false fun n r => if i = n then x n else r

private theorem scan_step (x : ℕ → Bool) (i n : ℕ) :
    scan x i (n+1) = if i = n then x n else scan x i n := rfl

theorem scan_lookup (x : ℕ → Bool) (i n : ℕ) (hi : i < n) : scan x i n = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan_step]
    split
    next e => rw [e]
    next e => exact ih (by omega)

theorem streaming_bill (n r : ℕ) (nlarge : 1 ≤ n) (bits : r ≤ 1+Nat.log 2 n) :
    2*(4*r+8)+6 ≤ 30*(1+Nat.log 2 n) ∧
    n*(4*r+8)+4*r ≤ 16*n*(1+Nat.log 2 n) := by
  constructor <;> nlinarith

end RhoFloor.Track109
