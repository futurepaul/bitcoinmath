module

public import RhoFloor.Frontier.Track94Feistel
public import RhoFloor.Frontier.Track94Fourier

@[expose] public section
noncomputable section
namespace RhoFloor.Track94
open Track67 Finset
open scoped Classical

variable {I L R A G H : Type} [Fintype A] [Fintype G] [Fintype H]
  [AddCommGroup L] [AddCommGroup R]

/-- Independence is required only on tuples of distinct arguments. -/
def tupleLaw (f : A → R → L) (prob : A → ℚ) (u : Type) (mass : ℚ) :=
  ∀ v : u → R, Function.Injective v → ∀ target : u → L,
    chance prob (fun a => ∀ i, f a (v i) = target i) = mass

theorem shear_success (x z : I → L × R) (goodZ : Function.Injective fun i => (z i).2)
    (f : A → R → L) (g : G → L → R) (h : H → R → L)
    (p : A → ℚ) (q : G → ℚ) (r : H → ℚ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (hr : ∀ c, 0 ≤ r c)
    {ξ l t : ℚ} (pl : 0 ≤ l) (pt : 0 ≤ t)
    (second : tupleLaw g q I t) (third : tupleLaw h r I l)
    (first : 1-ξ ≤ chance p (fun a => Function.Injective (fun i => (x i).1 + f a (x i).2))) :
    (1-ξ)*(t*l) ≤ ∑ a, p a * ∑ b, q b *
      chance r (fun c => ∀ i, triple (f a) (h c) (g b) (x i) = z i) := by
  let y (a : A) (i : I) := (x i).1 + f a (x i).2
  let E (a : A) (b : G) := ∀ i, g b (y a i) = (z i).2-(x i).2
  let D (a : A) (c : H) := ∀ i, h c (z i).2 = (z i).1-y a i
  have both (a b c) :
      (∀ i, triple (f a) (h c) (g b) (x i) = z i) ↔ E a b ∧ D a c := by
    unfold E D y
    rw [← forall_and]
    exact forall_congr' fun i => three_shears _ _ _ _ _ _ _ rfl rfl
  have row (a) : (∑ b, q b *
      chance r (fun c => ∀ i, triple (f a) (h c) (g b) (x i) = z i)) =
      chance q (E a)*chance r (D a) := by
    unfold chance
    rw [sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases e : E a b <;> simp [both,e]
  simp_rw [row]
  let S := univ.filter fun a => Function.Injective (y a)
  apply shear_kernel p (fun a => chance q (E a)) (fun a => chance r (D a)) S
  · exact fun a => ⟨hp a,sum_nonneg (fun b _ => by split <;> simp [hq]),
      sum_nonneg (fun c _ => by split <;> simp [hr])⟩
  · apply first.trans
    unfold S chance
    rw [sum_filter]
  · exact fun a ha => second (y a) (mem_filter.mp ha).2 (fun i => (z i).2-(x i).2)
  · exact fun a _ => third _ goodZ (fun i => (z i).1-y a i)
  · exact pt
  exact pl

omit [AddCommGroup R] in
theorem first_round (x : I → L × R) (pairs : Finset (I × I))
    (ordered : ∀ i j, i ≠ j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs)
    (f : A → R → L) (p : A → ℚ) (hp : ∀ a, 0 ≤ p a) (norm : ∑ a, p a = 1)
    {d : ℚ}
    (pair : ∀ ij ∈ pairs, chance p (fun a =>
      (x ij.1).1+f a (x ij.1).2 = (x ij.2).1+f a (x ij.2).2) ≤ d) :
    1-pairs.card*d ≤ chance p (fun a => Function.Injective (fun i => (x i).1 + f a (x i).2)) := by
  let y (a : A) (i : I) := (x i).1+f a (x i).2
  have loss := chance_union p hp pairs (fun ij a => y a ij.1 = y a ij.2)
    (fun a => ¬Function.Injective (y a)) (by
      intro a bad
      unfold Function.Injective at bad
      push Not at bad
      obtain ⟨i,j,e,h⟩ := bad
      rcases ordered i j h with o|o
      · exact ⟨_,o,e⟩
      exact ⟨_,o,e.symm⟩) pair
  have add : chance p (fun a => ¬Function.Injective (y a)) +
      chance p (fun a => Function.Injective (y a)) = 1 := by
    unfold chance
    rw [← sum_add_distrib,← norm]
    exact sum_congr rfl fun a _ => by by_cases h : Function.Injective (y a) <;> simp [h]
  exact sub_le_iff_le_add.mpr (by rw [← add,add_comm]; exact add_le_add_right loss _)

end RhoFloor.Track94
