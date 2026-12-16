module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section
open Finset Module
namespace RhoFloor.Track99

/-- Pick the mate of the first index and delete both. Repeated indices
can have many pairings, so only an upper bound is asserted. -/
theorem pairing_cover {X : Type} [Fintype X] [DecidableEq X] (k : ℕ) :
    ∃ S : Finset (List X), S.card ≤ (∏ i ∈ range k, (2*i+1)) * (Fintype.card X)^k ∧
      ∀ l : List X, l.length = 2*k → (∀ x, l.count x % 2 = 0) → l ∈ S := by
  induction k with
  | zero =>
    refine ⟨{[]},by simp,?_⟩
    intro l h _
    simpa using h
  | succ k ih =>
    obtain ⟨S,size,covers⟩ := ih
    let place := fun p : X × ℕ × List X =>
      p.1 :: (p.2.2.take p.2.1 ++ p.1 :: p.2.2.drop p.2.1)
    refine ⟨(univ ×ˢ (range (2*k+1) ×ˢ S)).image place, ?_, ?_⟩
    · apply card_image_le.trans
      rw [card_product,card_product,card_univ,card_range,prod_range_succ,pow_succ]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans (by exact le_of_eq (by ring))
    rintro (_ | ⟨x,l⟩) len even
    · simp at len
    have h := even x
    simp at h
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp (List.count_pos_iff.mp
      (show 0 < l.count x by omega))
    simp only [List.length_cons,List.length_append] at len
    have prev : s ++ t ∈ S := by
      apply covers
      · rw [List.length_append]; omega
      intro y
      have e := even y
      simp only [List.count_cons,List.count_append] at e ⊢
      split_ifs at e <;> omega
    refine mem_image.mpr ⟨(x,s.length,s++t),mem_product.mpr
      ⟨mem_univ _,mem_product.mpr ⟨mem_range.mpr (by change s.length < _; omega),prev⟩⟩,?_⟩
    simp [place]

/-- The signed summands are the translation tests left after cancellation
of even multiplicities. The twists may change their signs. -/
theorem even_moment {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (k : ℕ)
    (words : Finset (List X)) (a : List X → ℝ) (ε : ℝ) (pos : 0 ≤ ε)
    (count : words.card = (Fintype.card X)^(2*k)) (len : ∀ l ∈ words, l.length = 2*k)
    (unit : ∀ l ∈ words, a l ≤ 1)
    (tests : ∀ l ∈ words, (∃ x, l.count x % 2 ≠ 0) → a l ≤ ε) :
    (∑ l ∈ words, a l) / (Fintype.card X : ℝ)^(2*k) ≤
    (∏ i ∈ range k, (2*i+1 : ℝ)) / (Fintype.card X : ℝ)^k + ε := by
  obtain ⟨S,size,cover⟩ := pairing_cover (X := X) k
  have bound : (∑ l ∈ words, a l) ≤ ∑ l ∈ words, (ε + if l ∈ S then 1 else 0) := by
    apply sum_le_sum
    intro l hl
    split_ifs with h
    · linarith [unit l hl]
    · rw [add_zero]
      apply tests l hl
      by_contra! bad
      exact h (cover l (len l hl) bad)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,count,sum_boole,Nat.cast_pow] at bound
  have few := (card_le_card (show words.filter (· ∈ S) ⊆ S from
    fun _ h => (mem_filter.mp h).2)).trans size
  have small : ((words.filter (· ∈ S)).card : ℝ) ≤
      (∏ i ∈ range k, (2*i+1 : ℝ)) * (Fintype.card X : ℝ)^k := by exact_mod_cast few
  apply (div_le_iff₀ (by positivity)).mpr
  rw [add_mul, show 2*k = k+k by omega, pow_add, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity)]
  rw [show 2*k = k+k by omega,pow_add] at bound
  linarith

theorem moment_constants :
    (∏ i ∈ range 4, (2*i+1 : ℝ)) = 105 ∧ (∏ i ∈ range 2, (2*i+1 : ℝ)) = 3 := by
  norm_num [prod_range_succ]

theorem fourth_union (d : ℕ) (pos : 1 ≤ d) (ε : ℝ) :
    2^d * (3 / (2^(d-1) : ℝ)^2 + ε) = 12 / 2^d + 2^d*ε ∧
    (5 ≤ d → (12:ℝ)/2^d ≤ 3/8) ∧ (12:ℝ)/2^5 = 3/8 := by
  have e : (2:ℝ)^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel pos]
  refine ⟨?_,?_,by norm_num⟩
  · rw [e]; field_simp; ring
  intro h
  have p := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem eighth_resistance {X : Type} [DecidableEq X] [Fintype X] (z : X → ℝ)
    (M ε : ℝ) (bound : ∑ x, z x ^ 8 ≤ Fintype.card X * (105/M^4+ε)) :
    ((univ.filter (fun x => 3/4 ≤ |z x|)).card : ℝ) * (3/4)^8 ≤
      Fintype.card X * (105/M^4+ε) := by
  let s := univ.filter (fun x => 3/4 ≤ |z x|)
  have le := card_nsmul_le_sum s (fun x => z x ^ 8) ((3/4:ℝ)^8) (by
    intro x hx
    simpa only [(by decide : Even 8).pow_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) (mem_filter.mp hx).2 8)
  rw [nsmul_eq_mul] at le
  exact le.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)).trans bound)

theorem fit_correlation (M bad : ℝ) (pos : 0 < M) (close : bad ≤ M/8) :
    3/4 ≤ (M-2*bad)/M := by
  rw [le_div_iff₀ pos]
  linarith

theorem small_fiber_examples :
    (12:ℝ)/2^5 + 2^5/1024 < 1/2 ∧
    (2:ℝ)^(2*12) * (105 / (2^11 : ℝ)^4 + 1/2^48) < (3/4)^8 / 10 ∧
    (∀ l : List Bool, l.length = 2 → l.count true % 2 = 0 → l.count false % 2 = 0) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rintro (_ | ⟨x,_ | ⟨y,l⟩⟩) <;> simp
  rintro rfl
  cases x <;> cases y <;> simp

end RhoFloor.Track99
