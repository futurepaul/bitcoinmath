module

public import RhoFloor.Frontier.Track95Boundary

@[expose] public section
noncomputable section
namespace RhoFloor.Track95
open RhoFloor.Track74 RhoFloor.Track88
open Finset hiding val
open scoped BigOperators

variable {n q : ℕ}

def blend (v : Fin q → Cube n) (t : Cube q) := ∑ j, t j • v j

theorem raw_blend (v : Fin q → Cube n) (t : Cube q) (i : ℕ) :
    rawBit (blend v t) i = ∑ j, t j * rawBit (v j) i := by
  by_cases e : 2 ≤ i ∧ i ≤ n+1 <;> simp [rawBit,e,blend]

theorem factor_permutation (v : Fin q → Cube n) (p : Fin q → ℕ)
    (hp : ∀ i, 2 ≤ p i ∧ p i ≤ 2*(n/2)+1 ∧ pivot (v i) (p i))
    (inj : Function.Injective p) (y : Cube n) (c : ℕ → F) :
    Function.Bijective (fun t : Cube q => fun i => moved y (blend v t) (p i)+c (p i)) := by
  apply Function.Injective.bijective_of_finite
  intro t u h
  by_contra he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  let s := univ.filter fun j => t j ≠ u j
  obtain ⟨j,hj,hmax⟩ := exists_max_image s p ⟨i,by simp [s,hi]⟩
  have step (k) (hk : p j ≤ k) (l) (hl : l ≠ j) :
      t l * rawBit (v l) k = u l * rawBit (v l) k := by
    by_cases ht : t l = u l
    · rw [ht]
    have lt : p l < p j :=
      lt_of_le_of_ne (hmax l (mem_filter.mpr ⟨mem_univ _,ht⟩)) (fun e => hl (inj e))
    rw [(hp l).2.2.2 k (lt.trans_le hk),mul_zero,mul_zero]
  have eq (k) (hk : p j < k) : rawBit (blend v t) k = rawBit (blend v u) k := by
    rw [raw_blend,raw_blend]
    apply sum_congr rfl
    intro l _
    by_cases e : l = j
    · subst l; rw [(hp j).2.2.2 k hk,mul_zero,mul_zero]
    exact step k hk.le l e
  have child (k) (hk : p j < k) : moved y (blend v t) k = moved y (blend v u) k :=
    subtree_local _ _ _ _ _ (by omega) (fun _ _ => rfl)
      (fun _ h' => eq _ (hk.trans_le (below_le h')))
  have lo := (hp j).1
  have h' := add_right_cancel (show moved y (blend v t) (p j)+c (p j) =
    moved y (blend v u) (p j)+c (p j) from congrFun h j)
  rw [delta_equation _ _ _ (by omega) (hp j).2.1,delta_equation _ (blend v u) _ (by omega) (hp j).2.1,
    child (2*p j) (by omega),child (2*p j+1) (by omega)] at h'
  have raw := add_left_cancel (add_right_cancel (add_right_cancel h'))
  rw [raw_blend,raw_blend,← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun l => u l * _) (mem_univ j),
    (hp j).2.2.1,mul_one,mul_one] at raw
  have rest := sum_congr (s₁ := univ.erase j) rfl
    (fun l hl => step (p j) le_rfl l (mem_erase.mp hl).1)
  rw [rest] at raw
  exact (mem_filter.mp hj).2 (add_right_cancel raw)

def multi (v : Fin q → Cube n) (f : Cube n → F) (x : Cube n) :=
  ∑ t, f (x+blend v t)

theorem full_coefficient (hq : 0 < q) (v : Fin q → Cube n) (p : Fin q → ℕ)
    (hp : ∀ i, 2 ≤ p i ∧ p i ≤ 2*(n/2)+1 ∧ pivot (v i) (p i))
    (ha : ∀ i j, i ≠ j → apart (p i) (p j)) :
    ∃ B : Finset ℕ, B.card ≤ q*height n ∧ ∀ y : Cube n,
      top B (fun a => multi v rootBit (unheap (y+toggleSet a))) = 1 := by
  let S := univ.image p
  have hs : S.Nonempty := ⟨_,mem_image_of_mem p (mem_univ (⟨0,hq⟩ : Fin q))⟩
  have inj : Function.Injective p := fun i j e => by
    by_contra ne
    exact (ha i j ne).2.2 (by rw [e])
  have bounds (i) (hi : i ∈ S) : below 1 i ∧ i ≤ 2*(n/2)+1 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨below_root (lt_of_lt_of_le (by decide) (hp j).1),(hp j).2.1⟩
  have sep (i) (hi : i ∈ S) (j) (hj : j ∈ S) (h : i ≠ j) : apart i j := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,rfl⟩ := mem_image.mp hj
    exact ha k l (fun e => h (by rw [e]))
  obtain ⟨B,he⟩ := boundary_expansion (n := n) (i := 1) (h := height n) (by decide) (by omega)
    (by rw [one_mul]; exact Nat.lt_pow_succ_log_self (by decide) _) (fun _ => hs) bounds sep
  refine ⟨B,?_,fun y => ?_⟩
  · have h := (he.2.2.1 hs).2
    simpa [S,card_image_of_injective _ inj] using h
  obtain ⟨c,_,h⟩ := he.2.2.2.2 y
  let e := Equiv.ofBijective _ (factor_permutation v p hp inj y c)
  have eq (x : Cube n) : multi v rootBit (unheap x) = ∑ t, moved x (blend v t) 1 := by
    simp only [multi,moved,ite_true,sum_add_distrib,sum_const,card_univ,cube_size,nsmul_eq_mul,
      Nat.cast_pow,show ((2:ℕ) : F) = 0 by decide,zero_pow hq.ne',zero_mul,zero_add]
  simp_rw [eq]
  rw [top,sum_comm]
  have term (t : Cube q) : (∑ a ∈ B.powerset, moved (y+toggleSet a) (blend v t) 1) =
      ∏ i, e t i := by
    change top B _ = _
    rw [h,prod_image inj.injOn]; rfl
  simp_rw [term]
  rw [Equiv.sum_comp e (fun t => ∏ i, t i)]
  have prod (t : Cube q) : ∏ i, t i = if t = 1 then 1 else 0 := by
    split
    next ht => simp [ht]
    next ht =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
      exact prod_eq_zero (mem_univ i) ((bit _).resolve_right hi)
  simp [prod]

end RhoFloor.Track95
