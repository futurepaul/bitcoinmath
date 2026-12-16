module
public import RhoFloor.Frontier.Track110Base
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace RhoFloor.Track110
open Finset Module Track105
open scoped Classical
noncomputable section

variable {n : ℕ}

def distinguishes (V : Finset (Fin n)) (S : Finset (Fin n → Bool)) :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ V, x i = y i) → x = y

/-- Coding by visiting the least remaining priority. If either bit
is possible then no path can charge a forced bit at this position. -/
theorem coding (V : Finset (Fin n)) (S : Finset (Fin n → Bool))
    (π : Equiv.Perm (Fin n)) (F : (Fin n → Bool) → Fin n → Prop)
    (separates : distinguishes V S)
    (forces : ∀ x ∈ S, ∀ i ∈ V, F x i → ∀ y ∈ S,
      (∀ j ∈ V, π j < π i → x j = y j) → x i = y i) :
    ∑ x ∈ S, (2:ℝ)^#{i ∈ V | F x i} ≤ 2^V.card := by
  induction V using Finset.strongInductionOn generalizing S with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|hne
    · have h : S.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
        separates x hx y hy (by simp)
      simpa using h
    obtain ⟨i,hi,minimal⟩ := exists_min_image V π hne
    let W := V.erase i
    have small (T : Finset (Fin n → Bool)) (sub : T ⊆ S)
        (const : ∀ x ∈ T, ∀ y ∈ T, x i = y i) :
        ∑ x ∈ T, (2:ℝ)^#{j ∈ W | F x j} ≤ 2^W.card := by
      apply ih W (erase_ssubset hi) T
      · intro x hx y hy e
        apply separates x (sub hx) y (sub hy)
        intro j hj
        by_cases h : j = i
        · rw [h]; exact const x hx y hy
        exact e _ (mem_erase.mpr ⟨h,hj⟩)
      intro x hx k hk hf y hy e
      apply forces _ (sub hx) k (mem_erase.mp hk).2 hf _ (sub hy)
      intro j hj lt
      by_cases h : j = i
      · rw [h]; exact const x hx y hy
      exact e j (mem_erase.mpr ⟨h,hj⟩) lt
    have card : V.card = W.card+1 := (card_erase_add_one hi).symm
    rw [card,pow_succ]
    by_cases uniform : ∀ x ∈ S, ∀ y ∈ S, x i = y i
    · apply le_trans _ (mul_le_mul_of_nonneg_right (small S (Subset.refl _) uniform)
        (by norm_num : (0:ℝ) ≤ 2))
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rw [← pow_succ]
      apply pow_le_pow_right₀ (by norm_num)
      have sub : V.filter (F x) ⊆ insert i (W.filter (F x)) := by
        intro j hj
        obtain ⟨a,b⟩ := mem_filter.mp hj
        by_cases h : j = i
        · simp [h]
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨h,a⟩,b⟩)
      exact (card_le_card sub).trans (card_insert_le _ _)
    have free (x) (hx : x ∈ S) : ¬ F x i := by
      intro hf
      have h (y) (hy : y ∈ S) := forces x hx i hi hf y hy
        (fun j hj lt => (lt.not_ge (minimal _ hj)).elim)
      exact uniform fun y hy z hz => (h y hy).symm.trans (h z hz)
    have e (x) (hx : x ∈ S) : V.filter (F x) = W.filter (F x) := by
      ext j
      by_cases h : j = i
      · simp [h,free x hx,W]
      simp [h,W]
    rw [sum_congr (s₂ := S) rfl (fun x hx => congrArg (fun A : Finset (Fin n) => (2:ℝ)^A.card) (e x hx)),
      ← sum_filter_add_sum_filter_not S (fun x => x i),mul_two]
    apply add_le_add <;> apply small _ (filter_subset _ _) <;>
      simp only [mem_filter] <;> grind

def lastAt (π : Equiv.Perm (Fin n)) (A : Finset (Fin n)) (i : Fin n) :=
  ∀ j ∈ A, π j ≤ π i

theorem last_count (A : Finset (Fin n)) (i : Fin n) (hi : i ∈ A) :
    Fintype.card (Equiv.Perm (Fin n)) ≤
      A.card * #{π : Equiv.Perm (Fin n) | lastAt π A i} := by
  let P (j : Fin n) := univ.filter fun π : Equiv.Perm (Fin n) => lastAt π A j
  have same (j) (hj : j ∈ A) : (P j).card = (P i).card := by
    apply card_equiv (Equiv.mulRight (Equiv.swap i j))
    intro π
    have mem (k) (v : Equiv.Perm (Fin n)) : v ∈ P k ↔ lastAt v A k :=
      (mem_filter.trans (and_iff_right (mem_univ v)))
    rw [mem,mem]
    simp only [lastAt,Equiv.coe_mulRight,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    have stable (k) (hk : k ∈ A) : Equiv.swap i j k ∈ A := by
      by_cases a : k = i
      · simp [a,hj]
      by_cases b : k = j
      · simp [b,hi]
      rwa [Equiv.swap_apply_of_ne_of_ne a b]
    exact ⟨fun h k hk => h _ (stable _ hk),fun h k hk => by simpa using h _ (stable k hk)⟩
  have sub : univ ⊆ A.biUnion P := by
    intro π _
    obtain ⟨j,hj,e⟩ := exists_max_image A π ⟨i,hi⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have h := (card_le_card sub).trans card_biUnion_le
  rw [card_univ,sum_congr rfl same,sum_const,smul_eq_mul] at h
  exact h

theorem coding_mean {X Y : Type} [Fintype Y] [Nonempty Y] (S : Finset X)
    (u : X → Y → ℝ) (b N : ℝ)
    (mean : ∀ x ∈ S, b * Fintype.card Y ≤ ∑ y, u x y)
    (mass : ∀ y, ∑ x ∈ S, (2:ℝ)^(u x y) ≤ (2:ℝ)^N) :
    (S.card:ℝ) ≤ (2:ℝ)^(N-b) := by
  let p := (Fintype.card Y:ℝ)⁻¹
  have hp : 0 < p := by unfold p; positivity
  have avg (x) (hx : x ∈ S) : (2:ℝ)^b ≤ ∑ y, p*2^(u x y) := by
    have h := (convexOn_rpow_left (by norm_num : (0:ℝ) < 2)).map_sum_le
      (t := univ) (p := u x) (w := fun _ => p) (fun _ _ => hp.le)
      (by simp [p,Fintype.card_ne_zero]) (by simp)
    simp only [smul_eq_mul] at h
    apply le_trans _ h
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [← mul_sum,show p = (Fintype.card Y:ℝ)⁻¹ from rfl,← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).mpr (mean x hx)
  rw [Real.rpow_sub (by norm_num : (0:ℝ) < 2),le_div_iff₀ (by positivity)]
  have h := sum_le_sum avg
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  simp_rw [← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun y _ => mass y) hp.le).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_univ,← mul_assoc]
  simp [p,Fintype.card_ne_zero]

end
end RhoFloor.Track110
