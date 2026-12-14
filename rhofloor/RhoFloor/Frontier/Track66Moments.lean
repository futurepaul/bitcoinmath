module

public import RhoFloor.Frontier.Track66Grassmannian
public import Mathlib.Analysis.SpecialFunctions.Log.Base
@[expose] public section
namespace RhoFloor.Track66
open Matrix Finset
open scoped Matrix
noncomputable section

open Track57 Track60
open scoped symmDiff

variable {I J C : Type} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C]

theorem collision_floor (f : I → C) (w : I → ℝ) :
    (∑ i, w i)^2 ≤ (Fintype.card C : ℝ) *
      ∑ i, ∑ j, if f i = f j then w i * w j else 0 := by
  let m (c) := ∑ i, if f i = c then w i else 0
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) m
  have hm : ∑ c, m c = ∑ i, w i := by unfold m; rw [sum_comm]; simp
  have hh : ∑ c, m c ^ 2 = ∑ i, ∑ j, if f i = f j then w i * w j else 0 := by
    simp only [sq, m, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [mul_ite, eq_comm, mul_comm]
  simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, hm, hh] using h

theorem sum_swap_pairs (f : I → I → J → J → ℝ) :
    (∑ i, ∑ j, ∑ x, ∑ y, f i j x y) = ∑ x, ∑ y, ∑ i, ∑ j, f i j x y := by
  simpa only [Fintype.sum_prod_type] using
    (sum_comm (s := (univ : Finset (I × I))) (t := (univ : Finset (J × J)))
      (f := fun p q => f p.1 p.2 q.1 q.2))

/-- Equal feature labels in the dual Gram sum contribute the full squared row count. -/
theorem frame_floor (v : I → J → ℝ) (f : J → C)
    (hv : ∀ i x, v i x ^ 2 = 1) (he : ∀ x y, f x = f y → ∀ i, v i x = v i y) :
    (Fintype.card I : ℝ)^2 * (Fintype.card J : ℝ)^2 ≤
      (Fintype.card C : ℝ) * ∑ i, ∑ j, (∑ x, v i x * v j x)^2 := by
  have h := collision_floor f (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hs : (∑ i, ∑ j, (∑ x, v i x * v j x)^2) =
      ∑ x, ∑ y, (∑ i, v i x * v i y)^2 := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [sum_swap_pairs]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hs]
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Finset.mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  split
  · next hxy => simp [he x y hxy, ← sq, hv]
  rw [mul_zero]; exact sq_nonneg _

variable {N m t : ℕ}

def corr (v : I → Fin N → ℝ) (i j : I) := (∑ a, v i a * v j a) / N

theorem moment_floor (hn : 0 < N) (v : I → Fin N → ℝ) (hv : ∀ i a, v i a^2 = 1)
    (f : (Fin t → Fin N) → C)
    (he : ∀ x y, f x = f y → ∀ i, (∏ l, v i (x l)) = ∏ l, v i (y l)) :
    (Fintype.card I : ℝ)^2 ≤
      (Fintype.card C : ℝ) * ∑ i, ∑ j, corr v i j ^ (2*t) := by
  have hh := frame_floor (fun i (x : Fin t → Fin N) => ∏ l, v i (x l)) f
    (by intro i x; simp [← prod_pow, hv]) he
  have hd (i j) : corr v i j ^ (2*t) = (∑ x : Fin t → Fin N,
      (∏ l, v i (x l)) * ∏ l, v j (x l))^2 / ((N : ℝ)^t)^2 := by
    rw [corr, Nat.mul_comm 2, pow_mul, div_pow, div_pow, Fintype.sum_pow]
    simp only [prod_mul_distrib]
  simp only [hd, ← Finset.sum_div, ← mul_div_assoc]
  rw [le_div_iff₀ (by positivity)]
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hh

abbrev ParitySets (N t : ℕ) := {S : Finset (Fin N) // S.card ≤ t ∧ S.card % 2 = t % 2}
abbrev Ball (N m : ℕ) := {S : Finset (Fin N) // S.card ≤ m}

theorem parity_rep (x : Fin t → Fin N) :
    ∃ S : ParitySets N t, ∀ v : Fin N → ℝ, (∀ a, v a^2 = 1) →
      (∏ i, v (x i)) = ∏ a ∈ S.val, v a := by
  induction t with
  | zero => exact ⟨⟨∅,by simp⟩, by simp⟩
  | succ t ih =>
    obtain ⟨⟨S,hS⟩,he⟩ := ih (fun i => x i.succ)
    by_cases h : x 0 ∈ S
    · refine ⟨⟨S.erase (x 0),?_⟩, fun v hv => ?_⟩
      · rw [card_erase_of_mem h]
        have := card_pos.mpr ⟨x 0,h⟩
        omega
      rw [Fin.prod_univ_succ, he v hv]
      change v (x 0) * ∏ a ∈ S, v a = ∏ a ∈ S.erase (x 0), v a
      rw [← mul_prod_erase S v h, ← mul_assoc, ← sq, hv, one_mul]
    refine ⟨⟨insert (x 0) S,by rw [card_insert_of_notMem h]; omega⟩, fun v hv => ?_⟩
    rw [Fin.prod_univ_succ, he v hv]
    exact (prod_insert h).symm

theorem parity_floor (hn : 0 < N) (v : I → Fin N → ℝ) (hv : ∀ i a, v i a^2 = 1) (t : ℕ) :
    (Fintype.card I : ℝ)^2 ≤ (Fintype.card (ParitySets N t) : ℝ) *
      ∑ i, ∑ j, corr v i j ^ (2*t) := by
  classical
  choose f hf using (parity_rep (N := N) (t := t))
  exact moment_floor hn v hv f (fun x y h i => by rw [hf x _ (hv i), hf y _ (hv i), h])

theorem parity_product (v : Fin N → ℝ) (hv : ∀ i, v i^2 = 1) (S T : Finset (Fin N)) :
    (∏ i ∈ S, v i) * (∏ i ∈ T, v i) = ∏ i ∈ S ∆ T, v i := by
  have he : (∏ i ∈ S ∩ T, v i)^2 = 1 := by simp [← prod_pow, hv]
  rw [Finset.symmDiff_def, prod_union (by
    exact disjoint_left.mpr fun _ h g => (mem_sdiff.mp h).2 (mem_sdiff.mp g).1)]
  conv_lhs =>
    lhs
    rw [← sdiff_union_inter S T, prod_union (disjoint_sdiff_inter _ _)]
  conv_lhs =>
    rhs
    rw [← sdiff_union_inter T S, prod_union (disjoint_sdiff_inter _ _), inter_comm T S]
  rw [mul_mul_mul_comm, ← sq, he, mul_one]

def sign (u : Bit) : ℝ := if u = 0 then 1 else -1

theorem sign_sq (u : Bit) : sign u^2 = 1 := by unfold sign; split <;> norm_num

def characters (A : Square N) (S : Ball N m) (j : Fin N) := ∏ i ∈ S.val, sign (A i j)

def Biased (A : Square N) (m : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Finset (Fin N), S.Nonempty → S.card ≤ 2*m →
    |(∑ j, ∏ i ∈ S, sign (A i j)) / (N : ℝ)| ≤ ε

theorem boolean_welchRao_epsBiased2m_lb (A : Square N) (hn : 0 < N) {ε : ℝ}
    (h : Biased A m ε) (t : ℕ) :
    let M := (Fintype.card (Ball N m) : ℝ)
    let D := (Fintype.card (ParitySets N t) : ℝ)
    (M-D)/(D*(M-1)) ≤ ε^(2*t) := by
  intro M D
  let v := characters (m := m) A
  have hv (i : Ball N m) (a) : v i a^2 = 1 := by simp [v,characters,← prod_pow,sign_sq]
  have hh : M^2 ≤ D * ∑ i, ∑ j, corr v i j ^ (2*t) := parity_floor hn _ hv t
  have he : 0 ≤ ε^(2*t) := by rw [mul_comm, pow_mul]; exact sq_nonneg _
  have hu (i : Ball N m) : ∑ j, corr v i j^(2*t) ≤ 1 + (M-1)*ε^(2*t) := by
    have hb (j : Ball N m) : corr v i j^(2*t) ≤ (if j = i then 1 else 0) +
        (ε^(2*t) - if j = i then ε^(2*t) else 0) := by
      split
      · next e => subst j; simp [corr, ← sq, hv, (show (N : ℝ) ≠ 0 by positivity)]
      · next e =>
        have hc : (i.val ∆ j.val).card ≤ 2*m := by
          have ha := (card_le_card (symmDiff_subset_union (s := i.val) (t := j.val))).trans
            (card_union_le _ _)
          have := i.property
          have := j.property
          omega
        have he' := h _ (symmDiff_nonempty.mpr (fun heq => e (Subtype.ext heq.symm))) hc
        have hcorr : |corr v i j| ≤ ε := by
          unfold corr v characters
          simp_rw [parity_product (fun k => sign (A k _)) (fun _ => sign_sq _) i.val j.val]
          exact he'
        simp only [sub_zero,zero_add]
        rw [← Even.pow_abs (even_two_mul t)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcorr _
    apply le_trans (sum_le_sum fun j _ => hb j)
    simp [sum_add_distrib, sum_sub_distrib, M]
    exact le_of_eq (by ring)
  have hs := sum_le_sum (s := univ) fun i _ => hu i
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  have hd : 0 ≤ D := by unfold D; positivity
  have hm : 1 ≤ M := by
    have hpos : 0 < Fintype.card (Ball N m) := Fintype.card_pos_iff.mpr ⟨⟨∅,by simp⟩⟩
    unfold M
    exact_mod_cast hpos
  rcases (mul_nonneg hd (sub_nonneg.mpr hm)).eq_or_lt with hz|hp
  · rw [← hz, div_zero]; exact he
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (show 0 < M by linarith)
  change _ ≤ M * _ at hs
  linarith only [hh.trans (mul_le_mul_of_nonneg_left hs hd)]
