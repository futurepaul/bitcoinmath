module

public import Mathlib

/-! Approximate rank via row multilinearity. The expansion and factorial estimate
adapt the argument of project-zeros P/M48715. The reduction works for any binary minor. -/

@[expose] public section
noncomputable section
namespace RhoFloor.Frontier.Track78
open Finset Classical Matrix
open Fintype (card)

variable {X : Type} [Fintype X] [DecidableEq X]

private lemma det_rows (A : Matrix X X ℚ) (r : X → ℚ) (h : ∀ x y, |A x y| ≤ r x) :
    |A.det| ≤ (card X).factorial * ∏ x, r x := by
  rw [Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ∏ x, r x) fun σ _ => ?_).trans_eq ?_)
  · have hs : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [abs_mul, hs, one_mul, Finset.abs_prod, ← Equiv.prod_comp σ r]
    gcongr with i
    exact h _ _
  · simp [Fintype.card_perm, nsmul_eq_mul]

private def mixRows (S : Finset X) (A E : Matrix X X ℚ) : Matrix X X ℚ := Matrix.of fun x y => if x ∈ S then A x y else E x y

private lemma selected_rank (A E : Matrix X X ℚ) (S : Finset X) (h : (mixRows S A E).det ≠ 0) :
    #S ≤ A.rank := by
  have hli := (Matrix.linearIndependent_rows_of_det_ne_zero h).comp ((↑) : S → X) Subtype.val_injective
  have rows : ((mixRows S A E).row ∘ ((↑) : S → X)) = fun x : S => A.row x := by
    funext x y; exact ite_eq_left x.2
  rw [rows] at hli
  rw [Matrix.rank_eq_finrank_span_row, ← Fintype.card_coe, ← finrank_span_eq_card hli]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

private lemma det_upper (A E : Matrix X X ℚ) {a ε : ℚ} (hε : 0 < ε) (hle : ε ≤ a) (hA : ∀ x y, |A x y| ≤ a)
    (hE : ∀ x y, |E x y| ≤ ε) :
    |(A + E).det| ≤ 2 ^ card X * ((card X).factorial * (ε ^ card X * (a / ε) ^ A.rank)) := by
  have hsum : (A + E).det = ∑ S : Finset X, (mixRows S A E).det := by
    have := (Matrix.detRowAlternating (R := ℚ) (n := X)).toMultilinearMap.map_add_univ A E
    simp only [AlternatingMap.coe_multilinearMap] at this
    refine this.trans (Finset.sum_congr rfl fun S _ => congrArg _ ?_)
    ext x y
    simp only [mixRows, Matrix.of_apply, Finset.piecewise]
    split_ifs <;> rfl
  have h1 : 1 ≤ a / ε := by rw [le_div_iff₀ hε]; linarith
  have key : ∀ S : Finset X, |(mixRows S A E).det| ≤ (card X).factorial * (ε ^ card X * (a / ε) ^ A.rank) := by
    intro S
    by_cases hd : (mixRows S A E).det = 0
    · rw [hd, abs_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg (by linarith) _))
    refine (det_rows _ (fun x => if x ∈ S then a else ε) fun x y => ?_).trans ?_
    · simp only [mixRows, Matrix.of_apply]
      split_ifs
      exacts [hA x y, hE x y]
    · gcongr
      calc (∏ x, if x ∈ S then a else ε) = ∏ x, ε * (if x ∈ S then a / ε else 1) := by
            refine Finset.prod_congr rfl fun x _ => ?_
            split_ifs
            · field_simp
            · ring
        _ = ε ^ card X * (a / ε) ^ #S := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem, Finset.univ_inter,
              Finset.prod_const]
        _ ≤ _ := by
            gcongr
            exact selected_rank A E S hd
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun S _ => key S).trans_eq ?_)
  simp [Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]


private def liftMinusTwice (B : Matrix X X (ZMod 2)) (Z : Matrix X X ℤ) : Matrix X X ℤ :=
  Matrix.of fun i j ↦ ((B i j).val : ℤ) - 2 * Z i j

private theorem det_lower (B : Matrix X X (ZMod 2)) (Z : Matrix X X ℤ) (hd : B.det ≠ 0) :
    1 ≤ |(liftMinusTwice B Z).det| := by
  apply Int.one_le_abs
  intro he
  have eq : (Int.castRingHom (ZMod 2)).mapMatrix (liftMinusTwice B Z) = B := by
    ext i j
    simp [liftMinusTwice, show (2 : ZMod 2) = 0 by decide]
  have h := congrArg (Int.castRingHom (ZMod 2)) he
  rw [RingHom.map_det, map_zero, eq] at h
  exact hd h

private theorem det_estimate (B : Matrix X X (ZMod 2)) (A : Matrix X X ℚ)
    (Z : Matrix X X ℤ) {h : ℕ} (hd : B.det ≠ 0) (hN : 0 < card X)
    (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, |(1/2 : ℚ) * (B x y).val - A x y - Z x y| ≤ 1 / (16 * card X)) :
    (4 : ℚ) ^ card X ≤ (2 ^ h * (16 * card X)) ^ A.rank := by
  let E : Matrix X X ℚ := Matrix.of fun x y ↦ 1/2 * (B x y).val - A x y - Z x y
  have hE : ∀ x y, |E x y| ≤ 1 / (16 * card X) := hc
  have heq : A + E = (1 / 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (liftMinusTwice B Z) := by
    ext x y
    simp [E, liftMinusTwice]
    ring
  have hdet : (A + E).det = (1 / 2) ^ card X * (((liftMinusTwice B Z).det : ℤ) : ℚ) := by
    rw [heq, Matrix.det_smul, ← RingHom.map_det]
    rfl
  have hN' : (1 : ℚ) ≤ card X := by exact_mod_cast hN
  have hε : (0 : ℚ) < 1 / (16 * card X) := by positivity
  have hle : 1 / (16 * (card X : ℚ)) ≤ 2 ^ h :=
    calc 1 / (16 * (card X : ℚ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      _ ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have up := det_upper A _ hε hle hA hE
  have low : (1 / 2 : ℚ) ^ card X ≤ |(A + E).det| := by
    rw [hdet, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℚ) < 1 / 2)]
    have : (1 : ℚ) ≤ |(((liftMinusTwice B Z).det : ℤ) : ℚ)| := by
      exact_mod_cast det_lower B Z hd
    nlinarith [pow_pos (by norm_num : (0 : ℚ) < 1 / 2) (card X)]
  have hfac : (((card X).factorial : ℕ) : ℚ) ≤ (card X : ℚ) ^ card X := by exact_mod_cast Nat.factorial_le_pow _
  have hdiv : (2 : ℚ) ^ h / (1 / (16 * card X)) = 2 ^ h * (16 * card X) := by field_simp
  rw [hdiv] at up
  have hmul : (2 : ℚ) * card X * (1 / (16 * card X)) = 1 / 8 := by field_simp; norm_num
  have : (1 / 2 : ℚ) ^ card X ≤ (1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank :=
    calc (1 / 2 : ℚ) ^ card X
        ≤ 2 ^ card X * ((card X).factorial * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) :=
          low.trans up
      _ ≤ 2 ^ card X * ((card X) ^ card X * ((1 / (16 * card X)) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank)) := by
          gcongr
      _ = _ := by
          rw [← hmul, mul_pow (2 * (card X : ℚ)) (1 / (16 * card X)), mul_pow (2 : ℚ) (card X : ℚ)]
          ring
  calc (4 : ℚ) ^ card X = 8 ^ card X * (1 / 2) ^ card X := by rw [← mul_pow]; norm_num
    _ ≤ 8 ^ card X * ((1 / 8) ^ card X * (2 ^ h * (16 * card X)) ^ A.rank) := by gcongr
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num


theorem odd_det_rank (B : Matrix X X (ZMod 2)) (A : Matrix X X ℚ) (Z : Matrix X X ℤ)
    {h : ℕ} (hd : B.det ≠ 0) (hN : 0 < card X) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, |(1/2 : ℚ) * (B x y).val - A x y - Z x y| ≤ 1 / (16 * card X)) :
    2 * card X ≤ A.rank * (h + Nat.log 2 (card X) + 5) := by
  have h4 := det_estimate B A Z hd hN hA hc
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (card X)
  have key : (4 : ℕ) ^ card X ≤ (2 ^ (h + Nat.log 2 (card X) + 5)) ^ A.rank := by
    have : ((4 : ℕ) ^ card X : ℚ) ≤ ((2 ^ (h + Nat.log 2 (card X) + 5) : ℕ) : ℚ) ^ A.rank := by
      push_cast
      refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (card X : ℚ) ≤ 2 ^ (Nat.log 2 (card X) + 1) := by exact_mod_cast hlt.le
      calc (2 : ℚ) ^ h * (16 * card X) ≤ 2 ^ h * (16 * 2 ^ (Nat.log 2 (card X) + 1)) := by gcongr
        _ = 2 ^ (h + Nat.log 2 (card X) + 5) := by ring
    exact_mod_cast this
  rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at key
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key

  rwa [Nat.mul_comm A.rank]

private theorem select_rows {m n : Type} [Fintype m] [Fintype n]
    (B : Matrix m n (ZMod 2)) {k : ℕ} (hk : B.rank = k) :
    ∃ r : Fin k → m, (B.submatrix r id).rank = k := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (Set.range B.row)
  have : Finite b := (Set.finite_range B.row).subset hb
  let := Fintype.ofFinite b
  have he : card b = k := by
    rw [← hk, Matrix.rank_eq_finrank_span_row, ← hspan]
    have eq : Set.range (Subtype.val : b → _) = b := by ext; simp
    have hh := (finrank_span_eq_card hli).symm
    rw [eq] at hh
    exact hh
  let e := (Fintype.equivFinOfCardEq he).symm
  choose r hr using fun i : Fin k ↦ hb (e i).property
  refine ⟨r, ?_⟩
  have hrow : (B.submatrix r id).row = Subtype.val ∘ e := funext hr
  have hl : LinearIndependent (ZMod 2) (B.submatrix r id).row := hrow.symm ▸ hli.comp e e.injective
  exact hl.rank_matrix.trans (Fintype.card_fin _)

theorem invertible_minor {M k : ℕ} (B : Matrix (Fin M) (Fin M) (ZMod 2)) (hk : B.rank = k) :
    ∃ r c : Fin k → Fin M, (B.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := select_rows B hk
  obtain ⟨c, hc⟩ := select_rows (B.submatrix r id)ᵀ ((Matrix.rank_transpose _).trans hr)
  refine ⟨r, c, ?_⟩
  have hfull : (B.submatrix r c).rank = card (Fin k) := by
    rw [← Matrix.rank_transpose, Fintype.card_fin]
    exact hc
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp
      (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hfull))).ne_zero

theorem modZ_rank {M k h : ℕ} (B : Matrix (Fin M) (Fin M) (ZMod 2))
    (A : Matrix (Fin M) (Fin M) ℚ) (Z : Matrix (Fin M) (Fin M) ℤ)
    (hr : B.rank = k) (hk : 0 < k) (hA : ∀ i j, |A i j| ≤ 2 ^ h)
    (he : ∀ i j, |(1/2 : ℚ) * (B i j).val - A i j - Z i j| ≤ 1 / (16 * k)) :
    2 * k ≤ A.rank * (h + Nat.log 2 k + 5) := by
  obtain ⟨r, c, hd⟩ := invertible_minor B hr
  have he' : ∀ i j, |(1/2 : ℚ) * ((B.submatrix r c) i j).val -
      A.submatrix r c i j - Z.submatrix r c i j| ≤ 1 / (16 * card (Fin k)) := by
    rw [Fintype.card_fin]
    exact fun i j ↦ he (r i) (c j)
  have hl := odd_det_rank (B.submatrix r c) (A.submatrix r c) (Z.submatrix r c) (h := h)
    hd (by rw [Fintype.card_fin]; exact hk) (fun i j ↦ hA (r i) (c j)) he'
  rw [Fintype.card_fin] at hl
  exact hl.trans (Nat.mul_le_mul_right _ (A.rank_submatrix_le r c))

end RhoFloor.Frontier.Track78
