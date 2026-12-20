module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Algebra.Field.ZMod

/-!
# Mixed-minor permanent closure: the verified reduction layer

For square matrices `R`, `S` of the same size over a commutative ring, call the pair *dead* when
every square matrix assembled from distinct columns of the block matrix `[R S]` has permanent zero.
*Closure* is the statement that no pair of invertible matrices is dead.  Over the ternary field this
is the mixed-minor (identity-completing) form of the three-base permanent problem.  As paper
context only (this link is *not* proved in this file): a live pair supplies, together with the
identity block, a nonzero doubled-row permanent.

This file proves, for every index type and every field, the reductions on which an exhaustive
search for dead pairs rests:

* `permanent_updateCol_eq_sum`, `permanent_updateRow_eq_sum`: cofactor expansion of the
  permanent along a column and along a row;
* `pcof_eq_sum`: the permanental cofactor is the permanent of the complementary minor, written
  as a sum over the permutations sending the deleted column to the deleted row;
* `Dead.pcof_left`: in a dead pair with invertible second block, every permanental cofactor of
  the first block vanishes;
* `closure_iff_no_dead_pair_in_Z`: closure is equivalent to the absence of dead pairs inside the
  class `InZ` of invertible matrices all of whose permanental cofactors vanish;
* `Dead.swap`, `Dead.permRows`, `Dead.scaleRows`, `Dead.permColsLeft`, `Dead.scaleColsLeft`,
  `Dead.permColsRight`, `Dead.scaleColsRight`: deadness is invariant under exchanging the blocks,
  under simultaneous row permutation and row scaling, and under column permutation and column
  scaling of either block;
* `pcofRow_eq_pcof`: the row and column forms of a permanental cofactor agree;
* `InZ.row_kernel`: every row of a member of `InZ` lies in the kernel of the matrix of second
  order permanental cofactors of the remaining rows (the linear system that determines the last
  rows once the others are fixed);
* `closure_of_representatives`: the certificate interface.  If a set of matrices meets every
  monomial equivalence class of `InZ` and none of its members has an invertible dead partner, then
  closure holds;
* `closure_of_unique`, `closure_fin_two`: closure for index types of size one and two;
* `not_inZ_fin_three`, `ternaryClosure_three`: over the ternary field no invertible three-by-three
  matrix lies in `InZ`, hence closure holds in dimension three.

Scope.  The statements `TernaryClosure d` for `d ≥ 4` are *not* proved in Lean.  The
equivalence `ternaryClosure_iff` isolates the finite residual statement that an exhaustive
enumeration of `InZ` has to discharge; that enumeration is a computation outside this file and
is not kernel-checked.
-/

@[expose] public section

namespace RhoFloor.FregePermutationClosure

open Matrix Finset Equiv

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {K : Type*} [CommRing K]

/-! ## Cofactor expansion of the permanent -/

/-- The permanental cofactor at `(i, j)`: the permanent after replacing column `j` by the
`i`-th unit vector.  By `pcof_eq_sum` it is the sum, over the permutations sending `j` to `i`, of
the products of the entries off column `j`, that is, the permanent of the minor obtained by
deleting row `i` and column `j`. -/
def pcof (M : Matrix n n K) (i j : n) : K := (M.updateCol j (Pi.single i 1)).permanent

/-- Row form of the permanental cofactor: replace row `i` by the `j`-th unit vector. -/
def pcofRow (M : Matrix n n K) (i j : n) : K := (M.updateRow i (Pi.single j 1)).permanent

theorem prod_updateCol (M : Matrix n n K) (j : n) (v : n → K) (σ : Perm n) :
    ∏ k, (M.updateCol j v) (σ k) k = v (σ j) * ∏ k ∈ univ.erase j, M (σ k) k := by
  rw [← mul_prod_erase univ _ (mem_univ j), updateCol_self]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [updateCol_ne (ne_of_mem_erase hk)]

/-- The permanental cofactor as a sum over the permutations sending `j` to `i`. -/
theorem pcof_eq_sum (M : Matrix n n K) (i j : n) :
    pcof M i j = ∑ σ : Perm n, if σ j = i then ∏ k ∈ univ.erase j, M (σ k) k else 0 := by
  unfold pcof permanent
  refine sum_congr rfl fun σ _ => ?_
  simp only [prod_updateCol, Pi.single_apply]
  split_ifs <;> simp

/-- Cofactor expansion of the permanent along column `j`. -/
theorem permanent_updateCol_eq_sum (M : Matrix n n K) (j : n) (v : n → K) :
    (M.updateCol j v).permanent = ∑ i, v i * pcof M i j := by
  have h : ∀ σ : Perm n, ∏ k, (M.updateCol j v) (σ k) k
      = ∑ i, v i * ∏ k, (M.updateCol j (Pi.single i 1)) (σ k) k := by
    intro σ
    simp only [prod_updateCol]
    rw [sum_eq_single (σ j)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · intro h
      exact absurd (mem_univ _) h
  unfold pcof permanent
  simp only [h, mul_sum]
  exact sum_comm

/-- Cofactor expansion of the permanent along row `i`. -/
theorem permanent_updateRow_eq_sum (M : Matrix n n K) (i : n) (v : n → K) :
    (M.updateRow i v).permanent = ∑ j, v j * pcofRow M i j := by
  rw [← permanent_transpose, ← updateCol_transpose, permanent_updateCol_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pcof, pcofRow, updateCol_transpose, permanent_transpose]

/-- A matrix with a zero row has permanent zero. -/
theorem permanent_eq_zero_of_row_eq_zero (M : Matrix n n K) (i : n) (h : ∀ j, M i j = 0) :
    M.permanent = 0 := by
  unfold permanent
  refine sum_eq_zero fun σ _ => ?_
  refine prod_eq_zero (mem_univ (σ.symm i)) ?_
  rw [Equiv.apply_symm_apply]
  exact h _

omit [Fintype n] in
theorem updateRow_updateCol_single (M : Matrix n n K) (i j : n) :
    (M.updateRow i (Pi.single j 1)).updateCol j (Pi.single i 1)
      = (M.updateCol j (Pi.single i 1)).updateRow i (Pi.single j 1) := by
  ext a b
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [updateRow_apply, ha, hb]

theorem pcofRow_eq (M : Matrix n n K) (i j : n) :
    pcofRow M i j
      = ((M.updateRow i (Pi.single j 1)).updateCol j (Pi.single i 1)).permanent := by
  have h1 := permanent_updateCol_eq_sum (M.updateRow i (Pi.single j 1)) j
    (fun k => (M.updateRow i (Pi.single j 1)) k j)
  rw [updateCol_eq_self, sum_eq_single i] at h1
  · rw [pcofRow, h1, pcof]
    simp
  · intro k _ hk
    have h0 : pcof (M.updateRow i (Pi.single j 1)) k j = 0 := by
      refine permanent_eq_zero_of_row_eq_zero _ i fun b => ?_
      by_cases hb : b = j
      · subst hb
        simp [Ne.symm hk]
      · simp [hb]
    rw [h0, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem pcof_eq (M : Matrix n n K) (i j : n) :
    pcof M i j
      = ((M.updateCol j (Pi.single i 1)).updateRow i (Pi.single j 1)).permanent := by
  have h := pcofRow_eq Mᵀ j i
  rw [pcofRow, updateRow_transpose, permanent_transpose, updateCol_transpose,
    permanent_transpose] at h
  exact h

/-- The row and column forms of a permanental cofactor agree. -/
theorem pcofRow_eq_pcof (M : Matrix n n K) (i j : n) : pcofRow M i j = pcof M i j := by
  rw [pcofRow_eq, pcof_eq, updateRow_updateCol_single]

/-! ## Dead pairs -/

/-- The square matrix whose `k`-th column is the column of the block matrix `[R S]` selected by
`σ k`. -/
def mixed (R S : Matrix n n K) (σ : n → n ⊕ n) : Matrix n n K :=
  Matrix.of fun i k => Sum.elim (R i) (S i) (σ k)

/-- The pair `(R, S)` is dead: every selection of distinct columns of `[R S]` filling a square
matrix has permanent zero. -/
def Dead (R S : Matrix n n K) : Prop :=
  ∀ σ : n → n ⊕ n, Function.Injective σ → (mixed R S σ).permanent = 0

/-- Invertible matrices all of whose permanental cofactors vanish. -/
def InZ (R : Matrix n n K) : Prop := R.det ≠ 0 ∧ ∀ i j, pcof R i j = 0

variable (n K) in
/-- Closure: no pair of invertible matrices is dead. -/
def Closure : Prop := ∀ R S : Matrix n n K, R.det ≠ 0 → S.det ≠ 0 → ¬ Dead R S

omit [DecidableEq n] [Fintype n] [CommRing K] in
theorem mixed_swap (R S : Matrix n n K) (σ : n → n ⊕ n) :
    mixed S R σ = mixed R S (Sum.swap ∘ σ) := by
  ext i k
  simp only [mixed, of_apply, Function.comp_apply]
  cases σ k <;> rfl

/-- Deadness is symmetric in the two blocks. -/
theorem Dead.swap {R S : Matrix n n K} (h : Dead R S) : Dead S R := by
  intro σ hσ
  rw [mixed_swap]
  exact h _ (Sum.swap_leftInverse.injective.comp hσ)

theorem Dead.permanent_left {R S : Matrix n n K} (h : Dead R S) : R.permanent = 0 := by
  have h1 := h Sum.inl Sum.inl_injective
  have e : mixed R S Sum.inl = R := by
    ext i k
    rfl
  rwa [e] at h1

omit [Fintype n] in
theorem replace_injective (j u : n) :
    Function.Injective (fun k : n => if k = j then (Sum.inr u : n ⊕ n) else Sum.inl k) := by
  intro a b h
  by_cases ha : a = j <;> by_cases hb : b = j <;> simp_all

omit [Fintype n] [CommRing K] in
theorem mixed_replace (R S : Matrix n n K) (j u : n) :
    mixed R S (fun k => if k = j then Sum.inr u else Sum.inl k)
      = R.updateCol j (fun i => S i u) := by
  ext i k
  by_cases hk : k = j
  · subst hk
    simp [mixed]
  · simp [mixed, hk]

/-- In a dead pair whose second block is invertible, every permanental cofactor of the first
block vanishes. -/
theorem Dead.pcof_left [NoZeroDivisors K] {R S : Matrix n n K} (h : Dead R S)
    (hS : S.det ≠ 0) (i j : n) : pcof R i j = 0 := by
  have key : Sᵀ *ᵥ (fun i => pcof R i j) = 0 := by
    funext u
    have h1 := h _ (replace_injective j u)
    rw [mixed_replace, permanent_updateCol_eq_sum] at h1
    simpa [mulVec, dotProduct] using h1
  have h2 := eq_zero_of_mulVec_eq_zero (by rwa [det_transpose]) key
  exact congrFun h2 i

theorem Dead.inZ_left [NoZeroDivisors K] {R S : Matrix n n K} (h : Dead R S)
    (hR : R.det ≠ 0) (hS : S.det ≠ 0) : InZ R :=
  ⟨hR, h.pcof_left hS⟩

/-- Closure is equivalent to the absence of dead pairs inside `InZ`. -/
theorem closure_iff_no_dead_pair_in_Z [NoZeroDivisors K] :
    Closure n K ↔ ∀ R S : Matrix n n K, InZ R → InZ S → ¬ Dead R S := by
  constructor
  · intro h R S hR hS
    exact h R S hR.1 hS.1
  · intro h R S hR hS hd
    exact h R S (hd.inZ_left hR hS) (hd.swap.inZ_left hS hR) hd

/-! ## Monomial symmetries -/

omit [DecidableEq n] [Fintype n] [CommRing K] in
theorem mixed_permRows (R S : Matrix n n K) (π : Perm n) (σ : n → n ⊕ n) :
    mixed (R.submatrix π id) (S.submatrix π id) σ = (mixed R S σ).submatrix π id := by
  ext i k
  simp only [mixed, of_apply, submatrix_apply, id_eq]
  cases σ k <;> rfl

/-- Deadness is invariant under a simultaneous permutation of the rows of both blocks. -/
theorem Dead.permRows {R S : Matrix n n K} (h : Dead R S) (π : Perm n) :
    Dead (R.submatrix π id) (S.submatrix π id) := by
  intro σ hσ
  rw [mixed_permRows, permanent_permute_cols]
  exact h σ hσ

theorem permanent_scale_rows (c : n → K) (M : Matrix n n K) :
    (Matrix.of fun i k => c i * M i k).permanent = (∏ i, c i) * M.permanent := by
  simp only [permanent, of_apply, prod_mul_distrib, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.prod_comp σ c]

theorem permanent_scale_cols (c : n → K) (M : Matrix n n K) :
    (Matrix.of fun i k => M i k * c k).permanent = M.permanent * ∏ k, c k := by
  simp only [permanent, of_apply, prod_mul_distrib, sum_mul]

/-- Deadness is invariant under a simultaneous scaling of the rows of both blocks. -/
theorem Dead.scaleRows {R S : Matrix n n K} (h : Dead R S) (c : n → K) :
    Dead (Matrix.of fun i k => c i * R i k) (Matrix.of fun i k => c i * S i k) := by
  intro σ hσ
  have e : mixed (Matrix.of fun i k => c i * R i k) (Matrix.of fun i k => c i * S i k) σ
      = Matrix.of fun i k => c i * mixed R S σ i k := by
    ext i k
    simp only [mixed, of_apply]
    cases σ k <;> rfl
  rw [e, permanent_scale_rows, h σ hσ, mul_zero]

/-- Deadness is invariant under a permutation of the columns of the first block. -/
theorem Dead.permColsLeft {R S : Matrix n n K} (h : Dead R S) (π : Perm n) :
    Dead (R.submatrix id π) S := by
  intro σ hσ
  have e : mixed (R.submatrix id π) S σ = mixed R S (Sum.map π id ∘ σ) := by
    ext i k
    simp only [mixed, of_apply, Function.comp_apply]
    cases σ k <;> rfl
  rw [e]
  exact h _ ((Sum.map_injective.mpr ⟨π.injective, Function.injective_id⟩).comp hσ)

/-- Deadness is invariant under a scaling of the columns of the first block. -/
theorem Dead.scaleColsLeft {R S : Matrix n n K} (h : Dead R S) (c : n → K) :
    Dead (Matrix.of fun i j => R i j * c j) S := by
  intro σ hσ
  have e : mixed (Matrix.of fun i j => R i j * c j) S σ
      = Matrix.of fun i k => mixed R S σ i k * Sum.elim c (fun _ => 1) (σ k) := by
    ext i k
    simp only [mixed, of_apply]
    cases σ k <;> simp
  rw [e, permanent_scale_cols, h σ hσ, zero_mul]

/-- Deadness is invariant under a permutation of the columns of the second block. -/
theorem Dead.permColsRight {R S : Matrix n n K} (h : Dead R S) (π : Perm n) :
    Dead R (S.submatrix id π) :=
  (h.swap.permColsLeft π).swap

/-- Deadness is invariant under a scaling of the columns of the second block. -/
theorem Dead.scaleColsRight {R S : Matrix n n K} (h : Dead R S) (c : n → K) :
    Dead R (Matrix.of fun i j => S i j * c j) :=
  (h.swap.scaleColsLeft c).swap

/-! ## Representatives up to monomial equivalence -/

/-- `R` is obtained from `R₀` by permuting and scaling rows and columns. -/
def MonomialEquiv (R R₀ : Matrix n n K) : Prop :=
  ∃ (π ρ : Perm n) (c e : n → K), (∀ i, c i ≠ 0) ∧ (∀ j, e j ≠ 0) ∧
    R = Matrix.of fun i j => c i * R₀ (π i) (ρ j) * e j

/-- Transport of a dead pair along a monomial transformation: rows of both blocks are permuted
and scaled together, columns of the first block are permuted and scaled. -/
theorem Dead.transport {R S : Matrix n n K} (h : Dead R S) (π ρ : Perm n) (c e : n → K) :
    Dead (Matrix.of fun i j => c i * R (π i) (ρ j) * e j)
      (Matrix.of fun i j => c i * S (π i) j) :=
  (((h.permRows π).permColsLeft ρ).scaleRows c).scaleColsLeft e

theorem det_permRows_ne_zero {S : Matrix n n K} [Nontrivial K] [NoZeroDivisors K]
    (hS : S.det ≠ 0) (π : Perm n) : (S.submatrix π id).det ≠ 0 := by
  rw [det_permute]
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h, hS]

theorem det_scaleRows_ne_zero {S : Matrix n n K} [Nontrivial K] [NoZeroDivisors K]
    (hS : S.det ≠ 0) (c : n → K) (hc : ∀ i, c i ≠ 0) : (Matrix.of fun i j => c i * S i j).det ≠ 0 := by
  have e : (Matrix.of fun i j => c i * S i j) = diagonal c * S := by
    ext i j
    rw [diagonal_mul, of_apply]
  rw [e, det_mul, det_diagonal]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hc i) hS

/-- Certificate interface.  Suppose a set `reps` meets every monomial equivalence class of `InZ`
and no member of `reps` has an invertible dead partner.  Then closure holds.  An exhaustive
search therefore only has to enumerate `InZ` up to monomial equivalence and to decide, for each
representative, the existence of an invertible dead partner. -/
theorem closure_of_representatives {F : Type*} [Field F] (reps : Set (Matrix n n F))
    (hcover : ∀ R : Matrix n n F, InZ R → ∃ R₀ ∈ reps, MonomialEquiv R R₀)
    (hsearch : ∀ R₀ ∈ reps, ∀ S : Matrix n n F, S.det ≠ 0 → ¬ Dead R₀ S) :
    Closure n F := by
  intro R S hR hS hd
  obtain ⟨R₀, hR₀, π, ρ, c, e, hc, he, rfl⟩ := hcover R (hd.inZ_left hR hS)
  have h1 := hd.transport π.symm ρ.symm (fun i => (c (π.symm i))⁻¹)
    (fun j => (e (ρ.symm j))⁻¹)
  have e1 : (Matrix.of fun i j => (c (π.symm i))⁻¹
      * (Matrix.of fun i j => c i * R₀ (π i) (ρ j) * e j) (π.symm i) (ρ.symm j)
      * (e (ρ.symm j))⁻¹) = R₀ := by
    ext i j
    simp only [of_apply, Equiv.apply_symm_apply]
    rw [mul_assoc (c _), inv_mul_cancel_left₀ (hc _), mul_inv_cancel_right₀ (he _)]
  rw [e1] at h1
  refine hsearch R₀ hR₀ _ ?_ h1
  exact det_scaleRows_ne_zero (det_permRows_ne_zero hS π.symm) _
    fun i => inv_ne_zero (hc _)

/-! ## The linear system satisfied by each row -/

/-- If the permanent of `M` vanishes then each row of `M` is orthogonal to the vector of its own
permanental cofactors. -/
theorem row_orthogonal_of_permanent_eq_zero (M : Matrix n n K) (r : n)
    (h : M.permanent = 0) : ∑ m, M r m * pcofRow M r m = 0 := by
  rw [← permanent_updateRow_eq_sum, updateRow_eq_self]
  exact h

/-- Kernel equations: for a member of `InZ`, any row `r`, any other row `i₀` and any column `c`,
the row `r` is orthogonal to the vector of second order permanental cofactors obtained by
replacing row `i₀` with the `c`-th unit vector and row `r` with each unit vector in turn. -/
theorem InZ.row_kernel {R : Matrix n n K} (hR : InZ R) {i₀ r : n} (hne : r ≠ i₀) (c : n) :
    ∑ m, R r m * pcofRow (R.updateRow i₀ (Pi.single c 1)) r m = 0 := by
  have h0 : (R.updateRow i₀ (Pi.single c 1)).permanent = 0 := by
    have h := pcofRow_eq_pcof R i₀ c
    rw [pcofRow] at h
    rw [h]
    exact hR.2 i₀ c
  have h1 := row_orthogonal_of_permanent_eq_zero (R.updateRow i₀ (Pi.single c 1)) r h0
  rwa [updateRow_ne hne] at h1

/-! ## Small index types -/

/-- Closure for index types with exactly one element. -/
theorem closure_of_unique [Unique n] : Closure n K := by
  intro R S hR _ hd
  apply hR
  have h := hd.permanent_left
  rw [permanent_unique] at h
  rw [det_unique]
  exact h

theorem univ_perm_fin_two : (univ : Finset (Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

theorem permanent_fin_two (M : Matrix (Fin 2) (Fin 2) K) :
    M.permanent = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by
  unfold permanent
  rw [univ_perm_fin_two, sum_pair (by decide)]
  simp [Fin.prod_univ_two]

/-- Closure for two-by-two matrices over any field. -/
theorem closure_fin_two [NoZeroDivisors K] : Closure (Fin 2) K := by
  intro R S hR hS hd
  apply hR
  have h00 := hd.pcof_left hS 0 0
  have h01 := hd.pcof_left hS 0 1
  have h10 := hd.pcof_left hS 1 0
  have h11 := hd.pcof_left hS 1 1
  simp [pcof, permanent_fin_two] at h00 h01 h10 h11
  rw [det_fin_two, h00, h01]
  simp

theorem univ_perm_fin_three : (univ : Finset (Perm (Fin 3))) =
    {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} := by
  decide

theorem permanent_fin_three (M : Matrix (Fin 3) (Fin 3) K) :
    M.permanent = M 0 0 * M 1 1 * M 2 2 + M 1 0 * M 0 1 * M 2 2 + M 2 0 * M 1 1 * M 0 2
      + M 0 0 * M 2 1 * M 1 2 + M 1 0 * M 2 1 * M 0 2 + M 2 0 * M 0 1 * M 1 2 := by
  unfold permanent
  rw [univ_perm_fin_three, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_pair (by decide)]
  simp [Fin.prod_univ_three, swap_apply_def]
  ring

/-! ## The ternary field -/

/-- Mixed-minor closure of the three-base ternary permanent in dimension `d`. -/
abbrev TernaryClosure (d : ℕ) : Prop := Closure (Fin d) (ZMod 3)

/-- The residual statement left to exhaustive enumeration: closure in dimension `d` holds exactly
when no two members of `InZ` form a dead pair. -/
theorem ternaryClosure_iff (d : ℕ) :
    TernaryClosure d ↔
      ∀ R S : Matrix (Fin d) (Fin d) (ZMod 3), InZ R → InZ S → ¬ Dead R S :=
  closure_iff_no_dead_pair_in_Z

theorem ternaryClosure_one : TernaryClosure 1 := closure_of_unique

theorem ternaryClosure_two : TernaryClosure 2 := closure_fin_two

set_option synthInstance.maxSize 1024 in
/-- Over the ternary field, a three-by-three array all of whose two-by-two permanents vanish has
determinant zero. -/
theorem ternary_three_arith :
    ∀ a b d e : ZMod 3, a * e + b * d = 0 →
    ∀ c f : ZMod 3, b * f + c * e = 0 → a * f + c * d = 0 →
    ∀ g h : ZMod 3, a * h + b * g = 0 → d * h + e * g = 0 →
    ∀ i : ZMod 3, a * i + c * g = 0 → b * i + c * h = 0 → d * i + f * g = 0 →
      e * i + f * h = 0 →
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g = 0 := by
  decide +kernel

/-- No invertible three-by-three ternary matrix has all permanental cofactors zero. -/
theorem not_inZ_fin_three (R : Matrix (Fin 3) (Fin 3) (ZMod 3)) : ¬ InZ R := by
  rintro ⟨hdet, hc⟩
  apply hdet
  have h00 : R 1 1 * R 2 2 + R 1 2 * R 2 1 = 0 := by
    have h := hc 0 0
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h01 : R 1 0 * R 2 2 + R 1 2 * R 2 0 = 0 := by
    have h := hc 0 1
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h02 : R 1 0 * R 2 1 + R 1 1 * R 2 0 = 0 := by
    have h := hc 0 2
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h10 : R 0 1 * R 2 2 + R 0 2 * R 2 1 = 0 := by
    have h := hc 1 0
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h11 : R 0 0 * R 2 2 + R 0 2 * R 2 0 = 0 := by
    have h := hc 1 1
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h12 : R 0 0 * R 2 1 + R 0 1 * R 2 0 = 0 := by
    have h := hc 1 2
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h20 : R 0 1 * R 1 2 + R 0 2 * R 1 1 = 0 := by
    have h := hc 2 0
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h21 : R 0 0 * R 1 2 + R 0 2 * R 1 0 = 0 := by
    have h := hc 2 1
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have h22 : R 0 0 * R 1 1 + R 0 1 * R 1 0 = 0 := by
    have h := hc 2 2
    simp [pcof, permanent_fin_three] at h
    rw [← h]
    ring
  have key := ternary_three_arith (R 0 0) (R 0 1) (R 1 0) (R 1 1) h22 (R 0 2) (R 1 2) h20 h21
    (R 2 0) (R 2 1) h12 h02 (R 2 2) h11 h10 h01 h00
  rw [det_fin_three]
  exact key

/-- Closure in dimension three: the class `InZ` is empty there. -/
theorem ternaryClosure_three : TernaryClosure 3 :=
  (ternaryClosure_iff 3).2 fun R _ hR _ _ => not_inZ_fin_three R hR

end RhoFloor.FregePermutationClosure
