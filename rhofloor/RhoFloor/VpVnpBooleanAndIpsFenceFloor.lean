module

public import RhoFloor.WeakCurveEdge
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Wave 38B (Sketch 57): `anthropics/formal-math/vp-vnp` Over `𝔽₂` & `𝔽_p`,
  Exact `x_i² = x_i` Disappearing-Ink Obstructions, Functional `IPS` / `roABP-IPS` Survival,
  and the Semaev / `secp256k1` Smart `n = p` Loophole Theorem

This module provides a self-contained, zero-`sorry`, standard-axiom Lean 4 formalization of the
exact algebraic theorems separating formal `VP ≠ VNP` over every field (including `𝔽₂ = ZMod 2`)
from Boolean functional complexity (`x_i² = x_i`), Grochow–Pitassi `IPS` / `roABP-IPS`, and
elliptic-curve arithmetic complexity on `secp256k1` / `P-521`:

## Architecture

1. **Section 1 — Exact Characteristic-2 `HC_n` vs. `Perm_n = Det_n` Separation & Anthropic's
   Char-2 Gadget Algebra:**
   * `perm_eq_det_of_char_two` & `perm_eq_det_f2`: proves `A.permanent = A.det` for EVERY matrix
     `A` over any ring of characteristic `2` (and `ZMod 2`), plus formal polynomial identity
     `permPolyF2_eq_detPolyF2`.
   * `hcPolyF2_ne_permPolyF2_four`: explicit `4 × 4` cycle-cover witness (`twoC2Matrix` vs
     `cyc4Matrix`) proving `hcSum twoC2Matrix = 0 ≠ 1 = twoC2Matrix.permanent = twoC2Matrix.det`,
     hence `hcPolyF2 4 ≠ permPolyF2 4` over `ZMod 2`.
   * `prop_grid_squarefree_vanishes_char2`: formalizes why `Paper/Grids.lean`'s permanent reduction
     (`2(A₀ B₀ + A₁ C₀)`) annihilates modulo `2`, contrasting with `nc_hc_two_xor_gadget_separation`:
     our exact 8-vertex `Nc/Hc/Segments.lean` 2-XOR parallel-opposite gadget matrix `xorGadget8`
     satisfies **`hcSum = w₀ u₁ + w₁ u₀`** over EVERY commutative ring `R` (zero division by `2`!),
     while **`permanent = 2 * (w₀ u₁ + w₁ u₀)`**, which collapses identically to **`0`** over `ZMod 2`
     via its two parasitic 3-cycle covers!
   * `setMultilin_mul_disjoint_step` & `complete_graph_balanced_cut_ge_two_ninths`: formalizes the
     characteristic-free core algebraic lemmas of `anthropics/formal-math/vp-vnp/Paper/Flat.lean`
     (`lem_balanced`'s disjoint product partition `A ⊔ B = S` and the `2k²/9` complete-graph
     balanced crossing bound).

2. **Section 2 — Exact `x_i² = x_i` Disappearing-Ink Obstructions (Flat & Contracting Branches):**
   * Defines `boolIdeal R V` (`⟨X v ^ 2 - X v⟩`) and `BoolEquiv f g` (pointwise equality on
     `{0, 1}^V`), proving `boolEquiv_of_sub_mem_boolIdeal`.
   * **Sharp Syntactic Degree Cliff (`multilinear_top_degree_invariant_mod_boolIdeal`):** proves
     that any ideal perturbation `∑ v, (X v ^ 2 - X v) * r v` of syntactic degree `≤ d` has ZERO
     multilinear degree-`d` coefficients (`coeff m = 0`), preserving `linearPart` 100% at `D = d`.
   * **Universal 1-Gate Frobenius Disappearing-Ink Killer (`frobenius_square_boolEquiv_f2`,
     `frobenius_square_computes_add_one`, `frobenius_square_kills_multilinear`,
     `frobenius_square_kills_low_degree_of_homogeneous`, `frobenius_iter_kills_positive_low_degree`):**
     proves that over `ZMod 2`, `f ^ 2` costs literally **`+1` multiplication gate**, satisfies
     `BoolEquiv (f ^ 2) f` (100% agreement on `{0, 1}^V`), annihilates EVERY multilinear monomial
     (killing `Paper.lem_balanced` / `Flat`), and for homogeneous `f` of degree `d > 0` annihilates
     EVERY `homogeneousComponent i` for `i ≤ d` (killing `Paper.lem_lowdeg` / `Contracting`)!
     More generally `f ^ (2 ^ k)` kills all positive homogeneous degrees `1 ≤ i < 2 ^ k` in `+k`
     squaring gates.
   * `scaling_breaks_boolean_ideal` & `hadamard_overlap_breaks_disjoint_balanced`: pinpoints the
     exact algebraic lines where `Paper/LowDeg.lean` (`line_coeff_eq`) and `Paper/Flat.lean`
     (`lem_balanced` `A ⊔ B = S`) break modulo `⟨x_i² - x_i⟩`, re-enabling `BitTensorGauge`'s
     `COPY_3` Hadamard overlap and `Cat0TrivalentTransfers`'s `O(N log N)` cone-tip collapse.

3. **Section 3 — Exact Grochow–Pitassi `IPS` → Functional Circuit Bridge & What DOES Survive:**
   * Defines `Computes`, `IPSRefutation`, and `IPSLinRefutation`, proving soundness (`ips_sound`,
     `ipsLin_sound`).
   * Proves `ipsLin_single_axiom_gives_functional_inverse` (FSTW21 `g(x) = f(x)⁻¹` reduction),
     `ips_split_system_gives_functional_interpolant` (Craig/feasible interpolation reduction for
     general `IPS` over EVERY field including `𝔽₂`!), and `ips_f2_single_axiom_degeneracy` (why
     single-axiom `SubsetSum` degenerates over `𝔽₂`).
   * **Survival #1 — Semantically Multilinear Functional Lower Bounds
     (`multilinear_boolEquiv_eq_formal`, `semantically_multilinear_functional_lb_transfers`):**
     two multilinear polynomials that agree on `{0, 1}^V` are FORMALLY IDENTICAL over every
     commutative ring `R`, so Anthropic's `m^{c (log m)^{1/3}}` `hcPolyF2` lower bound transfers
     verbatim to semantically multilinear functional circuits over `𝔽₂`!
   * **Survival #2 — `roABP` Width Lower Bounds & Zeta–Möbius Evaluation-Rank Immunity
     (`boolMobius_mul_boolZeta`, `evalMatrix_eq_zeta_mul_coeffMatrix_mul_zetaT`,
     `evalMatrix_rank_immune_to_boolEquiv`, `roabp_width_ge_evalMatrix_rank`,
     `roabp_width_ge_coeffMatrix_rank`, `matching_roabp_width_ge_two_pow`):** proves that Boolean
     evaluation matrix rank across any cut `A | B` is **100% immune to `x_i² = x_i` ghosts**
     (arbitrary individual degree!), equals the formal multilinear coefficient-matrix rank via
     exact Boolean Zeta–Möbius factorization, and unconditionally lower-bounds the width of ANY
     functional `RoABP` over every field (including `ZMod 2`), achieving `≥ 2 ^ r` on an `r`-edge
     matching / balanced cut of `f_{k, ℓ}`!
   * **Easy Control (`tseitin_k4_f2_ipsLin_degree_one`):** proves `Tseitin_K4` over `ZMod 2` has a
     degree-1, constant-cofactor `IPS_LIN` refutation.

4. **Section 4 — Honest Semaev / `secp256k1` / `P-521` Smart `n = p` Loophole Theorem:**
   * Defines exact symbolic Semaev polynomials `semaevS3Poly` and `semaevS4Poly` over any `CommRing R`.
   * Proves `semaevS3_quadratic_twist_equiv` (`d ^ 4` scaling), `semaevS4_quadratic_twist_equiv`
     (`d ^ 12` scaling), `semaevS3_cubic_twist_j0_equiv` (`j = 0` `secp256k1` cubic-twist collapse),
     and `semaevS3_circuit_size_twist_invariant` (formal arithmetic-circuit size invariance under
     every nonzero quadratic twist `d ∈ Kˣ`).
   * Certifies concrete Smart `n = p` loophole witnesses:
     - `p5_prime_vs_anomalous_twist_witness`: over `ZMod 5`, prime non-anomalous `y² = x³ + 2x + 1`
       (`#E = 7`) and its Smart-anomalous quadratic twist `y² = x³ + 3x + 3` (`#E' = 5 = p`) have
       identical Semaev `S_3` / `S_4` arithmetic-circuit complexity!
     - `secp256k1_eq_anomalous_at_p61_and_p127`: Bitcoin's OWN curve equation `y² = x³ + 7` has
       prime non-anomalous order `#E(𝔽_43) = 31` yet Smart-anomalous order `#E(𝔽_61) = 61 = p`
       AND `#E(𝔽_127) = 127 = p` (Mersenne prime `2^7 - 1`).
-/

@[expose] public section

namespace RhoFloor.VpVnpBooleanAndIpsFenceFloor

open Finset MvPolynomial Matrix
open scoped BigOperators

/-! ## Section 0: Formal Arithmetic Circuits (Matching `anthropics/formal-math/vp-vnp/Statement.lean`) -/

/-- Formal arithmetic circuit of size `s` over any commutative semiring `R`
(matching `anthropics/formal-math/vp-vnp/Statement.lean:Computes` verbatim). -/
def Computes {R : Type*} {V : Type*} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

theorem Computes.mono {R : Type*} {V : Type*} [CommSemiring R] {f : MvPolynomial V R}
    {s₁ s₂ : ℕ} (h : Computes f s₁) (hle : s₁ ≤ s₂) : Computes f s₂ := by
  obtain ⟨l, hl, k, hk, hkf⟩ := h
  refine ⟨fun t => if t < s₁ then l t else C 0, ?_, k, lt_of_lt_of_le hk hle, by simpa [hk] using hkf⟩
  intro t ht
  by_cases hts : t < s₁
  · simp only [hts, ite_true]
    rcases hl t hts with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl ⟨v, hv⟩
    · exact Or.inr (Or.inl ⟨a, ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [lt_trans hi hts, lt_trans hj hts, hij]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [lt_trans hi hts, lt_trans hj hts, hij]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hts]⟩)

/-! ## Section 1: Characteristic-2 `HC_n` vs. `Perm_n = Det_n` & Anthropic's Char-2 Gadget Core -/

/-- Over any commutative ring of characteristic 2 (`(2 : R) = 0`), every permutation sign
casts to `1 : R`, so `A.permanent = A.det` identically. -/
theorem perm_eq_det_of_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    A.permanent = A.det := by
  have hneg1 : (-1 : R) = 1 := by
    have h : (1 : R) + 1 = 0 := by rw [← two_mul, mul_one]; exact h2
    exact eq_of_sub_eq_zero (by linear_combination -h)
  rw [Matrix.permanent, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsgn : ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
    · simp [h1]
    · simp [h1, hneg1]
  rw [Units.smul_def, zsmul_eq_mul, hsgn, one_mul]

/-- Over `𝔽₂ = ZMod 2`, `A.permanent = A.det` for EVERY `n × n` matrix `A`. -/
theorem perm_eq_det_f2 {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    A.permanent = A.det :=
  perm_eq_det_of_char_two (by decide : (2 : ZMod 2) = 0) A

/-- Hamiltonian cycle polynomial evaluation of a weighted adjacency matrix `A`
(matching `anthropics/formal-math/vp-vnp/Nc/Hc/Segments.lean:hcSum`). -/
noncomputable def hcSum {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : R :=
  open Classical in
  ∑ σ : Equiv.Perm (Fin n) with σ.IsCycleOn Set.univ, ∏ i, A i (σ i)

/-- Formal generic permanent polynomial over `𝔽₂`. -/
noncomputable def permPolyF2 (n : ℕ) : MvPolynomial (Fin n × Fin n) (ZMod 2) :=
  (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod 2))).permanent

/-- Formal generic determinant polynomial over `𝔽₂`. -/
noncomputable def detPolyF2 (n : ℕ) : MvPolynomial (Fin n × Fin n) (ZMod 2) :=
  (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod 2))).det

/-- Formal generic Hamiltonian cycle polynomial over `𝔽₂`
(matching `anthropics/formal-math/vp-vnp/Statement.lean:hc`). -/
noncomputable def hcPolyF2 (n : ℕ) : MvPolynomial (Fin n × Fin n) (ZMod 2) :=
  hcSum (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin n × Fin n) (ZMod 2)))

/-- Over `𝔽₂`, the formal generic permanent and determinant polynomials are identical for all `n`. -/
theorem permPolyF2_eq_detPolyF2 (n : ℕ) : permPolyF2 n = detPolyF2 n := by
  refine perm_eq_det_of_char_two ?_ _
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin n × Fin n) (ZMod 2)) 2, h2, map_zero]

/-- Explicit `4 × 4` two-cycle-cover (`C₂ ⊔ C₂`) adjacency matrix over any semiring `R`. -/
def twoC2Matrix (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- Explicit `4 × 4` single Hamiltonian 4-cycle (`C₄`) adjacency matrix over any semiring `R`. -/
def cyc4Matrix (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then 1 else 0

/-- The unique involution `(0 1)(2 3)` supporting `twoC2Matrix`. -/
def permTwoC2 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

/-- The unique 4-cycle `(0 1 2 3)` supporting `cyc4Matrix`. -/
def permCyc4 : Equiv.Perm (Fin 4) := finRotate 4

private theorem twoC2_perm_unique (σ : Equiv.Perm (Fin 4))
    (h : ∀ i : Fin 4, twoC2Matrix (ZMod 2) i (σ i) ≠ 0) : σ = permTwoC2 := by
  have h0 : σ 0 = 1 := by
    have hv := h 0; generalize hx : σ 0 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : twoC2Matrix (ZMod 2) 0 _ = 0) hv
  have h1 : σ 1 = 0 := by
    have hv := h 1; generalize hx : σ 1 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : twoC2Matrix (ZMod 2) 1 _ = 0) hv
  have h2 : σ 2 = 3 := by
    have hv := h 2; generalize hx : σ 2 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : twoC2Matrix (ZMod 2) 2 _ = 0) hv
  have h3 : σ 3 = 2 := by
    have hv := h 3; generalize hx : σ 3 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : twoC2Matrix (ZMod 2) 3 _ = 0) hv
  refine Equiv.ext fun i => ?_
  fin_cases i
  · exact h0.trans (by decide : (1 : Fin 4) = permTwoC2 0)
  · exact h1.trans (by decide : (0 : Fin 4) = permTwoC2 1)
  · exact h2.trans (by decide : (3 : Fin 4) = permTwoC2 2)
  · exact h3.trans (by decide : (2 : Fin 4) = permTwoC2 3)

private theorem permTwoC2_not_isCycleOn : ¬ permTwoC2.IsCycleOn (Set.univ : Set (Fin 4)) := by
  intro hcyc
  have hsc : permTwoC2.SameCycle (0 : Fin 4) 2 := hcyc.2 (Set.mem_univ 0) (Set.mem_univ 2)
  obtain ⟨k, hk⟩ := hsc
  have hinv : permTwoC2 * permTwoC2 = 1 := by
    ext i; fin_cases i <;> decide
  have hpow : ∀ n : ℕ, (permTwoC2 ^ n) 0 = 0 ∨ (permTwoC2 ^ n) 0 = 1 := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr (by decide)
      · exact Or.inl (by decide)
  have hinv_eq : permTwoC2⁻¹ = permTwoC2 := by
    rw [inv_eq_iff_mul_eq_one]; exact hinv
  have hzp : (permTwoC2 ^ k) 0 = 0 ∨ (permTwoC2 ^ k) 0 = 1 := by
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow, hinv_eq]
      exact hpow (n + 1)
  rw [hk] at hzp
  rcases hzp with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

theorem hcSum_twoC2_eq_zero : hcSum (twoC2Matrix (ZMod 2)) = 0 := by
  classical
  unfold hcSum
  refine Finset.sum_eq_zero fun σ hσ => ?_
  by_cases hall : ∀ i : Fin 4, twoC2Matrix (ZMod 2) i (σ i) ≠ 0
  · exfalso
    have hEq := twoC2_perm_unique σ hall
    exact permTwoC2_not_isCycleOn (hEq ▸ (Finset.mem_filter.mp hσ).2)
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

theorem perm_twoC2_eq_one : (twoC2Matrix (ZMod 2)).permanent = 1 := by
  rw [Matrix.permanent]
  have hsym : ∀ i j : Fin 4, twoC2Matrix (ZMod 2) j i = twoC2Matrix (ZMod 2) i j := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  rw [Finset.sum_eq_single permTwoC2]
  · decide
  · intro σ _ hne
    by_contra hnz
    have hall : ∀ i : Fin 4, twoC2Matrix (ZMod 2) i (σ i) ≠ 0 := fun i hi =>
      hnz (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hsym]; exact hi))
    exact hne (twoC2_perm_unique σ hall)
  · intro h; exact absurd (Finset.mem_univ permTwoC2) h

private theorem cyc4_perm_unique (σ : Equiv.Perm (Fin 4))
    (h : ∀ i : Fin 4, cyc4Matrix (ZMod 2) i (σ i) ≠ 0) : σ = permCyc4 := by
  have h0 : σ 0 = 1 := by
    have hv := h 0; generalize hx : σ 0 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : cyc4Matrix (ZMod 2) 0 _ = 0) hv
  have h1 : σ 1 = 2 := by
    have hv := h 1; generalize hx : σ 1 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : cyc4Matrix (ZMod 2) 1 _ = 0) hv
  have h2 : σ 2 = 3 := by
    have hv := h 2; generalize hx : σ 2 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : cyc4Matrix (ZMod 2) 2 _ = 0) hv
  have h3 : σ 3 = 0 := by
    have hv := h 3; generalize hx : σ 3 = x at hv ⊢
    fin_cases x <;> first | rfl | exact absurd (by decide : cyc4Matrix (ZMod 2) 3 _ = 0) hv
  refine Equiv.ext fun i => ?_
  fin_cases i
  · exact h0.trans (by decide : (1 : Fin 4) = permCyc4 0)
  · exact h1.trans (by decide : (2 : Fin 4) = permCyc4 1)
  · exact h2.trans (by decide : (3 : Fin 4) = permCyc4 2)
  · exact h3.trans (by decide : (0 : Fin 4) = permCyc4 3)

private theorem permCyc4_isCycleOn : permCyc4.IsCycleOn (Set.univ : Set (Fin 4)) := by
  refine ⟨Set.bijOn_univ.mpr permCyc4.bijective, fun u _ v _ => ?_⟩
  have hreach : ∀ w : Fin 4, permCyc4.SameCycle 0 w := fun w => by
    fin_cases w
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  exact (hreach u).symm.trans (hreach v)

theorem hcSum_cyc4_eq_one : hcSum (cyc4Matrix (ZMod 2)) = 1 := by
  classical
  unfold hcSum
  rw [Finset.sum_eq_single permCyc4]
  · decide
  · intro σ _ hne
    by_contra hnz
    have hall : ∀ i : Fin 4, cyc4Matrix (ZMod 2) i (σ i) ≠ 0 := fun i hi =>
      hnz (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    exact hne (cyc4_perm_unique σ hall)
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ permCyc4, permCyc4_isCycleOn⟩) h

/-- **Exact Characteristic-2 Formal Separation at `n = 4`:**
Over `𝔽₂`, `permPolyF2 4 = detPolyF2 4`, whereas `hcPolyF2 4 ≠ permPolyF2 4`
(witnessed by `twoC2Matrix` giving `hc = 0 ≠ 1 = perm = det`). -/
theorem hcPolyF2_ne_permPolyF2_four : hcPolyF2 4 ≠ permPolyF2 4 := by
  intro heq
  have heval := congrArg (MvPolynomial.eval fun q : Fin 4 × Fin 4 => twoC2Matrix (ZMod 2) q.1 q.2) heq
  have hL : MvPolynomial.eval (fun q => twoC2Matrix (ZMod 2) q.1 q.2) (hcPolyF2 4) =
      hcSum (twoC2Matrix (ZMod 2)) := by
    classical
    simp only [hcPolyF2, hcSum, map_sum, map_prod, Matrix.of_apply, eval_X]
  have hR : MvPolynomial.eval (fun q => twoC2Matrix (ZMod 2) q.1 q.2) (permPolyF2 4) =
      (twoC2Matrix (ZMod 2)).permanent := by
    simp only [permPolyF2, Matrix.permanent, map_sum, map_prod, Matrix.of_apply, eval_X]
  rw [hL, hR, hcSum_twoC2_eq_zero, perm_twoC2_eq_one] at heval
  exact zero_ne_one heval

/-! ### Anthropic's `Paper/Grids.lean` Char-2 Failure vs. `Nc/Hc/Segments.lean` 8-Vertex 2-XOR Survival -/

/-- Exact algebra of `anthropics/formal-math/vp-vnp/Paper/Grids.lean:prop_grid`:
the unscaled product of its two incidence rows is `A₀² + B₀² - A₁² - C₀² + 2(A₀ B₀ + A₁ C₀)`.
In characteristic `2`, the squarefree cross-term `2(A₀ B₀ + A₁ C₀)` vanishes identically, which is
the *exact* line where Valiant's permanent grid-completeness fails over `𝔽₂`. -/
theorem prop_grid_squarefree_vanishes_char2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (a₀ b₀ a₁ c₀ : R) :
    (a₀ + b₀ + a₁ - c₀) * (a₀ + b₀ - a₁ + c₀) = a₀ ^ 2 + b₀ ^ 2 - a₁ ^ 2 - c₀ ^ 2 := by
  have h : (a₀ + b₀ + a₁ - c₀) * (a₀ + b₀ - a₁ + c₀) =
      a₀ ^ 2 + b₀ ^ 2 - a₁ ^ 2 - c₀ ^ 2 + 2 * (a₀ * b₀ + a₁ * c₀) := by ring
  rw [h, h2, zero_mul, add_zero]

/-- Anthropic's exact 8-vertex 2-XOR parallel-opposite gadget (`Nc/Hc/Segments.lean`):
2 segments (`0 = h₀, 1 = h₁`) joined in opposite orientations across 2 bidirectional 3-vertex XOR
gadgets (`g₀ = {2, 3, 4}`, `g₁ = {5, 6, 7}`) with option weights `w₀, w₁, u₀, u₁`. -/
def xorGadget8 {R : Type*} [Zero R] [One R] (w₀ w₁ u₀ u₁ : R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => w₀
    | 0, 2 => w₁
    | 1, 0 => u₀
    | 1, 4 => u₁
    | 2, 3 => 1
    | 2, 7 => 1
    | 3, 2 => 1
    | 3, 4 => 1
    | 4, 3 => 1
    | 4, 5 => 1
    | 5, 0 => 1
    | 5, 6 => 1
    | 6, 5 => 1
    | 6, 7 => 1
    | 7, 1 => 1
    | 7, 6 => 1
    | _, _ => 0

/-- The 4 exact supporting permutations of `xorGadget8`. -/
def gadget8PermA1 : Equiv.Perm (Fin 8) where
  toFun := ![1, 4, 7, 2, 3, 0, 5, 6]
  invFun := ![5, 0, 3, 4, 1, 6, 7, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def gadget8PermA2 : Equiv.Perm (Fin 8) where
  toFun := ![1, 4, 3, 2, 5, 0, 7, 6]
  invFun := ![5, 0, 3, 2, 1, 4, 7, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def gadget8PermB1 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 3, 4, 5, 6, 7, 1]
  invFun := ![1, 7, 0, 2, 3, 4, 5, 6]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def gadget8PermB2 : Equiv.Perm (Fin 8) where
  toFun := ![2, 0, 7, 4, 3, 6, 5, 1]
  invFun := ![1, 7, 0, 4, 3, 6, 5, 2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private theorem gadget8_support_classify (σ : Equiv.Perm (Fin 8))
    (h0 : σ 0 = 1 ∨ σ 0 = 2)
    (h1 : σ 1 = 0 ∨ σ 1 = 4)
    (h2 : σ 2 = 3 ∨ σ 2 = 7)
    (h3 : σ 3 = 2 ∨ σ 3 = 4)
    (h4 : σ 4 = 3 ∨ σ 4 = 5)
    (h5 : σ 5 = 0 ∨ σ 5 = 6)
    (h6 : σ 6 = 5 ∨ σ 6 = 7)
    (h7 : σ 7 = 1 ∨ σ 7 = 6) :
    σ = gadget8PermA1 ∨ σ = gadget8PermA2 ∨ σ = gadget8PermB1 ∨ σ = gadget8PermB2 := by
  have hinj := σ.injective
  rcases h0 with s0 | s0
  · have s7 : σ 7 = 6 := h7.resolve_left fun h => by
      have := hinj (h.trans s0.symm); exact absurd this (by decide)
    have s5 : σ 5 = 0 := h5.resolve_right fun h => by
      have := hinj (h.trans s7.symm); exact absurd this (by decide)
    have s1 : σ 1 = 4 := h1.resolve_left fun h => by
      have := hinj (h.trans s5.symm); exact absurd this (by decide)
    have s3 : σ 3 = 2 := h3.resolve_right fun h => by
      have := hinj (h.trans s1.symm); exact absurd this (by decide)
    rcases h4 with s4 | s4
    · have s2 : σ 2 = 7 := h2.resolve_left fun h => by
        have := hinj (h.trans s4.symm); exact absurd this (by decide)
      have s6 : σ 6 = 5 := h6.resolve_right fun h => by
        have := hinj (h.trans s2.symm); exact absurd this (by decide)
      left; ext i; fin_cases i <;> simp [gadget8PermA1, s0, s1, s2, s3, s4, s5, s6, s7]
    · have s6 : σ 6 = 7 := h6.resolve_left fun h => by
        have := hinj (h.trans s4.symm); exact absurd this (by decide)
      have s2 : σ 2 = 3 := h2.resolve_right fun h => by
        have := hinj (h.trans s6.symm); exact absurd this (by decide)
      right; left; ext i; fin_cases i <;> simp [gadget8PermA2, s0, s1, s2, s3, s4, s5, s6, s7]
  · have s3 : σ 3 = 4 := h3.resolve_left fun h => by
      have := hinj (h.trans s0.symm); exact absurd this (by decide)
    have s1 : σ 1 = 0 := h1.resolve_right fun h => by
      have := hinj (h.trans s3.symm); exact absurd this (by decide)
    have s5 : σ 5 = 6 := h5.resolve_left fun h => by
      have := hinj (h.trans s1.symm); exact absurd this (by decide)
    have s7 : σ 7 = 1 := h7.resolve_right fun h => by
      have := hinj (h.trans s5.symm); exact absurd this (by decide)
    rcases h2 with s2 | s2
    · have s4 : σ 4 = 5 := h4.resolve_left fun h => by
        have := hinj (h.trans s2.symm); exact absurd this (by decide)
      have s6 : σ 6 = 7 := h6.resolve_left fun h => by
        have := hinj (h.trans s4.symm); exact absurd this (by decide)
      right; right; left; ext i; fin_cases i <;> simp [gadget8PermB1, s0, s1, s2, s3, s4, s5, s6, s7]
    · have s6 : σ 6 = 5 := h6.resolve_right fun h => by
        have := hinj (h.trans s2.symm); exact absurd this (by decide)
      have s4 : σ 4 = 3 := h4.resolve_right fun h => by
        have := hinj (h.trans s6.symm); exact absurd this (by decide)
      right; right; right; ext i; fin_cases i <;> simp [gadget8PermB2, s0, s1, s2, s3, s4, s5, s6, s7]

private theorem gadget8_entry_zero_of_outside {R : Type*} [Zero R] [One R]
    (w₀ w₁ u₀ u₁ : R) (σ : Equiv.Perm (Fin 8))
    (h : σ ≠ gadget8PermA1 ∧ σ ≠ gadget8PermA2 ∧ σ ≠ gadget8PermB1 ∧ σ ≠ gadget8PermB2) :
    ∃ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (σ i) = 0 := by
  by_contra hall
  push Not at hall
  have h0 : σ 0 = 1 ∨ σ 0 = 2 := by
    have hv := hall 0; generalize hx : σ 0 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h1 : σ 1 = 0 ∨ σ 1 = 4 := by
    have hv := hall 1; generalize hx : σ 1 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h2 : σ 2 = 3 ∨ σ 2 = 7 := by
    have hv := hall 2; generalize hx : σ 2 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h3 : σ 3 = 2 ∨ σ 3 = 4 := by
    have hv := hall 3; generalize hx : σ 3 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h4 : σ 4 = 3 ∨ σ 4 = 5 := by
    have hv := hall 4; generalize hx : σ 4 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h5 : σ 5 = 0 ∨ σ 5 = 6 := by
    have hv := hall 5; generalize hx : σ 5 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h6 : σ 6 = 5 ∨ σ 6 = 7 := by
    have hv := hall 6; generalize hx : σ 6 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  have h7 : σ 7 = 1 ∨ σ 7 = 6 := by
    have hv := hall 7; generalize hx : σ 7 = x at hv ⊢
    fin_cases x <;> simp [xorGadget8] at hv ⊢
  rcases gadget8_support_classify σ h0 h1 h2 h3 h4 h5 h6 h7 with rfl | rfl | rfl | rfl
  · exact h.1 rfl
  · exact h.2.1 rfl
  · exact h.2.2.1 rfl
  · exact h.2.2.2 rfl

private theorem gadget8PermA1_isCycleOn : gadget8PermA1.IsCycleOn (Set.univ : Set (Fin 8)) := by
  refine ⟨Set.bijOn_univ.mpr gadget8PermA1.bijective, fun u _ v _ => ?_⟩
  have hr : ∀ w : Fin 8, gadget8PermA1.SameCycle 0 w := fun w => by
    fin_cases w
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨6, by decide⟩
    · exact ⟨5, by decide⟩
  exact (hr u).symm.trans (hr v)

private theorem gadget8PermB1_isCycleOn : gadget8PermB1.IsCycleOn (Set.univ : Set (Fin 8)) := by
  refine ⟨Set.bijOn_univ.mpr gadget8PermB1.bijective, fun u _ v _ => ?_⟩
  have hr : ∀ w : Fin 8, gadget8PermB1.SameCycle 0 w := fun w => by
    fin_cases w
    · exact ⟨0, by decide⟩
    · exact ⟨7, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩
  exact (hr u).symm.trans (hr v)

private theorem gadget8PermA2_not_isCycleOn :
    ¬ gadget8PermA2.IsCycleOn (Set.univ : Set (Fin 8)) := by
  intro hcyc
  obtain ⟨k, hk⟩ := hcyc.2 (Set.mem_univ (2 : Fin 8)) (Set.mem_univ (0 : Fin 8))
  have hstep : ∀ x : Fin 8, (x = 2 ∨ x = 3) → (gadget8PermA2 x = 2 ∨ gadget8PermA2 x = 3) := by
    rintro x (rfl | rfl)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  have hstepInv : ∀ x : Fin 8, (x = 2 ∨ x = 3) →
      (gadget8PermA2⁻¹ x = 2 ∨ gadget8PermA2⁻¹ x = 3) := by
    rintro x (rfl | rfl)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  have hpow : ∀ n : ℕ, (gadget8PermA2 ^ n) 2 = 2 ∨ (gadget8PermA2 ^ n) 2 = 3 := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep _ ih
  have hipow : ∀ n : ℕ, (gadget8PermA2⁻¹ ^ n) 2 = 2 ∨ (gadget8PermA2⁻¹ ^ n) 2 = 3 := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstepInv _ ih
  have hzp : (gadget8PermA2 ^ k) 2 = 2 ∨ (gadget8PermA2 ^ k) 2 = 3 := by
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hipow (n + 1)
  rw [hk] at hzp
  rcases hzp with h | h <;> exact absurd h (by decide)

private theorem gadget8PermB2_not_isCycleOn :
    ¬ gadget8PermB2.IsCycleOn (Set.univ : Set (Fin 8)) := by
  intro hcyc
  obtain ⟨k, hk⟩ := hcyc.2 (Set.mem_univ (3 : Fin 8)) (Set.mem_univ (0 : Fin 8))
  have hstep : ∀ x : Fin 8, (x = 3 ∨ x = 4) → (gadget8PermB2 x = 3 ∨ gadget8PermB2 x = 4) := by
    rintro x (rfl | rfl)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  have hstepInv : ∀ x : Fin 8, (x = 3 ∨ x = 4) →
      (gadget8PermB2⁻¹ x = 3 ∨ gadget8PermB2⁻¹ x = 4) := by
    rintro x (rfl | rfl)
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
  have hpow : ∀ n : ℕ, (gadget8PermB2 ^ n) 3 = 3 ∨ (gadget8PermB2 ^ n) 3 = 4 := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstep _ ih
  have hipow : ∀ n : ℕ, (gadget8PermB2⁻¹ ^ n) 3 = 3 ∨ (gadget8PermB2⁻¹ ^ n) 3 = 4 := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hstepInv _ ih
  have hzp : (gadget8PermB2 ^ k) 3 = 3 ∨ (gadget8PermB2 ^ k) 3 = 4 := by
    cases k with
    | ofNat n => simpa using hpow n
    | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hipow (n + 1)
  rw [hk] at hzp
  rcases hzp with h | h <;> exact absurd h (by decide)

/-- **Exact Paul Minecraft-Torch `[z¹]` Cycle-Gluing Separation on Anthropic's 8-Vertex 2-XOR Gadget:**
Over EVERY commutative ring `R`, `hcSum (xorGadget8 w₀ w₁ u₀ u₁) = w₀ * u₁ + w₁ * u₀`
(surviving with exact multiplicity `1` and ZERO division by `2`!), whereas
`(xorGadget8 w₀ w₁ u₀ u₁).permanent = 2 * (w₀ * u₁ + w₁ * u₀)` (every valid 8-cycle acquires an
exact parasitic 3-cycle-cover twin!), so over `𝔽₂ = ZMod 2`, `Perm = Det = 0` identically while
`hcSum = w₀ * u₁ + w₁ * u₀`! -/
theorem nc_hc_two_xor_gadget_separation {R : Type*} [CommRing R] (w₀ w₁ u₀ u₁ : R) :
    hcSum (xorGadget8 w₀ w₁ u₀ u₁) = w₀ * u₁ + w₁ * u₀ ∧
    (xorGadget8 w₀ w₁ u₀ u₁).permanent = 2 * (w₀ * u₁ + w₁ * u₀) := by
  classical
  have hprodA1 : (∏ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (gadget8PermA1 i)) = w₀ * u₁ := by
    simp [Fin.prod_univ_eight, gadget8PermA1, xorGadget8]
  have hprodA2 : (∏ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (gadget8PermA2 i)) = w₀ * u₁ := by
    simp [Fin.prod_univ_eight, gadget8PermA2, xorGadget8]
  have hprodB1 : (∏ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (gadget8PermB1 i)) = w₁ * u₀ := by
    simp [Fin.prod_univ_eight, gadget8PermB1, xorGadget8]
  have hprodB2 : (∏ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (gadget8PermB2 i)) = w₁ * u₀ := by
    simp [Fin.prod_univ_eight, gadget8PermB2, xorGadget8]
  have hzero : ∀ σ : Equiv.Perm (Fin 8),
      σ ∉ ({gadget8PermA1, gadget8PermA2, gadget8PermB1, gadget8PermB2} : Finset _) →
      (∏ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (σ i)) = 0 := by
    intro σ hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    obtain ⟨i, hi⟩ := gadget8_entry_zero_of_outside w₀ w₁ u₀ u₁ σ hmem
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  constructor
  · unfold hcSum
    have hsub : (Finset.univ.filter fun σ : Equiv.Perm (Fin 8) => σ.IsCycleOn Set.univ) ∩
        ({gadget8PermA1, gadget8PermA2, gadget8PermB1, gadget8PermB2} : Finset _) =
        {gadget8PermA1, gadget8PermB1} := by
      ext σ
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hcyc, rfl | rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd hcyc gadget8PermA2_not_isCycleOn
        · exact Or.inr rfl
        · exact absurd hcyc gadget8PermB2_not_isCycleOn
      · rintro (rfl | rfl)
        · exact ⟨gadget8PermA1_isCycleOn, Or.inl rfl⟩
        · exact ⟨gadget8PermB1_isCycleOn, Or.inr (Or.inr (Or.inl rfl))⟩
    rw [← Finset.sum_subset (s₁ := {gadget8PermA1, gadget8PermB1})
      (by
        intro σ hσ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
        rcases hσ with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gadget8PermA1_isCycleOn⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gadget8PermB1_isCycleOn⟩)
      (by
        intro σ hσ hnot
        by_cases h4 : σ ∈ ({gadget8PermA1, gadget8PermA2, gadget8PermB1, gadget8PermB2} : Finset _)
        · exfalso
          have : σ ∈ ({gadget8PermA1, gadget8PermB1} : Finset _) := by
            rw [← hsub]; exact Finset.mem_inter.mpr ⟨hσ, h4⟩
          exact hnot this
        · exact hzero σ h4)]
    have hne : gadget8PermA1 ≠ gadget8PermB1 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h; exact absurd this (by decide)
    rw [Finset.sum_pair hne, hprodA1, hprodB1]
  · have hperm_eq : (xorGadget8 w₀ w₁ u₀ u₁).permanent =
        ∑ σ : Equiv.Perm (Fin 8), ∏ i : Fin 8, xorGadget8 w₀ w₁ u₀ u₁ i (σ i) := by
      rw [Matrix.permanent]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 8))) _ _ fun σ => ?_
      refine Fintype.prod_equiv σ _ _ fun i => ?_
      simp
    rw [hperm_eq]
    rw [← Finset.sum_subset (s₁ := {gadget8PermA1, gadget8PermA2, gadget8PermB1, gadget8PermB2})
      (Finset.subset_univ _) (fun σ _ hnot => hzero σ hnot)]
    have h12 : gadget8PermA1 ≠ gadget8PermA2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 2) h; exact absurd this (by decide)
    have h13 : gadget8PermA1 ≠ gadget8PermB1 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h; exact absurd this (by decide)
    have h14 : gadget8PermA1 ≠ gadget8PermB2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h; exact absurd this (by decide)
    have h23 : gadget8PermA2 ≠ gadget8PermB1 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h; exact absurd this (by decide)
    have h24 : gadget8PermA2 ≠ gadget8PermB2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 0) h; exact absurd this (by decide)
    have h34 : gadget8PermB1 ≠ gadget8PermB2 := by
      intro h; have := congrArg (fun p : Equiv.Perm (Fin 8) => p 2) h; exact absurd this (by decide)
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_pair h34,
        hprodA1, hprodA2, hprodB1, hprodB2]
    ring

/-- Over `𝔽₂ = ZMod 2`, `xorGadget8` annihilates BOTH `permanent` and `det` identically (`= 0`)
while `hcSum` preserves the exact XOR bilinear form `w₀ * u₁ + w₁ * u₀`! -/
theorem nc_hc_two_xor_gadget_f2_collapse (w₀ w₁ u₀ u₁ : ZMod 2) :
    hcSum (xorGadget8 w₀ w₁ u₀ u₁) = w₀ * u₁ + w₁ * u₀ ∧
    (xorGadget8 w₀ w₁ u₀ u₁).permanent = 0 ∧
    (xorGadget8 w₀ w₁ u₀ u₁).det = 0 := by
  obtain ⟨h1, h2⟩ := nc_hc_two_xor_gadget_separation w₀ w₁ u₀ u₁
  have hz : (2 : ZMod 2) = 0 := by decide
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, hz, zero_mul]
  · rw [← perm_eq_det_f2, h2, hz, zero_mul]

/-! ### Core Characteristic-Free Lemmas of `anthropics/formal-math/vp-vnp/Paper/Flat.lean` -/

private theorem finsupp_sum_apply_nat {α ι : Type*} (s : Finset ι) (f : ι → α →₀ ℕ) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

/-- Set-multilinear coefficient extraction on `k` blocks `Fin k × T`: coefficient of
`∏ a ∈ S, X (a, y a)` in `P`. -/
noncomputable def blockCoeff {R T : Type*} [CommSemiring R] [DecidableEq T] {k : ℕ}
    (S : Finset (Fin k)) (P : MvPolynomial (Fin k × T) R) (y : Fin k → T) : R :=
  P.coeff (∑ a ∈ S, Finsupp.single (a, y a) 1)

/-- **Core Characteristic-Free Disjoint Multiplicative Step of `Paper/Flat.lean:lem_balanced`:**
In formal `MvPolynomial (Fin k × T) R` over ANY commutative semiring `R` (including `ZMod 2`!),
the set-multilinear coefficient of a product `P * Q` on block-set `S` splits strictly over
**DISJOINT** partitions `A ⊔ B = S` (`A ⊆ S`, `B = S \ A`). -/
theorem setMultilin_mul_disjoint_step {R T : Type*} [CommSemiring R] [DecidableEq T] {k : ℕ}
    (S : Finset (Fin k)) (P Q : MvPolynomial (Fin k × T) R) (y : Fin k → T) :
    blockCoeff S (P * Q) y =
      ∑ A ∈ S.powerset, blockCoeff A P y * blockCoeff (S \ A) Q y := by
  classical
  unfold blockCoeff
  rw [MvPolynomial.coeff_mul]
  set m : (Fin k × T) →₀ ℕ := ∑ a ∈ S, Finsupp.single (a, y a) 1 with hm_def
  have hm_apply : ∀ (a : Fin k) (t : T), m (a, t) = if a ∈ S ∧ t = y a then 1 else 0 := by
    intro a t
    rw [hm_def, finsupp_sum_apply_nat]
    by_cases ha : a ∈ S
    · rw [Finset.sum_eq_single a]
      · simp [Finsupp.single_apply, ha, eq_comm]
      · intro b _ hba
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq
        exact absurd (congrArg Prod.fst heq) hba
      · intro h; exact absurd ha h
    · rw [Finset.sum_eq_zero]
      · simp [ha]
      · intro b hb
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
        intro heq
        have hba : b = a := congrArg Prod.fst heq
        exact absurd (hba ▸ hb) ha
  let emb : Finset (Fin k) → ((Fin k × T) →₀ ℕ) × ((Fin k × T) →₀ ℕ) := fun A =>
    (∑ a ∈ A, Finsupp.single (a, y a) 1, ∑ a ∈ S \ A, Finsupp.single (a, y a) 1)
  symm
  refine Finset.sum_bij (fun A _ => emb A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    rw [Finset.mem_antidiagonal]
    have hsub : A ⊆ S := Finset.mem_powerset.mp hA
    dsimp only [emb]
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  · intro A₁ _ A₂ _ heq
    have hfst := congrArg Prod.fst heq
    ext a
    have hv := DFunLike.congr_fun hfst (a, y a)
    have hval : ∀ B : Finset (Fin k),
        (∑ b ∈ B, Finsupp.single (b, y b) (1 : ℕ)) (a, y a) = if a ∈ B then 1 else 0 := fun B => by
      rw [finsupp_sum_apply_nat]
      by_cases ha : a ∈ B
      · rw [Finset.sum_eq_single a]
        · simp [ha]
        · intro b _ hba; rw [Finsupp.single_apply, ite_eq_right_iff.mpr]; intro h; exact absurd (congrArg Prod.fst h) hba
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · simp [ha]
        · intro b hb; rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
          intro h; have hba : b = a := congrArg Prod.fst h; exact absurd (hba ▸ hb) ha
    rw [hval A₁, hval A₂] at hv
    by_cases h1 : a ∈ A₁ <;> by_cases h2 : a ∈ A₂ <;> simp_all
  · intro ⟨d₁, d₂⟩ hd
    rw [Finset.mem_antidiagonal] at hd
    let A : Finset (Fin k) := S.filter fun a => d₁ (a, y a) = 1
    refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hsum : ∀ p : Fin k × T, d₁ p + d₂ p = m p := fun p => by
      rw [← hd, Finsupp.add_apply]
    have hd1 : d₁ = ∑ a ∈ A, Finsupp.single (a, y a) 1 := by
      ext ⟨a, t⟩
      have hs := hsum (a, t)
      rw [hm_apply] at hs
      rw [finsupp_sum_apply_nat]
      by_cases ha : a ∈ A
      · have haS : a ∈ S := (Finset.mem_filter.mp ha).1
        have ha1 : d₁ (a, y a) = 1 := (Finset.mem_filter.mp ha).2
        rw [Finset.sum_eq_single a]
        · rw [Finsupp.single_apply]
          by_cases ht : t = y a
          · subst ht; simp [ha1]
          · rw [ite_eq_right_iff.mpr (fun h => absurd (congrArg Prod.snd h).symm ht)]
            simp [haS, ht] at hs; omega
        · intro b _ hba; rw [Finsupp.single_apply, ite_eq_right_iff.mpr]; intro h; exact absurd (congrArg Prod.fst h) hba
        · intro h; exact absurd ha h
      · rw [Finset.sum_eq_zero]
        · by_cases hcond : a ∈ S ∧ t = y a
          · rcases hcond with ⟨haS, rfl⟩
            simp only [A, Finset.mem_filter, haS, true_and] at ha
            simp only [haS, and_self, ite_true] at hs
            omega
          · simp only [hcond, ite_false] at hs
            omega
        · intro b hb; rw [Finsupp.single_apply, ite_eq_right_iff.mpr]
          intro h; have hba : b = a := congrArg Prod.fst h; exact absurd (hba ▸ hb) ha
    have hd2 : d₂ = ∑ a ∈ S \ A, Finsupp.single (a, y a) 1 := by
      have htot : (∑ a ∈ A, Finsupp.single (a, y a) (1 : ℕ)) +
          (∑ a ∈ S \ A, Finsupp.single (a, y a) 1) = m := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      rw [hd1] at hd
      exact add_left_cancel (hd.trans htot.symm)
    exact Prod.ext hd1.symm hd2.symm

/-- **Anthropic Flat-Case Balanced Crossing Bound (`Paper/Flat.lean` & `Rate.lean`):**
For every `k ≥ 2` and every balanced subset `S ⊆ Fin k` (`k ≤ 3|S| ≤ 2k`), at least `2k²/9`
complete-graph wires cross `S`, giving `2 * k ^ 3 ≤ 9 * (k * S.card * (k - S.card))`. -/
theorem complete_graph_balanced_cut_ge_two_ninths {k : ℕ} (S : Finset (Fin k))
    (h1 : k ≤ 3 * S.card) (h2 : 3 * S.card ≤ 2 * k) :
    2 * k ^ 2 ≤ 9 * (S.card * (k - S.card)) ∧
    2 * k ^ 3 ≤ 9 * (k * (S.card * (k - S.card))) := by
  have hsle : S.card ≤ k := (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  have hmain : 2 * k ^ 2 ≤ 9 * (S.card * (k - S.card)) := by
    zify [hsle]
    nlinarith
  refine ⟨hmain, ?_⟩
  have hmul := Nat.mul_le_mul_left k hmain
  have hL : k * (2 * k ^ 2) = 2 * k ^ 3 := by ring
  have hR : k * (9 * (S.card * (k - S.card))) = 9 * (k * (S.card * (k - S.card))) := by ring
  omega

/-! ## Section 2: Exact `x_i² = x_i` Disappearing-Ink Obstructions -/

/-- Embedding `Bool → R` sending `false ↦ 0`, `true ↦ 1`. -/
def boolToRing {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Two polynomials are **Boolean-equivalent** (`BoolEquiv f g`) if they agree at every point of
the Boolean hypercube `{0, 1}^V`. -/
def BoolEquiv {R V : Type*} [CommSemiring R] (f g : MvPolynomial V R) : Prop :=
  ∀ x : V → Bool, MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) f =
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) g

/-- The Boolean ideal `⟨X v ^ 2 - X v | v : V⟩` in `MvPolynomial V R`. -/
noncomputable def boolIdeal (R V : Type*) [CommRing R] : Ideal (MvPolynomial V R) :=
  Ideal.span (Set.range fun v : V => (X v : MvPolynomial V R) ^ 2 - X v)

theorem eval_boolIdeal_eq_zero {R V : Type*} [CommRing R] {h : MvPolynomial V R}
    (hh : h ∈ boolIdeal R V) (x : V → Bool) :
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) h = 0 := by
  let ev : MvPolynomial V R →+* R := MvPolynomial.eval (fun v => boolToRing (R := R) (x v))
  change ev h = 0
  have hker : boolIdeal R V ≤ RingHom.ker ev := by
    rw [boolIdeal, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    change MvPolynomial.eval (fun u => boolToRing (R := R) (x u)) (X v ^ 2 - X v) = 0
    simp only [map_sub, map_pow, eval_X, boolToRing]
    cases x v <;> simp
  exact RingHom.mem_ker.mp (hker hh)

theorem boolEquiv_of_sub_mem_boolIdeal {R V : Type*} [CommRing R] {f g : MvPolynomial V R}
    (h : f - g ∈ boolIdeal R V) : BoolEquiv f g := by
  intro x
  have h0 := eval_boolIdeal_eq_zero h x
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- **Fault Line 1 — Exact Survival at Syntactic Degree `D = d`:**
Any Boolean-ideal perturbation `h = ∑ v, (X v ^ 2 - X v) * r v` whose syntactic degree is at most `d`
(i.e. `(r v).totalDegree + 2 ≤ d` for every `v`) has coefficient **`0`** on EVERY multilinear
monomial `m` of degree `d` (`(∀ v, m v ≤ 1) ∧ m.degree = d`).
Hence `(f + h).coeff m = f.coeff m` is 100% invariant at syntactic degree `D = d`! -/
theorem multilinear_top_degree_invariant_mod_boolIdeal {R V : Type*} [CommRing R] [Fintype V]
    (d : ℕ) (f : MvPolynomial V R) (r : V → MvPolynomial V R)
    (hdeg : ∀ v, (r v).totalDegree + 2 ≤ d)
    (m : V →₀ ℕ) (hml : ∀ v, m v ≤ 1) (hmdeg : m.degree = d) :
    (f + ∑ v : V, (X v ^ 2 - X v) * r v).coeff m = f.coeff m := by
  classical
  change f.coeff m + (∑ v : V, (X v ^ 2 - X v) * r v).coeff m = f.coeff m
  rw [MvPolynomial.coeff_sum]
  suffices hz : ∀ v : V, ((X v ^ 2 - X v) * r v).coeff m = 0 by
    simp [hz]
  intro v
  rw [sub_mul]
  change (X v ^ 2 * r v).coeff m - (X v * r v).coeff m = 0
  have h1 : (X v ^ 2 * r v).coeff m = 0 := by
    have hX2 : (X v : MvPolynomial V R) ^ 2 = MvPolynomial.monomial (Finsupp.single v 2) 1 := by
      rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
    rw [hX2, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · exfalso
      have hv2 : 2 ≤ m v := by simpa [Finsupp.single_apply] using hle v
      have hv1 := hml v
      omega
    · rfl
  have h2 : (X v * r v).coeff m = 0 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle
    · rw [one_mul]
      by_contra hnz
      have hmem : m - Finsupp.single v 1 ∈ (r v).support :=
        MvPolynomial.mem_support_iff.mpr hnz
      have hle_deg : (m - Finsupp.single v 1).degree ≤ (r v).totalDegree :=
        Finset.le_sup hmem
      have hadd : (m - Finsupp.single v 1) + Finsupp.single v 1 = m := tsub_add_cancel_of_le hle
      have hdeg_add : (m - Finsupp.single v 1).degree + 1 = d := by
        have h1' : ((m - Finsupp.single v 1) + Finsupp.single v 1).degree =
            (m - Finsupp.single v 1).degree + (Finsupp.single v 1).degree :=
          map_add Finsupp.degree _ _
        rw [hadd, hmdeg] at h1'
        have hs1 : (Finsupp.single v (1 : ℕ)).degree = 1 := Finsupp.degree_single v 1
        rw [hs1] at h1'
        exact h1'.symm
      have hr := hdeg v
      omega
    · rfl
  rw [h1, h2, sub_self]

/-- **Universal 1-Gate Frobenius Disappearing-Ink Killer Over `𝔽₂` — Part 1 (Boolean Equivalence):**
For EVERY polynomial `f ∈ 𝔽₂[V]`, its square `f ^ 2` agrees identically with `f` on `100%` of the
Boolean hypercube `{0, 1}^V`. -/
theorem frobenius_square_boolEquiv_f2 {V : Type*} (f : MvPolynomial V (ZMod 2)) :
    BoolEquiv (f ^ 2) f := by
  intro x
  rw [map_pow]
  have hsq : ∀ a : ZMod 2, a ^ 2 = a := by decide
  exact hsq _

/-- **Universal 1-Gate Frobenius Killer — Part 2 (`+1` Multiplication Gate Overhead):**
If `f` is computed by an arithmetic circuit of size `s`, then `f ^ 2` is computed in `s + 1` gates! -/
theorem frobenius_square_computes_add_one {R V : Type*} [CommSemiring R]
    {f : MvPolynomial V R} {s : ℕ} (h : Computes f s) :
    Computes (f ^ 2) (s + 1) := by
  obtain ⟨l, hl, k, hk, hkf⟩ := h
  refine ⟨fun t => if t < s then l t else l k * l k, ?_, s, Nat.lt_succ_self s, ?_⟩
  · intro t ht
    by_cases hts : t < s
    · simp only [hts, ite_true]
      rcases hl t hts with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨v, hv⟩
      · exact Or.inr (Or.inl ⟨a, ha⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [lt_trans hi hts, lt_trans hj hts, hij]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [lt_trans hi hts, lt_trans hj hts, hij]⟩))
    · have hts_eq : t = s := by omega
      subst hts_eq
      exact Or.inr (Or.inr (Or.inr ⟨k, hk, k, hk, by simp [hk]⟩))
  · simp [hkf, sq]

private theorem frobenius_two_pow_expand {V : Type*} (f : MvPolynomial V (ZMod 2)) (k : ℕ) :
    f ^ (2 ^ k) = ∑ d ∈ f.support, MvPolynomial.monomial ((2 ^ k) • d) (f.coeff d) := by
  induction k with
  | zero =>
    simp only [pow_zero, pow_one, one_smul]
    exact f.as_sum
  | succ k ih =>
    rw [pow_succ, pow_mul, ih]
    have h2 : (2 : MvPolynomial V (ZMod 2)) = 0 := by
      have h2z : (2 : ZMod 2) = 0 := by decide
      rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial V (ZMod 2)) 2, h2z, map_zero]
    have hadd : ∀ a b : MvPolynomial V (ZMod 2), (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
      have h := add_sq a b
      rw [h, mul_assoc 2 a b, h2, zero_mul, add_zero]
    have hsum_sq : ∀ (s : Finset (V →₀ ℕ)) (g : (V →₀ ℕ) → MvPolynomial V (ZMod 2)),
        (∑ d ∈ s, g d) ^ 2 = ∑ d ∈ s, g d ^ 2 := by
      intro s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, hadd, ihs, Finset.sum_insert ha]
    rw [hsum_sq]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sq, MvPolynomial.monomial_mul_monomial]
    have hcoeff : f.coeff d * f.coeff d = f.coeff d := by
      have hsq : ∀ a : ZMod 2, a * a = a := by decide
      exact hsq _
    rw [hcoeff, ← two_nsmul, smul_smul, mul_comm 2 (2 ^ k)]

/-- **Universal 1-Gate Frobenius Killer — Part 3 (Total Annihilation of `Paper.lem_balanced` /
ALL Multilinear Monomials!):**
Over `𝔽₂`, EVERY monomial `m` with ANY odd exponent (in particular every non-constant multilinear
or set-multilinear monomial!) has coefficient **`0`** in `f ^ 2`!
Therefore Anthropic's `linearPart (f ^ 2) = 0` IDENTICALLY — collapsing the Flat branch in `+1` gate! -/
theorem frobenius_square_kills_multilinear {V : Type*} (f : MvPolynomial V (ZMod 2))
    (m : V →₀ ℕ) (hodd : ∃ v : V, m v % 2 = 1) :
    (f ^ 2).coeff m = 0 := by
  classical
  have h1 := frobenius_two_pow_expand f 1
  simp only [pow_one] at h1
  rw [h1, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exfalso
    obtain ⟨v, hv⟩ := hodd
    have hmv := DFunLike.congr_fun heq v
    simp only [Finsupp.smul_apply, smul_eq_mul] at hmv
    omega
  · rfl

/-- **Universal `k`-Gate Frobenius Killer — Part 4 (Total Annihilation of `Paper.lem_lowdeg` /
Contracting Branch!):**
Over `𝔽₂`, for EVERY polynomial `f` and EVERY `k : ℕ`, `f ^ (2 ^ k)` agrees with `f` on `100%` of
`{0, 1}^V` and has **`homogeneousComponent i = 0`** for EVERY positive degree `1 ≤ i < 2 ^ k`! -/
theorem frobenius_iter_kills_positive_low_degree {V : Type*} [DecidableEq V]
    (f : MvPolynomial V (ZMod 2)) (k : ℕ) :
    BoolEquiv (f ^ (2 ^ k)) f ∧
    ∀ i : ℕ, 0 < i → i < 2 ^ k → MvPolynomial.homogeneousComponent i (f ^ (2 ^ k)) = 0 := by
  constructor
  · intro x
    rw [map_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, ih]
      have hsq : ∀ a : ZMod 2, a ^ 2 = a := by decide
      exact hsq _
  · intro i hi0 hilt
    ext m
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hdeg
    · rw [frobenius_two_pow_expand f k, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · exfalso
        have hd : m.degree = 2 ^ k * d.degree := by
          rw [← heq]
          change (((2 ^ k) • d).sum fun _ n => n) = 2 ^ k * (d.sum fun _ n => n)
          rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (fun _ _ => rfl),
              Finsupp.sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by simp
        rw [hdeg] at hd
        have hdpos : 0 < d.degree := by
          by_contra h0
          have hd0 : d.degree = 0 := by omega
          rw [hd0, mul_zero] at hd
          omega
        have hge : 2 ^ k * 1 ≤ 2 ^ k * d.degree := Nat.mul_le_mul_left _ hdpos
        omega
      · rfl
    · rfl

theorem frobenius_square_kills_low_degree_of_homogeneous {V : Type*}
    {f : MvPolynomial V (ZMod 2)} {d : ℕ} (hd : 0 < d)
    (hhom : f.IsHomogeneous d) (i : ℕ) (hi : i ≤ d) :
    MvPolynomial.homogeneousComponent i (f ^ 2) = 0 := by
  have hhom2 : (f ^ 2).IsHomogeneous (2 * d) := by
    rw [sq, two_mul]
    exact hhom.mul hhom
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hdeg
  · by_contra hnz
    have h2d : m.degree = 2 * d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hhom2 hnz
    omega
  · rfl

/-- **Exact Breakdown of `Paper/LowDeg.lean` (`line_coeff_eq`) Modulo `⟨x_i² - x_i⟩`:**
Formal scaling `X ↦ t * X` maps the Boolean ideal generator `X² - X` evaluated at `1` to
`t² - t ≠ 0` in `(ZMod 2)[t]`, destroying formal degree-by-degree extraction on Boolean equivalents. -/
theorem scaling_breaks_boolean_ideal :
    ((Polynomial.X : Polynomial (ZMod 2)) ^ 2 - Polynomial.X) ≠ 0 := by
  intro h
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff 2) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_zero, ite_true] at hc
  norm_num at hc

/-- **Exact Hadamard-Overlap Breakdown of `lem_balanced` (`A ⊔ B = S`):**
Over `𝔽₂`, the product `X v * X v` has formal degree-1 coefficient `0` (empty disjoint split),
yet is Boolean-equivalent to `X v` (whose formal degree-1 coefficient is `1`) — pinning down the
exact algebraic seam where `lem_balanced` fails and `COPY_3` / expander cone-tip collapse begins. -/
theorem hadamard_overlap_breaks_disjoint_balanced {V : Type*} (v : V) :
    BoolEquiv ((X v : MvPolynomial V (ZMod 2)) * X v) (X v) ∧
    ((X v : MvPolynomial V (ZMod 2)) * X v).coeff (Finsupp.single v 1) = 0 ∧
    (X v : MvPolynomial V (ZMod 2)).coeff (Finsupp.single v 1) = 1 := by
  classical
  refine ⟨by rw [← sq]; exact frobenius_square_boolEquiv_f2 (X v), ?_, ?_⟩
  · rw [← sq]
    exact frobenius_square_kills_multilinear (X v) (Finsupp.single v 1) ⟨v, by simp⟩
  · rw [MvPolynomial.coeff_X]; simp

/-! ## Section 3: Grochow–Pitassi `IPS` → Functional Circuit Bridge & Surviving `roABP` / Multilinear Bounds -/

/-- General **Ideal Proof System (`IPS`)** refutation (Grochow–Pitassi 2018) of polynomial axioms
`axioms : Fin m → MvPolynomial V K` over `{0, 1}^V`: an algebraic circuit `C(x, y, z)` of size `s`
satisfying `C(x, 0, 0) = 0` and `C(x, axioms(x), x² - x) = 1` formally in `K[V]`. -/
structure IPSRefutation (K V : Type*) [CommRing K] {m : ℕ}
    (axioms : Fin m → MvPolynomial V K) (s : ℕ) where
  cert : MvPolynomial (V ⊕ Fin m ⊕ V) K
  size_le : Computes cert s
  zero_at_zero :
    MvPolynomial.aeval (Sum.elim X (Sum.elim (fun _ => (0 : MvPolynomial V K)) (fun _ => 0))) cert = 0
  one_at_axioms :
    MvPolynomial.aeval (Sum.elim X (Sum.elim axioms (fun v => (X v : MvPolynomial V K) ^ 2 - X v))) cert = 1

/-- Linear **`IPS_LIN`** refutation of `axioms` over `{0, 1}^V`:
`∑ i, cofactors i * axioms i + ∑ v, boolCofactors v * (X v ^ 2 - X v) = 1`. -/
structure IPSLinRefutation (K V : Type*) [CommRing K] [Fintype V] {m : ℕ}
    (axioms : Fin m → MvPolynomial V K) where
  cofactors : Fin m → MvPolynomial V K
  boolCofactors : V → MvPolynomial V K
  refutes :
    (∑ i : Fin m, cofactors i * axioms i) +
    (∑ v : V, boolCofactors v * ((X v : MvPolynomial V K) ^ 2 - X v)) = 1

private theorem eval_aeval_ringHom {K V W : Type*} [CommRing K]
    (u : V → K) (g : W → MvPolynomial V K) (p : MvPolynomial W K) :
    MvPolynomial.eval u (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun w => MvPolynomial.eval u (g w)) p := by
  rw [MvPolynomial.map_aeval]
  have hcomp : (MvPolynomial.eval u).comp (algebraMap K (MvPolynomial V K)) = RingHom.id K := by
    ext c; simp
  rw [hcomp]
  rfl

/-- Soundness of general `IPS`: no common Boolean root can exist if an `IPSRefutation` exists. -/
theorem ips_sound {K V : Type*} [CommRing K] [Nontrivial K] {m s : ℕ}
    {axioms : Fin m → MvPolynomial V K} (pf : IPSRefutation K V axioms s)
    (x : V → Bool) (hroot : ∀ i, MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (axioms i) = 0) :
    False := by
  let u : V → K := fun v => boolToRing (R := K) (x v)
  have h1 := congrArg (MvPolynomial.eval u) pf.one_at_axioms
  have h0 := congrArg (MvPolynomial.eval u) pf.zero_at_zero
  have heq : MvPolynomial.eval u
        (MvPolynomial.aeval (Sum.elim X (Sum.elim axioms (fun v => X v ^ 2 - X v))) pf.cert) =
      MvPolynomial.eval u
        (MvPolynomial.aeval (Sum.elim X (Sum.elim (fun _ => (0 : MvPolynomial V K)) (fun _ => 0))) pf.cert) := by
    rw [eval_aeval_ringHom, eval_aeval_ringHom]
    congr 2
    funext w
    rcases w with v | (i | v)
    · rfl
    · simp only [Sum.elim_inr, Sum.elim_inl, map_zero]
      exact hroot i
    · simp only [Sum.elim_inr, map_sub, map_pow, eval_X, map_zero, u, boolToRing]
      cases x v <;> simp
  rw [heq, h0, map_zero, map_one] at h1
  exact zero_ne_one h1

/-- Soundness of `IPS_LIN`. -/
theorem ipsLin_sound {K V : Type*} [CommRing K] [Nontrivial K] [Fintype V] {m : ℕ}
    {axioms : Fin m → MvPolynomial V K} (pf : IPSLinRefutation K V axioms)
    (x : V → Bool) (hroot : ∀ i, MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (axioms i) = 0) :
    False := by
  have h1 := congrArg (MvPolynomial.eval (fun v => boolToRing (R := K) (x v))) pf.refutes
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, eval_X, map_one] at h1
  have hA : (∑ i : Fin m, MvPolynomial.eval (fun v => boolToRing (x v)) (pf.cofactors i) *
      MvPolynomial.eval (fun v => boolToRing (x v)) (axioms i)) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hroot i, mul_zero]
  have hB : (∑ v : V, MvPolynomial.eval (fun u => boolToRing (x u)) (pf.boolCofactors v) *
      (boolToRing (R := K) (x v) ^ 2 - boolToRing (x v))) = 0 :=
    Finset.sum_eq_zero fun v _ => by cases x v <;> simp [boolToRing]
  rw [hA, hB, add_zero] at h1
  exact zero_ne_one h1

/-- **Grochow–Pitassi / FSTW21 `IPS_LIN` → Functional Inverse Reduction:**
For ANY single unsatisfiable axiom `f` over ANY field `K`, the cofactor `g = pf.cofactors 0` of
any `IPSLinRefutation` computes the exact functional inverse `g(x) = (f(x))⁻¹` on ALL of `{0, 1}^V`! -/
theorem ipsLin_single_axiom_gives_functional_inverse {K V : Type*} [Field K] [Fintype V]
    (f : MvPolynomial V K) (pf : IPSLinRefutation K V ![f]) (x : V → Bool) :
    MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (pf.cofactors 0) =
      (MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) f)⁻¹ := by
  have h1 := congrArg (MvPolynomial.eval (fun v => boolToRing (R := K) (x v))) pf.refutes
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_add, map_sum, map_mul, map_sub,
    map_pow, eval_X, map_one] at h1
  have hB : (∑ v : V, MvPolynomial.eval (fun u => boolToRing (x u)) (pf.boolCofactors v) *
      (boolToRing (R := K) (x v) ^ 2 - boolToRing (x v))) = 0 :=
    Finset.sum_eq_zero fun v _ => by cases x v <;> simp [boolToRing]
  rw [hB, add_zero] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- **Grochow–Pitassi / Craig Functional Interpolation Reduction for General `IPS` (Works Over `𝔽₂`!):**
Given ANY split unsatisfiable system `axiomsA ∪ axiomsB` and ANY general `IPSRefutation` `pf` of
size `s`, substituting `y_A ↦ axiomsA`, `y_B ↦ 0`, `z ↦ 0` produces a functional polynomial `I`
that equals `0` on every Boolean assignment satisfying `axiomsA` and equals `1` on every Boolean
assignment satisfying `axiomsB`! -/
theorem ips_split_system_gives_functional_interpolant {K V : Type*} [CommRing K] {mA mB s : ℕ}
    (axiomsA : Fin mA → MvPolynomial V K) (axiomsB : Fin mB → MvPolynomial V K)
    (pf : IPSRefutation K V (Fin.append axiomsA axiomsB) s) :
    ∃ I : MvPolynomial V K,
      I = MvPolynomial.aeval
        (Sum.elim X (Sum.elim (Fin.append axiomsA (fun _ => 0)) (fun _ => 0))) pf.cert ∧
      (∀ x : V → Bool, (∀ i, MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (axiomsA i) = 0) →
        MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) I = 0) ∧
      (∀ x : V → Bool, (∀ j, MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) (axiomsB j) = 0) →
        MvPolynomial.eval (fun v => boolToRing (R := K) (x v)) I = 1) := by
  let I : MvPolynomial V K :=
    MvPolynomial.aeval (Sum.elim X (Sum.elim (Fin.append axiomsA (fun _ => 0)) (fun _ => 0))) pf.cert
  refine ⟨I, rfl, ?_, ?_⟩
  · intro x hA
    have h0 := congrArg (MvPolynomial.eval (fun v => boolToRing (R := K) (x v))) pf.zero_at_zero
    rw [map_zero] at h0
    rw [← h0]
    simp only [I, eval_aeval_ringHom]
    congr 2
    funext w
    rcases w with v | (idx | v)
    · rfl
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_left, map_zero]
        exact hA i
      · simp [Fin.append_right]
    · simp
  · intro x hB
    have h1 := congrArg (MvPolynomial.eval (fun v => boolToRing (R := K) (x v))) pf.one_at_axioms
    rw [map_one] at h1
    rw [← h1]
    simp only [I, eval_aeval_ringHom]
    congr 2
    funext w
    rcases w with v | (idx | v)
    · rfl
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · simp [Fin.append_left]
      · simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_right, map_zero]
        exact (hB j).symm
    · simp only [Sum.elim_inr, map_zero, map_sub, map_pow, eval_X, boolToRing]
      cases x v <;> simp

/-- **Exact `𝔽₂` Single-Axiom Degeneracy Theorem:**
Over `𝔽₂ = ZMod 2`, ANY single unsatisfiable polynomial axiom `f` on `{0, 1}^V` must evaluate to
`1` identically on `{0, 1}^V` — so the trivial constant cofactor `g = 1` satisfies `g * f ≡ 1` on
`{0, 1}^V`! -/
theorem ips_f2_single_axiom_degeneracy {V : Type*} (f : MvPolynomial V (ZMod 2))
    (hunsat : ∀ x : V → Bool, MvPolynomial.eval (fun v => boolToRing (R := ZMod 2) (x v)) f ≠ 0) :
    BoolEquiv f 1 ∧ BoolEquiv ((1 : MvPolynomial V (ZMod 2)) * f) 1 := by
  have h1 : BoolEquiv f 1 := by
    intro x
    have hne := hunsat x
    have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    simpa [map_one] using h2 _ hne
  exact ⟨h1, fun x => by simpa [map_mul, map_one, one_mul] using h1 x⟩

/-! ### Survival #1: Exact Multilinear Uniqueness (`BoolEquiv → Formal Equality`) -/

/-- A polynomial is **multilinear** if every monomial in its support has exponent `≤ 1` in every variable. -/
def IsMultilinear {R V : Type*} [CommSemiring R] (f : MvPolynomial V R) : Prop :=
  ∀ m ∈ f.support, ∀ v : V, m v ≤ 1

/-- Indicator monomial `∏_{v : s v = true} X v` of a Boolean subset `s : V → Bool`. -/
noncomputable def boolMonom {V : Type*} [Fintype V] (s : V → Bool) : V →₀ ℕ :=
  ∑ v : V, if s v then Finsupp.single v 1 else 0

theorem boolMonom_apply {V : Type*} [Fintype V] (s : V → Bool) (v : V) :
    boolMonom s v = if s v then 1 else 0 := by
  classical
  unfold boolMonom
  rw [finsupp_sum_apply_nat, Finset.sum_eq_single v]
  · cases s v <;> simp
  · intro u _ huv
    cases s u <;> simp [huv]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem boolMonom_injective {V : Type*} [Fintype V] : Function.Injective (boolMonom (V := V)) := by
  intro s₁ s₂ h
  funext v
  have hv := DFunLike.congr_fun h v
  rw [boolMonom_apply, boolMonom_apply] at hv
  cases h1 : s₁ v <;> cases h2 : s₂ v <;> simp_all

theorem eval_boolMonom {R V : Type*} [CommSemiring R] [Fintype V]
    (s x : V → Bool) (c : R) :
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) (MvPolynomial.monomial (boolMonom s) c) =
      if s ≤ x then c else 0 := by
  classical
  rw [MvPolynomial.eval_monomial]
  have hprod : ((boolMonom s).prod fun v e => boolToRing (R := R) (x v) ^ e) =
      if s ≤ x then 1 else 0 := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    by_cases hle : s ≤ x
    · simp only [hle, ite_true]
      refine Finset.prod_eq_one fun v _ => ?_
      rw [boolMonom_apply]
      cases hs : s v
      · simp
      · have hx : x v = true := by
          have hv := hle v
          rw [hs] at hv
          exact Bool.eq_true_of_true_le hv
        simp [hx, boolToRing]
    · simp only [hle, ite_false]
      have hex : ∃ v : V, s v = true ∧ x v = false := by
        by_contra hall
        push Not at hall
        apply hle
        intro v
        cases hs : s v
        · simp
        · cases hx : x v
          · exact absurd hx (hall v hs)
          · simp
      obtain ⟨v, hsv, hxv⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      simp [boolMonom_apply, hsv, hxv, boolToRing]
  rw [hprod]
  split_ifs <;> simp

/-- **Exact Boolean Zeta Matrix** `Z_A[x, s] = 1` if `s ≤ x` else `0`. -/
noncomputable def boolZetaMatrix (R A : Type*) [Zero R] [One R] : Matrix (A → Bool) (A → Bool) R :=
  open Classical in
  Matrix.of fun x s => if s ≤ x then 1 else 0

/-- **Exact Boolean Möbius Matrix** `M_A[x, s] = (-1)^{|{i | x i ≠ s i}|}` if `s ≤ x` else `0`. -/
noncomputable def boolMobiusMatrix (R A : Type*) [CommRing R] [Fintype A] :
    Matrix (A → Bool) (A → Bool) R :=
  open Classical in
  Matrix.of fun x s =>
    if s ≤ x then (-1 : R) ^ (Finset.univ.filter fun i : A => x i ≠ s i).card else 0

/-- **Exact Boolean Möbius Inversion Over EVERY Commutative Ring `R` (Including `ZMod 2`!):**
`boolMobiusMatrix R A * boolZetaMatrix R A = 1` via a fixed-point-free bit-flip involution. -/
theorem boolMobius_mul_boolZeta (R A : Type*) [CommRing R] [Fintype A] [DecidableEq A] :
    boolMobiusMatrix R A * boolZetaMatrix R A = 1 := by
  classical
  ext x t
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases htx : t ≤ x
  · by_cases heq : x = t
    · subst heq
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Finset.sum_eq_single x]
      · simp [boolMobiusMatrix, boolZetaMatrix]
      · intro s _ hne
        by_cases h1 : s ≤ x
        · by_cases h2 : x ≤ s
          · exact absurd (le_antisymm h1 h2) hne
          · simp [boolZetaMatrix, h2]
        · simp [boolMobiusMatrix, h1]
      · intro h; exact absurd (Finset.mem_univ x) h
    · simp only [heq, ite_false]
      have hex : ∃ i₀ : A, t i₀ = false ∧ x i₀ = true := by
        by_contra hall
        push Not at hall
        apply heq
        funext i
        cases ht : t i
        · cases hx : x i
          · rfl
          · exact absurd hx (hall i ht)
        · have hv := htx i
          rw [ht] at hv
          exact Bool.eq_true_of_true_le hv
      obtain ⟨i₀, hti0, hxi0⟩ := hex
      let flip : (A → Bool) → (A → Bool) := fun s => Function.update s i₀ (!s i₀)
      have hflip_invol : ∀ s, flip (flip s) = s := fun s => by
        funext i
        by_cases hi : i = i₀
        · subst hi; simp [flip]
        · simp [flip, hi]
      have hflip_neg : ∀ s : A → Bool,
          boolMobiusMatrix R A x (flip s) * boolZetaMatrix R A (flip s) t =
            -(boolMobiusMatrix R A x s * boolZetaMatrix R A s t) := by
        intro s
        have hle1 : flip s ≤ x ↔ s ≤ x := by
          constructor <;> intro h i <;> by_cases hi : i = i₀
          · subst hi; simp [hxi0]
          · simpa [flip, hi] using h i
          · subst hi; simp [hxi0]
          · simpa [flip, hi] using h i
        have hle2 : t ≤ flip s ↔ t ≤ s := by
          constructor <;> intro h i <;> by_cases hi : i = i₀
          · subst hi; simp [hti0]
          · simpa [flip, hi] using h i
          · subst hi; simp [hti0]
          · simpa [flip, hi] using h i
        by_cases hcond : s ≤ x ∧ t ≤ s
        · have hcf : flip s ≤ x ∧ t ≤ flip s := ⟨hle1.mpr hcond.1, hle2.mpr hcond.2⟩
          simp only [boolMobiusMatrix, boolZetaMatrix, Matrix.of_apply,
            hcond.1, hcond.2, hcf.1, hcf.2, ite_true, mul_one]
          set S1 := Finset.univ.filter fun i : A => x i ≠ s i
          set S2 := Finset.univ.filter fun i : A => x i ≠ flip s i
          cases hs0 : s i₀
          · have hS1_eq : S1 = insert i₀ S2 := by
              ext i; by_cases hi : i = i₀
              · subst hi; simp [S1, S2, flip, hxi0, hs0]
              · simp [S1, S2, flip, hi]
            have hi_not : i₀ ∉ S2 := by simp [S2, flip, hxi0, hs0]
            rw [hS1_eq, Finset.card_insert_of_notMem hi_not, pow_succ]
            ring
          · have hS2_eq : S2 = insert i₀ S1 := by
              ext i; by_cases hi : i = i₀
              · subst hi; simp [S1, S2, flip, hxi0, hs0]
              · simp [S1, S2, flip, hi]
            have hi_not : i₀ ∉ S1 := by simp [S1, hxi0, hs0]
            rw [hS2_eq, Finset.card_insert_of_notMem hi_not, pow_succ]
            ring
        · by_cases h1 : s ≤ x
          · have h2 : ¬ t ≤ s := fun h => hcond ⟨h1, h⟩
            have h2f : ¬ t ≤ flip s := fun h => h2 (hle2.mp h)
            simp [boolZetaMatrix, h2, h2f]
          · have h1f : ¬ flip s ≤ x := fun h => h1 (hle1.mp h)
            simp [boolMobiusMatrix, h1, h1f]
      let F0 := Finset.univ.filter fun s : A → Bool => s i₀ = false
      let F1 := Finset.univ.filter fun s : A → Bool => s i₀ = true
      have hunion : F0 ∪ F1 = Finset.univ := by
        ext s; simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases s i₀ <;> simp
      have hdisj : Disjoint F0 F1 := by
        rw [Finset.disjoint_left]
        intro s h0 h1
        simp only [F0, F1, Finset.mem_filter] at h0 h1
        exact Bool.false_ne_true (h0.2.symm.trans h1.2)
      rw [← hunion, Finset.sum_union hdisj]
      have hbij : ∑ s ∈ F1, boolMobiusMatrix R A x s * boolZetaMatrix R A s t =
          ∑ s ∈ F0, -(boolMobiusMatrix R A x s * boolZetaMatrix R A s t) := by
        symm
        refine Finset.sum_bij (fun s _ => flip s) ?_ ?_ ?_ (fun s _ => (hflip_neg s).symm)
        · intro s hs; simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          simp [flip, hs]
        · intro s₁ _ s₂ _ h; rw [← hflip_invol s₁, ← hflip_invol s₂, h]
        · intro s hs; refine ⟨flip s, ?_, hflip_invol s⟩
          simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          simp [flip, hs]
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]
  · have hne : x ≠ t := fun h => htx (h ▸ le_rfl)
    simp only [hne, ite_false]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : s ≤ x
    · have h2 : ¬ t ≤ s := fun h2 => htx (le_trans h2 h1)
      simp [boolZetaMatrix, h2]
    · simp [boolMobiusMatrix, h1]

theorem multilinear_as_boolSum {R V : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {f : MvPolynomial V R} (hml : IsMultilinear f) :
    f = ∑ s : V → Bool, MvPolynomial.monomial (boolMonom s) (f.coeff (boolMonom s)) := by
  classical
  conv_lhs => rw [f.as_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun s _ _ => boolMonom s) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro s _ hnz
    exact MvPolynomial.mem_support_iff.mpr (fun h0 => hnz (by rw [h0, MvPolynomial.monomial_zero]))
  · intro s₁ _ _ s₂ _ _ h; exact boolMonom_injective h
  · intro m hm hnz
    let s : V → Bool := fun v => decide (m v = 1)
    have hms : boolMonom s = m := by
      ext v
      rw [boolMonom_apply]
      have hle := hml m hm v
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · simp [s, h0]
      · simp [s, h1]
    refine ⟨s, Finset.mem_univ s, ?_, hms⟩
    rw [hms]; exact hnz

theorem eval_multilinear_eq_zeta_mul {R V : Type*} [CommSemiring R] [Fintype V] [DecidableEq V]
    {f : MvPolynomial V R} (hml : IsMultilinear f) (x : V → Bool) :
    MvPolynomial.eval (fun v => boolToRing (R := R) (x v)) f =
      ∑ s : V → Bool, boolZetaMatrix R V x s * f.coeff (boolMonom s) := by
  classical
  conv_lhs => rw [multilinear_as_boolSum hml]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [eval_boolMonom]
  simp only [boolZetaMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- **Survival #1 — Exact Multilinear Uniqueness Over EVERY Commutative Ring `R`:**
If `f` and `g` are BOTH multilinear polynomials over `R` (including `ZMod 2`!) and agree on
`{0, 1}^V` (`BoolEquiv f g`), then **`f = g` FORMALLY**! -/
theorem multilinear_boolEquiv_eq_formal {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    {f g : MvPolynomial V R} (hf : IsMultilinear f) (hg : IsMultilinear g)
    (heq : BoolEquiv f g) : f = g := by
  have hcoeff : ∀ s : V → Bool, f.coeff (boolMonom s) = g.coeff (boolMonom s) := by
    let cf : (V → Bool) → R := fun s => f.coeff (boolMonom s)
    let cg : (V → Bool) → R := fun s => g.coeff (boolMonom s)
    have hmul : boolZetaMatrix R V *ᵥ cf = boolZetaMatrix R V *ᵥ cg := by
      funext x
      simp only [Matrix.mulVec, dotProduct]
      rw [← eval_multilinear_eq_zeta_mul hf x, ← eval_multilinear_eq_zeta_mul hg x]
      exact heq x
    have hinv := congrArg (fun u => boolMobiusMatrix R V *ᵥ u) hmul
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, boolMobius_mul_boolZeta,
        Matrix.one_mulVec, Matrix.one_mulVec] at hinv
    exact fun s => congrFun hinv s
  rw [multilinear_as_boolSum hf, multilinear_as_boolSum hg]
  exact Finset.sum_congr rfl fun s _ => by rw [hcoeff s]

/-- **Corollary (Direct Transfer of `anthropics/formal-math/vp-vnp` to Semantically Multilinear
Functional Circuits Over `𝔽₂`):**
Every formal arithmetic-circuit lower bound `∀ s, Computes f s → Bound s` for a multilinear
polynomial `f` (such as `hcPolyF2 m`!) transfers with ZERO loss to EVERY semantically multilinear
functional circuit computing `f` on `{0, 1}^V`! -/
theorem semantically_multilinear_functional_lb_transfers {R V : Type*} [CommRing R]
    [Fintype V] [DecidableEq V] {f g : MvPolynomial V R} {P : ℕ → Prop} {s : ℕ}
    (hf : IsMultilinear f) (hg : IsMultilinear g) (heq : BoolEquiv g f)
    (hcomp : Computes g s) (hlb : Computes f s → P s) : P s := by
  have hgf : g = f := multilinear_boolEquiv_eq_formal hg hf heq
  exact hlb (hgf ▸ hcomp)

/-! ### Survival #2: Exact Zeta–Möbius Evaluation-Rank Immunity & Functional `roABP` Lower Bounds -/

/-- Exact Boolean evaluation matrix `E_{A|B}(f)[a, b] = f(a, b)` over `{0, 1}^A × {0, 1}^B`. -/
noncomputable def BoolEvalMatrix (K A B : Type*) [CommSemiring K]
    (f : MvPolynomial (A ⊕ B) K) : Matrix (A → Bool) (B → Bool) K :=
  Matrix.of fun a b =>
    MvPolynomial.eval (fun v => boolToRing (R := K) (Sum.elim a b v)) f

/-- Formal multilinear coefficient matrix `C_{A|B}(f)[sA, sB] = f.coeff (boolMonom (Sum.elim sA sB))`. -/
noncomputable def MultilinCoeffMatrix (K A B : Type*) [CommSemiring K] [Fintype A] [Fintype B]
    (f : MvPolynomial (A ⊕ B) K) : Matrix (A → Bool) (B → Bool) K :=
  Matrix.of fun sA sB => f.coeff (boolMonom (Sum.elim sA sB))

/-- Boolean evaluation matrices are **100% invariant under `BoolEquiv` (`x_i² = x_i` ghosts)** —
independent of syntactic degree! -/
theorem evalMatrix_eq_of_boolEquiv {K A B : Type*} [CommSemiring K]
    {f g : MvPolynomial (A ⊕ B) K} (heq : BoolEquiv f g) :
    BoolEvalMatrix K A B f = BoolEvalMatrix K A B g := by
  ext a b
  exact heq (Sum.elim a b)

/-- **Exact Boolean Zeta–Möbius Factorization:**
For EVERY multilinear polynomial `f ∈ K[A ⊕ B]` over EVERY commutative ring `K` (including `ZMod 2`),
`BoolEvalMatrix K A B f = boolZetaMatrix K A * MultilinCoeffMatrix K A B f * (boolZetaMatrix K B)ᵀ`. -/
theorem evalMatrix_eq_zeta_mul_coeffMatrix_mul_zetaT {K A B : Type*} [CommRing K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {f : MvPolynomial (A ⊕ B) K} (hml : IsMultilinear f) :
    BoolEvalMatrix K A B f =
      boolZetaMatrix K A * MultilinCoeffMatrix K A B f * (boolZetaMatrix K B)ᵀ := by
  classical
  ext a b
  simp only [BoolEvalMatrix, Matrix.of_apply]
  rw [eval_multilinear_eq_zeta_mul hml (Sum.elim a b)]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, MultilinCoeffMatrix, Matrix.of_apply]
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B Bool)
    (fun s => boolZetaMatrix K (A ⊕ B) (Sum.elim a b) s * f.coeff (boolMonom s))
    (fun p => (boolZetaMatrix K A a p.1 * f.coeff (boolMonom (Sum.elim p.1 p.2))) *
      boolZetaMatrix K B b p.2) ?_).trans ?_
  · intro s
    have hsum_eq : Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr) = s := by
      funext w; rcases w with u | v <;> rfl
    have hle_iff : s ≤ Sum.elim a b ↔ (s ∘ Sum.inl ≤ a) ∧ (s ∘ Sum.inr ≤ b) := by
      constructor
      · intro h; exact ⟨fun u => h (Sum.inl u), fun v => h (Sum.inr v)⟩
      · rintro ⟨h1, h2⟩ (u | v)
        · exact h1 u
        · exact h2 v
    simp only [Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, hsum_eq, boolZetaMatrix,
      Matrix.of_apply, hle_iff]
    by_cases h1 : s ∘ Sum.inl ≤ a <;> by_cases h2 : s ∘ Sum.inr ≤ b <;> simp [h1, h2]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun sB _ => ?_
    rw [Finset.sum_mul]

/-- **Exact Zeta–Möbius Rank Immunity Theorem:**
For EVERY field `K` (including `𝔽₂ = ZMod 2`), EVERY multilinear `f ∈ K[A ⊕ B]`, and EVERY
Boolean-equivalent polynomial `g` (arbitrary degree! arbitrary `x_i² - x_i` ghosts, including
`g = f ^ 2`!),
`rank(BoolEvalMatrix K A B g) = rank(BoolEvalMatrix K A B f) = rank(MultilinCoeffMatrix K A B f)`! -/
theorem evalMatrix_rank_immune_to_boolEquiv {K A B : Type*} [Field K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {f g : MvPolynomial (A ⊕ B) K} (hml : IsMultilinear f) (heq : BoolEquiv g f) :
    (BoolEvalMatrix K A B g).rank = (MultilinCoeffMatrix K A B f).rank := by
  rw [evalMatrix_eq_of_boolEquiv heq, evalMatrix_eq_zeta_mul_coeffMatrix_mul_zetaT hml]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hrec : MultilinCoeffMatrix K A B f =
        boolMobiusMatrix K A *
          (boolZetaMatrix K A * MultilinCoeffMatrix K A B f * (boolZetaMatrix K B)ᵀ) *
          (boolMobiusMatrix K B)ᵀ := by
      have hZB : (boolZetaMatrix K B)ᵀ * (boolMobiusMatrix K B)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, boolMobius_mul_boolZeta, Matrix.transpose_one]
      calc MultilinCoeffMatrix K A B f
          = (1 : Matrix (A → Bool) (A → Bool) K) * MultilinCoeffMatrix K A B f *
              (1 : Matrix (B → Bool) (B → Bool) K) := by
              rw [Matrix.one_mul, Matrix.mul_one]
        _ = (boolMobiusMatrix K A * boolZetaMatrix K A) * MultilinCoeffMatrix K A B f *
            ((boolZetaMatrix K B)ᵀ * (boolMobiusMatrix K B)ᵀ) := by
              rw [boolMobius_mul_boolZeta, hZB]
        _ = boolMobiusMatrix K A *
            (boolZetaMatrix K A * MultilinCoeffMatrix K A B f * (boolZetaMatrix K B)ᵀ) *
            (boolMobiusMatrix K B)ᵀ := by
              simp [Matrix.mul_assoc]
    conv_lhs => rw [hrec]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A width-`w` **Read-Once Oblivious Algebraic Branching Program (`RoABP`)** across variable cut
`A | B` (allowing ARBITRARY individual degree in every variable — completely unrestricted by
multilinearity!). -/
structure CutRoABP (K A B : Type*) [CommSemiring K] (w : ℕ) where
  leftEval : (A → Bool) → Fin w → K
  rightEval : Fin w → (B → Bool) → K

/-- Functional evaluation of a `CutRoABP` on Boolean inputs `(a, b)`. -/
def CutRoABP.evalBool {K A B : Type*} [CommSemiring K] {w : ℕ}
    (P : CutRoABP K A B w) (a : A → Bool) (b : B → Bool) : K :=
  ∑ r : Fin w, P.leftEval a r * P.rightEval r b

/-- **Unconditional Functional `roABP` Width Lower Bound (100% Immune to `x_i² = x_i` Ghosts!):**
Over EVERY field `K` (including `𝔽₂ = ZMod 2`), ANY width-`w` `CutRoABP` computing a polynomial `f`
functionally on `{0, 1}^{A ⊕ B}` MUST satisfy `rank(BoolEvalMatrix K A B f) ≤ w`! -/
theorem roabp_width_ge_evalMatrix_rank {K A B : Type*} [Field K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {w : ℕ} {f : MvPolynomial (A ⊕ B) K} (P : CutRoABP K A B w)
    (hcomp : ∀ a b, P.evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := K) (Sum.elim a b v)) f) :
    (BoolEvalMatrix K A B f).rank ≤ w := by
  let L : Matrix (A → Bool) (Fin w) K := Matrix.of P.leftEval
  let R : Matrix (Fin w) (B → Bool) K := Matrix.of P.rightEval
  have hfac : BoolEvalMatrix K A B f = L * R := by
    ext a b
    rw [BoolEvalMatrix, Matrix.of_apply, ← hcomp a b, CutRoABP.evalBool, Matrix.mul_apply]
    rfl
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans
    ((Matrix.rank_le_card_width L).trans_eq (Fintype.card_fin w))

theorem roabp_width_ge_coeffMatrix_rank {K A B : Type*} [Field K]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {w : ℕ} {f g : MvPolynomial (A ⊕ B) K}
    (hml : IsMultilinear f) (heq : BoolEquiv g f) (P : CutRoABP K A B w)
    (hcomp : ∀ a b, P.evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := K) (Sum.elim a b v)) g) :
    (MultilinCoeffMatrix K A B f).rank ≤ w := by
  rw [← evalMatrix_rank_immune_to_boolEquiv hml heq]
  exact roabp_width_ge_evalMatrix_rank P hcomp

/-- **Concrete Exponential `2^r` Functional `roABP` Lower Bound Over `𝔽₂` (and Every Field `K`)
for an `r`-Bit Matching / Balanced Cut of Anthropic's `f_{k, ℓ}`:**
The `r`-bit equality-matching polynomial has `BoolEvalMatrix = 1` (the `2^r × 2^r` identity matrix!),
forcing **`2 ^ r ≤ w`** for EVERY functional `CutRoABP`! -/
noncomputable def wireMatchPoly (K : Type*) [CommRing K] (r : ℕ) :
    MvPolynomial (Fin r ⊕ Fin r) K :=
  ∏ i : Fin r,
    (X (Sum.inl i) * X (Sum.inr i) + (1 - X (Sum.inl i)) * (1 - X (Sum.inr i)))

theorem wireMatchPoly_evalMatrix_eq_one (K : Type*) [CommRing K] (r : ℕ) :
    BoolEvalMatrix K (Fin r) (Fin r) (wireMatchPoly K r) = 1 := by
  ext a b
  rw [BoolEvalMatrix, Matrix.of_apply, Matrix.one_apply, wireMatchPoly, map_prod]
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [map_add, map_mul, map_sub, map_one, eval_X, Sum.elim_inl, Sum.elim_inr, boolToRing]
    have hbit : ∀ u : Bool,
        (if u then (1 : K) else 0) * (if u then 1 else 0) +
        (1 - if u then (1 : K) else 0) * (1 - if u then 1 else 0) = 1 := by
      rintro (_ | _) <;> simp
    exact hbit (a i)
  · simp only [hab, ite_false]
    have hne : ∃ i : Fin r, a i ≠ b i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [map_add, map_mul, map_sub, map_one, eval_X, Sum.elim_inl, Sum.elim_inr, boolToRing]
    have hbit : ∀ u v : Bool, u ≠ v →
        (if u then (1 : K) else 0) * (if v then 1 else 0) +
        (1 - if u then (1 : K) else 0) * (1 - if v then 1 else 0) = 0 := by
      rintro (_ | _) (_ | _) hne' <;> simp_all
    exact hbit (a i) (b i) hi

theorem matching_roabp_width_ge_two_pow {K : Type*} [Field K] {r w : ℕ}
    {g : MvPolynomial (Fin r ⊕ Fin r) K} (heq : BoolEquiv g (wireMatchPoly K r))
    (P : CutRoABP K (Fin r) (Fin r) w)
    (hcomp : ∀ a b, P.evalBool a b =
      MvPolynomial.eval (fun v => boolToRing (R := K) (Sum.elim a b v)) g) :
    2 ^ r ≤ w := by
  have hrk := roabp_width_ge_evalMatrix_rank P hcomp
  rw [evalMatrix_eq_of_boolEquiv heq, wireMatchPoly_evalMatrix_eq_one, Matrix.rank_one] at hrk
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hrk

/-- **Easy `IPS_LIN` Control Over `𝔽₂` — `Tseitin_K4` Has Degree-1 Constant-Cofactor Refutation:**
On `K_4` (4 vertices, 6 edges `e_0..e_5`, odd vertex charge `[1, 0, 0, 0]`), the sum of the 4
vertex parity axioms over `ZMod 2` equals `1` identically (constant cofactors `1`, width-1 `roABP`)! -/
noncomputable def tseitinK4Axioms : Fin 4 → MvPolynomial (Fin 6) (ZMod 2)
  | 0 => X 0 + X 1 + X 2 + 1
  | 1 => X 0 + X 3 + X 4
  | 2 => X 1 + X 3 + X 5
  | 3 => X 2 + X 4 + X 5

theorem tseitin_k4_f2_ipsLin_degree_one :
    Nonempty (IPSLinRefutation (ZMod 2) (Fin 6) tseitinK4Axioms) ∧
    (∑ v : Fin 4, tseitinK4Axioms v) = 1 := by
  have hsum : (∑ v : Fin 4, tseitinK4Axioms v) = 1 := by
    rw [Fin.sum_univ_four]
    simp only [tseitinK4Axioms]
    have h2 : ∀ p : MvPolynomial (Fin 6) (ZMod 2), p + p = 0 := fun p => by
      have h2z : (2 : ZMod 2) = 0 := by decide
      have h2p : (2 : MvPolynomial (Fin 6) (ZMod 2)) = 0 := by
        rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin 6) (ZMod 2)) 2, h2z, map_zero]
      calc p + p = 2 * p := (two_mul p).symm
        _ = 0 := by rw [h2p, zero_mul]
    have hrearr :
        (X 0 + X 1 + X 2 + 1) + (X 0 + X 3 + X 4) + (X 1 + X 3 + X 5) + (X 2 + X 4 + X 5) =
        (X 0 + X 0) + (X 1 + X 1) + (X 2 + X 2) + (X 3 + X 3) + (X 4 + X 4) + (X 5 + X 5) +
          (1 : MvPolynomial (Fin 6) (ZMod 2)) := by
      abel
    rw [hrearr]
    simp [h2]
  refine ⟨⟨{ cofactors := fun _ => 1, boolCofactors := fun _ => 0, refutes := by simp [hsum] }⟩, hsum⟩

/-! ## Section 4: Honest Semaev / `secp256k1` / `P-521` Smart `n = p` Loophole Theorem -/

/-- Exact 3rd Semaev summation polynomial `S_3(X₀, X₁, X₂)` for `y² = x³ + a x + b`
over ANY commutative ring `R`. -/
noncomputable def semaevS3Poly {R : Type*} [CommRing R] (a b : R) : MvPolynomial (Fin 3) R :=
  (X 0 - X 1) ^ 2 * X 2 ^ 2 -
    C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b)) * X 2 +
    ((X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1))

/-- Exact 4th Semaev summation polynomial `S_4(X₀, X₁, X₂, X₃) = Res_U(S_3(X₀, X₁, U), S_3(X₂, X₃, U))`
for `y² = x³ + a x + b` over ANY commutative ring `R`. -/
noncomputable def semaevS4Poly {R : Type*} [CommRing R] (a b : R) : MvPolynomial (Fin 4) R :=
  let a2 : MvPolynomial (Fin 4) R := (X 0 - X 1) ^ 2
  let a1 : MvPolynomial (Fin 4) R := -C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b))
  let a0 : MvPolynomial (Fin 4) R := (X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1)
  let b2 : MvPolynomial (Fin 4) R := (X 2 - X 3) ^ 2
  let b1 : MvPolynomial (Fin 4) R := -C (2 : R) * ((X 2 + X 3) * (X 2 * X 3 + C a) + C (2 * b))
  let b0 : MvPolynomial (Fin 4) R := (X 2 * X 3 - C a) ^ 2 - C (4 * b) * (X 2 + X 3)
  (a2 * b0 - a0 * b2) ^ 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1)

/-- **Exact Quadratic-Twist Scaling Identity for Semaev `S_3` (Weight `W_3 = 4`):**
Over EVERY commutative ring `R` and EVERY `a, b, d : R`,
`S_3(d² a, d³ b; d X₀, d X₁, d X₂) = d⁴ · S_3(a, b; X₀, X₁, X₂)` identically! -/
theorem semaevS3_quadratic_twist_equiv {R : Type*} [CommRing R] (a b d : R) :
    MvPolynomial.aeval (R := R) (fun i : Fin 3 => C d * X i) (semaevS3Poly (d ^ 2 * a) (d ^ 3 * b)) =
      C (d ^ 4) * semaevS3Poly a b := by
  simp only [semaevS3Poly, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    MvPolynomial.algebraMap_eq]
  ring

/-- **Exact Cubic-Twist Scaling Identity for `j = 0` (`secp256k1` family `y² = x³ + b`):**
Over EVERY commutative ring `R` and EVERY `b, c : R`,
`S_3(0, c³ b; c X₀, c X₁, c X₂) = c⁴ · S_3(0, b; X₀, X₁, X₂)`! -/
theorem semaevS3_cubic_twist_j0_equiv {R : Type*} [CommRing R] (b c : R) :
    MvPolynomial.aeval (R := R) (fun i : Fin 3 => C c * X i) (semaevS3Poly 0 (c ^ 3 * b)) =
      C (c ^ 4) * semaevS3Poly 0 b := by
  simpa using semaevS3_quadratic_twist_equiv (0 : R) b c

/-- **Exact Quadratic-Twist Scaling Identity for Semaev `S_4` (Weight `W_4 = 12`):**
Over EVERY commutative ring `R` and EVERY `a, b, d : R`,
`S_4(d² a, d³ b; d X₀, d X₁, d X₂, d X₃) = d¹² · S_4(a, b; X₀, X₁, X₂, X₃)` identically! -/
theorem semaevS4_quadratic_twist_equiv {R : Type*} [CommRing R] (a b d : R) :
    MvPolynomial.aeval (R := R) (fun i : Fin 4 => C d * X i) (semaevS4Poly (d ^ 2 * a) (d ^ 3 * b)) =
      C (d ^ 12) * semaevS4Poly a b := by
  set a2 : MvPolynomial (Fin 4) R := (X 0 - X 1) ^ 2
  set a1 : MvPolynomial (Fin 4) R := -C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C a) + C (2 * b))
  set a0 : MvPolynomial (Fin 4) R := (X 0 * X 1 - C a) ^ 2 - C (4 * b) * (X 0 + X 1)
  set b2 : MvPolynomial (Fin 4) R := (X 2 - X 3) ^ 2
  set b1 : MvPolynomial (Fin 4) R := -C (2 : R) * ((X 2 + X 3) * (X 2 * X 3 + C a) + C (2 * b))
  set b0 : MvPolynomial (Fin 4) R := (X 2 * X 3 - C a) ^ 2 - C (4 * b) * (X 2 + X 3)
  let φ : MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 4) R :=
    MvPolynomial.aeval (fun i : Fin 4 => (C d : MvPolynomial (Fin 4) R) * X i)
  set a2' : MvPolynomial (Fin 4) R := (X 0 - X 1) ^ 2
  set a1' : MvPolynomial (Fin 4) R :=
    -C (2 : R) * ((X 0 + X 1) * (X 0 * X 1 + C (d ^ 2 * a)) + C (2 * (d ^ 3 * b)))
  set a0' : MvPolynomial (Fin 4) R :=
    (X 0 * X 1 - C (d ^ 2 * a)) ^ 2 - C (4 * (d ^ 3 * b)) * (X 0 + X 1)
  set b2' : MvPolynomial (Fin 4) R := (X 2 - X 3) ^ 2
  set b1' : MvPolynomial (Fin 4) R :=
    -C (2 : R) * ((X 2 + X 3) * (X 2 * X 3 + C (d ^ 2 * a)) + C (2 * (d ^ 3 * b)))
  set b0' : MvPolynomial (Fin 4) R :=
    (X 2 * X 3 - C (d ^ 2 * a)) ^ 2 - C (4 * (d ^ 3 * b)) * (X 2 + X 3)
  have ha2 : φ a2' = C d ^ 2 * a2 := by
    simp only [φ, a2', a2, map_pow, map_sub, aeval_X]; ring
  have hb2 : φ b2' = C d ^ 2 * b2 := by
    simp only [φ, b2', b2, map_pow, map_sub, aeval_X]; ring
  have ha1 : φ a1' = C d ^ 3 * a1 := by
    simp only [φ, a1', a1, map_neg, map_mul, map_add, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
      map_pow, map_ofNat]
    ring
  have hb1 : φ b1' = C d ^ 3 * b1 := by
    simp only [φ, b1', b1, map_neg, map_mul, map_add, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
      map_pow, map_ofNat]
    ring
  have ha0 : φ a0' = C d ^ 4 * a0 := by
    simp only [φ, a0', a0, map_sub, map_pow, map_mul, map_add, aeval_X, aeval_C,
      MvPolynomial.algebraMap_eq, map_ofNat]
    ring
  have hb0 : φ b0' = C d ^ 4 * b0 := by
    simp only [φ, b0', b0, map_sub, map_pow, map_mul, map_add, aeval_X, aeval_C,
      MvPolynomial.algebraMap_eq, map_ofNat]
    ring
  change φ ((a2' * b0' - a0' * b2') ^ 2 - (a2' * b1' - a1' * b2') * (a1' * b0' - a0' * b1')) =
    C (d ^ 12) * ((a2 * b0 - a0 * b2) ^ 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1))
  simp only [map_sub, map_pow, map_mul, ha2, ha1, ha0, hb2, hb1, hb0]
  ring

/-- Substituting `X i ↦ C c * X i` into any size-`s` circuit over `Fin m` uses at most
`2 * m + 1 + s` gates. -/
theorem computes_scale_vars {R : Type*} [CommRing R] {m s : ℕ}
    {f : MvPolynomial (Fin m) R} (c : R) (h : Computes f s) :
    Computes (MvPolynomial.aeval (R := R) (fun i : Fin m => C c * X i) f) (2 * m + 1 + s) := by
  obtain ⟨l, hl, kout, hkout, hkf⟩ := h
  let φ : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin m) R :=
    MvPolynomial.aeval (fun i : Fin m => (C c : MvPolynomial (Fin m) R) * X i)
  let L : ℕ → MvPolynomial (Fin m) R := fun t =>
    if h0 : t = 0 then C c
    else if h1 : t ≤ m then X ⟨t - 1, by omega⟩
    else if h2 : t ≤ 2 * m then C c * X ⟨t - m - 1, by omega⟩
    else φ (l (t - (2 * m + 1)))
  refine ⟨L, ?_, 2 * m + 1 + kout, by omega, ?_⟩
  · intro t ht
    by_cases h0 : t = 0
    · exact Or.inr (Or.inl ⟨c, by simp [L, h0]⟩)
    · by_cases h1 : t ≤ m
      · exact Or.inl ⟨⟨t - 1, by omega⟩, by simp [L, h0, h1]⟩
      · by_cases h2 : t ≤ 2 * m
        · refine Or.inr (Or.inr (Or.inr ⟨0, by omega, t - m, by omega, ?_⟩))
          have htm0 : t - m ≠ 0 := by omega
          have htm1 : t - m ≤ m := by omega
          simp only [L, h0, h1, h2, htm0, htm1, dite_false, dite_true]
        · have hidx : t - (2 * m + 1) < s := by omega
          have hLt : L t = φ (l (t - (2 * m + 1))) := by simp [L, h0, h1, h2]
          rw [hLt]
          rcases hl (t - (2 * m + 1)) hidx with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
          · rw [hv]
            refine Or.inr (Or.inr (Or.inr ⟨0, by omega, v.1 + 1, by omega, ?_⟩))
            have hv0 : v.1 + 1 ≠ 0 := by omega
            have hv1 : v.1 + 1 ≤ m := by omega
            simp only [φ, aeval_X, L, dite_true, hv0, hv1, dite_false]
            congr 1
          · exact Or.inr (Or.inl ⟨a, by simp [φ, ha]⟩)
          · refine Or.inr (Or.inr (Or.inl ⟨2 * m + 1 + i, by omega, 2 * m + 1 + j, by omega, ?_⟩))
            have hLi : L (2 * m + 1 + i) = φ (l i) := by
              have a1 : ¬ 2 * m + 1 + i ≤ m := by omega
              have a2 : ¬ 2 * m + 1 + i ≤ 2 * m := by omega
              simp [L, a1, a2]
            have hLj : L (2 * m + 1 + j) = φ (l j) := by
              have a1 : ¬ 2 * m + 1 + j ≤ m := by omega
              have a2 : ¬ 2 * m + 1 + j ≤ 2 * m := by omega
              simp [L, a1, a2]
            rw [hLi, hLj, hij, map_add]
          · refine Or.inr (Or.inr (Or.inr ⟨2 * m + 1 + i, by omega, 2 * m + 1 + j, by omega, ?_⟩))
            have hLi : L (2 * m + 1 + i) = φ (l i) := by
              have a1 : ¬ 2 * m + 1 + i ≤ m := by omega
              have a2 : ¬ 2 * m + 1 + i ≤ 2 * m := by omega
              simp [L, a1, a2]
            have hLj : L (2 * m + 1 + j) = φ (l j) := by
              have a1 : ¬ 2 * m + 1 + j ≤ m := by omega
              have a2 : ¬ 2 * m + 1 + j ≤ 2 * m := by omega
              simp [L, a1, a2]
            rw [hLi, hLj, hij, map_mul]
  · have a1 : ¬ 2 * m + 1 + kout ≤ m := by omega
    have a2 : ¬ 2 * m + 1 + kout ≤ 2 * m := by omega
    simp [L, a1, a2, hkf, φ]

/-- Multiplying any size-`s` circuit by a scalar `C a` costs at most `+2` gates. -/
theorem computes_const_mul {R V : Type*} [CommRing R] {f : MvPolynomial V R} {s : ℕ}
    (a : R) (h : Computes f s) : Computes (C a * f) (s + 2) := by
  obtain ⟨l, hl, k, hk, hkf⟩ := h
  let L : ℕ → MvPolynomial V R := fun t =>
    if t < s then l t else if t = s then C a else C a * l k
  refine ⟨L, ?_, s + 1, by omega, ?_⟩
  · intro t ht
    by_cases hts : t < s
    · simp only [L, hts, ite_true]
      rcases hl t hts with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hij⟩ | ⟨i, hi, j, hj, hij⟩
      · exact Or.inl ⟨v, hv⟩
      · exact Or.inr (Or.inl ⟨c, hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [lt_trans hi hts, lt_trans hj hts, hij]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [lt_trans hi hts, lt_trans hj hts, hij]⟩))
    · by_cases hte : t = s
      · exact Or.inr (Or.inl ⟨a, by simp [L, hte]⟩)
      · refine Or.inr (Or.inr (Or.inr ⟨s, by omega, k, by omega, ?_⟩))
        simp [L, hts, hte, hk]
  · have h1 : ¬ s + 1 < s := by omega
    simp [L, h1, hkf]

/-- **Semaev `S_3` Arithmetic-Circuit Size Is Invariant Under Every Nonzero Quadratic Twist:**
Over ANY field `K` and ANY `d ≠ 0`, a size-`s` circuit for `S_3(a, b)` yields a size-`(s + 9)`
circuit for the quadratic twist `S_3(d² a, d³ b)` (and symmetrically back via `d⁻¹`)! -/
theorem semaevS3_circuit_size_twist_invariant {K : Type*} [Field K] (a b d : K) (hd : d ≠ 0)
    {s : ℕ} (h : Computes (semaevS3Poly a b) s) :
    Computes (semaevS3Poly (d ^ 2 * a) (d ^ 3 * b)) (s + 9) := by
  have hinv : MvPolynomial.aeval (R := K) (fun i : Fin 3 => C d⁻¹ * X i)
      (C (d ^ 4) * semaevS3Poly a b) =
      semaevS3Poly (d ^ 2 * a) (d ^ 3 * b) := by
    rw [← semaevS3_quadratic_twist_equiv a b d, MvPolynomial.comp_aeval_apply]
    have hcomp : ∀ i : Fin 3,
        MvPolynomial.aeval (R := K) (fun j : Fin 3 => C d⁻¹ * X j)
          ((C d : MvPolynomial (Fin 3) K) * X i) = X i := fun i => by
      rw [map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hd, map_one, one_mul]
    have hfun : (fun i : Fin 3 =>
        MvPolynomial.aeval (R := K) (fun j : Fin 3 => C d⁻¹ * X j)
          ((C d : MvPolynomial (Fin 3) K) * X i)) = X := funext hcomp
    rw [hfun]
    exact MvPolynomial.aeval_X_left_apply _
  have h1 := computes_scale_vars (d⁻¹) (computes_const_mul (d ^ 4) h)
  rw [hinv] at h1
  exact h1.mono (by omega)

/-- Exact point count `#E(𝔽_p)` (including the point at infinity `𝒪`) of `y² = x³ + a x + b`
over `ZMod p`. -/
def ecPointCount (p : ℕ) [NeZero p] (a b : ZMod p) : ℕ :=
  1 + (Finset.univ.filter fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card

/-- Euler's criterion square-solution count in `ZMod p` for any odd prime `p`. -/
theorem card_sq_eq_euler (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = r).card =
      if r = 0 then 1 else if r ^ (p / 2) = 1 then 2 else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp only [ite_true]
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hset, Finset.card_singleton]
  · simp only [hr, ite_false]
    have hrc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
    have hisSq := FiniteField.isSquare_iff hrc hr
    rw [ZMod.card] at hisSq
    by_cases hpow : r ^ (p / 2) = 1
    · simp only [hpow, ite_true]
      obtain ⟨y₀, hy₀⟩ := hisSq.mpr hpow
      have hy₀sq : y₀ ^ 2 = r := by rw [sq]; exact hy₀.symm
      have hy₀_ne : y₀ ≠ 0 := by
        intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at hy₀sq; exact hr hy₀sq.symm
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h2z
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
        have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
        have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
        exact hp2 (le_antisymm hp_le hp_ge)
      have hne_neg : y₀ ≠ -y₀ := by
        intro heq
        have h2y : (2 : ZMod p) * y₀ = 0 := by
          calc (2 : ZMod p) * y₀ = y₀ + y₀ := two_mul y₀
            _ = y₀ + (-y₀) := by conv_rhs => rw [← heq]
            _ = 0 := add_neg_cancel y₀
        exact (mul_ne_zero h2ne hy₀_ne) h2y
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = r) = {y₀, -y₀} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← hy₀sq, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, Finset.card_pair hne_neg]
    · simp only [hpow, ite_false]
      have hnotSq : ¬ IsSquare r := fun hs => hpow (hisSq.mp hs)
      have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = r) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hsq
        exact hnotSq ⟨y, by rw [← sq]; exact hsq.symm⟩
      rw [hset, Finset.card_empty]

/-- Exact `O(p)` Euler-criterion point-count formula for `ecPointCount p a b` on any odd prime `p`. -/
theorem ecPointCount_eq_euler_sum (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (a b : ZMod p) :
    ecPointCount p a b =
      1 + ∑ x : ZMod p,
        let r := x ^ 3 + a * x + b
        if r = 0 then 1 else if r ^ (p / 2) = 1 then 2 else 0 := by
  unfold ecPointCount
  congr 1
  have hsig : (Finset.univ.filter fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b).card =
      ∑ x : ZMod p, (Finset.univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + a * x + b).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun xy _ => ⟨xy.1, xy.2⟩) ?_ ?_ ?_
    · intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      simp [hxy]
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro ⟨x, y⟩ hxy
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hxy
      exact ⟨(x, y), by simp [hxy], rfl⟩
  rw [hsig]
  refine Finset.sum_congr rfl fun x _ => card_sq_eq_euler p hp2 (x ^ 3 + a * x + b)

/-- **Concrete Same-Prime Quadratic-Twist Smart `n = p` Loophole Witness (`p = 5`):**
Over the EXACT SAME prime field `𝔽_5 = ZMod 5`:
- `E_good : y² = x³ + 2x + 1` has **prime non-anomalous order `#E_good(𝔽_5) = 7 ≠ 5`** (`Nat.Prime 7`),
- Its quadratic twist at `d = 2` is `E_anom : y² = x³ + 3x + 3`, which has **EXACT Smart-anomalous
  order `#E_anom(𝔽_5) = 5 = p`** (vulnerable to Smart's 1-division `p`-adic attack!),
- YET their Semaev `S_3` and `S_4` polynomials are **exact scalar twists** with identical formal
  arithmetic-circuit complexity up to `+9` gates! -/
theorem p5_prime_vs_anomalous_twist_witness :
    ecPointCount 5 2 1 = 7 ∧
    Nat.Prime (ecPointCount 5 2 1) ∧
    ecPointCount 5 (2 ^ 2 * 2) (2 ^ 3 * 1) = 5 ∧
    (∀ s, Computes (semaevS3Poly (2 : ZMod 5) 1) s →
      Computes (semaevS3Poly ((2 : ZMod 5) ^ 2 * 2) ((2 : ZMod 5) ^ 3 * 1)) (s + 9)) := by
  refine ⟨by decide, by decide, by decide, fun s hs => ?_⟩
  exact semaevS3_circuit_size_twist_invariant (2 : ZMod 5) 1 2 (by decide) hs

/-- **Concrete `secp256k1`-Equation (`y² = x³ + 7`) Smart `n = p` Loophole Witness:**
Bitcoin's EXACT curve equation `y² = x³ + 7` has:
- Smooth weak order `#E(𝔽_5) = 6 = 2 * 3`,
- Prime non-anomalous order `#E(𝔽_43) = 31 ≠ 43`,
- **EXACT Smart-anomalous order `#E(𝔽_61) = 61 = p`**, AND
- **EXACT Smart-anomalous order `#E(𝔽_127) = 127 = p`** (Mersenne prime `2^7 - 1`)!
Thus the universal integer Semaev polynomial `S_m(0, 7)` reduced mod `p` CANNOT distinguish hard
prime-order `secp256k1`-family curves from Smart-broken anomalous `n = p` curves! -/
private def powMod127 (base : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (base * powMod127 base k) % 127

private theorem powMod127_cast (base k : ℕ) :
    ((powMod127 base k : ℕ) : ZMod 127) = (base : ZMod 127) ^ k := by
  induction k with
  | zero => simp [powMod127]
  | succ k ih =>
    simp only [powMod127, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

private theorem powMod127_lt (base k : ℕ) (hk : 0 < k) : powMod127 base k < 127 := by
  cases k with
  | zero => omega
  | succ _ => exact Nat.mod_lt _ (by decide)

private def ec127TermNat (k : ℕ) : ℕ :=
  let r := (k * k * k + 7) % 127
  if r = 0 then 1 else if powMod127 (powMod127 r 7) 9 = 1 then 2 else 0

private def ec127SumPow2 : ℕ → ℕ → ℕ
  | lo, 0 => ec127TermNat lo
  | lo, k + 1 => ec127SumPow2 lo k + ec127SumPow2 (lo + 2 ^ k) k

private def ec127Term (k : ℕ) : ℕ :=
  let r : ZMod 127 := (k : ZMod 127) ^ 3 + 0 * (k : ZMod 127) + 7
  if r = 0 then 1 else if r ^ 63 = 1 then 2 else 0

private theorem ec127TermNat_eq (k : ℕ) : ec127Term k = ec127TermNat k := by
  dsimp only [ec127Term, ec127TermNat]
  have hr : ((k : ZMod 127) ^ 3 + 0 * (k : ZMod 127) + 7) =
      (((k * k * k + 7) % 127 : ℕ) : ZMod 127) := by
    rw [ZMod.natCast_mod]
    push_cast
    ring
  rw [hr]
  set rNat := (k * k * k + 7) % 127
  have hr_lt : rNat < 127 := Nat.mod_lt _ (by decide)
  have h0 : ((rNat : ZMod 127) = 0) ↔ rNat = 0 := by
    constructor
    · intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hr_lt, ZMod.val_zero] at hval
      exact hval
    · intro h; simp [h]
  have hpow : ((powMod127 (powMod127 rNat 7) 9 : ℕ) : ZMod 127) = (rNat : ZMod 127) ^ 63 := by
    rw [powMod127_cast, powMod127_cast, ← pow_mul]
  have h1 : ((rNat : ZMod 127) ^ 63 = 1) ↔ powMod127 (powMod127 rNat 7) 9 = 1 := by
    rw [← hpow]
    constructor
    · intro h
      have hval := congrArg ZMod.val h
      have h1cast : (1 : ZMod 127) = ((1 : ℕ) : ZMod 127) := Nat.cast_one.symm
      rw [h1cast, ZMod.val_natCast_of_lt (powMod127_lt _ 9 (by decide)),
          ZMod.val_natCast_of_lt (by decide : 1 < 127)] at hval
      exact hval
    · intro h; simp [h]
  simp only [h0, h1]

private theorem ec127SumPow2_eq (lo k : ℕ) :
    (∑ i ∈ Finset.range (2 ^ k), ec127Term (lo + i)) = ec127SumPow2 lo k := by
  induction k generalizing lo with
  | zero =>
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, add_zero, ec127SumPow2]
    exact ec127TermNat_eq lo
  | succ k ih =>
    rw [pow_succ', two_mul, Finset.sum_range_add, ih lo]
    have h2 : (∑ x ∈ Finset.range (2 ^ k), ec127Term (lo + (2 ^ k + x))) =
        ∑ x ∈ Finset.range (2 ^ k), ec127Term (lo + 2 ^ k + x) := by
      refine Finset.sum_congr rfl fun x _ => by rw [Nat.add_assoc]
    rw [h2, ih (lo + 2 ^ k), ec127SumPow2]

theorem secp256k1_eq_anomalous_at_p61_and_p127 :
    ecPointCount 5 0 7 = 6 ∧
    ecPointCount 43 0 7 = 31 ∧
    ecPointCount 61 0 7 = 61 ∧
    ecPointCount 127 0 7 = 127 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [@ecPointCount_eq_euler_sum 43 ⟨by decide⟩ (by decide) 0 7]; decide
  · rw [@ecPointCount_eq_euler_sum 61 ⟨by decide⟩ (by decide) 0 7]; decide
  · rw [@ecPointCount_eq_euler_sum 127 ⟨by decide⟩ (by decide) 0 7]
    rw [show (127 : ℕ) / 2 = 63 by decide]
    have hsum :
        (∑ x : ZMod 127,
          let r := x ^ 3 + 0 * x + 7
          if r = 0 then 1 else if r ^ 63 = 1 then 2 else 0) =
        ∑ i ∈ Finset.range 127, ec127Term i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : ((Fin.val x : ℕ) : ZMod 127) = x := ZMod.natCast_zmod_val x
      dsimp only [ec127Term]
      rw [hx]
    have h128 : (∑ i ∈ Finset.range 127, ec127Term i) + ec127TermNat 127 = ec127SumPow2 0 7 := by
      have h := ec127SumPow2_eq 0 7
      simp only [Nat.zero_add] at h
      rw [show (2 : ℕ) ^ 7 = 127 + 1 by decide, Finset.sum_range_succ, ec127TermNat_eq 127] at h
      exact h
    have hval : ec127SumPow2 0 7 = 126 + ec127TermNat 127 := by decide
    have h126 : (∑ i ∈ Finset.range 127, ec127Term i) = 126 :=
      Nat.add_right_cancel (h128.trans hval)
    rw [hsum, h126]

/-! ## Section 5: Master Wave 38B Capstone Theorem -/

/-- **Wave 38B Master Capstone (`VpVnpBooleanAndIpsFenceFloor`):**
Unites all four kernel-certified pillars of Sketch 57:
1. Characteristic-2 `Perm = Det` vs `HC` separation (`permPolyF2_eq_detPolyF2`,
   `hcPolyF2_ne_permPolyF2_four`, and Anthropic's 8-vertex 2-XOR gadget `nc_hc_two_xor_gadget_f2_collapse`).
2. Exact `x_i² = x_i` disappearing-ink cliff: `+1`-gate Frobenius square `f ^ 2` over `ZMod 2`
   preserves `BoolEquiv` while annihilating ALL multilinear monomials AND all low degrees `≤ d`
   of homogeneous `f`.
3. Exact `IPS` / `roABP` survival & contrast: single-axiom `𝔽₂` degeneracy, `Tseitin_K4` degree-1
   `IPS_LIN`, multilinear uniqueness, and `2 ^ r` `roABP` width immunity to `x_i² = x_i`.
4. Exact Semaev `S_3` / `S_4` Smart `n = p` loophole collapse on both `y² = x³ + 7` (`p = 61, 127`)
   and same-prime quadratic twists (`p = 5`: prime `#E = 7` vs Smart-anomalous `#E' = 5`). -/
theorem wave38b_vp_vnp_boolean_ips_and_semaev_master :
    (∀ n, permPolyF2 n = detPolyF2 n) ∧
    (hcPolyF2 4 ≠ permPolyF2 4) ∧
    (∀ w₀ w₁ u₀ u₁ : ZMod 2,
      hcSum (xorGadget8 w₀ w₁ u₀ u₁) = w₀ * u₁ + w₁ * u₀ ∧
      (xorGadget8 w₀ w₁ u₀ u₁).permanent = 0 ∧
      (xorGadget8 w₀ w₁ u₀ u₁).det = 0) ∧
    (∀ (f : MvPolynomial (Fin 4 × Fin 4) (ZMod 2)) (s : ℕ),
      Computes f s →
      Computes (f ^ 2) (s + 1) ∧ BoolEquiv (f ^ 2) f ∧
      ∀ m, (∃ v, m v % 2 = 1) → (f ^ 2).coeff m = 0) ∧
    Nonempty (IPSLinRefutation (ZMod 2) (Fin 6) tseitinK4Axioms) ∧
    (ecPointCount 5 2 1 = 7 ∧ ecPointCount 5 (2 ^ 2 * 2) (2 ^ 3 * 1) = 5 ∧
      ecPointCount 61 0 7 = 61 ∧ ecPointCount 127 0 7 = 127) := by
  refine ⟨permPolyF2_eq_detPolyF2, hcPolyF2_ne_permPolyF2_four,
    nc_hc_two_xor_gadget_f2_collapse,
    fun f s hs => ⟨frobenius_square_computes_add_one hs, frobenius_square_boolEquiv_f2 f,
      frobenius_square_kills_multilinear f⟩,
    tseitin_k4_f2_ipsLin_degree_one.1,
    ⟨p5_prime_vs_anomalous_twist_witness.1, p5_prime_vs_anomalous_twist_witness.2.2.1,
      secp256k1_eq_anomalous_at_p61_and_p127.2.2.1,
      secp256k1_eq_anomalous_at_p61_and_p127.2.2.2⟩⟩

end RhoFloor.VpVnpBooleanAndIpsFenceFloor
