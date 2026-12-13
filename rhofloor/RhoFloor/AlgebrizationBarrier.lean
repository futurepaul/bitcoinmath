module

public import RhoFloor.NaturalProofs
public import RhoFloor.Compression
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic

/-!
# The Third Complexity Wall: Aaronson–Wigderson Algebrization & The Three-Wall Barrier Registry

This module formalizes the **third classical complexity-theoretic barrier — Algebrization
(Aaronson & Wigderson, 2009)** — and assembles the **Unified Three-Wall Barrier Registry**
(`Relativization` + `Algebrization` + `Natural Proofs`) surrounding the blank center of
`rhofloor`:

1. **Multilinear Extension (`MLE`) over ANY Prime Field `ZMod q` (`lagrangeBool`,
   `multilinearExt`, `multilinearExt_eval_bool`, `multilinearExt_totalDegree_le`,
   `multilinearExt_degreeOf_le`, `multilinear_lagrange_expansion`, `multilinearExt_unique`):**
   * Every Boolean function `f : (Fin m → Bool) → Bool` admits a **unique** multilinear polynomial
     extension `multilinearExt q f : MvPolynomial (Fin m) (ZMod q)` of total degree `≤ m` and
     individual variable degree `≤ 1` agreeing with `f` on `{0, 1}^m`.
   * Proves the general Lagrange interpolation identity `multilinear_lagrange_expansion` for all
     multilinear polynomials, giving both uniqueness (`multilinearExt_unique`) and the explicit
     `ZMod q`-linear isomorphism `MultilinearSpace m q ≃ₗ[ZMod q] ((Fin m → Bool) → ZMod q)`.

2. **Algebrizing `secp256k1` Oracle Witness (`AlgebrizingOracle`, `AlgebrizingVecOracle`,
   `secpDlogBitOracle`, `secp256k1AlgOracle`, `algebrizing_secp256k1_one_query`,
   `algebrizing_secp256k1_collapse`):**
   * Models Aaronson–Wigderson algebrizing oracles `(A, Ã)` where the low-degree polynomial
     extension `Ã` agrees with `A` on `{0, 1}^m` and may be queried at **arbitrary field points**
     `v : Fin m → ZMod q`.
   * Constructs the explicit degree-`≤ 513` multilinear extension `secp256k1AlgOracle q` of the
     `secp256k1` discrete-log bit oracle over ANY prime field `ZMod q` and proves that every
     private key `x : ZMod n` is recovered in **1 single query** with **100% probability**.

3. **Aaronson–Wigderson Power & Limitations (`algebrizing_power_one_query_detection`,
   `boolean_point_detection_lower_bound`, `algebrizing_oracle_separation`,
   `algebrization_poly_query_bound`, `algebrization_secret_recovery_bound`,
   `algebrization_hidden_secret_recovery_bound`, `algebrization_subspace_indistinguishable`,
   `algebrization_adaptive_indistinguishable`):**
   * **Why Algebrization Strictly Beats Relativization (`algebrizing_oracle_separation`):**
     Over any prime `q ≥ 3`, evaluating `multilinearExt q (pointIndicator a)` at the single
     non-Boolean field point `v = (2, 2, ..., 2)` ALWAYS yields `∏ (if a_i then 2 else -1) ≠ 0`,
     distinguishing every point function `δ_a` from `0` in **1 algebraic query**, whereas any
     classical Boolean oracle algorithm requires `2 ^ m` queries.
   * **Adaptive Information-Theoretic Query Bound (`algebrization_poly_query_bound`,
     `algebrization_secret_recovery_bound`, `algebrization_hidden_secret_recovery_bound`):**
     Using `RhoFloor.Compression`, any adaptive `T`-query algebraic oracle algorithm over `ZMod q`
     recovers at most `q ^ T` secrets (exact recovery of all `2 ^ m` secrets `a` requires
     `2 ^ m ≤ q ^ T`; exact recovery of arbitrary `m`-variable Boolean oracles `f` requires
     `2 ^ (2 ^ m) ≤ q ^ T`).
   * **Field-Independent Linear-Algebra Dimension Bound (`algebrization_subspace_indistinguishable`,
     `algebrization_adaptive_indistinguishable`):**
     For ANY prime `q` (arbitrarily large!) and ANY `T` field queries `v₁, ..., v_T ∈ (ZMod q)^m`,
     the evaluation map on the `2 ^ m`-dimensional space `MultilinearSpace m q` has kernel
     dimension `≥ 2 ^ m - T`. Whenever `T < 2 ^ m`, a nonzero multilinear polynomial vanishes on
     all `T` queries, and for EVERY `P₀ ∈ MultilinearSpace m q` at least `q ^ (2 ^ m - T)`
     distinct multilinear polynomials give identical answers — even for **adaptive** `T`-query
     algorithms!

4. **Unified Three-Wall Barrier Registry (`three_barriers_registry`):**
   Bundles all three unconditional, machine-checked walls around the blank center into one theorem:
   **Relativization** (`NaturalProofs.relativized_secp256k1_one_query`),
   **Algebrization** (`algebrizing_secp256k1_one_query` + `algebrization_subspace_indistinguishable`),
   and **Natural Proofs** (`NaturalProofs.razborov_rudich_natural_proofs_barrier` +
   `NaturalProofs.no_natural_proof_of_prf`).
-/

@[expose] public section

namespace RhoFloor.AlgebrizationBarrier

open RhoFloor.CircuitDefs
open RhoFloor.Secp256k1
open RhoFloor.NaturalProofs
open RhoFloor.Compression

/-! ## 1. Multilinear Extensions (`MLE`) over `ZMod q` -/

/-- Canonical Lagrange indicator polynomial for a Boolean point `a : Fin m → Bool` over `ZMod q`:
`∏ i, (if a i then X i else 1 - X i)`. -/
noncomputable def lagrangeBool (q : ℕ) {m : ℕ} (a : Fin m → Bool) :
    MvPolynomial (Fin m) (ZMod q) :=
  ∏ i : Fin m, if a i then MvPolynomial.X i else 1 - MvPolynomial.X i

/-- The canonical multilinear extension (MLE) of a Boolean function `f : (Fin m → Bool) → Bool`
over `ZMod q`: `∑ a, if f a then lagrangeBool q a else 0`. -/
noncomputable def multilinearExt (q : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool) :
    MvPolynomial (Fin m) (ZMod q) :=
  ∑ a : Fin m → Bool, if f a then lagrangeBool q a else 0

/-- Evaluation of `lagrangeBool q a` on any Boolean point `x ∈ {0, 1}^m` is the Kronecker delta
`δ_{x, a}`. -/
theorem lagrangeBool_eval_bool (q : ℕ) {m : ℕ} (a x : Fin m → Bool) :
    MvPolynomial.eval (fun i => if x i then (1 : ZMod q) else 0) (lagrangeBool q a) =
      if x = a then 1 else 0 := by
  unfold lagrangeBool
  rw [map_prod]
  have hfac : ∀ i : Fin m,
      MvPolynomial.eval (fun j => if x j then (1 : ZMod q) else 0)
        (if a i then MvPolynomial.X i else 1 - MvPolynomial.X i) =
      if x i = a i then (1 : ZMod q) else 0 := by
    intro i
    cases ha : a i <;> cases hx : x i <;> simp [hx]
  simp_rw [hfac]
  by_cases hxa : x = a
  · subst hxa
    simp
  · simp only [hxa, ↓reduceIte]
    have hex : ∃ i : Fin m, x i ≠ a i := by
      by_contra hall
      push Not at hall
      exact hxa (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- **MLE Theorem 1 (Exact Boolean Agreement):** For every `x : Fin m → Bool`,
`(multilinearExt q f).eval (fun i => if x i then 1 else 0) = if f x then 1 else 0`. -/
theorem multilinearExt_eval_bool (q : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool)
    (x : Fin m → Bool) :
    MvPolynomial.eval (fun i => if x i then (1 : ZMod q) else 0) (multilinearExt q f) =
      if f x then 1 else 0 := by
  unfold multilinearExt
  rw [map_sum]
  rw [Finset.sum_eq_single x]
  · cases hfx : f x with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [lagrangeBool_eval_bool]
      simp
  · intro a _ hax
    cases hfa : f a with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [lagrangeBool_eval_bool]
      simp [Ne.symm hax]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private theorem totalDegree_finset_sum_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ B) :
    (∑ i ∈ s, f i).totalDegree ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private theorem degreeOf_finset_sum_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (v : σ) (B : ℕ)
    (hf : ∀ i ∈ s, (f i).degreeOf v ≤ B) :
    (∑ i ∈ s, f i).degreeOf v ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.degreeOf_add_le v _ _) (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

private theorem degreeOf_finset_prod_le {R σ ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (v : σ) :
    (∏ i ∈ s, f i).degreeOf v ≤ ∑ i ∈ s, (f i).degreeOf v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.degreeOf_mul_le v _ _) (Nat.add_le_add_left ih _)

private theorem totalDegree_X_le {R σ : Type*} [CommSemiring R] (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine le_trans (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)) ?_
  simp

private theorem degreeOf_X_le {R σ : Type*} [CommSemiring R] [DecidableEq σ] (i j : σ) :
    (MvPolynomial.X j : MvPolynomial σ R).degreeOf i ≤ if j = i then 1 else 0 := by
  rw [MvPolynomial.degreeOf_eq_sup, MvPolynomial.X]
  refine Finset.sup_le fun d hd => ?_
  have hmem := MvPolynomial.support_monomial_subset hd
  rw [Finset.mem_singleton] at hmem
  subst hmem
  simp [Finsupp.single_apply]

/-- Total degree of every Lagrange indicator polynomial `lagrangeBool q a` is at most `m`. -/
theorem lagrangeBool_totalDegree_le (q : ℕ) {m : ℕ} (a : Fin m → Bool) :
    (lagrangeBool q a).totalDegree ≤ m := by
  unfold lagrangeBool
  calc (∏ i : Fin m, if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod q))
          else 1 - MvPolynomial.X i).totalDegree
      ≤ ∑ i : Fin m, (if a i then (MvPolynomial.X i : MvPolynomial (Fin m) (ZMod q))
          else 1 - MvPolynomial.X i).totalDegree :=
        MvPolynomial.totalDegree_finsetProd Finset.univ _
    _ ≤ ∑ _i : Fin m, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        cases a i with
        | true => exact totalDegree_X_le i
        | false =>
          refine le_trans (MvPolynomial.totalDegree_sub _ _) (max_le ?_ ?_)
          · simp
          · exact totalDegree_X_le i
    _ = m := by simp

/-- Individual degree of `lagrangeBool q a` in every variable `i : Fin m` is at most `1`. -/
theorem lagrangeBool_degreeOf_le (q : ℕ) {m : ℕ} (a : Fin m → Bool) (i : Fin m) :
    (lagrangeBool q a).degreeOf i ≤ 1 := by
  unfold lagrangeBool
  calc (∏ j : Fin m, if a j then (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod q))
          else 1 - MvPolynomial.X j).degreeOf i
      ≤ ∑ j : Fin m, (if a j then (MvPolynomial.X j : MvPolynomial (Fin m) (ZMod q))
          else 1 - MvPolynomial.X j).degreeOf i :=
        degreeOf_finset_prod_le Finset.univ _ i
    _ ≤ ∑ j : Fin m, (if j = i then 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        cases a j with
        | true => exact degreeOf_X_le i j
        | false =>
          refine le_trans (MvPolynomial.degreeOf_sub_le i _ _) (max_le ?_ ?_)
          · simp
          · exact degreeOf_X_le i j
    _ = 1 := by simp

/-- **MLE Theorem 2 (Total Degree Bound):** `(multilinearExt q f).totalDegree ≤ m`. -/
theorem multilinearExt_totalDegree_le (q : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool) :
    (multilinearExt q f).totalDegree ≤ m := by
  unfold multilinearExt
  refine totalDegree_finset_sum_le Finset.univ _ m fun a _ => ?_
  cases f a with
  | false => simp
  | true => exact lagrangeBool_totalDegree_le q a

/-- **MLE Theorem 3 (Multilinearity):** For every `i : Fin m`,
`(multilinearExt q f).degreeOf i ≤ 1`. -/
theorem multilinearExt_degreeOf_le (q : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool) (i : Fin m) :
    (multilinearExt q f).degreeOf i ≤ 1 := by
  unfold multilinearExt
  refine degreeOf_finset_sum_le Finset.univ _ i 1 fun a _ => ?_
  cases f a with
  | false => simp
  | true => exact lagrangeBool_degreeOf_le q a i

/-- Monomial Lagrange expansion: every multilinear monomial `monomial d 1` (with `∀ i, d i ≤ 1`)
equals the Lagrange sum of its Boolean evaluations. -/
private theorem multilinear_monomial_expansion (q : ℕ) {m : ℕ} (d : Fin m →₀ ℕ)
    (hd : ∀ i : Fin m, d i ≤ 1) :
    MvPolynomial.monomial d (1 : ZMod q) =
      ∑ a : Fin m → Bool,
        MvPolynomial.C (MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0)
          (MvPolynomial.monomial d (1 : ZMod q))) * lagrangeBool q a := by
  let g : Fin m → Bool → MvPolynomial (Fin m) (ZMod q) := fun i b =>
    if d i = 1 then
      if b then MvPolynomial.X i else 0
    else
      if b then MvPolynomial.X i else 1 - MvPolynomial.X i
  have hsum_g : ∀ i : Fin m, ∑ b : Bool, g i b = (MvPolynomial.X i) ^ (d i) := by
    intro i
    have hdi : d i = 0 ∨ d i = 1 := by have := hd i; omega
    rcases hdi with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  have hmon : MvPolynomial.monomial d (1 : ZMod q) = ∏ i : Fin m, (MvPolynomial.X i) ^ (d i) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    intro i
    simp
  calc MvPolynomial.monomial d (1 : ZMod q)
      = ∏ i : Fin m, (MvPolynomial.X i) ^ (d i) := hmon
    _ = ∏ i : Fin m, ∑ b : Bool, g i b :=
        Finset.prod_congr rfl fun i _ => (hsum_g i).symm
    _ = ∑ a : Fin m → Bool, ∏ i : Fin m, g i (a i) := Fintype.prod_sum g
    _ = ∑ a : Fin m → Bool,
          MvPolynomial.C (MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0)
            (MvPolynomial.monomial d (1 : ZMod q))) * lagrangeBool q a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have heval_mon :
            MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0)
              (MvPolynomial.monomial d (1 : ZMod q)) =
            ∏ i : Fin m, (if a i then (1 : ZMod q) else 0) ^ (d i) := by
          rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype]
          intro i
          simp
        rw [heval_mon]
        by_cases hall : ∀ i : Fin m, d i = 1 → a i = true
        · have hprod_one : (∏ i : Fin m, (if a i then (1 : ZMod q) else 0) ^ (d i)) = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            have hdi : d i = 0 ∨ d i = 1 := by have := hd i; omega
            rcases hdi with h0 | h1
            · simp [h0]
            · simp [h1, hall i h1]
          rw [hprod_one, map_one, one_mul]
          unfold lagrangeBool
          refine Finset.prod_congr rfl fun i _ => ?_
          dsimp only [g]
          by_cases h1 : d i = 1
          · simp [h1, hall i h1]
          · simp [h1]
        · push Not at hall
          obtain ⟨i₀, hi₀_d, hi₀_a⟩ := hall
          have hi₀_false : a i₀ = false := Bool.eq_false_iff.mpr hi₀_a
          have hprod_zero_lhs : (∏ i : Fin m, g i (a i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hi₀_d, hi₀_false])
          have hprod_zero_rhs :
              (∏ i : Fin m, (if a i then (1 : ZMod q) else 0) ^ (d i)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀_d, hi₀_false])
          rw [hprod_zero_lhs, hprod_zero_rhs, map_zero, zero_mul]

/-- **General Multilinear Lagrange Interpolation Identity:**
Every multilinear polynomial `P : MvPolynomial (Fin m) (ZMod q)` (`∀ i, P.degreeOf i ≤ 1`) is
identically determined by its evaluations on the Boolean hypercube `{0, 1}^m`. -/
theorem multilinear_lagrange_expansion (q : ℕ) {m : ℕ}
    (P : MvPolynomial (Fin m) (ZMod q)) (hdeg : ∀ i : Fin m, P.degreeOf i ≤ 1) :
    P = ∑ a : Fin m → Bool,
      MvPolynomial.C (MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0) P) *
        lagrangeBool q a := by
  have hsupp_le : ∀ d ∈ P.support, ∀ i : Fin m, d i ≤ 1 := by
    intro d hd i
    have h1 : d i ≤ P.degreeOf i := by
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s i) hd
    exact le_trans h1 (hdeg i)
  conv_lhs => rw [MvPolynomial.as_sum P]
  have hterm : ∀ d ∈ P.support,
      MvPolynomial.monomial d (P.coeff d) =
        ∑ a : Fin m → Bool,
          MvPolynomial.C (P.coeff d *
            MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0)
              (MvPolynomial.monomial d (1 : ZMod q))) * lagrangeBool q a := by
    intro d hd
    have hsplit : MvPolynomial.monomial d (P.coeff d) =
        MvPolynomial.C (P.coeff d) * MvPolynomial.monomial d (1 : ZMod q) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    conv_lhs => rw [hsplit, multilinear_monomial_expansion q d (hsupp_le d hd), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, mul_assoc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  conv_rhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hsplit : MvPolynomial.monomial d (P.coeff d) =
      MvPolynomial.C (P.coeff d) * MvPolynomial.monomial d (1 : ZMod q) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hsplit, map_mul, MvPolynomial.eval_C]

/-- **MLE Theorem 4 (Uniqueness):** Any multilinear polynomial `P : MvPolynomial (Fin m) (ZMod q)`
(`∀ i, P.degreeOf i ≤ 1`) that agrees with `f : (Fin m → Bool) → Bool` on `{0, 1}^m` is
identically equal to `multilinearExt q f`. -/
theorem multilinearExt_unique (q : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool)
    (P : MvPolynomial (Fin m) (ZMod q))
    (hdeg : ∀ i : Fin m, P.degreeOf i ≤ 1)
    (hagree : ∀ x : Fin m → Bool,
      MvPolynomial.eval (fun i => if x i then (1 : ZMod q) else 0) P =
        if f x then (1 : ZMod q) else 0) :
    P = multilinearExt q f := by
  rw [multilinear_lagrange_expansion q P hdeg]
  unfold multilinearExt
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hagree a]
  cases f a <;> simp

/-! ## 2. Algebrizing Oracles & The `secp256k1` 1-Query Collapse Witness -/

/-- An **Aaronson–Wigderson (2009) Algebrizing Oracle** `(A, Ã)` over `ZMod q` with total-degree
bound `D`: a Boolean oracle `A : (Fin m → Bool) → Bool` paired with a low-degree polynomial
extension `Ã : MvPolynomial (Fin m) (ZMod q)` agreeing with `A` on `{0, 1}^m` and queryable at
arbitrary field points `v : Fin m → ZMod q`. -/
structure AlgebrizingOracle (m q D : ℕ) where
  /-- The underlying Boolean oracle `A : {0, 1}^m → {0, 1}`. -/
  oracle : (Fin m → Bool) → Bool
  /-- The low-degree algebraic extension `Ã ∈ 𝔽_q[X₁, ..., X_m]`. -/
  ext : MvPolynomial (Fin m) (ZMod q)
  /-- Total degree bound `deg(Ã) ≤ D`. -/
  deg_le : ext.totalDegree ≤ D
  /-- Exact agreement with `A` on the Boolean hypercube `{0, 1}^m`. -/
  agrees_bool : ∀ x : Fin m → Bool,
    MvPolynomial.eval (fun i => if x i then (1 : ZMod q) else 0) ext =
      if oracle x then 1 else 0

/-- Query an algebrizing oracle `(A, Ã)` at an arbitrary field point `v : Fin m → ZMod q`. -/
noncomputable def AlgebrizingOracle.query {m q D : ℕ} (O : AlgebrizingOracle m q D)
    (v : Fin m → ZMod q) : ZMod q :=
  MvPolynomial.eval v O.ext

/-- Canonical multilinear algebrizing oracle `(A, multilinearExt q A)` of total degree `≤ m`. -/
noncomputable def mkMultilinearOracle (q : ℕ) {m : ℕ} (A : (Fin m → Bool) → Bool) :
    AlgebrizingOracle m q m where
  oracle := A
  ext := multilinearExt q A
  deg_le := multilinearExt_totalDegree_le q A
  agrees_bool := multilinearExt_eval_bool q A

/-- A `k`-bit **Algebrizing Vector Oracle** `(A, Ã)` over `ZMod q` with total-degree bound `D`:
each output bit `j : Fin k` has a degree-`≤ D` polynomial extension `Ã_j` agreeing with `A(·) j`
on `{0, 1}^m`. -/
structure AlgebrizingVecOracle (m k q D : ℕ) where
  /-- Underlying `k`-bit Boolean oracle `A : {0, 1}^m → {0, 1}^k`. -/
  oracle : (Fin m → Bool) → (Fin k → Bool)
  /-- Coordinate polynomial extensions `Ã_j ∈ 𝔽_q[X₁, ..., X_m]`. -/
  ext : Fin k → MvPolynomial (Fin m) (ZMod q)
  /-- Per-coordinate total degree bound `deg(Ã_j) ≤ D`. -/
  deg_le : ∀ j : Fin k, (ext j).totalDegree ≤ D
  /-- Exact Boolean agreement on every coordinate `j : Fin k`. -/
  agrees_bool : ∀ (x : Fin m → Bool) (j : Fin k),
    MvPolynomial.eval (fun i => if x i then (1 : ZMod q) else 0) (ext j) =
      if oracle x j then 1 else 0

/-- Query all `k` polynomial coordinates in parallel at any field point `v : Fin m → ZMod q`. -/
noncomputable def AlgebrizingVecOracle.query {m k q D : ℕ} (O : AlgebrizingVecOracle m k q D)
    (v : Fin m → ZMod q) : Fin k → ZMod q :=
  fun j => MvPolynomial.eval v (O.ext j)

/-- Canonical multilinear algebrizing vector oracle `(A, multilinearExt q A)` of total degree `≤ m`. -/
noncomputable def mkMultilinearVecOracle (q : ℕ) {m k : ℕ}
    (A : (Fin m → Bool) → (Fin k → Bool)) : AlgebrizingVecOracle m k q m where
  oracle := A
  ext := fun j => multilinearExt q (fun bits => A bits j)
  deg_le := fun j => multilinearExt_totalDegree_le q (fun bits => A bits j)
  agrees_bool := fun bits j => multilinearExt_eval_bool q (fun b => A b j) bits

theorem mkMultilinearVecOracle_oracle (q : ℕ) {m k : ℕ}
    (A : (Fin m → Bool) → (Fin k → Bool)) :
    (mkMultilinearVecOracle q A).oracle = A := rfl

theorem mkMultilinearVecOracle_degreeOf_le (q : ℕ) {m k : ℕ}
    (A : (Fin m → Bool) → (Fin k → Bool)) (j : Fin k) (i : Fin m) :
    ((mkMultilinearVecOracle q A).ext j).degreeOf i ≤ 1 :=
  multilinearExt_degreeOf_le q (fun bits => A bits j) i

/-- Exact 513-to-256-bit discrete-logarithm Boolean oracle for Bitcoin's `secp256k1`: maps the
canonical 513-bit encoding of `Q = x • G` to the 256-bit little-endian encoding of `x.val`
(and outputs all-`false` on bitstrings not encoding a subgroup point). -/
noncomputable def secpDlogBitOracle : (Fin 513 → Bool) → (Fin 256 → Bool) :=
  fun bits =>
    open Classical in
    if h : ∃ P : Secp256k1.Subgroup, encodeSecpPoint P = bits then
      encodeNat 256 (Secp256k1.scalarEquiv.symm h.choose).val
    else
      fun _ => false

theorem secpDlogBitOracle_encodeSecpPoint (x : ZMod Secp256k1.n) :
    secpDlogBitOracle (encodeSecpPoint (x • Secp256k1.gen)) = encodeNat 256 x.val := by
  classical
  unfold secpDlogBitOracle
  have hex : ∃ P : Secp256k1.Subgroup, encodeSecpPoint P = encodeSecpPoint (x • Secp256k1.gen) :=
    ⟨x • Secp256k1.gen, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hP : hex.choose = x • Secp256k1.gen := encodeSecpPoint_injective hex.choose_spec
  rw [hP]
  have hsymm : Secp256k1.scalarEquiv.symm (x • Secp256k1.gen) = x := by
    change Secp256k1.scalarEquiv.symm (Secp256k1.scalarEquiv x) = x
    exact Secp256k1.scalarEquiv.symm_apply_apply x
  rw [hsymm]

/-- Explicit degree-`≤ 513` multilinear algebrizing oracle extension `(A_secp, Ã_secp)` of
Bitcoin's `secp256k1` discrete-logarithm bit oracle over ANY field `ZMod q`. -/
noncomputable def secp256k1AlgOracle (q : ℕ) : AlgebrizingVecOracle 513 256 q 513 :=
  mkMultilinearVecOracle q secpDlogBitOracle

/-- A 1-query algebraic oracle algorithm recovering `x : ZMod n` from `Q = x • G` via a single
parallel evaluation of `Ã` at the Boolean embedding of `encodeSecpPoint Q` in `(ZMod q)^513`. -/
def oneQueryAlgDLogSolver (q : ℕ) (Q : Secp256k1.Subgroup) :
    OracleTree (Fin 513 → ZMod q) (Fin 256 → ZMod q) (ZMod Secp256k1.n) 1 :=
  .query (fun i => if encodeSecpPoint Q i then (1 : ZMod q) else 0) fun ans =>
    .done (decodeNat (fun j : Fin 256 => decide (ans j ≠ 0)) : ZMod Secp256k1.n)

private theorem decide_ite_one_zero_ne_zero (q : ℕ) [Fact q.Prime] (b : Bool) :
    decide ((if b then (1 : ZMod q) else 0) ≠ 0) = b := by
  have h10 : (1 : ZMod q) ≠ 0 := one_ne_zero
  cases b <;> simp [h10]

/-- Direct recovery theorem: `secp256k1AlgOracle q` solves `100%` of `secp256k1` ECDLP instances
in **1 single algebraic query** over any prime field `ZMod q`. -/
theorem secp256k1AlgOracle_recovers (q : ℕ) [Fact q.Prime] (x : ZMod Secp256k1.n) :
    (oneQueryAlgDLogSolver q (x • Secp256k1.gen)).eval (secp256k1AlgOracle q).query = x := by
  simp only [oneQueryAlgDLogSolver, OracleTree.eval]
  have hbits : (fun j : Fin 256 =>
      decide ((secp256k1AlgOracle q).query
        (fun i => if encodeSecpPoint (x • Secp256k1.gen) i then (1 : ZMod q) else 0) j ≠ 0)) =
      encodeNat 256 x.val := by
    funext j
    have hval : (secp256k1AlgOracle q).query
        (fun i => if encodeSecpPoint (x • Secp256k1.gen) i then (1 : ZMod q) else 0) j =
        if encodeNat 256 x.val j then (1 : ZMod q) else 0 := by
      rw [AlgebrizingVecOracle.query,
          (secp256k1AlgOracle q).agrees_bool (encodeSecpPoint (x • Secp256k1.gen)) j,
          secp256k1AlgOracle, mkMultilinearVecOracle_oracle, secpDlogBitOracle_encodeSecpPoint x]
    exact (congrArg (fun v : ZMod q => decide (v ≠ 0)) hval).trans
      (decide_ite_one_zero_ne_zero q (encodeNat 256 x.val j))
  rw [hbits]
  have hx_lt : x.val < 2 ^ 256 := lt_trans (ZMod.val_lt x) Secp256k1.n_bit_bounds.2
  rw [decodeNat_encodeNat 256 x.val hx_lt, ZMod.natCast_zmod_val]

/-- **Algebrization Witness on Bitcoin's `secp256k1` (`algebrizing_secp256k1_one_query`):**
Over ANY prime field `ZMod q`, there exists a low-degree multilinear algebrizing oracle
`O : AlgebrizingVecOracle 513 256 q 513` (`totalDegree ≤ 513`, every `degreeOf i ≤ 1`) relative
to which a 1-query algebraic oracle algorithm recovers every private key `x : ZMod n` with
**100% probability**. Hence no purely algebrizing proof can establish `AsymptoticExpECDLP`. -/
theorem algebrizing_secp256k1_one_query (q : ℕ) [Fact q.Prime] :
    ∃ O : AlgebrizingVecOracle 513 256 q 513,
      (∀ j : Fin 256, ∀ i : Fin 513, (O.ext j).degreeOf i ≤ 1) ∧
      ∀ x : ZMod Secp256k1.n,
        (oneQueryAlgDLogSolver q (x • Secp256k1.gen)).eval O.query = x :=
  ⟨secp256k1AlgOracle q,
   fun j i => mkMultilinearVecOracle_degreeOf_le q secpDlogBitOracle j i,
   secp256k1AlgOracle_recovers q⟩

/-- **100%-Success-Count Collapse of `secp256k1` Relative to `secp256k1AlgOracle q`:**
All `n` private keys of `secp256k1` are recovered in 1 algebraic query. -/
theorem algebrizing_secp256k1_collapse (q : ℕ) [Fact q.Prime] :
    open Classical in
    (Finset.univ.filter fun x : ZMod Secp256k1.n =>
      (oneQueryAlgDLogSolver q (x • Secp256k1.gen)).eval (secp256k1AlgOracle q).query = x).card =
      Secp256k1.n := by
  classical
  rw [Finset.filter_true_of_mem (fun x _ => secp256k1AlgOracle_recovers q x),
      Finset.card_univ, ZMod.card]

/-! ## 3. Oracle Transcript & Agreement Infrastructure -/

/-- Record the sequence of `T` queries made by an adaptive `OracleTree` against oracle `O`. -/
def oracleQueries {QIn QOut Out : Type} (O : QIn → QOut) :
    ∀ {T : ℕ}, OracleTree QIn QOut Out T → (Fin T → QIn)
  | 0, .done _ => Fin.elim0
  | _ + 1, .query arg next => Fin.cons arg (oracleQueries O (next (O arg)))

/-- Record the sequence of `T` answers observed by an adaptive `OracleTree` against oracle `O`. -/
def oracleTranscript {QIn QOut Out : Type} (O : QIn → QOut) :
    ∀ {T : ℕ}, OracleTree QIn QOut Out T → (Fin T → QOut)
  | 0, .done _ => Fin.elim0
  | _ + 1, .query arg next => Fin.cons (O arg) (oracleTranscript O (next (O arg)))

/-- Replay an adaptive `OracleTree` purely from its length-`T` transcript of oracle answers
(without access to the oracle `O`). -/
def evalFromTranscript {QIn QOut Out : Type} :
    ∀ {T : ℕ}, OracleTree QIn QOut Out T → (Fin T → QOut) → Out
  | 0, .done out, _ => out
  | _ + 1, .query _ next, ans => evalFromTranscript (next (ans 0)) (Fin.tail ans)

/-- **Transcript Determinism:** The output of any adaptive `OracleTree` is completely determined
by its length-`T` response transcript. -/
theorem evalFromTranscript_oracleTranscript {QIn QOut Out : Type} (O : QIn → QOut) :
    ∀ {T : ℕ} (alg : OracleTree QIn QOut Out T),
      evalFromTranscript alg (oracleTranscript O alg) = alg.eval O
  | 0, .done _ => rfl
  | _ + 1, .query arg next => by
      simp only [oracleTranscript, evalFromTranscript, Fin.cons_zero, Fin.tail_cons,
        OracleTree.eval]
      exact evalFromTranscript_oracleTranscript O (next (O arg))

/-- **Adaptive Oracle Agreement Lemma:** If `O₁` and `O₂` agree on every query issued by `alg`
during its execution on `O₁`, then `alg` returns the exact same output on `O₁` and `O₂`. -/
theorem oracleTree_eval_eq_of_agree_on_queries {QIn QOut Out : Type} (O₁ O₂ : QIn → QOut) :
    ∀ {T : ℕ} (alg : OracleTree QIn QOut Out T),
      (∀ t : Fin T, O₁ (oracleQueries O₁ alg t) = O₂ (oracleQueries O₁ alg t)) →
      alg.eval O₁ = alg.eval O₂
  | 0, .done _, _ => rfl
  | _ + 1, .query arg next, hagree => by
      have h0 : O₁ arg = O₂ arg := by
        simpa [oracleQueries] using hagree 0
      have htail : ∀ t,
          O₁ (oracleQueries O₁ (next (O₁ arg)) t) = O₂ (oracleQueries O₁ (next (O₁ arg)) t) := by
        intro t
        simpa [oracleQueries] using hagree t.succ
      simp only [OracleTree.eval]
      rw [← h0]
      exact oracleTree_eval_eq_of_agree_on_queries O₁ O₂ (next (O₁ arg)) htail

/-! ## 4. Fact A: Why Algebrization Strictly Beats Relativization (`1` vs. `2^m` Queries) -/

/-- Point-indicator Boolean function `δ_a : {0, 1}^m → Bool`, equal to `true` iff `x = a`. -/
def pointIndicator {m : ℕ} (a : Fin m → Bool) : (Fin m → Bool) → Bool :=
  fun x => decide (x = a)

/-- The multilinear extension of `pointIndicator a` is exactly `lagrangeBool q a`. -/
theorem multilinearExt_pointIndicator (q : ℕ) {m : ℕ} (a : Fin m → Bool) :
    multilinearExt q (pointIndicator a) = lagrangeBool q a := by
  unfold multilinearExt pointIndicator
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The multilinear extension of the all-false Boolean function is the zero polynomial `0`. -/
theorem multilinearExt_zero (q : ℕ) (m : ℕ) :
    multilinearExt q (fun _ : Fin m → Bool => false) = 0 := by
  simp [multilinearExt]

/-- A 1-query algebraic detector querying the single non-Boolean field point `(2, 2, ..., 2)`. -/
def oneQueryAlgDetector (m q : ℕ) : OracleTree (Fin m → ZMod q) (ZMod q) Bool 1 :=
  .query (fun _ => (2 : ZMod q)) fun ans => .done (decide (ans ≠ 0))

/-- **Fact A (`algebrizing_power_one_query_detection`):**
Over ANY prime field `ZMod q` with `q ≥ 3`, evaluating `multilinearExt q (pointIndicator a)` at
the SINGLE non-Boolean field point `v = (2, 2, ..., 2)` ALWAYS equals
`∏ i, (if a i then 2 else -1) ≠ 0`. Hence `oneQueryAlgDetector m q` distinguishes EVERY point
function `δ_a` from the all-zero oracle in **1 single algebraic query** — illustrating why
algebrizing techniques (such as `IP = PSPACE` / sum-check) strictly transcend relativization. -/
theorem algebrizing_power_one_query_detection (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (m : ℕ) :
    (∀ a : Fin m → Bool,
      MvPolynomial.eval (fun _ => (2 : ZMod q)) (multilinearExt q (pointIndicator a)) =
        (∏ i : Fin m, if a i then (2 : ZMod q) else (-1 : ZMod q)) ∧
      MvPolynomial.eval (fun _ => (2 : ZMod q)) (multilinearExt q (pointIndicator a)) ≠ 0) ∧
    (oneQueryAlgDetector m q).eval (mkMultilinearOracle q (fun _ : Fin m → Bool => false)).query =
      false ∧
    (∀ a : Fin m → Bool,
      (oneQueryAlgDetector m q).eval (mkMultilinearOracle q (pointIndicator a)).query = true) := by
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hneg1ne : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have heval : ∀ a : Fin m → Bool,
      MvPolynomial.eval (fun _ => (2 : ZMod q)) (multilinearExt q (pointIndicator a)) =
        ∏ i : Fin m, if a i then (2 : ZMod q) else (-1 : ZMod q) := by
    intro a
    rw [multilinearExt_pointIndicator]
    unfold lagrangeBool
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases a i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_sub, map_one, MvPolynomial.eval_X]
      ring
  have hne : ∀ a : Fin m → Bool,
      MvPolynomial.eval (fun _ => (2 : ZMod q)) (multilinearExt q (pointIndicator a)) ≠ 0 := by
    intro a
    rw [heval a]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    cases a i with
    | true => exact h2ne
    | false => exact hneg1ne
  refine ⟨fun a => ⟨heval a, hne a⟩, ?_, ?_⟩
  · simp only [oneQueryAlgDetector, OracleTree.eval, AlgebrizingOracle.query, mkMultilinearOracle,
      multilinearExt_zero, map_zero, ne_eq, not_true_eq_false, decide_false]
  · intro a
    simp only [oneQueryAlgDetector, OracleTree.eval, AlgebrizingOracle.query, mkMultilinearOracle]
    simp [hne a]

/-- **Classical Boolean Query Lower Bound (`2^m` Queries Needed):**
Any deterministic adaptive classical Boolean oracle algorithm making `T < 2 ^ m` queries fails to
distinguish at least one point indicator `pointIndicator a` from the all-zero oracle `fun _ => false`. -/
theorem boolean_point_detection_lower_bound {m T : ℕ} (hT : T < 2 ^ m)
    (alg : OracleTree (Fin m → Bool) Bool Bool T) :
    ∃ a : Fin m → Bool, alg.eval (pointIndicator a) = alg.eval (fun _ => false) := by
  let qs : Finset (Fin m → Bool) := Finset.univ.image (oracleQueries (fun _ => false) alg)
  have hcard : qs.card < Fintype.card (Fin m → Bool) := by
    calc qs.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
      _ = T := by simp
      _ < 2 ^ m := hT
      _ = Fintype.card (Fin m → Bool) := by simp
  have hne : (Finset.univ \ qs).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin m → Bool)) ⊆ qs := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_sdiff] at ha
  refine ⟨a, ?_⟩
  symm
  refine oracleTree_eval_eq_of_agree_on_queries (fun _ => false) (pointIndicator a) alg ?_
  intro t
  have hmem : oracleQueries (fun _ => false) alg t ∈ qs :=
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have hneq : oracleQueries (fun _ => false) alg t ≠ a := fun heq => ha.2 (heq ▸ hmem)
  simp [pointIndicator, hneq]

/-- **Exponential Algebrizing-vs-Relativizing Oracle Separation (`1` vs. `2^m` Queries):**
Over any prime `q ≥ 3` and every `m : ℕ`:
1. A single non-Boolean field query to the multilinear extension distinguishes EVERY `δ_a` from `0`;
2. NO classical Boolean oracle algorithm making fewer than `2 ^ m` queries can do so. -/
theorem algebrizing_oracle_separation (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (m : ℕ) :
    ((oneQueryAlgDetector m q).eval (mkMultilinearOracle q (fun _ : Fin m → Bool => false)).query =
        false ∧
      ∀ a : Fin m → Bool,
        (oneQueryAlgDetector m q).eval (mkMultilinearOracle q (pointIndicator a)).query = true) ∧
    (∀ (T : ℕ), T < 2 ^ m → ∀ alg : OracleTree (Fin m → Bool) Bool Bool T,
      ∃ a : Fin m → Bool, alg.eval (pointIndicator a) = alg.eval (fun _ => false)) := by
  have hA := algebrizing_power_one_query_detection q hq m
  exact ⟨⟨hA.2.1, hA.2.2⟩, fun T hT alg => boolean_point_detection_lower_bound hT alg⟩

/-! ### 4b. Genuine Non-Boolean Algebrizing Separation on Bitcoin's `secp256k1` Verification Oracle -/

/-- Boolean discrete-log verification oracle for a `secp256k1` public key `Q`:
accepts the unique 256-bit canonical scalar `z` (`decodeNat z < n`) satisfying
`(decodeNat z : ZMod n) • gen = Q`. -/
def secpVerifyOracle (Q : Secp256k1.Subgroup) : (Fin 256 → Bool) → Bool :=
  fun z => decide (decodeNat z < Secp256k1.n ∧
    (decodeNat z : ZMod Secp256k1.n) • Secp256k1.gen = Q)

private theorem encodeNat_decodeNat_local :
    ∀ (w : ℕ) (bs : Fin w → Bool), encodeNat w (decodeNat bs) = bs
  | 0, bs => by funext j; exact Fin.elim0 j
  | w + 1, bs => by
      have hdec_succ : decodeNat bs =
          (if bs 0 then 1 else 0) + 2 * decodeNat (fun j : Fin w => bs j.succ) := by
        unfold decodeNat
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.val_succ, pow_succ']
        split_ifs <;> ring
      funext j
      cases j using Fin.cases with
      | zero =>
          unfold encodeNat
          rw [hdec_succ, Fin.val_zero, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
          cases bs 0 <;> simp
      | succ j' =>
          unfold encodeNat
          rw [Fin.val_succ, Nat.testBit_succ, hdec_succ]
          have hdiv : ((if bs 0 then 1 else 0) +
              2 * decodeNat (fun j : Fin w => bs j.succ)) / 2 =
              decodeNat (fun j : Fin w => bs j.succ) := by
            cases bs 0
            · simp
            · simp; omega
          rw [hdiv]
          exact congrFun (encodeNat_decodeNat_local w (fun j : Fin w => bs j.succ)) j'

theorem secpVerifyOracle_eq_pointIndicator (x : ZMod Secp256k1.n) :
    secpVerifyOracle (x • Secp256k1.gen) = pointIndicator (encodeNat 256 x.val) := by
  funext z
  unfold secpVerifyOracle pointIndicator
  have hx_lt_n : x.val < Secp256k1.n := ZMod.val_lt x
  have hx_lt_256 : x.val < 2 ^ 256 := lt_trans hx_lt_n Secp256k1.n_bit_bounds.2
  by_cases hzeq : z = encodeNat 256 x.val
  · subst hzeq
    rw [decodeNat_encodeNat 256 x.val hx_lt_256, ZMod.natCast_zmod_val]
    simp [hx_lt_n]
  · simp only [hzeq, decide_false, decide_eq_false_iff_not, not_and]
    intro hz_lt_n hsmul
    have hcast : (decodeNat z : ZMod Secp256k1.n) = x :=
      Secp256k1.smul_gen_bijective.injective hsmul
    have hval : decodeNat z = x.val := by
      have := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hz_lt_n] at this
    apply hzeq
    rw [← hval, encodeNat_decodeNat_local 256 z]

/-- Non-Boolean field query point `v^(j) = (2⁻¹, ..., 1_j, ..., 2⁻¹) ∈ (ZMod q)^256` extracting
bit `j` of a unique secret from the multilinear extension of `secpVerifyOracle`. -/
noncomputable def verifyAlgBitQuery (q : ℕ) (j : Fin 256) : Fin 256 → ZMod q :=
  fun i => if i = j then (1 : ZMod q) else (2 : ZMod q)⁻¹

/-- Evaluating the multilinear extension of `secpVerifyOracle (x • G)` at the genuine non-Boolean
field point `verifyAlgBitQuery q j` yields `(2⁻¹)^255 ≠ 0` iff bit `j` of `x` is `1`, and `0` iff
bit `j` of `x` is `0`. -/
theorem multilinearExt_secpVerifyOracle_at_bitQuery (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q)
    (x : ZMod Secp256k1.n) (j : Fin 256) :
    MvPolynomial.eval (verifyAlgBitQuery q j)
        (multilinearExt q (secpVerifyOracle (x • Secp256k1.gen))) =
      if x.val.testBit j.val then ((2 : ZMod q)⁻¹) ^ 255 else 0 := by
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hhalf_sub : (1 : ZMod q) - (2 : ZMod q)⁻¹ = (2 : ZMod q)⁻¹ := by
    have hmul : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have h2 : (2 : ZMod q) = 1 + 1 := by norm_num
    have hsum : (2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹ = 1 := by
      calc (2 : ZMod q)⁻¹ + (2 : ZMod q)⁻¹ = (1 + 1) * (2 : ZMod q)⁻¹ := by ring
        _ = (2 : ZMod q) * (2 : ZMod q)⁻¹ := by rw [← h2]
        _ = 1 := hmul
    exact sub_eq_of_eq_add hsum.symm
  rw [secpVerifyOracle_eq_pointIndicator, multilinearExt_pointIndicator]
  unfold lagrangeBool
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest :
      (∏ i ∈ Finset.univ.erase j,
          MvPolynomial.eval (verifyAlgBitQuery q j)
            (if encodeNat 256 x.val i then MvPolynomial.X i else 1 - MvPolynomial.X i)) =
        ((2 : ZMod q)⁻¹) ^ 255 := by
    have hterm : ∀ i ∈ Finset.univ.erase j,
        MvPolynomial.eval (verifyAlgBitQuery q j)
          (if encodeNat 256 x.val i then MvPolynomial.X i else 1 - MvPolynomial.X i) =
          (2 : ZMod q)⁻¹ := by
      intro i hi
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      cases encodeNat 256 x.val i with
      | true => simp [verifyAlgBitQuery, hne]
      | false => simp [verifyAlgBitQuery, hne, hhalf_sub]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [hrest]
  unfold encodeNat
  cases x.val.testBit j.val with
  | true => simp [verifyAlgBitQuery]
  | false => simp [verifyAlgBitQuery]

/-- Constructive `k`-step non-Boolean algebraic oracle algorithm building bits of `x : ZMod n`. -/
noncomputable def verifyAlgBitTree (q : ℕ) :
    (k : ℕ) → (Fin (256 - k) → Bool) →
      OracleTree (Fin 256 → ZMod q) (ZMod q) (ZMod Secp256k1.n) k
  | 0, acc =>
      .done (decodeNat (fun j : Fin 256 => acc ⟨j.val, by omega⟩) : ZMod Secp256k1.n)
  | k + 1, acc =>
      .query (verifyAlgBitQuery q ⟨256 - (k + 1), by omega⟩) fun ans =>
        verifyAlgBitTree q k fun j =>
          if h : j.val < 256 - (k + 1) then acc ⟨j.val, h⟩
          else decide (ans ≠ 0)

noncomputable def verifyAlgDLogSolver (q : ℕ) :
    OracleTree (Fin 256 → ZMod q) (ZMod q) (ZMod Secp256k1.n) 256 :=
  verifyAlgBitTree q 256 (fun j => Fin.elim0 j)

private theorem verifyAlgBitTree_eval (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q)
    (x : ZMod Secp256k1.n) :
    ∀ (k : ℕ), k ≤ 256 → ∀ (acc : Fin (256 - k) → Bool),
      (∀ i : Fin (256 - k), acc i = x.val.testBit i.val) →
      (verifyAlgBitTree q k acc).eval
        (mkMultilinearOracle q (secpVerifyOracle (x • Secp256k1.gen))).query = x := by
  intro k
  induction k with
  | zero =>
      intro _ acc hacc
      simp only [verifyAlgBitTree, OracleTree.eval]
      have hbits : (fun j : Fin 256 => acc ⟨j.val, by omega⟩) = encodeNat 256 x.val := by
        funext j
        exact hacc ⟨j.val, by omega⟩
      rw [hbits, decodeNat_encodeNat 256 x.val (lt_trans (ZMod.val_lt x) Secp256k1.n_bit_bounds.2),
        ZMod.natCast_zmod_val]
  | succ k ih =>
      intro hk acc hacc
      simp only [verifyAlgBitTree, OracleTree.eval]
      apply ih (by omega)
      intro i
      by_cases hlt : i.val < 256 - (k + 1)
      · simp only [hlt, ↓reduceDIte]
        exact hacc ⟨i.val, hlt⟩
      · simp only [hlt, ↓reduceDIte]
        have hi_eq : i.val = 256 - (k + 1) := by omega
        have h2ne : (2 : ZMod q) ≠ 0 := by
          intro h0
          have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
          have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
          omega
        have hev := multilinearExt_secpVerifyOracle_at_bitQuery q hq x ⟨256 - (k + 1), by omega⟩
        have htb : x.val.testBit (256 - (k + 1)) = x.val.testBit i.val :=
          congrArg x.val.testBit hi_eq.symm
        have hval : (mkMultilinearOracle q (secpVerifyOracle (x • Secp256k1.gen))).query
            (verifyAlgBitQuery q ⟨256 - (k + 1), by omega⟩) =
            if x.val.testBit i.val then ((2 : ZMod q)⁻¹) ^ 255 else 0 := by
          dsimp only [AlgebrizingOracle.query, mkMultilinearOracle]
          exact hev.trans (by rw [htb])
        rw [hval]
        cases x.val.testBit i.val <;> simp [h2ne]

/-- **Genuine Non-Boolean Algebrizing Separation on Bitcoin's `secp256k1` Verification Oracle
(`256` Non-Boolean Algebraic Queries vs. `n - 1 > 2^255` Classical Boolean Queries):**
Over ANY prime field `ZMod q` with `q ≥ 3`:
1. The `256`-query algebraic algorithm `verifyAlgDLogSolver q` queries `Ã` strictly at
   **non-Boolean** field points `(2⁻¹, ..., 1_j, ..., 2⁻¹)` and recovers **100%** of all `n`
   private keys `x : ZMod n` from `secpVerifyOracle (x • gen)`.
2. Every classical Boolean oracle algorithm making `T` queries with `T + 1 < n` (in particular any
   `T ≤ 2 ^ 255`) **fails** to recover at least one `secp256k1` private key from `secpVerifyOracle`. -/
theorem secp256k1_verify_algebrizing_separation (q : ℕ) [Fact q.Prime] (hq : 3 ≤ q) :
    (∀ x : ZMod Secp256k1.n,
      (verifyAlgDLogSolver q).eval
        (mkMultilinearOracle q (secpVerifyOracle (x • Secp256k1.gen))).query = x) ∧
    (∀ (T : ℕ), T + 1 < Secp256k1.n →
      ∀ alg : OracleTree (Fin 256 → Bool) Bool (ZMod Secp256k1.n) T,
        ∃ x : ZMod Secp256k1.n, alg.eval (secpVerifyOracle (x • Secp256k1.gen)) ≠ x) := by
  constructor
  · intro x
    unfold verifyAlgDLogSolver
    exact verifyAlgBitTree_eval q hq x 256 (le_refl 256) (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 i)
  · intro T hT alg
    let xGuess : ZMod Secp256k1.n := alg.eval (fun _ => false)
    let queriedScalars : Finset (ZMod Secp256k1.n) :=
      Finset.univ.image (fun t : Fin T =>
        (decodeNat (oracleQueries (fun _ => false) alg t) : ZMod Secp256k1.n))
    let bad : Finset (ZMod Secp256k1.n) := insert xGuess queriedScalars
    have hbad_lt : bad.card < Fintype.card (ZMod Secp256k1.n) := by
      calc bad.card ≤ queriedScalars.card + 1 := Finset.card_insert_le _ _
        _ ≤ T + 1 := by
            have hq : queriedScalars.card ≤ (Finset.univ : Finset (Fin T)).card :=
              Finset.card_image_le
            simp only [Finset.card_univ, Fintype.card_fin] at hq
            omega
        _ < Secp256k1.n := hT
        _ = Fintype.card (ZMod Secp256k1.n) := (ZMod.card Secp256k1.n).symm
    have hne : (Finset.univ \ bad).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (ZMod Secp256k1.n)) ⊆ bad :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_sdiff] at hx
    refine ⟨x, ?_⟩
    have hagree : ∀ t : Fin T,
        (fun _ => false) (oracleQueries (fun _ => false) alg t) =
        secpVerifyOracle (x • Secp256k1.gen) (oracleQueries (fun _ => false) alg t) := by
      intro t
      symm
      rw [secpVerifyOracle_eq_pointIndicator, pointIndicator, decide_eq_false_iff_not]
      intro heq
      have hcast : (decodeNat (oracleQueries (fun _ => false) alg t) : ZMod Secp256k1.n) = x := by
        rw [heq, decodeNat_encodeNat 256 x.val
          (lt_trans (ZMod.val_lt x) Secp256k1.n_bit_bounds.2), ZMod.natCast_zmod_val]
      have hmem : x ∈ queriedScalars := by
        rw [← hcast]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
      exact hx.2 (Finset.mem_insert_of_mem hmem)
    rw [← oracleTree_eval_eq_of_agree_on_queries (fun _ => false)
      (secpVerifyOracle (x • Secp256k1.gen)) alg hagree]
    intro hEq
    exact hx.2 (hEq ▸ Finset.mem_insert_self xGuess queriedScalars)

/-! ## 5. Fact B.1: Adaptive Information-Theoretic Query Bounds (`RhoFloor.Compression`) -/

/-- **General Adaptive Algebraic-Query Bound (`algebrization_poly_query_bound`):**
For ANY prime `q`, ANY finite secret space `α`, ANY family of degree-`≤ D` algebraic oracles
`family : α → AlgebrizingOracle m q D`, and ANY adaptive `T`-query algebraic oracle algorithm
`alg : OracleTree (Fin m → ZMod q) (ZMod q) α T`:
1. `alg` recovers **at most `q ^ T`** secrets `s : α`;
2. Exact recovery of all secrets in `α` forces **`Fintype.card α ≤ q ^ T`**;
3. Whenever `q ^ T < Fintype.card α`, there exist two distinct secrets `s₁ ≠ s₂` producing the
   **exact same adaptive `T`-query transcript** (and therefore identical output on `alg`). -/
theorem algebrization_poly_query_bound {α : Type} [Fintype α] [DecidableEq α]
    {m q D T : ℕ} [Fact q.Prime]
    (family : α → AlgebrizingOracle m q D)
    (alg : OracleTree (Fin m → ZMod q) (ZMod q) α T) :
    ((Finset.univ.filter fun s : α => alg.eval (family s).query = s).card ≤ q ^ T) ∧
    ((∀ s : α, alg.eval (family s).query = s) → Fintype.card α ≤ q ^ T) ∧
    (q ^ T < Fintype.card α →
      ∃ s₁ s₂ : α, s₁ ≠ s₂ ∧
        oracleTranscript (family s₁).query alg = oracleTranscript (family s₂).query alg ∧
        alg.eval (family s₁).query = alg.eval (family s₂).query) := by
  let enc : α → (Fin T → ZMod q) := fun s => oracleTranscript (family s).query alg
  let dec : (Fin T → ZMod q) → α := evalFromTranscript alg
  have hdec : ∀ s : α, dec (enc s) = alg.eval (family s).query :=
    fun s => evalFromTranscript_oracleTranscript (family s).query alg
  have hcard_cod : Fintype.card (Fin T → ZMod q) = q ^ T := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  refine ⟨?_, ?_, ?_⟩
  · have hrec := Compression.card_recovered_le enc dec
    rw [hcard_cod] at hrec
    simpa only [hdec] using hrec
  · intro hall
    have hloss := Compression.lossless_incompressibility enc dec (fun s => by rw [hdec, hall s])
    rwa [hcard_cod] at hloss
  · intro hlt
    have hlt' : Fintype.card (Fin T → ZMod q) < Fintype.card α := by rwa [hcard_cod]
    obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hlt'
    refine ⟨s₁, s₂, hne, heq, ?_⟩
    rw [← hdec s₁, ← hdec s₂, heq]

/-- **Adaptive Hidden-Point Recovery Bound (`algebrization_secret_recovery_bound`):**
Even though 1 non-Boolean field query detects `δ_a ≠ 0`, **recovering** the hidden `m`-bit secret
`a ∈ {0, 1}^m` from `T` adaptive field queries to `multilinearExt q (pointIndicator a)` succeeds
on **at most `q ^ T` out of `2 ^ m` secrets**, so exact recovery of all `2 ^ m` secrets requires
**`2 ^ m ≤ q ^ T`**. -/
theorem algebrization_secret_recovery_bound {m q T : ℕ} [Fact q.Prime]
    (alg : OracleTree (Fin m → ZMod q) (ZMod q) (Fin m → Bool) T) :
    ((Finset.univ.filter fun a : Fin m → Bool =>
        alg.eval (mkMultilinearOracle q (pointIndicator a)).query = a).card ≤ q ^ T) ∧
    ((∀ a : Fin m → Bool,
        alg.eval (mkMultilinearOracle q (pointIndicator a)).query = a) → 2 ^ m ≤ q ^ T) := by
  have h := algebrization_poly_query_bound
    (family := fun a : Fin m → Bool => mkMultilinearOracle q (pointIndicator a)) alg
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  exact ⟨h.1, fun hall => hcard ▸ h.2.1 hall⟩

/-- **Hidden-Secret & Arbitrary-Boolean-Oracle Impossibility (`algebrization_hidden_secret_recovery_bound`):**
1. If `q ^ T < 2 ^ m`, NO adaptive `T`-query algebraic algorithm querying `multilinearExt q (δ_a)`
   can recover every `m`-bit secret `a`.
2. For arbitrary `m`-variable Boolean oracles `f : TruthTable m`, whenever `q ^ T < 2 ^ (2 ^ m)`
   (e.g., polynomial queries `T = poly(m)` over any polynomial-size field `q = poly(m)`), NO
   adaptive `T`-query algorithm can distinguish all Boolean oracles — there always exist two
   distinct Boolean oracles `f₁ ≠ f₂` with identical `T`-query algebraic transcripts! -/
theorem algebrization_hidden_secret_recovery_bound {m q T : ℕ} [Fact q.Prime] :
    (q ^ T < 2 ^ m →
      ¬ ∃ alg : OracleTree (Fin m → ZMod q) (ZMod q) (Fin m → Bool) T,
          ∀ a : Fin m → Bool, alg.eval (mkMultilinearOracle q (pointIndicator a)).query = a) ∧
    (q ^ T < 2 ^ (2 ^ m) →
      ∀ (Out : Type) (alg : OracleTree (Fin m → ZMod q) (ZMod q) Out T),
        ∃ f₁ f₂ : TruthTable m, f₁ ≠ f₂ ∧
          oracleTranscript (mkMultilinearOracle q f₁).query alg =
            oracleTranscript (mkMultilinearOracle q f₂).query alg ∧
          alg.eval (mkMultilinearOracle q f₁).query =
            alg.eval (mkMultilinearOracle q f₂).query) := by
  refine ⟨?_, ?_⟩
  · rintro hlt ⟨alg, hall⟩
    have hle := (algebrization_secret_recovery_bound alg).2 hall
    omega
  · intro hlt Out alg
    let enc : TruthTable m → (Fin T → ZMod q) :=
      fun f => oracleTranscript (mkMultilinearOracle q f).query alg
    have hcard_dom : Fintype.card (TruthTable m) = 2 ^ (2 ^ m) := by
      simp [TruthTable]
    have hcard_cod : Fintype.card (Fin T → ZMod q) = q ^ T := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hlt' : Fintype.card (Fin T → ZMod q) < Fintype.card (TruthTable m) := by
      rw [hcard_dom, hcard_cod]
      exact hlt
    obtain ⟨f₁, f₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hlt'
    refine ⟨f₁, f₂, hne, heq, ?_⟩
    rw [← evalFromTranscript_oracleTranscript (mkMultilinearOracle q f₁).query alg,
        ← evalFromTranscript_oracleTranscript (mkMultilinearOracle q f₂).query alg]
    exact congrArg (evalFromTranscript alg) heq

/-! ## 6. Fact B.2: Field-Independent Linear-Algebra Dimension Bound on `MultilinearSpace` -/

/-- The `ZMod q`-vector space of all `m`-variable multilinear polynomials over `ZMod q`:
`{ P ∈ 𝔽_q[X₁, ..., X_m] | ∀ i, deg_{X_i}(P) ≤ 1 }`. -/
def MultilinearSpace (m q : ℕ) : Submodule (ZMod q) (MvPolynomial (Fin m) (ZMod q)) where
  carrier := { P | ∀ i : Fin m, P.degreeOf i ≤ 1 }
  zero_mem' := fun i => by simp
  add_mem' := fun {P Q} hP hQ i =>
    le_trans (MvPolynomial.degreeOf_add_le i P Q) (max_le (hP i) (hQ i))
  smul_mem' := fun c {P} hP i => by
    rw [MvPolynomial.smul_eq_C_mul]
    calc (MvPolynomial.C c * P).degreeOf i
        ≤ (MvPolynomial.C c).degreeOf i + P.degreeOf i := MvPolynomial.degreeOf_mul_le i _ _
      _ = P.degreeOf i := by simp
      _ ≤ 1 := hP i

/-- Explicit `ZMod q`-linear isomorphism between `MultilinearSpace m q` and all `ZMod q`-valued
functions on the Boolean hypercube `(Fin m → Bool) → ZMod q` via Lagrange interpolation. -/
noncomputable def multilinearEquivFun (m q : ℕ) :
    MultilinearSpace m q ≃ₗ[ZMod q] ((Fin m → Bool) → ZMod q) where
  toFun P a := MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0) P.1
  map_add' P Q := by
    funext a
    simp
  map_smul' c P := by
    funext a
    simp [MvPolynomial.smul_eq_C_mul]
  invFun g :=
    ⟨∑ a : Fin m → Bool, MvPolynomial.C (g a) * lagrangeBool q a, by
      intro i
      refine degreeOf_finset_sum_le Finset.univ _ i 1 fun a _ => ?_
      calc (MvPolynomial.C (g a) * lagrangeBool q a).degreeOf i
          ≤ (MvPolynomial.C (g a)).degreeOf i + (lagrangeBool q a).degreeOf i :=
            MvPolynomial.degreeOf_mul_le i _ _
        _ = (lagrangeBool q a).degreeOf i := by simp
        _ ≤ 1 := lagrangeBool_degreeOf_le q a i⟩
  left_inv P := by
    apply Subtype.ext
    exact (multilinear_lagrange_expansion q P.1 P.2).symm
  right_inv g := by
    funext x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, lagrangeBool_eval_bool]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hax
      simp [Ne.symm hax]
    · intro hx
      exact absurd (Finset.mem_univ x) hx

noncomputable instance instFintypeMultilinearSpace (m q : ℕ) [NeZero q] :
    Fintype (MultilinearSpace m q) :=
  Fintype.ofEquiv ((Fin m → Bool) → ZMod q) (multilinearEquivFun m q).symm.toEquiv

/-- Exact vector-space dimension: `dim_{𝔽_q}(MultilinearSpace m q) = 2 ^ m`. -/
theorem finrank_multilinearSpace (m q : ℕ) [Fact q.Prime] :
    Module.finrank (ZMod q) (MultilinearSpace m q) = 2 ^ m := by
  rw [(multilinearEquivFun m q).finrank_eq, Module.finrank_fintype_fun_eq_card]
  simp

/-- Exact cardinality: `|MultilinearSpace m q| = q ^ (2 ^ m)`. -/
theorem card_multilinearSpace (m q : ℕ) [NeZero q] :
    Fintype.card (MultilinearSpace m q) = q ^ (2 ^ m) := by
  rw [Fintype.card_congr (multilinearEquivFun m q).toEquiv]
  simp [ZMod.card]

/-- Linear evaluation map sending each multilinear polynomial `P ∈ MultilinearSpace m q` to its
vector of values `(P(v₁), ..., P(v_T)) ∈ (Fin T → ZMod q)` at `T` arbitrary field queries. -/
noncomputable def evalQueriesLinear (m q T : ℕ) (queries : Fin T → Fin m → ZMod q) :
    MultilinearSpace m q →ₗ[ZMod q] (Fin T → ZMod q) where
  toFun P t := MvPolynomial.eval (queries t) P.1
  map_add' P Q := by
    funext t
    simp
  map_smul' c P := by
    funext t
    simp [MvPolynomial.smul_eq_C_mul]

/-- **Field-Independent Linear-Algebra Dimension & Fiber Indistinguishability Bound
(`algebrization_subspace_indistinguishable`):**
For ANY prime `q` (no matter how huge!), ANY dimension `m`, and ANY `T` field queries
`queries : Fin T → Fin m → ZMod q`:
1. **Kernel Dimension Floor:** `2 ^ m - T ≤ finrank (ker (evalQueriesLinear m q T queries))`;
2. **Nonzero Vanishing Witness:** whenever `T < 2 ^ m`, there exists a **nonzero** multilinear
   polynomial `P ∈ MultilinearSpace m q` (`P ≠ 0`, and non-vanishing on `{0, 1}^m`!) that vanishes
   on ALL `T` field queries (`∀ t, P.eval (queries t) = 0`);
3. **Exponential Fiber Indistinguishability:** for EVERY multilinear polynomial
   `P₀ : MultilinearSpace m q`, at least **`q ^ (2 ^ m - T)`** distinct multilinear polynomials
   produce the **exact same answers** on all `T` field queries! -/
theorem algebrization_subspace_indistinguishable (q : ℕ) [Fact q.Prime]
    (m T : ℕ) (queries : Fin T → Fin m → ZMod q) :
    (2 ^ m - T ≤ Module.finrank (ZMod q) (LinearMap.ker (evalQueriesLinear m q T queries))) ∧
    (T < 2 ^ m →
      ∃ P : MvPolynomial (Fin m) (ZMod q),
        (∀ i : Fin m, P.degreeOf i ≤ 1) ∧
        P ≠ 0 ∧
        (∃ a : Fin m → Bool,
          MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0) P ≠ 0) ∧
        ∀ t : Fin T, MvPolynomial.eval (queries t) P = 0) ∧
    (∀ P₀ : MultilinearSpace m q,
      open Classical in
      q ^ (2 ^ m - T) ≤
        (Finset.univ.filter fun P : MultilinearSpace m q =>
          ∀ t : Fin T, MvPolynomial.eval (queries t) P.1 =
            MvPolynomial.eval (queries t) P₀.1).card) := by
  classical
  set L := evalQueriesLinear m q T queries with hL_def
  have hfin_dom : Module.Finite (ZMod q) (MultilinearSpace m q) :=
    Module.Finite.equiv (multilinearEquivFun m q).symm
  have hrn : Module.finrank (ZMod q) (LinearMap.range L) +
      Module.finrank (ZMod q) (LinearMap.ker L) = 2 ^ m := by
    rw [LinearMap.finrank_range_add_finrank_ker L, finrank_multilinearSpace m q]
  have hrange_le : Module.finrank (ZMod q) (LinearMap.range L) ≤ T := by
    calc Module.finrank (ZMod q) (LinearMap.range L)
        ≤ Module.finrank (ZMod q) (Fin T → ZMod q) := Submodule.finrank_le (LinearMap.range L)
      _ = T := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker_dim : 2 ^ m - T ≤ Module.finrank (ZMod q) (LinearMap.ker L) := by omega
  refine ⟨hker_dim, ?_, ?_⟩
  · intro hT
    have hker_pos : 0 < Module.finrank (ZMod q) (LinearMap.ker L) := by omega
    have hne_bot : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      omega
    obtain ⟨P, hP_mem, hP_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hP1_ne : P.1 ≠ 0 := fun h0 => hP_ne (Subtype.ext h0)
    have hbool_ne : ∃ a : Fin m → Bool,
        MvPolynomial.eval (fun i => if a i then (1 : ZMod q) else 0) P.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : P.1 = 0 := by
        rw [multilinear_lagrange_expansion q P.1 P.2]
        simp [hall]
      exact hP1_ne hzero
    have hvanish : ∀ t : Fin T, MvPolynomial.eval (queries t) P.1 = 0 := fun t =>
      congrFun (LinearMap.mem_ker.mp hP_mem) t
    exact ⟨P.1, P.2, hP1_ne, hbool_ne, hvanish⟩
  · intro P₀
    have hcard_ker : Fintype.card (LinearMap.ker L) =
        q ^ Module.finrank (ZMod q) (LinearMap.ker L) := by
      rw [Module.card_eq_pow_finrank (K := ZMod q) (V := LinearMap.ker L), ZMod.card]
    let shift : LinearMap.ker L → MultilinearSpace m q := fun K => P₀ + K.1
    have hshift_inj : Function.Injective shift := by
      intro K₁ K₂ hEq
      apply Subtype.ext
      exact add_left_cancel hEq
    have hshift_mem : ∀ K : LinearMap.ker L,
        shift K ∈ Finset.univ.filter fun P : MultilinearSpace m q =>
          ∀ t : Fin T, MvPolynomial.eval (queries t) P.1 =
            MvPolynomial.eval (queries t) P₀.1 := by
      intro K
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun t => ?_⟩
      have hK0 : MvPolynomial.eval (queries t) K.1.1 = 0 :=
        congrFun (LinearMap.mem_ker.mp K.2) t
      change MvPolynomial.eval (queries t) (P₀.1 + K.1.1) = MvPolynomial.eval (queries t) P₀.1
      rw [map_add, hK0, add_zero]
    have hsub : Finset.univ.image shift ⊆
        Finset.univ.filter fun P : MultilinearSpace m q =>
          ∀ t : Fin T, MvPolynomial.eval (queries t) P.1 =
            MvPolynomial.eval (queries t) P₀.1 := by
      intro P hP
      rw [Finset.mem_image] at hP
      obtain ⟨K, _, rfl⟩ := hP
      exact hshift_mem K
    have hq_pos : 0 < q := (Fact.out : q.Prime).pos
    calc q ^ (2 ^ m - T)
        ≤ q ^ Module.finrank (ZMod q) (LinearMap.ker L) := Nat.pow_le_pow_right hq_pos hker_dim
      _ = Fintype.card (LinearMap.ker L) := hcard_ker.symm
      _ = (Finset.univ.image shift).card := by
          rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_univ]
      _ ≤ (Finset.univ.filter fun P : MultilinearSpace m q =>
            ∀ t : Fin T, MvPolynomial.eval (queries t) P.1 =
              MvPolynomial.eval (queries t) P₀.1).card :=
          Finset.card_le_card hsub

/-- **Adaptive Subspace Indistinguishability (`algebrization_adaptive_indistinguishable`):**
Lifts `algebrization_subspace_indistinguishable` from fixed queries to **arbitrary adaptive**
`T`-query algorithms `alg : OracleTree (Fin m → ZMod q) (ZMod q) Out T`:
1. For EVERY `P₀ : MultilinearSpace m q`, at least **`q ^ (2 ^ m - T)`** distinct multilinear
   polynomials `P : MultilinearSpace m q` produce the **exact same adaptive output** on `alg`;
2. Whenever `T < 2 ^ m`, there exists a **nonzero** multilinear polynomial `P ≠ 0` that `alg`
   cannot distinguish from the identically zero polynomial `0`! -/
theorem algebrization_adaptive_indistinguishable {Out : Type}
    (q : ℕ) [Fact q.Prime] (m T : ℕ)
    (alg : OracleTree (Fin m → ZMod q) (ZMod q) Out T) :
    (∀ P₀ : MultilinearSpace m q,
      open Classical in
      q ^ (2 ^ m - T) ≤
        (Finset.univ.filter fun P : MultilinearSpace m q =>
          alg.eval (fun v => MvPolynomial.eval v P.1) =
            alg.eval (fun v => MvPolynomial.eval v P₀.1)).card) ∧
    (T < 2 ^ m →
      ∃ P : MvPolynomial (Fin m) (ZMod q),
        (∀ i : Fin m, P.degreeOf i ≤ 1) ∧
        P ≠ 0 ∧
        alg.eval (fun v => MvPolynomial.eval v P) =
          alg.eval (fun _ => (0 : ZMod q))) := by
  classical
  refine ⟨?_, ?_⟩
  · intro P₀
    let queries : Fin T → Fin m → ZMod q :=
      oracleQueries (fun v => MvPolynomial.eval v P₀.1) alg
    have hsub := (algebrization_subspace_indistinguishable q m T queries).2.2 P₀
    refine le_trans hsub (Finset.card_le_card ?_)
    intro P hP
    rw [Finset.mem_filter] at hP ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    symm
    exact oracleTree_eval_eq_of_agree_on_queries
      (fun v => MvPolynomial.eval v P₀.1)
      (fun v => MvPolynomial.eval v P.1)
      alg
      (fun t => (hP.2 t).symm)
  · intro hT
    let queries : Fin T → Fin m → ZMod q := oracleQueries (fun _ => (0 : ZMod q)) alg
    obtain ⟨P, hdeg, hne, _, hvanish⟩ :=
      (algebrization_subspace_indistinguishable q m T queries).2.1 hT
    refine ⟨P, hdeg, hne, ?_⟩
    symm
    exact oracleTree_eval_eq_of_agree_on_queries
      (fun _ => (0 : ZMod q))
      (fun v => MvPolynomial.eval v P)
      alg
      (fun t => (hvanish t).symm)

/-! ## 7. Unified Three-Wall Barrier Registry -/

/-- **Unified Three-Wall Complexity Barrier Registry (`three_barriers_registry`):**
Packages all three classical complexity-theoretic barriers — machine-checked unconditionally in
`rhofloor` around the Blank Center of `secp256k1` / `AsymptoticExpECDLP`:

1. **Wall 1 — Baker–Gill–Solovay Relativization (1975):**
   Relative to a black-box discrete-log oracle `O`, a 1-query algorithm solves `100%` of
   Bitcoin's `secp256k1` ECDLP instances (`NaturalProofs.relativized_secp256k1_one_query`).
2. **Wall 2 — Aaronson–Wigderson Algebrization (2009):**
   * *(Collapse)* Over every prime field `ZMod q`, an explicit degree-`≤ 513` multilinear
     algebrizing oracle solves `100%` of `secp256k1` ECDLP in 1 algebraic query
     (`algebrizing_secp256k1_one_query`).
   * *(Subspace Indistinguishability)* Over every prime field `ZMod q`, any `T < 2 ^ m` field
     queries leave a `(≥ 2 ^ m - T)`-dimensional kernel of nonzero multilinear extensions
     vanishing on all `T` queries (`algebrization_subspace_indistinguishable`).
3. **Wall 3 — Razborov–Rudich Natural Proofs (1997):**
   * *(Constructive PRF Break)* Every natural property separating size-`s` circuits breaks every
     size-`s` PRF family (`NaturalProofs.razborov_rudich_natural_proofs_barrier`).
   * *(Impossibility)* Whenever secure size-`s` PRFs exist (e.g. Naor–Reingold from DDH/ECDLP),
     no natural proof can establish a size-`s` Boolean circuit lower bound
     (`NaturalProofs.no_natural_proof_of_prf`). -/
theorem three_barriers_registry :
    -- Wall 1: Relativization on `secp256k1`
    (∃ O : Secp256k1.Subgroup → ZMod Secp256k1.n,
      ∀ x : ZMod Secp256k1.n, (oneQueryDLogSolver (x • Secp256k1.gen)).eval O = x) ∧
    -- Wall 2: Algebrization (1-query `secp256k1` collapse + linear-algebra kernel floor)
    ((∀ (q : ℕ) [Fact q.Prime],
        ∃ O : AlgebrizingVecOracle 513 256 q 513,
          (∀ j : Fin 256, ∀ i : Fin 513, (O.ext j).degreeOf i ≤ 1) ∧
          ∀ x : ZMod Secp256k1.n,
            (oneQueryAlgDLogSolver q (x • Secp256k1.gen)).eval O.query = x) ∧
      (∀ (q : ℕ) [Fact q.Prime] (m T : ℕ) (queries : Fin T → Fin m → ZMod q),
        2 ^ m - T ≤ Module.finrank (ZMod q) (LinearMap.ker (evalQueriesLinear m q T queries)) ∧
        (T < 2 ^ m →
          ∃ P : MvPolynomial (Fin m) (ZMod q),
            (∀ i : Fin m, P.degreeOf i ≤ 1) ∧
            P ≠ 0 ∧
            ∀ t : Fin T, MvPolynomial.eval (queries t) P = 0))) ∧
    -- Wall 3: Razborov–Rudich Natural Proofs Barrier
    ((∀ {m K pNum pDen t s : ℕ} (P : TruthTable m → Prop),
        IsNaturalProperty P pNum pDen t s →
        ∀ (F : Fin K → TruthTable m), (∀ k : Fin K, ComputableInSize s (F k)) →
          ∃ D : BoolCircuit (2 ^ m) 1,
            D.size ≤ t ∧
            prfAcceptCount D F = 0 ∧
            pNum * Fintype.card (TruthTable m) ≤ pDen * randAcceptCount D ∧
            BreaksPRF D F pNum pDen) ∧
      (∀ {m K pNum pDen t s : ℕ} (F : Fin K → TruthTable m),
        (∀ k : Fin K, ComputableInSize s (F k)) →
        IsSecurePRF F t pNum pDen →
        ¬ ∃ P : TruthTable m → Prop, IsNaturalProperty P pNum pDen t s)) := by
  refine ⟨relativized_secp256k1_one_query, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro q _
    exact algebrizing_secp256k1_one_query q
  · intro q _ m T queries
    have h := algebrization_subspace_indistinguishable q m T queries
    refine ⟨h.1, fun hT => ?_⟩
    obtain ⟨P, hdeg, hne, _, hvanish⟩ := h.2.1 hT
    exact ⟨P, hdeg, hne, hvanish⟩
  · intro m K pNum pDen t s P hNat F hF_small
    exact razborov_rudich_natural_proofs_barrier P hNat F hF_small
  · intro m K pNum pDen t s F hF_small hF_sec
    exact no_natural_proof_of_prf F hF_small hF_sec

end RhoFloor.AlgebrizationBarrier
