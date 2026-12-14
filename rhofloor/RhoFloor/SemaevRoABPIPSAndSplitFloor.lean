module

public import RhoFloor.SemaevS3S4Identities
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Unconditional Exponential Any-Order `roABP-IPS`, Non-Affine Encoding, Split-Semaev, & Symmetrized-Semaev Lower Bounds on `secp256k1` and `NIST P-521`

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`) upgrades Semaev `S₃`/`S₄` proof-complexity
hardness from dynamic Polynomial Calculus / Gröbner bases to **algebraic Ideal Proof System
(`IPS_lin`)** lower bounds over arbitrary prime fields (and literal `secp256k1` / `NIST P-521`):

1. **Section 1 — Greedy Independent Set & Partial-Fraction Evaluation-Matrix Rank Engine:**
   * `greedy_indep_set_card`: any symmetric graph on a finite set `S` of maximum degree `≤ Δ`
     contains an independent set `I ⊆ S` with `S.card ≤ (Δ + 1) * I.card`.
   * `partial_fraction_linIndep`: over ANY field `K`, for pairwise-coprime non-constant
     polynomials `P_i ∈ K[X]` (`1 ≤ deg P_i ≤ d`) avoiding a finite set `B ⊆ K` with
     `d * (|J| - 1) < |B|`, the reciprocal evaluation vectors `y ↦ (P_i(y))⁻¹` on `B` are
     **linearly independent** over `K`.
   * `partial_fraction_factorRank_lb` & `partial_fraction_matrixRank_lb`: unconditional rank
     lower bound `min k ((B.card + d - 1) / d) ≤ rank([P_i(y)⁻¹])`.
   * `normalizedFactors_noncoprime_card_le`: unified `AdjoinRoot` + `normalizedFactors`
     coprimality degree bound avoiding algebraic closures over EVERY field `K`.

2. **Section 2 — Universal Evaluation-Matrix Rank Floors for `1/S₃`, `1/S₃^sym`, and `1/S₄`:**
   * `semaevS3_inv_evalMatrix_rank_lb`: over EVERY field `K` (`2 ≠ 0`), any non-2-torsion
     `x_R` (`x_R³ + a x_R + b ≠ 0`), and ANY sets `A₁, A₂ ⊆ K` avoiding `S₃ = 0`:
     `min (((A₁.erase x_R).card + 2) / 3) ((A₂.card + 1) / 2) ≤ rank([S₃(x₁, x₂, x_R)⁻¹])`.
   * `semaevS3Sym_inv_evalMatrix_rank_lb`: exact symmetrized Semaev identity
     `S₃(x₁, x₂, x_R) = S₃^sym(x₁ + x₂, x₁ x₂, x_R)` and unconditional rank floor
     `min ((E₁.card + 2) / 3) ((E₂.card + 1) / 2) ≤ rank([S₃^sym(e₁, e₂, x_R)⁻¹])` for `x_R ≠ 0`.
   * `semaevS4_inv_evalMatrix_rank_lb`: using our exact resultant factorizations at roots of
     `S₃(y, c₀, x_R) = 0`, proves `S₄(X, c₀, y, x_R) ≠ 0` over EVERY field extension `L/K`
     and EVERY `y ∈ L`, yielding
     `min ((A₁.card - 2 + 12) / 13) ((A₂.card + 3) / 4) ≤ rank([S₄(x₁, c₀, x₂, x_R)⁻¹])`.

3. **Section 3 — Unconditional Any-Order `roABP-IPS`, Set-Multilinear `ΣΠΣ`-IPS, & Arbitrary
   Non-Affine Factor-Base Encodings:**
   * Defines `CutRoABP`, `AnyOrderRoABP`, `SetMultilinearSPS`, and `FunctionalIPSLin`.
   * Proves `midpoint_partition_freezing` for EVERY permutation `ord : (Fin k ⊕ Fin k) ≃ Fin (2 * k)`
     and EVERY injective (possibly arbitrarily nonlinear / lookup-table!) encodings
     `enc₁, enc₂ : (Fin k → Bool) → K`.
   * `anyOrder_roABP_IPS_S3_lb`, `anyOrder_roABP_IPS_S3Sym_lb`, `anyOrder_roABP_IPS_S4_lb`:
     exponential width lower bounds under **EVERY** variable ordering and **EVERY** injective
     factor-base encoding.

4. **Section 4 — Split Semaev (`m`-Way Tree Splitting with Auxiliary Variables) Lockout:**
   * `splitSemaev_reduces_to_S3` & `splitSemaevChain_reduces_to_S3`: introducing auxiliary
     splitting variables `u` (`S₃(x₁, x₂, u) = 0, S₃(x₃, x_R, u) = 0`) — whether `u` is a free
     field variable or bit-encoded — admits an exact zero-overhead specialization `(x₃, u) ↦ (c₀, u₀)`
     killing `S₃(c₀, x_R, u₀) = 0` identically and preserving `roABP` width, preserving the full
     exponential any-order `roABP-IPS` lower bound (`splitSemaev_anyOrder_roABP_IPS_lb`).

5. **Section 5 — Concrete Kernel-Certified `secp256k1` and `NIST P-521` Theorems:**
   * Unconditional exponential lower bounds on literal `secp256k1` (`ZMod Secp256k1.p`) and
     `NIST P-521` (`ZMod p521_p`) for `S₃`, `S₃^sym`, `S₄`, and Split `S₄`:
     - `secp256k1` `S₃` / `S₃^sym` (`k = 85`): block width `> 2^83`, **any-order** width `> 2^41`.
     - `NIST P-521` `S₃` / `S₃^sym` (`k = 174`): block width `> 2^172`, **any-order** width `> 2^85`.
     - `secp256k1` `S₄` (`k = 64`): block width `> 2^60`, **any-order** width `> 2^28`
       (Split `S₄`: block `> 2^62`, any-order `> 2^30`).
     - `NIST P-521` `S₄` (`k = 130`): block width `> 2^126`, **any-order** width `> 2^61`
       (Split `S₄`: block `> 2^128`, any-order `> 2^63`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.SemaevRoABPIPSAndSplitFloor

open Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.SemaevS3S4Identities

/-! ## Section 1: Greedy Independent Set & Partial-Fraction Evaluation-Matrix Rank Engine -/

/-- **Greedy Independent Set Lemma:**
Any finite set `S` equipped with a symmetric adjacency relation `adj` of maximum degree `≤ Δ`
contains a pairwise non-adjacent subset `I ⊆ S` with `S.card ≤ (Δ + 1) * I.card`. -/
theorem greedy_indep_set_card {ι : Type*} [DecidableEq ι]
    (adj : ι → ι → Prop) [DecidableRel adj]
    (hsym : ∀ x y, adj x y → adj y x)
    (Δ : ℕ) (S : Finset ι)
    (hdeg : ∀ x ∈ S, (S.filter (fun y => y ≠ x ∧ adj x y)).card ≤ Δ) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬ adj x y) ∧ S.card ≤ (Δ + 1) * I.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨u, hu⟩ := hne
      let N := S.filter (fun y => y ≠ u ∧ adj u y)
      let S' := (S.erase u) \ N
      have hS'_sub : S' ⊆ S := by
        intro x hx
        exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hx).1
      have hS'_lt : S'.card < n := by
        rw [← hcard]
        have hsub : S' ⊆ S.erase u := Finset.sdiff_subset
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hu)
      have hdeg' : ∀ x ∈ S', (S'.filter (fun y => y ≠ x ∧ adj x y)).card ≤ Δ := by
        intro x hx
        have hxS : x ∈ S := hS'_sub hx
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub)) (hdeg x hxS)
      obtain ⟨I', hI'_sub, hI'_indep, hI'_card⟩ := ih S'.card hS'_lt S' hdeg' rfl
      refine ⟨insert u I', ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxI'
        · exact hu
        · exact hS'_sub (hI'_sub hxI')
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxI' <;>
        rcases Finset.mem_insert.mp hy with rfl | hyI'
        · exact absurd rfl hxy
        · have hyS' : y ∈ S' := hI'_sub hyI'
          have hy_not_N : y ∉ N := (Finset.mem_sdiff.mp hyS').2
          intro hadj
          exact hy_not_N (Finset.mem_filter.mpr ⟨hS'_sub hyS', hxy.symm, hadj⟩)
        · have hxS' : x ∈ S' := hI'_sub hxI'
          have hx_not_N : x ∉ N := (Finset.mem_sdiff.mp hxS').2
          intro hadj
          exact hx_not_N (Finset.mem_filter.mpr ⟨hS'_sub hxS', hxy, hsym x y hadj⟩)
        · exact hI'_indep x hxI' y hyI' hxy
      · have hu_notin : u ∉ I' := by
          intro huI'
          have huS' := hI'_sub huI'
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp huS').1).1 rfl
        have hcover : S ⊆ insert u (N ∪ S') := by
          intro x hx
          by_cases hxu : x = u
          · exact Finset.mem_insert.mpr (Or.inl hxu)
          · apply Finset.mem_insert.mpr; right
            by_cases hxN : x ∈ N
            · exact Finset.mem_union.mpr (Or.inl hxN)
            · exact Finset.mem_union.mpr
                (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxu, hx⟩, hxN⟩))
        have hScard : S.card ≤ 1 + N.card + S'.card := by
          calc S.card ≤ (insert u (N ∪ S')).card := Finset.card_le_card hcover
            _ ≤ (N ∪ S').card + 1 := Finset.card_insert_le _ _
            _ ≤ N.card + S'.card + 1 := Nat.add_le_add_right (Finset.card_union_le N S') 1
            _ = 1 + N.card + S'.card := by omega
        have hNle : N.card ≤ Δ := hdeg u hu
        rw [Finset.card_insert_of_notMem hu_notin, ← hcard]
        calc S.card ≤ 1 + Δ + (Δ + 1) * I'.card := by linarith
          _ = (Δ + 1) * (I'.card + 1) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, fun _ hx => (Finset.notMem_empty _ hx).elim,
        by rw [← hcard]; simp⟩

/-- Constructive rank-`r` factorization of a matrix `M : Matrix m n K`. -/
def HasFactorRank {K m n : Type*} [CommSemiring K] (M : Matrix m n K) (r : ℕ) : Prop :=
  ∃ (L : m → Fin r → K) (R : Fin r → n → K), ∀ i j, M i j = ∑ t : Fin r, L i t * R t j

/-- Restriction of a rank-`r` factorization to a submatrix preserves `HasFactorRank`. -/
theorem hasFactorRank_submatrix {K m₁ n₁ m₂ n₂ : Type*} [CommSemiring K]
    {M : Matrix m₁ n₁ K} {r : ℕ} (h : HasFactorRank M r)
    (f : m₂ → m₁) (g : n₂ → n₁) :
    HasFactorRank (M.submatrix f g) r := by
  obtain ⟨L, R, hLR⟩ := h
  exact ⟨fun i t => L (f i) t, fun t j => R t (g j), fun i j => hLR (f i) (g j)⟩

/-- Transpose preserves `HasFactorRank`. -/
theorem hasFactorRank_transpose {K m n : Type*} [CommSemiring K]
    {M : Matrix m n K} {r : ℕ} (h : HasFactorRank M r) :
    HasFactorRank M.transpose r := by
  obtain ⟨L, R, hLR⟩ := h
  refine ⟨fun j t => R t j, fun t i => L i t, fun j i => ?_⟩
  simp only [Matrix.transpose_apply, hLR i j]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

/-- Any linearly independent family of `m` rows of a matrix `M` with `HasFactorRank M r`
forces `m ≤ r` over ANY field `K`. -/
theorem card_le_of_linIndep_rows_hasFactorRank {K m n : Type*} [Field K] [Fintype m]
    {M : Matrix m n K} {r : ℕ}
    (hlin : ∀ c : m → K, (∀ j : n, ∑ i : m, c i * M i j = 0) → ∀ i : m, c i = 0)
    (hfac : HasFactorRank M r) :
    Fintype.card m ≤ r := by
  obtain ⟨L, R, hLR⟩ := hfac
  let φ : (m → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun c t => ∑ i : m, c i * L i t
      map_add' := fun c₁ c₂ => by
        ext t; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext t; simp [mul_assoc, Finset.mul_sum] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext i
    apply hlin c
    intro j
    calc ∑ i' : m, c i' * M i' j
        = ∑ i' : m, c i' * (∑ t : Fin r, L i' t * R t j) := by
          refine Finset.sum_congr rfl fun i' _ => by rw [hLR i' j]
      _ = ∑ t : Fin r, (∑ i' : m, c i' * L i' t) * R t j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ t : Fin r, (0 : K) * R t j := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hct : φ c t = 0 := congrArg (fun v => v t) hc
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hct
          rw [hct]
      _ = 0 := by simp
  have hfin : Module.finrank K (m → K) ≤ Module.finrank K (Fin r → K) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simpa using hfin

/-- Pointwise equality preserves `HasFactorRank`. -/
theorem hasFactorRank_congr {K m n : Type*} [CommSemiring K]
    {M N : Matrix m n K} {r : ℕ} (h : HasFactorRank M r) (heq : ∀ i j, M i j = N i j) :
    HasFactorRank N r := by
  obtain ⟨L, R, hLR⟩ := h
  exact ⟨L, R, fun i j => (heq i j).symm.trans (hLR i j)⟩

/-- Monotonicity of `HasFactorRank` in the rank bound `r`. -/
theorem hasFactorRank_mono {K m n : Type*} [CommSemiring K]
    {M : Matrix m n K} {k r : ℕ} (h : HasFactorRank M k) (hkr : k ≤ r) :
    HasFactorRank M r := by
  classical
  obtain ⟨L, R, hLR⟩ := h
  refine ⟨fun i t => if ht : t.val < k then L i ⟨t.val, ht⟩ else 0,
          fun t j => if ht : t.val < k then R ⟨t.val, ht⟩ j else 0,
          fun i j => ?_⟩
  rw [hLR i j]
  let emb : Fin k ↪ Fin r := Fin.castLEEmb hkr
  have hmap : ∑ s : Fin k, L i s * R s j =
      ∑ t ∈ Finset.univ.map emb,
        (if ht : t.val < k then L i ⟨t.val, ht⟩ else 0) *
        (if ht : t.val < k then R ⟨t.val, ht⟩ j else 0) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : (emb s).val < k := s.isLt
    simp only [hs, ↓reduceDIte]
    rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
  have hnotlt : ¬ t.val < k := fun hlt =>
    ht (Finset.mem_map.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [hnotlt]

/-- **Matrix Rank Upper Bound Implies `HasFactorRank`:**
Over any field `K` with finite index types `m, n`, `M.rank ≤ r → HasFactorRank M r`. -/
theorem hasFactorRank_of_rank_le {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {M : Matrix m n K} {r : ℕ} (hr : M.rank ≤ r) :
    HasFactorRank M r := by
  classical
  let W : Submodule K (m → K) := LinearMap.range M.mulVecLin
  let k := Module.finrank K W
  have hk : k ≤ r := hr
  let b : Module.Basis (Fin k) K W := Module.finBasis K W
  let colVec : n → W := fun j => ⟨M.mulVec (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  have hfac_k : HasFactorRank M k := by
    refine ⟨fun i s => (b s : m → K) i, fun s j => b.repr (colVec j) s, fun i j => ?_⟩
    have hsum := b.sum_repr (colVec j)
    have heval : (colVec j : m → K) i = M i j := by
      simp [colVec, Matrix.mulVec_single]
    rw [← heval, ← hsum]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  exact hasFactorRank_mono hfac_k hk

/-- **Partial-Fraction Linear Independence Theorem (Over ANY Field `K`):**
Let `J` be a finite set indexing pairwise-coprime polynomials `P_i ∈ K[X]` with `1 ≤ deg P_i ≤ d`.
If `B ⊆ K` is a finite set avoiding all roots of every `P_i` and `d * (J.card - 1) < B.card`,
then the reciprocal evaluation vectors `y ↦ (P_i(y))⁻¹` (`i ∈ J`) are linearly independent on `B`. -/
theorem partial_fraction_linIndep {K ι : Type*} [Field K] [DecidableEq ι]
    (J : Finset ι) (P : ι → K[X]) (d : ℕ) (B : Finset K)
    (hdeg_ge : ∀ i ∈ J, 1 ≤ (P i).natDegree)
    (hdeg_le : ∀ i ∈ J, (P i).natDegree ≤ d)
    (hcop : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → IsCoprime (P i) (P j))
    (hB_nz : ∀ i ∈ J, ∀ y ∈ B, (P i).eval y ≠ 0)
    (hB_card : d * (J.card - 1) < B.card)
    (c : ι → K)
    (hlin : ∀ y ∈ B, ∑ i ∈ J, c i * ((P i).eval y)⁻¹ = 0) :
    ∀ i ∈ J, c i = 0 := by
  classical
  -- Construct the numerator polynomial `Q = ∑ i ∈ J, C (c i) * ∏ j ∈ J.erase i, P j`.
  let Q : K[X] := ∑ i ∈ J, C (c i) * ∏ j ∈ J.erase i, P j
  have hQ_eval : ∀ y ∈ B, Q.eval y = 0 := by
    intro y hy
    have hprod_ne : (∏ j ∈ J, (P j).eval y) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hB_nz j hj y hy
    have hmul : Q.eval y = (∏ j ∈ J, (P j).eval y) * (∑ i ∈ J, c i * ((P i).eval y)⁻¹) := by
      change (evalRingHom y) Q = _
      simp only [Q, map_sum, map_mul, map_prod, coe_evalRingHom, eval_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hsplit : (∏ j ∈ J, (P j).eval y) = (P i).eval y * ∏ j ∈ J.erase i, (P j).eval y :=
        (Finset.mul_prod_erase J (fun j => (P j).eval y) hi).symm
      rw [hsplit]
      have hPi : (P i).eval y ≠ 0 := hB_nz i hi y hy
      field_simp [hPi]
    rw [hmul, hlin y hy, mul_zero]
  have hQ_deg : Q.natDegree ≤ d * (J.card - 1) := by
    refine natDegree_sum_le_of_forall_le J _ fun i hi => ?_
    calc (C (c i) * ∏ j ∈ J.erase i, P j).natDegree
        ≤ (C (c i)).natDegree + (∏ j ∈ J.erase i, P j).natDegree := natDegree_mul_le
      _ = (∏ j ∈ J.erase i, P j).natDegree := by simp
      _ ≤ ∑ j ∈ J.erase i, (P j).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ J.erase i, d := Finset.sum_le_sum fun j hj => hdeg_le j (Finset.mem_of_mem_erase hj)
      _ = (J.erase i).card * d := by simp
      _ = (J.card - 1) * d := by rw [Finset.card_erase_of_mem hi]
      _ = d * (J.card - 1) := mul_comm _ _
  have hQ_zero : Q = 0 := by
    by_contra hne
    have hsub : B.val ≤ Q.roots := by
      rw [Multiset.le_iff_subset B.nodup]
      intro y hy
      exact (mem_roots hne).mpr (hQ_eval y hy)
    have hle : B.card ≤ Q.roots.card := Multiset.card_le_card hsub
    have hroots : Q.roots.card ≤ Q.natDegree := card_roots' Q
    omega
  -- Now for each `i₀ ∈ J`, `P i₀` divides every term `i ≠ i₀`, hence divides the `i₀`-th term!
  intro i₀ hi₀
  have hdvd_other : ∀ i ∈ J.erase i₀, P i₀ ∣ C (c i) * ∏ j ∈ J.erase i, P j := by
    intro i hi
    have hiJ : i ∈ J := Finset.mem_of_mem_erase hi
    have hne : i₀ ≠ i := (Finset.mem_erase.mp hi).1.symm
    have hi₀_mem : i₀ ∈ J.erase i := Finset.mem_erase.mpr ⟨hne, hi₀⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem P hi₀_mem) _
  have hdvd_sum : P i₀ ∣ ∑ i ∈ J.erase i₀, C (c i) * ∏ j ∈ J.erase i, P j :=
    Finset.dvd_sum hdvd_other
  have hQ_split : Q = C (c i₀) * (∏ j ∈ J.erase i₀, P j) +
      ∑ i ∈ J.erase i₀, C (c i) * ∏ j ∈ J.erase i, P j :=
    (Finset.add_sum_erase J (fun i => C (c i) * ∏ j ∈ J.erase i, P j) hi₀).symm
  have hdvd_term : P i₀ ∣ C (c i₀) * ∏ j ∈ J.erase i₀, P j := by
    have h0 : P i₀ ∣ C (c i₀) * (∏ j ∈ J.erase i₀, P j) +
        ∑ i ∈ J.erase i₀, C (c i) * ∏ j ∈ J.erase i, P j := by
      rw [← hQ_split, hQ_zero]; exact dvd_zero _
    exact (dvd_add_left hdvd_sum).mp h0
  have hcop_prod : IsCoprime (P i₀) (∏ j ∈ J.erase i₀, P j) :=
    IsCoprime.prod_right fun j hj =>
      hcop i₀ hi₀ j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
  have hdvd_C : P i₀ ∣ C (c i₀) := hcop_prod.dvd_of_dvd_mul_right hdvd_term
  by_contra hc_ne
  have hC_ne : C (c i₀) ≠ 0 := by simpa using hc_ne
  have hdeg_le0 : (P i₀).natDegree ≤ (C (c i₀)).natDegree := natDegree_le_of_dvd hdvd_C hC_ne
  simp only [natDegree_C] at hdeg_le0
  have hge1 := hdeg_ge i₀ hi₀
  omega

/-- **Partial-Fraction Factor-Rank Lower Bound:**
If `I` indexes `k` pairwise-coprime polynomials `P_i ∈ K[X]` (`1 ≤ deg P_i ≤ d`) nonvanishing
on `B ⊆ K`, then ANY rank-`r` factorization of `M_{i,y} = (P_i(y))⁻¹` satisfies
`min I.card ((B.card + d - 1) / d) ≤ r`. -/
theorem partial_fraction_factorRank_lb {K ι : Type*} [Field K] [DecidableEq ι]
    (I : Finset ι) (P : ι → K[X]) (d : ℕ) (hd : 1 ≤ d) (B : Finset K)
    (hdeg_ge : ∀ i ∈ I, 1 ≤ (P i).natDegree)
    (hdeg_le : ∀ i ∈ I, (P i).natDegree ≤ d)
    (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → IsCoprime (P i) (P j))
    (hB_nz : ∀ i ∈ I, ∀ y ∈ B, (P i).eval y ≠ 0)
    (r : ℕ)
    (hfac : HasFactorRank (fun (i : {x // x ∈ I}) (y : {b // b ∈ B}) => ((P i.1).eval y.1)⁻¹) r) :
    min I.card ((B.card + d - 1) / d) ≤ r := by
  classical
  set m := min I.card ((B.card + d - 1) / d)
  by_cases hm0 : m = 0
  · rw [hm0]; exact Nat.zero_le r
  have hm_le_I : m ≤ I.card := min_le_left _ _
  obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq hm_le_I
  have hB_pos : 1 ≤ B.card := by
    by_contra h0
    have hB0 : B.card = 0 := by omega
    have hdiv0 : (B.card + d - 1) / d = 0 := by
      rw [hB0]; exact Nat.div_eq_of_lt (by omega)
    have : m = 0 := by simp [m, hdiv0]
    exact hm0 this
  have hB_lt : d * (J.card - 1) < B.card := by
    rw [hJ_card]
    have hm_le_B : m ≤ (B.card + d - 1) / d := min_le_right _ _
    have h1 : m - 1 ≤ (B.card - 1) / d := by
      have hdiv : (B.card + d - 1) / d = (B.card - 1) / d + 1 := by
        have : B.card + d - 1 = (B.card - 1) + d := by omega
        rw [this, Nat.add_div_right _ (by omega)]
      omega
    have h2 : d * (m - 1) ≤ d * ((B.card - 1) / d) := Nat.mul_le_mul_left d h1
    have h3 : d * ((B.card - 1) / d) ≤ B.card - 1 := Nat.mul_div_le (B.card - 1) d
    omega
  let subM : Matrix {x // x ∈ J} {b // b ∈ B} K :=
    fun i y => ((P i.1).eval y.1)⁻¹
  have hsub_fac : HasFactorRank subM r :=
    hasFactorRank_submatrix hfac (fun (i : {x // x ∈ J}) => ⟨i.1, hJ_sub i.2⟩) id
  have hlin : ∀ c : {x // x ∈ J} → K,
      (∀ y : {b // b ∈ B}, ∑ i : {x // x ∈ J}, c i * subM i y = 0) →
      ∀ i : {x // x ∈ J}, c i = 0 := by
    intro c hc i
    let c' : ι → K := fun x => if hx : x ∈ J then c ⟨x, hx⟩ else 0
    have hc' : ∀ y ∈ B, ∑ x ∈ J, c' x * ((P x).eval y)⁻¹ = 0 := by
      intro y hy
      have hy0 := hc ⟨y, hy⟩
      rw [← hy0]
      rw [← Finset.sum_attach J (fun x => c' x * ((P x).eval y)⁻¹)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [c', x.2, subM]
    have hzero := partial_fraction_linIndep J P d B
      (fun x hx => hdeg_ge x (hJ_sub hx))
      (fun x hx => hdeg_le x (hJ_sub hx))
      (fun x hx y hy hxy => hcop x (hJ_sub hx) y (hJ_sub hy) hxy)
      (fun x hx y hy => hB_nz x (hJ_sub hx) y hy)
      hB_lt c' hc' i.1 i.2
    simpa [c', i.2] using hzero
  have hcard_le := card_le_of_linIndep_rows_hasFactorRank hlin hsub_fac
  simpa [Fintype.card_coe, hJ_card] using hcard_le

/-- Elementary irreducible-divisor cover for any nonzero `P ∈ K[X]`:
there exists a finite set `F` of irreducible divisors of `P` with `F.card ≤ P.natDegree`
such that every irreducible divisor `p ∣ P` is associated to some `q ∈ F`. -/
theorem exists_irred_factor_cover {K : Type*} [Field K] [DecidableEq K[X]]
    (P : K[X]) (hP : P ≠ 0) :
    ∃ F : Finset K[X],
      F.card ≤ P.natDegree ∧
      (∀ q ∈ F, Irreducible q ∧ q ∣ P) ∧
      (∀ p : K[X], Irreducible p → p ∣ P → ∃ q ∈ F, Associated q p) := by
  classical
  induction hdeg : P.natDegree using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases h0 : n = 0
    · refine ⟨∅, by simp, fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
      intro p hpirr hp_dvd
      have hPdeg0 : P.natDegree = 0 := by omega
      have hP_unit : IsUnit P := by
        rw [eq_C_of_natDegree_eq_zero hPdeg0]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hP; rw [eq_C_of_natDegree_eq_zero hPdeg0, hc, map_zero]))
      exact (hpirr.not_isUnit (isUnit_of_dvd_unit hp_dvd hP_unit)).elim
    · by_cases hirr : Irreducible P
      · refine ⟨{P}, by simp; omega, fun q hq => by
            rcases Finset.mem_singleton.mp hq with rfl; exact ⟨hirr, dvd_refl q⟩, ?_⟩
        intro p hpirr hp_dvd
        refine ⟨P, Finset.mem_singleton_self P, ?_⟩
        obtain ⟨u, hu⟩ := hp_dvd
        rcases hirr.isUnit_or_isUnit hu with hpU | huU
        · exact (hpirr.not_isUnit hpU).elim
        · exact ⟨huU.unit⁻¹, by rw [hu, mul_assoc]; simp⟩
      · have hnotU : ¬ IsUnit P := by
          intro hU
          have : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hU
          omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨A, B, hPeq, hAnU, hBnU⟩ := hirr hnotU
        have hAne : A ≠ 0 := by intro h; rw [h, zero_mul] at hPeq; exact hP hPeq
        have hBne : B ≠ 0 := by intro h; rw [h, mul_zero] at hPeq; exact hP hPeq
        have hAdeg_pos : 1 ≤ A.natDegree := by
          by_contra h
          have hA0 : A.natDegree = 0 := by omega
          apply hAnU
          rw [eq_C_of_natDegree_eq_zero hA0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc =>
            hAne (by rw [eq_C_of_natDegree_eq_zero hA0, hc, map_zero]))
        have hBdeg_pos : 1 ≤ B.natDegree := by
          by_contra h
          have hB0 : B.natDegree = 0 := by omega
          apply hBnU
          rw [eq_C_of_natDegree_eq_zero hB0]
          exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc =>
            hBne (by rw [eq_C_of_natDegree_eq_zero hB0, hc, map_zero]))
        have hdeg_add : A.natDegree + B.natDegree = n := by
          rw [← hdeg, hPeq, natDegree_mul hAne hBne]
        obtain ⟨FA, hFA_card, hFA_mem, hFA_cov⟩ := ih A.natDegree (by omega) A hAne rfl
        obtain ⟨FB, hFB_card, hFB_mem, hFB_cov⟩ := ih B.natDegree (by omega) B hBne rfl
        refine ⟨FA ∪ FB, ?_, ?_, ?_⟩
        · calc (FA ∪ FB).card ≤ FA.card + FB.card := Finset.card_union_le FA FB
            _ ≤ A.natDegree + B.natDegree := Nat.add_le_add hFA_card hFB_card
            _ = n := hdeg_add
        · intro q hq
          rcases Finset.mem_union.mp hq with hqA | hqB
          · exact ⟨(hFA_mem q hqA).1, dvd_trans (hFA_mem q hqA).2 (by rw [hPeq]; exact dvd_mul_right A B)⟩
          · exact ⟨(hFB_mem q hqB).1, dvd_trans (hFB_mem q hqB).2 (by rw [hPeq]; exact dvd_mul_left B A)⟩
        · intro p hpirr hp_dvd
          have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
          rw [hPeq] at hp_dvd
          rcases hp_prime.dvd_or_dvd hp_dvd with hpA | hpB
          · obtain ⟨q, hq, hassoc⟩ := hFA_cov p hpirr hpA
            exact ⟨q, Finset.mem_union_left _ hq, hassoc⟩
          · obtain ⟨q, hq, hassoc⟩ := hFB_cov p hpirr hpB
            exact ⟨q, Finset.mem_union_right _ hq, hassoc⟩

open scoped Classical in
/-- **Unified Irreducible-Factor Coprimality Degree Bound (Over ANY Field `K`):**
Given a family of polynomials `P : ι → K[X]` indexed by `S` with `1 ≤ deg(P i) ≤ d`, suppose that
for every `i ∈ S` and every irreducible factor `q ∣ P i`, there are at most `D_x` indices `j ∈ S`
with `q ∣ P j`. Then every `i ∈ S` is non-coprime to at most `d * (D_x - 1)` other indices `j ∈ S`. -/
theorem normalizedFactors_noncoprime_card_le {K ι : Type*} [Field K] [DecidableEq ι]
    (S : Finset ι) (P : ι → K[X]) (d D_x : ℕ)
    (hdeg_ge : ∀ i ∈ S, 1 ≤ (P i).natDegree)
    (hdeg_le : ∀ i ∈ S, (P i).natDegree ≤ d)
    (hirr_bound : ∀ i ∈ S, ∀ q : K[X], Irreducible q → q ∣ P i →
      (S.filter (fun j => q ∣ P j)).card ≤ D_x)
    (i : ι) (hi : i ∈ S) :
    (S.filter (fun j => j ≠ i ∧ ¬ IsCoprime (P i) (P j))).card ≤ d * (D_x - 1) := by
  classical
  have hPi_ne : P i ≠ 0 := by
    intro h0; have := hdeg_ge i hi; simp [h0] at this
  obtain ⟨facs, hfacs_card_deg, hfacs_mem, hfacs_cov⟩ := exists_irred_factor_cover (P i) hPi_ne
  have hfacs_card : facs.card ≤ d := le_trans hfacs_card_deg (hdeg_le i hi)
  have hcover : S.filter (fun j => j ≠ i ∧ ¬ IsCoprime (P i) (P j)) ⊆
      facs.biUnion (fun q => (S.filter (fun j => q ∣ P j)).erase i) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjS, hjne, hncop⟩
    have hg_not_unit : ¬ IsUnit (EuclideanDomain.gcd (P i) (P j)) := by
      intro hu
      apply hncop
      have hbez := EuclideanDomain.gcd_eq_gcd_ab (P i) (P j)
      obtain ⟨u, hu_eq⟩ := hu
      refine ⟨(u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdA (P i) (P j),
              (u⁻¹ : K[X]ˣ) * EuclideanDomain.gcdB (P i) (P j), ?_⟩
      calc ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdA (P i) (P j) * P i +
            ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcdB (P i) (P j) * P j
          = ((u⁻¹ : K[X]ˣ) : K[X]) * (P i * EuclideanDomain.gcdA (P i) (P j) +
              P j * EuclideanDomain.gcdB (P i) (P j)) := by ring
        _ = ((u⁻¹ : K[X]ˣ) : K[X]) * EuclideanDomain.gcd (P i) (P j) := by rw [← hbez]
        _ = ((u⁻¹ : K[X]ˣ) : K[X]) * u := by rw [← hu_eq]
        _ = 1 := Units.inv_mul u
    have hg_ne : EuclideanDomain.gcd (P i) (P j) ≠ 0 := by
      intro h0
      have hdvd : 0 ∣ P i := by rw [← h0]; exact EuclideanDomain.gcd_dvd_left (P i) (P j)
      exact hPi_ne (zero_dvd_iff.mp hdvd)
    obtain ⟨p, hpirr, hp_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
    have hp_dvd_i : p ∣ P i := dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_left _ _)
    have hp_dvd_j : p ∣ P j := dvd_trans hp_dvd_g (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨q, hq_mem, hqp⟩ := hfacs_cov p hpirr hp_dvd_i
    refine Finset.mem_biUnion.mpr ⟨q, hq_mem, ?_⟩
    exact Finset.mem_erase.mpr ⟨hjne, Finset.mem_filter.mpr ⟨hjS, hqp.dvd.trans hp_dvd_j⟩⟩
  calc (S.filter (fun j => j ≠ i ∧ ¬ IsCoprime (P i) (P j))).card
      ≤ (facs.biUnion (fun q => (S.filter (fun j => q ∣ P j)).erase i)).card :=
        Finset.card_le_card hcover
    _ ≤ ∑ q ∈ facs, ((S.filter (fun j => q ∣ P j)).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ facs, (D_x - 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have ⟨hq_irr, hq_dvd⟩ := hfacs_mem q hq
        have hi_mem : i ∈ S.filter (fun j => q ∣ P j) := Finset.mem_filter.mpr ⟨hi, hq_dvd⟩
        rw [Finset.card_erase_of_mem hi_mem]
        exact Nat.sub_le_sub_right (hirr_bound i hi q hq_irr hq_dvd) 1
    _ = facs.card * (D_x - 1) := by simp
    _ ≤ d * (D_x - 1) := Nat.mul_le_mul_right _ hfacs_card

/-! ## Section 2: Universal Partial-Fraction Evaluation-Matrix Rank Floors for `1/S₃`, `1/S₃^sym`, & `1/S₄` -/

/-- Univariate polynomial `S₃(a, b; x₁, Y, x_R) ∈ K[Y]` in the second coordinate `Y`. -/
noncomputable def semaevS3Poly {K : Type*} [CommRing K] (a b x₁ x_R : K) : K[X] :=
  C ((x₁ - x_R) ^ 2) * X ^ 2 +
  C (-2 * ((x₁ + x_R) * (x₁ * x_R + a) + 2 * b)) * X +
  C ((x₁ * x_R - a) ^ 2 - 4 * b * (x₁ + x_R))

theorem semaevS3Poly_eval {K : Type*} [CommRing K] (a b x₁ x_R y : K) :
    (semaevS3Poly a b x₁ x_R).eval y = semaevS3 a b x₁ y x_R := by
  unfold semaevS3Poly semaevS3
  simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

theorem semaevS3Poly_eval₂ {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b x₁ x_R : K) (y : L) :
    (semaevS3Poly a b x₁ x_R).eval₂ f y = semaevS3 (f a) (f b) (f x₁) y (f x_R) := by
  unfold semaevS3Poly semaevS3
  simp [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]
  ring

/-- Degree-2 exact characterization of `semaevS3Poly a b x₁ x_R` when `x₁ ≠ x_R`. -/
theorem semaevS3Poly_natDegree {K : Type*} [Field K] (a b x₁ x_R : K) (hne : x₁ ≠ x_R) :
    (semaevS3Poly a b x₁ x_R).natDegree = 2 := by
  refine le_antisymm (by unfold semaevS3Poly; compute_degree!) ?_
  refine le_natDegree_of_ne_zero ?_
  have hlc : (x₁ - x_R) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  simp only [semaevS3Poly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  simpa using hlc

/-- Exact linear degeneration of `S₃(a, b; x₁, x_R, x_R)` at `y = x_R`. -/
theorem semaevS3_diag_eq {K : Type*} [CommRing K] (a b x₁ x_R : K) :
    semaevS3 a b x₁ x_R x_R =
      (-4 * (x_R ^ 3 + a * x_R + b)) * x₁ + (x_R ^ 4 - 2 * a * x_R ^ 2 - 8 * b * x_R + a ^ 2) := by
  unfold semaevS3; ring

/-- Over ANY field `L` (`2 ≠ 0`), if `x_R³ + a x_R + b ≠ 0`, then for EVERY `y ∈ L`
(including `y = x_R`!), the univariate polynomial `X ↦ S₃(a, b; X, y, x_R)` is NONZERO of degree `≤ 2`. -/
theorem semaevS3_poly_ne_zero_of_non2Torsion {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0) (a b x_R y : L) (hR : x_R ^ 3 + a * x_R + b ≠ 0) :
    semaevS3Poly a b y x_R ≠ 0 ∧ (semaevS3Poly a b y x_R).natDegree ≤ 2 := by
  constructor
  · by_cases hy : y = x_R
    · rw [hy]
      intro h0
      have h1 := congrArg (fun p : L[X] => p.coeff 1) h0
      simp only [semaevS3Poly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        coeff_zero] at h1
      norm_num at h1
      rcases h1 with h20 | hrest
      · exact h2 h20
      · have hcoef : 2 * (x_R ^ 3 + a * x_R + b) = 0 := by linear_combination hrest
        exact hR ((mul_eq_zero.mp hcoef).resolve_left h2)
    · intro h0
      have h2c := congrArg (fun p : L[X] => p.coeff 2) h0
      simp only [semaevS3Poly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        coeff_zero] at h2c
      norm_num at h2c
      exact hy (sub_eq_zero.mp h2c)
  · unfold semaevS3Poly
    compute_degree!

/-- **HEADLINE 1A — Universal Evaluation-Matrix Rank Lower Bound for `1 / S₃`:**
Over EVERY field `K` (`2 ≠ 0`), for ANY curve `(a, b)`, ANY non-2-torsion target `x_R`
(`x_R³ + a x_R + b ≠ 0`), and ANY finite sets `A₁, A₂ ⊆ K` avoiding `S₃(a, b; x₁, x₂, x_R) = 0`,
the reciprocal evaluation matrix `M_{x₁, x₂} = S₃(a, b; x₁, x₂, x_R)⁻¹` satisfies:
`min (((A₁.erase x_R).card + 2) / 3) ((A₂.card + 1) / 2) ≤ r`
for every rank-`r` factorization `HasFactorRank M r` (and hence `≤ M.rank`)! -/
theorem semaevS3_inv_evalMatrix_factorRank_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (A₁ A₂ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS3 a b x₁ x₂ x_R ≠ 0)
    (r : ℕ)
    (hfac : HasFactorRank (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) =>
      (semaevS3 a b x₁.1 x₂.1 x_R)⁻¹) r) :
    min (((A₁.erase x_R).card + 2) / 3) ((A₂.card + 1) / 2) ≤ r := by
  classical
  let S := A₁.erase x_R
  let P : K → K[X] := fun x₁ => semaevS3Poly a b x₁ x_R
  have hdeg2 : ∀ x₁ ∈ S, (P x₁).natDegree = 2 := fun x₁ hx₁ =>
    semaevS3Poly_natDegree a b x₁ x_R (Finset.mem_erase.mp hx₁).1
  have hirr_bound : ∀ x₁ ∈ S, ∀ q : K[X], Irreducible q → q ∣ P x₁ →
      (S.filter (fun x₂ => q ∣ P x₂)).card ≤ 2 := by
    intro x₁ _ q hq _
    have : Fact (Irreducible q) := ⟨hq⟩
    let L := AdjoinRoot q
    let f : K →+* L := AdjoinRoot.of q
    let α : L := AdjoinRoot.root q
    have h2L : (2 : L) ≠ 0 := by
      have hmap : f 2 = (2 : L) := map_ofNat f 2
      rw [← hmap]; intro h0; exact h2 (f.injective (by simpa using h0))
    have hRL : (f x_R) ^ 3 + f a * (f x_R) + f b ≠ 0 := by
      have hmap : f (x_R ^ 3 + a * x_R + b) = (f x_R) ^ 3 + f a * (f x_R) + f b := by simp
      rw [← hmap]; intro h0; exact hR (f.injective (by simpa using h0))
    have ⟨hF_ne, hF_deg⟩ := semaevS3_poly_ne_zero_of_non2Torsion h2L (f a) (f b) (f x_R) α hRL
    let F : L[X] := semaevS3Poly (f a) (f b) α (f x_R)
    have hsub : ((S.filter (fun x₂ => q ∣ P x₂)).image f).val ≤ F.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      have hqdvd : q ∣ P x₂ := (Finset.mem_filter.mp hx₂).2
      have hev0 : (P x₂).eval₂ f α = 0 := by
        obtain ⟨g, hg⟩ := hqdvd
        rw [hg, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
      rw [semaevS3Poly_eval₂] at hev0
      have hFeval : F.eval (f x₂) = 0 := by
        rw [semaevS3Poly_eval, semaevS3_swap12]
        exact hev0
      exact (mem_roots hF_ne).mpr hFeval
    calc (S.filter (fun x₂ => q ∣ P x₂)).card
        = ((S.filter (fun x₂ => q ∣ P x₂)).image f).card :=
          (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ F.roots.card := Multiset.card_le_card hsub
      _ ≤ F.natDegree := card_roots' F
      _ ≤ 2 := hF_deg
  have hdeg_graph : ∀ x₁ ∈ S,
      (S.filter (fun x₂ => x₂ ≠ x₁ ∧ ¬ IsCoprime (P x₁) (P x₂))).card ≤ 2 := by
    intro x₁ hx₁
    have h := normalizedFactors_noncoprime_card_le S P 2 2
      (fun u hu => by rw [hdeg2 u hu]; omega)
      (fun u hu => by rw [hdeg2 u hu])
      hirr_bound x₁ hx₁
    simpa using h
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ :=
    greedy_indep_set_card (fun u v => ¬ IsCoprime (P u) (P v))
      (fun _ _ h hc => h hc.symm) 2 S hdeg_graph
  have hI_cop : ∀ u ∈ I, ∀ v ∈ I, u ≠ v → IsCoprime (P u) (P v) := by
    intro u hu v hv huv
    exact not_not.mp (hI_indep u hu v hv huv)
  have hfac_I : HasFactorRank (fun (i : {x // x ∈ I}) (y : {b // b ∈ A₂}) =>
      ((P i.1).eval y.1)⁻¹) r := by
    have hsub := hasFactorRank_submatrix hfac
      (fun i : {x // x ∈ I} => ⟨i.1, Finset.mem_of_mem_erase (hI_sub i.2)⟩) id
    have heq : (fun (i : {x // x ∈ I}) (y : {b // b ∈ A₂}) => ((P i.1).eval y.1)⁻¹) =
        Matrix.submatrix (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) =>
          (semaevS3 a b x₁.1 x₂.1 x_R)⁻¹)
          (fun i : {x // x ∈ I} => ⟨i.1, Finset.mem_of_mem_erase (hI_sub i.2)⟩) id := by
      ext i y; dsimp only [Matrix.submatrix, P]; rw [semaevS3Poly_eval]; rfl
    rw [heq]; exact hsub
  have hpf := partial_fraction_factorRank_lb I P 2 (by omega) A₂
    (fun u hu => by rw [hdeg2 u (hI_sub hu)]; omega)
    (fun u hu => by rw [hdeg2 u (hI_sub hu)])
    hI_cop
    (fun u hu y hy => by
      rw [semaevS3Poly_eval]
      exact hnz u (Finset.mem_of_mem_erase (hI_sub hu)) y hy)
    r hfac_I
  have hceil : (S.card + 2) / 3 ≤ I.card := by omega
  exact le_trans (min_le_min_right _ hceil) hpf

/-- `Matrix.rank` version of `semaevS3_inv_evalMatrix_factorRank_lb`. -/
theorem semaevS3_inv_evalMatrix_rank_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (A₁ A₂ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS3 a b x₁ x₂ x_R ≠ 0) :
    min (((A₁.erase x_R).card + 2) / 3) ((A₂.card + 1) / 2) ≤
      (Matrix.of (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) =>
        (semaevS3 a b x₁.1 x₂.1 x_R)⁻¹)).rank :=
  semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR A₁ A₂ hnz _
    (hasFactorRank_of_rank_le le_rfl)

/-! ### Symmetrized Semaev `S₃^sym(e₁, e₂; x_R)` Evaluation-Matrix Rank Floor -/

/-- Exact symmetrized Semaev polynomial `S₃^sym(a, b; e₁, e₂, x_R)` in elementary symmetric
coordinates `e₁ = x₁ + x₂`, `e₂ = x₁ x₂`. -/
def semaevS3Sym {R : Type*} [CommRing R] (a b e₁ e₂ x_R : R) : R :=
  (x_R * e₁ - e₂) ^ 2 - 4 * x_R ^ 2 * e₂ - 2 * a * e₂ - (2 * a * x_R + 4 * b) * e₁ +
    (a ^ 2 - 4 * b * x_R)

/-- Exact identity: `S₃^sym(x₁ + x₂, x₁ x₂, x_R) = S₃(x₁, x₂, x_R)` over EVERY commutative ring. -/
theorem semaevS3Sym_eq_semaevS3 {R : Type*} [CommRing R] (a b x₁ x₂ x_R : R) :
    semaevS3Sym a b (x₁ + x₂) (x₁ * x₂) x_R = semaevS3 a b x₁ x₂ x_R := by
  unfold semaevS3Sym semaevS3; ring

/-- Univariate monic quadratic `e₂ ↦ S₃^sym(a, b; e₁, e₂, x_R)` in `K[X]`. -/
noncomputable def semaevS3SymPolyE2 {K : Type*} [CommRing K] (a b e₁ x_R : K) : K[X] :=
  X ^ 2 + C (-2 * x_R * e₁ - 4 * x_R ^ 2 - 2 * a) * X +
  C (x_R ^ 2 * e₁ ^ 2 - (2 * a * x_R + 4 * b) * e₁ + (a ^ 2 - 4 * b * x_R))

/-- Univariate quadratic `e₁ ↦ S₃^sym(a, b; e₁, e₂, x_R)` in `K[X]` (leading coeff `x_R²`). -/
noncomputable def semaevS3SymPolyE1 {K : Type*} [CommRing K] (a b e₂ x_R : K) : K[X] :=
  C (x_R ^ 2) * X ^ 2 + C (-2 * x_R * e₂ - 2 * a * x_R - 4 * b) * X +
  C (e₂ ^ 2 - 4 * x_R ^ 2 * e₂ - 2 * a * e₂ + a ^ 2 - 4 * b * x_R)

theorem semaevS3SymPolyE2_eval {K : Type*} [CommRing K] (a b e₁ x_R e₂ : K) :
    (semaevS3SymPolyE2 a b e₁ x_R).eval e₂ = semaevS3Sym a b e₁ e₂ x_R := by
  unfold semaevS3SymPolyE2 semaevS3Sym
  simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

theorem semaevS3SymPolyE2_eval₂ {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b e₁ x_R : K) (e₂ : L) :
    (semaevS3SymPolyE2 a b e₁ x_R).eval₂ f e₂ = semaevS3Sym (f a) (f b) (f e₁) e₂ (f x_R) := by
  unfold semaevS3SymPolyE2 semaevS3Sym
  simp [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]; ring

theorem semaevS3SymPolyE1_eval {K : Type*} [CommRing K] (a b e₂ x_R e₁ : K) :
    (semaevS3SymPolyE1 a b e₂ x_R).eval e₁ = semaevS3Sym a b e₁ e₂ x_R := by
  unfold semaevS3SymPolyE1 semaevS3Sym
  simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

/-- **HEADLINE 1B — Universal Evaluation-Matrix Rank Floor for Symmetrized Semaev `1 / S₃^sym`:**
Over EVERY field `K` (even characteristic 2!) and ANY `x_R ≠ 0`, for ANY sets `E₁, E₂ ⊆ K`
avoiding `S₃^sym(a, b; e₁, e₂, x_R) = 0`:
`min ((E₁.card + 2) / 3) ((E₂.card + 1) / 2) ≤ r` (ZERO excluded points!). -/
theorem semaevS3Sym_inv_evalMatrix_factorRank_lb {K : Type*} [Field K] [DecidableEq K]
    (a b x_R : K) (hxR : x_R ≠ 0)
    (E₁ E₂ : Finset K)
    (hnz : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, semaevS3Sym a b e₁ e₂ x_R ≠ 0)
    (r : ℕ)
    (hfac : HasFactorRank (fun (e₁ : {x // x ∈ E₁}) (e₂ : {y // y ∈ E₂}) =>
      (semaevS3Sym a b e₁.1 e₂.1 x_R)⁻¹) r) :
    min ((E₁.card + 2) / 3) ((E₂.card + 1) / 2) ≤ r := by
  classical
  let P : K → K[X] := fun e₁ => semaevS3SymPolyE2 a b e₁ x_R
  have hdeg2 : ∀ e₁ ∈ E₁, (P e₁).natDegree = 2 := by
    intro e₁ _
    unfold P semaevS3SymPolyE2
    compute_degree!
  have hirr_bound : ∀ e₁ ∈ E₁, ∀ q : K[X], Irreducible q → q ∣ P e₁ →
      (E₁.filter (fun e₁' => q ∣ P e₁')).card ≤ 2 := by
    intro e₁ _ q hq _
    have : Fact (Irreducible q) := ⟨hq⟩
    let L := AdjoinRoot q
    let f : K →+* L := AdjoinRoot.of q
    let α : L := AdjoinRoot.root q
    let F : L[X] := semaevS3SymPolyE1 (f a) (f b) α (f x_R)
    have hF_ne : F ≠ 0 := by
      intro h0
      have hc2 := congrArg (fun p : L[X] => p.coeff 2) h0
      simp only [F, semaevS3SymPolyE1, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        coeff_zero] at hc2
      norm_num at hc2
      exact hxR hc2
    have hF_deg : F.natDegree ≤ 2 := by
      unfold F semaevS3SymPolyE1
      compute_degree!
    have hsub : ((E₁.filter (fun e₁' => q ∣ P e₁')).image f).val ≤ F.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      have hqdvd : q ∣ P e₁' := (Finset.mem_filter.mp he₁').2
      have hev0 : (P e₁').eval₂ f α = 0 := by
        obtain ⟨g, hg⟩ := hqdvd
        rw [hg, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
      rw [semaevS3SymPolyE2_eval₂] at hev0
      exact (mem_roots hF_ne).mpr (by rw [IsRoot, semaevS3SymPolyE1_eval]; exact hev0)
    calc (E₁.filter (fun e₁' => q ∣ P e₁')).card
        = ((E₁.filter (fun e₁' => q ∣ P e₁')).image f).card :=
          (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ F.roots.card := Multiset.card_le_card hsub
      _ ≤ F.natDegree := card_roots' F
      _ ≤ 2 := hF_deg
  have hdeg_graph : ∀ e₁ ∈ E₁,
      (E₁.filter (fun e₁' => e₁' ≠ e₁ ∧ ¬ IsCoprime (P e₁) (P e₁'))).card ≤ 2 := by
    intro e₁ he₁
    simpa using normalizedFactors_noncoprime_card_le E₁ P 2 2
      (fun u hu => by rw [hdeg2 u hu]; omega)
      (fun u hu => by rw [hdeg2 u hu])
      hirr_bound e₁ he₁
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ :=
    greedy_indep_set_card (fun u v => ¬ IsCoprime (P u) (P v))
      (fun _ _ h hc => h hc.symm) 2 E₁ hdeg_graph
  have hfac_I : HasFactorRank (fun (i : {x // x ∈ I}) (y : {b // b ∈ E₂}) =>
      ((P i.1).eval y.1)⁻¹) r := by
    have hsub := hasFactorRank_submatrix hfac (fun i : {x // x ∈ I} => ⟨i.1, hI_sub i.2⟩) id
    have heq : (fun (i : {x // x ∈ I}) (y : {b // b ∈ E₂}) => ((P i.1).eval y.1)⁻¹) =
        Matrix.submatrix (fun (e₁ : {x // x ∈ E₁}) (e₂ : {y // y ∈ E₂}) =>
          (semaevS3Sym a b e₁.1 e₂.1 x_R)⁻¹)
          (fun i : {x // x ∈ I} => ⟨i.1, hI_sub i.2⟩) id := by
      ext i y; dsimp only [Matrix.submatrix, P]; rw [semaevS3SymPolyE2_eval]; rfl
    rw [heq]; exact hsub
  have hpf := partial_fraction_factorRank_lb I P 2 (by omega) E₂
    (fun u hu => by rw [hdeg2 u (hI_sub hu)]; omega)
    (fun u hu => by rw [hdeg2 u (hI_sub hu)])
    (fun u hu v hv huv => not_not.mp (hI_indep u hu v hv huv))
    (fun u hu y hy => by rw [semaevS3SymPolyE2_eval]; exact hnz u (hI_sub hu) y hy)
    r hfac_I
  have hceil : (E₁.card + 2) / 3 ≤ I.card := by omega
  exact le_trans (min_le_min_right _ hceil) hpf

/-! ### Universal Partial-Fraction Evaluation-Matrix Rank Floor for `1 / S₄` -/

/-- Symmetry of `quadResultant` swapping the two quadratics. -/
theorem quadResultant_swap {R : Type*} [CommRing R] (A₁ B₁ C₁ A₂ B₂ C₂ : R) :
    quadResultant A₂ B₂ C₂ A₁ B₁ C₁ = quadResultant A₁ B₁ C₁ A₂ B₂ C₂ := by
  unfold quadResultant; ring

/-- Symmetry of `semaevS4` swapping `(x₁, x₂)` with `(x₃, x₄)`. -/
theorem semaevS4_swap12_34 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) :
    semaevS4 a b x₃ x₄ x₁ x₂ = semaevS4 a b x₁ x₂ x₃ x₄ :=
  quadResultant_swap _ _ _ _ _ _

/-- Exact resultant factorization when the second quadratic splits as `A₂ (z - r₁)(z - r₂)`. -/
theorem quadResultant_of_factored_second {R : Type*} [CommRing R]
    (A₁ B₁ C₁ A₂ r₁ r₂ : R) :
    quadResultant A₁ B₁ C₁ A₂ (-A₂ * (r₁ + r₂)) (A₂ * r₁ * r₂) =
      A₂ ^ 2 * (A₁ * r₁ ^ 2 + B₁ * r₁ + C₁) * (A₁ * r₂ ^ 2 + B₁ * r₂ + C₁) := by
  unfold quadResultant; ring

/-- Exact resultant factorization when the second quadratic degenerates to `B₂ (z - r₁)`. -/
theorem quadResultant_of_linear_second {R : Type*} [CommRing R]
    (A₁ B₁ C₁ B₂ r₁ : R) :
    quadResultant A₁ B₁ C₁ 0 B₂ (-B₂ * r₁) =
      A₁ * B₂ ^ 2 * (A₁ * r₁ ^ 2 + B₁ * r₁ + C₁) := by
  unfold quadResultant; ring

/-- Univariate quartic polynomial `X ↦ S₄(a, b; x₁, x₂, X, x₄)` in `K[X]`. -/
noncomputable def semaevS4Poly {K : Type*} [CommRing K] (a b x₁ x₂ x₄ : K) : K[X] :=
  let g := semaevS4Coeffs a b x₁ x₂ x₄
  C g.1 * X ^ 4 + C g.2.1 * X ^ 3 + C g.2.2.1 * X ^ 2 + C g.2.2.2.1 * X + C g.2.2.2.2

theorem semaevS4Poly_eval {K : Type*} [CommRing K] (a b x₁ x₂ x₄ y : K) :
    (semaevS4Poly a b x₁ x₂ x₄).eval y = semaevS4 a b x₁ x₂ y x₄ := by
  have heq := semaevS4_eq_poly a b x₁ x₂ y x₄
  unfold semaevS4Poly
  dsimp only at heq ⊢
  simp [eval_add, eval_mul, eval_pow, eval_X, eval_C]
  exact heq.symm

theorem semaevS4Poly_eval₂ {K L : Type*} [CommRing K] [CommRing L]
    (f : K →+* L) (a b x₁ x₂ x₄ : K) (y : L) :
    (semaevS4Poly a b x₁ x₂ x₄).eval₂ f y = semaevS4 (f a) (f b) (f x₁) (f x₂) y (f x₄) := by
  have h1 : (semaevS4Poly a b x₁ x₂ x₄).map f = semaevS4Poly (f a) (f b) (f x₁) (f x₂) (f x₄) := by
    unfold semaevS4Poly semaevS4Coeffs semaevS4GenCoeffs semaevS3A semaevS3B semaevS3C
    dsimp only
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  rw [← Polynomial.eval_map, h1, semaevS4Poly_eval]

theorem semaevS4Poly_natDegree_le {K : Type*} [CommRing K] (a b x₁ x₂ x₄ : K) :
    (semaevS4Poly a b x₁ x₂ x₄).natDegree ≤ 4 := by
  unfold semaevS4Poly
  dsimp only
  compute_degree!

theorem semaevS4Poly_natDegree_eq_four {K : Type*} [Field K] (a b x₁ x₂ x₄ : K)
    (hs3 : semaevS3 a b x₁ x₂ x₄ ≠ 0) :
    (semaevS4Poly a b x₁ x₂ x₄).natDegree = 4 := by
  have hlc : (semaevS4Coeffs a b x₁ x₂ x₄).1 ≠ 0 := by
    rw [semaevS4_lc_eq_sq]; exact pow_ne_zero 2 hs3
  unfold semaevS4Poly
  dsimp only
  compute_degree!

/-- **Universal Nonvanishing of `X ↦ S₄(a, b; X, c₀, y, x_R)` Over EVERY Field Extension `L`:**
For EVERY field `L` (`2 ≠ 0`), EVERY non-2-torsion `(c₀, x_R)`, and EVERY `y ∈ L`
(including roots of `S₃(y, c₀, x_R) = 0` AND `y = x_R`!), the quartic `X ↦ S₄(a, b; X, c₀, y, x_R)`
is NONZERO of degree `≤ 4`! -/
theorem semaevS4_poly_ne_zero_everywhere {L : Type*} [Field L]
    (h2 : (2 : L) ≠ 0) (a b c₀ x_R y : L)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0) :
    semaevS4Poly a b y x_R c₀ ≠ 0 ∧ (semaevS4Poly a b y x_R c₀).natDegree ≤ 4 := by
  refine ⟨?_, semaevS4Poly_natDegree_le a b y x_R c₀⟩
  by_cases hs3 : semaevS3 a b y x_R c₀ ≠ 0
  · intro h0
    have hdeg := semaevS4Poly_natDegree_eq_four a b y x_R c₀ hs3
    simp [h0] at hdeg
  · push Not at hs3
    let A₂ := semaevS3A y x_R
    let B₂ := semaevS3B a b y x_R
    let C₂ := semaevS3C a b y x_R
    have hroot : A₂ * c₀ ^ 2 + B₂ * c₀ + C₂ = 0 := by
      simpa [A₂, B₂, C₂, ← semaevS3_eq_quad] using hs3
    by_cases hyR : y = x_R
    · have hA₂ : A₂ = 0 := by simp [A₂, semaevS3A, hyR]
      have hB₂_eq : B₂ = -4 * (x_R ^ 3 + a * x_R + b) := by
        simp only [B₂, semaevS3B, hyR]; ring
      have h4 : (-4 : L) ≠ 0 := by
        intro h40
        have : (2 : L) * 2 = 0 := by linear_combination -h40
        exact h2 (mul_self_eq_zero.mp this)
      have hB₂_ne : B₂ ≠ 0 := by rw [hB₂_eq]; exact mul_ne_zero h4 hR
      have hC₂ : C₂ = -B₂ * c₀ := by linear_combination hroot - c₀ ^ 2 * hA₂
      let G : L[X] := (X - C c₀) ^ 2 * C (B₂ ^ 2) * semaevS3Poly a b c₀ c₀
      have hG_ne : G ≠ 0 := by
        have h1 : (X - C c₀) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero c₀)
        have h2' : (C (B₂ ^ 2) : L[X]) ≠ 0 := C_ne_zero.mpr (pow_ne_zero 2 hB₂_ne)
        have h3 : semaevS3Poly a b c₀ c₀ ≠ 0 :=
          (semaevS3_poly_ne_zero_of_non2Torsion h2 a b c₀ c₀ hc₀).1
        exact mul_ne_zero (mul_ne_zero h1 h2') h3
      have heq_poly : semaevS4Poly a b y x_R c₀ = G := by
        have hlhs : semaevS4Poly a b y x_R c₀ =
            semaevS4 (C a) (C b) (C y) (C x_R) X (C c₀) := by
          have := semaevS4Poly_eval₂ (C : L →+* L[X]) a b y x_R c₀ X
          rw [eval₂_C_X] at this
          exact this
        have hA₂C : semaevS3A (C y) (C x_R) = 0 := by
          unfold semaevS3A; rw [hyR]; ring
        have hB₂C : semaevS3B (C a) (C b) (C y) (C x_R) = C B₂ := by
          change semaevS3B (C a) (C b) (C y) (C x_R) = C (semaevS3B a b y x_R)
          unfold semaevS3B; simp only [map_add, map_mul, map_neg, map_ofNat]
        have hC₂C : semaevS3C (C a) (C b) (C y) (C x_R) = C (-B₂ * c₀) := by
          rw [← hC₂]
          change semaevS3C (C a) (C b) (C y) (C x_R) = C (semaevS3C a b y x_R)
          unfold semaevS3C; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
        rw [hlhs, semaevS4_swap12_34]
        unfold semaevS4
        rw [hA₂C, hB₂C, hC₂C, map_mul, map_neg]
        rw [quadResultant_of_linear_second]
        have hA1 : semaevS3A X (C c₀) = (X - C c₀) ^ 2 := rfl
        have hS3c : semaevS3A X (C c₀) * (C c₀) ^ 2 + semaevS3B (C a) (C b) X (C c₀) * C c₀ +
            semaevS3C (C a) (C b) X (C c₀) = semaevS3Poly a b c₀ c₀ := by
          rw [← semaevS3_eq_quad]
          have := semaevS3Poly_eval₂ (C : L →+* L[X]) a b c₀ c₀ X
          rw [eval₂_C_X] at this
          rw [semaevS3_swap12, ← this]
        rw [hS3c, hA1]
        simp only [G, map_pow]
      rw [heq_poly]; exact hG_ne
    · have hA₂_ne : A₂ ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hyR)
      let u₂ : L := -B₂ / A₂ - c₀
      have hB₂_fac : B₂ = -A₂ * (c₀ + u₂) := by
        simp only [u₂]; field_simp [hA₂_ne]; ring
      have hC₂_fac : C₂ = A₂ * c₀ * u₂ := by
        have h1 : C₂ = -(A₂ * c₀ ^ 2 + B₂ * c₀) := by linear_combination hroot
        rw [h1, hB₂_fac]; ring
      let G : L[X] := C (A₂ ^ 2) * semaevS3Poly a b c₀ c₀ * semaevS3Poly a b u₂ c₀
      have hG_ne : G ≠ 0 := by
        have h1 : (C (A₂ ^ 2) : L[X]) ≠ 0 := C_ne_zero.mpr (pow_ne_zero 2 hA₂_ne)
        have h2' : semaevS3Poly a b c₀ c₀ ≠ 0 :=
          (semaevS3_poly_ne_zero_of_non2Torsion h2 a b c₀ c₀ hc₀).1
        have h3 : semaevS3Poly a b u₂ c₀ ≠ 0 :=
          (semaevS3_poly_ne_zero_of_non2Torsion h2 a b c₀ u₂ hc₀).1
        exact mul_ne_zero (mul_ne_zero h1 h2') h3
      have heq_poly : semaevS4Poly a b y x_R c₀ = G := by
        have hlhs : semaevS4Poly a b y x_R c₀ =
            semaevS4 (C a) (C b) (C y) (C x_R) X (C c₀) := by
          have := semaevS4Poly_eval₂ (C : L →+* L[X]) a b y x_R c₀ X
          rw [eval₂_C_X] at this
          exact this
        have hA₂C : semaevS3A (C y) (C x_R) = C A₂ := by
          change semaevS3A (C y) (C x_R) = C (semaevS3A y x_R)
          unfold semaevS3A; simp only [map_sub, map_pow]
        have hB₂C : semaevS3B (C a) (C b) (C y) (C x_R) = -C A₂ * (C c₀ + C u₂) := by
          have hB' : semaevS3B (C a) (C b) (C y) (C x_R) = C B₂ := by
            change semaevS3B (C a) (C b) (C y) (C x_R) = C (semaevS3B a b y x_R)
            unfold semaevS3B; simp only [map_add, map_mul, map_neg, map_ofNat]
          rw [hB', hB₂_fac]; simp [map_add, map_mul, map_neg]
        have hC₂C : semaevS3C (C a) (C b) (C y) (C x_R) = C A₂ * C c₀ * C u₂ := by
          have hC' : semaevS3C (C a) (C b) (C y) (C x_R) = C C₂ := by
            change semaevS3C (C a) (C b) (C y) (C x_R) = C (semaevS3C a b y x_R)
            unfold semaevS3C; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
          rw [hC', hC₂_fac]; simp [map_mul]
        rw [hlhs, semaevS4_swap12_34]
        unfold semaevS4
        rw [hA₂C, hB₂C, hC₂C]
        rw [quadResultant_of_factored_second]
        have hS3c : semaevS3A X (C c₀) * (C c₀) ^ 2 + semaevS3B (C a) (C b) X (C c₀) * C c₀ +
            semaevS3C (C a) (C b) X (C c₀) = semaevS3Poly a b c₀ c₀ := by
          rw [← semaevS3_eq_quad]
          have := semaevS3Poly_eval₂ (C : L →+* L[X]) a b c₀ c₀ X
          rw [eval₂_C_X] at this
          rw [semaevS3_swap12, ← this]
        have hS3u : semaevS3A X (C c₀) * (C u₂) ^ 2 + semaevS3B (C a) (C b) X (C c₀) * C u₂ +
            semaevS3C (C a) (C b) X (C c₀) = semaevS3Poly a b u₂ c₀ := by
          rw [← semaevS3_eq_quad]
          have := semaevS3Poly_eval₂ (C : L →+* L[X]) a b u₂ c₀ X
          rw [eval₂_C_X] at this
          rw [semaevS3_swap23, semaevS3_swap12, ← this]
        rw [hS3c, hS3u]
        simp only [G, map_pow]
      rw [heq_poly]; exact hG_ne

/-- **HEADLINE 1C — Universal Evaluation-Matrix Rank Lower Bound for `1 / S₄`:**
Over EVERY field `K` (`2 ≠ 0`), for ANY curve `(a, b)`, ANY non-2-torsion `(c₀, x_R)`, and ANY
finite sets `A₁, A₂ ⊆ K` avoiding `S₄(a, b; x₁, c₀, x₂, x_R) = 0`:
`min ((A₁.card - 2 + 12) / 13) ((A₂.card + 3) / 4) ≤ r`
for every rank-`r` factorization of `M_{x₁, x₂} = S₄(a, b; x₁, c₀, x₂, x_R)⁻¹`! -/
theorem semaevS4_inv_evalMatrix_factorRank_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (A₁ A₂ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0)
    (r : ℕ)
    (hfac : HasFactorRank (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) =>
      (semaevS4 a b x₁.1 c₀ x₂.1 x_R)⁻¹) r) :
    min (((A₁.card - 2) + 12) / 13) ((A₂.card + 3) / 4) ≤ r := by
  classical
  -- Exclude the at most 2 elements of `A₁` where `S₃(a, b; x₁, c₀, x_R) = 0`.
  let S := A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ x_R ≠ 0)
  have hS_card : A₁.card - 2 ≤ S.card := by
    let bad := A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ x_R = 0)
    have ⟨hQ_ne, hQ_deg⟩ := semaevS3_poly_ne_zero_of_non2Torsion h2 a b x_R c₀ hR
    have hbad_sub : bad.val ≤ (semaevS3Poly a b c₀ x_R).roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro x hx
      have h0 : semaevS3 a b x c₀ x_R = 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
      exact (mem_roots hQ_ne).mpr (by rw [IsRoot, semaevS3Poly_eval, semaevS3_swap12]; exact h0)
    have hbad_le : bad.card ≤ 2 :=
      le_trans (Multiset.card_le_card hbad_sub) (le_trans (card_roots' _) hQ_deg)
    have hpart := Finset.card_filter_add_card_filter_not (s := A₁)
      (p := fun x₁ => semaevS3 a b x₁ c₀ x_R ≠ 0)
    have hpart' : (A₁.filter (fun x₁ => ¬ semaevS3 a b x₁ c₀ x_R ≠ 0)) = bad := by
      ext x; simp [bad]
    rw [hpart'] at hpart
    have hS_eq : (A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ x_R ≠ 0)).card = S.card := rfl
    rw [hS_eq] at hpart
    omega
  let P : K → K[X] := fun x₁ => semaevS4Poly a b x₁ c₀ x_R
  have hdeg4 : ∀ x₁ ∈ S, (P x₁).natDegree = 4 := fun x₁ hx₁ =>
    semaevS4Poly_natDegree_eq_four a b x₁ c₀ x_R (Finset.mem_filter.mp hx₁).2
  have hirr_bound : ∀ x₁ ∈ S, ∀ q : K[X], Irreducible q → q ∣ P x₁ →
      (S.filter (fun x₂ => q ∣ P x₂)).card ≤ 4 := by
    intro x₁ _ q hq _
    have : Fact (Irreducible q) := ⟨hq⟩
    let L := AdjoinRoot q
    let f : K →+* L := AdjoinRoot.of q
    let α : L := AdjoinRoot.root q
    have h2L : (2 : L) ≠ 0 := by
      have hmap : f 2 = (2 : L) := map_ofNat f 2
      rw [← hmap]; intro h0; exact h2 (f.injective (by simpa using h0))
    have hc₀L : (f c₀) ^ 3 + f a * (f c₀) + f b ≠ 0 := by
      have hmap : f (c₀ ^ 3 + a * c₀ + b) = (f c₀) ^ 3 + f a * (f c₀) + f b := by simp
      rw [← hmap]; intro h0; exact hc₀ (f.injective (by simpa using h0))
    have hRL : (f x_R) ^ 3 + f a * (f x_R) + f b ≠ 0 := by
      have hmap : f (x_R ^ 3 + a * x_R + b) = (f x_R) ^ 3 + f a * (f x_R) + f b := by simp
      rw [← hmap]; intro h0; exact hR (f.injective (by simpa using h0))
    have ⟨hF_ne, hF_deg⟩ :=
      semaevS4_poly_ne_zero_everywhere h2L (f a) (f b) (f c₀) (f x_R) α hc₀L hRL
    let F : L[X] := semaevS4Poly (f a) (f b) α (f x_R) (f c₀)
    have hsub : ((S.filter (fun x₂ => q ∣ P x₂)).image f).val ≤ F.roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro z hz
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
      have hqdvd : q ∣ P x₂ := (Finset.mem_filter.mp hx₂).2
      have hev0 : (P x₂).eval₂ f α = 0 := by
        obtain ⟨g, hg⟩ := hqdvd
        rw [hg, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
      rw [semaevS4Poly_eval₂] at hev0
      have hFeval : F.eval (f x₂) = 0 := by
        rw [semaevS4Poly_eval, semaevS4_swap12_34]
        exact hev0
      exact (mem_roots hF_ne).mpr hFeval
    calc (S.filter (fun x₂ => q ∣ P x₂)).card
        = ((S.filter (fun x₂ => q ∣ P x₂)).image f).card :=
          (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ F.roots.card := Multiset.card_le_card hsub
      _ ≤ F.natDegree := card_roots' F
      _ ≤ 4 := hF_deg
  have hdeg_graph : ∀ x₁ ∈ S,
      (S.filter (fun x₂ => x₂ ≠ x₁ ∧ ¬ IsCoprime (P x₁) (P x₂))).card ≤ 12 := by
    intro x₁ hx₁
    have h := normalizedFactors_noncoprime_card_le S P 4 4
      (fun u hu => by rw [hdeg4 u hu]; omega)
      (fun u hu => by rw [hdeg4 u hu])
      hirr_bound x₁ hx₁
    simpa using h
  obtain ⟨I, hI_sub, hI_indep, hI_card⟩ :=
    greedy_indep_set_card (fun u v => ¬ IsCoprime (P u) (P v))
      (fun _ _ h hc => h hc.symm) 12 S hdeg_graph
  have hfac_I : HasFactorRank (fun (i : {x // x ∈ I}) (y : {b // b ∈ A₂}) =>
      ((P i.1).eval y.1)⁻¹) r := by
    have hsub := hasFactorRank_submatrix hfac
      (fun i : {x // x ∈ I} => ⟨i.1, (Finset.mem_filter.mp (hI_sub i.2)).1⟩) id
    have heq : (fun (i : {x // x ∈ I}) (y : {b // b ∈ A₂}) => ((P i.1).eval y.1)⁻¹) =
        Matrix.submatrix (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) =>
          (semaevS4 a b x₁.1 c₀ x₂.1 x_R)⁻¹)
          (fun i : {x // x ∈ I} => ⟨i.1, (Finset.mem_filter.mp (hI_sub i.2)).1⟩) id := by
      ext i y; dsimp only [Matrix.submatrix, P]; rw [semaevS4Poly_eval]; rfl
    rw [heq]; exact hsub
  have hpf := partial_fraction_factorRank_lb I P 4 (by omega) A₂
    (fun u hu => by rw [hdeg4 u (hI_sub hu)]; omega)
    (fun u hu => by rw [hdeg4 u (hI_sub hu)])
    (fun u hu v hv huv => not_not.mp (hI_indep u hu v hv huv))
    (fun u hu y hy => by
      rw [semaevS4Poly_eval]
      exact hnz u (Finset.mem_filter.mp (hI_sub hu)).1 y hy)
    r hfac_I
  have hceil : ((A₁.card - 2) + 12) / 13 ≤ I.card := by omega
  exact le_trans (min_le_min_right _ hceil) hpf

/-- `Matrix.rank` version of `semaevS4_inv_evalMatrix_factorRank_lb`. -/
theorem semaevS4_inv_evalMatrix_rank_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (A₁ A₂ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0) :
    min (((A₁.card - 2) + 12) / 13) ((A₂.card + 3) / 4) ≤
      (Matrix.of (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) =>
        (semaevS4 a b x₁.1 c₀ x₂.1 x_R)⁻¹)).rank :=
  semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR A₁ A₂ hnz _
    (hasFactorRank_of_rank_le le_rfl)

/-! ## Section 3: Unconditional Any-Order `roABP-IPS`, Set-Multilinear `ΣΠΣ`-IPS, & Arbitrary Non-Affine Encodings -/

/-- A width-`W` read-once algebraic branching program (`CutRoABP`) across a variable cut `U | V`:
any width-`W` roABP whose prefix variables are `U` and suffix variables are `V` computes a function
`f : (U → Bool) → (V → Bool) → K` factoring through the `W` layer states at the cut. -/
structure CutRoABP (K U V : Type*) [CommSemiring K] (W : ℕ)
    (f : (U → Bool) → (V → Bool) → K) : Prop where
  factor : HasFactorRank (fun u v => f u v) W

/-- A top-fan-in-`s` set-multilinear depth-3 (`ΣΠΣ`) circuit across a partition `U | V` computes
`f u v = ∑ t : Fin s, L_t(u) * R_t(v)`. -/
structure SetMultilinearSPS (K U V : Type*) [CommSemiring K] (s : ℕ)
    (f : (U → Bool) → (V → Bool) → K) : Prop where
  factor : HasFactorRank (fun u v => f u v) s

/-- **Arbitrary-Order Width-`W` Functional `roABP` (`AnyOrderRoABP`):**
Given ANY adversarial variable ordering `ord : ι ≃ Fin n`, a width-`W` roABP in order `ord`
computing `f : (ι → Bool) → K` has a width-`W` `CutRoABP` across EVERY prefix/suffix cut `c`. -/
structure AnyOrderRoABP (K ι : Type*) [CommSemiring K] {n : ℕ}
    (ord : ι ≃ Fin n) (W : ℕ) (f : (ι → Bool) → K) : Prop where
  cut : ∀ c : ℕ,
    HasFactorRank
      (fun (u : {v : ι // (ord v).val < c} → Bool) (w : {v : ι // c ≤ (ord v).val} → Bool) =>
        f (fun v => if h : (ord v).val < c then u ⟨v, h⟩ else w ⟨v, Nat.not_lt.mp h⟩)) W

/-- Functional `IPS_lin` refutation certificate for a single polynomial axiom `P(z) = 0` on `{0, 1}^ι`:
a certificate `C : (ι → Bool) → K` satisfying `C z * P z = 1` for every Boolean assignment `z`.
(Any polynomial identity `C(z) P(z) + ∑ Q_i(z)(z_i² - z_i) = 1` of UNBOUNDED degree satisfies this!) -/
def IsFunctionalIPSLin {K ι : Type*} [CommRing K]
    (P : (ι → Bool) → K) (C : (ι → Bool) → K) : Prop :=
  ∀ z : ι → Bool, C z * P z = 1

/-- Every functional `IPS_lin` certificate equals the exact pointwise reciprocal `P(z)⁻¹`. -/
theorem functionalIPSLin_eq_inv {K ι : Type*} [Field K]
    {P C : (ι → Bool) → K} (h : IsFunctionalIPSLin P C) :
    ∀ z, C z = (P z)⁻¹ := by
  intro z
  have hz := h z
  have hP : P z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hz; exact zero_ne_one hz
  exact eq_inv_of_mul_eq_one_left hz

/-- Every functional `IPS_lin` certificate forces `P z ≠ 0` everywhere on `{0, 1}^ι`. -/
theorem functionalIPSLin_ne_zero {K ι : Type*} [Field K]
    {P C : (ι → Bool) → K} (h : IsFunctionalIPSLin P C) :
    ∀ z, P z ≠ 0 := by
  intro z h0
  have hz := h z; rw [h0, mul_zero] at hz; exact zero_ne_one hz

/-- **Midpoint-Cut Freezing Lemma for ANY Adversarial Ordering `ord : (Fin k ⊕ Fin k) ≃ Fin (2 * k)`:**
At the midpoint cut `c = k`, let `U = {v | ord v < k}` and `V = {v | k ≤ ord v}`.
Either `U` contains `≥ (k + 1) / 2` left-block bits AND `V` contains `≥ (k + 1) / 2` right-block bits,
OR `U` contains `≥ (k + 1) / 2` right-block bits AND `V` contains `≥ (k + 1) / 2` left-block bits!
In BOTH cases, freezing the opposite subsets produces a `2^⌈k/2⌉ × 2^⌈k/2⌉` submatrix of
independent `enc₁` vs `enc₂` values across the cut `U | V`! -/
theorem anyOrder_midpoint_split_rank {K : Type*} [CommSemiring K]
    {k W : ℕ} (ord : (Fin k ⊕ Fin k) ≃ Fin (2 * k))
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (G : K → K → K)
    (hro : AnyOrderRoABP K (Fin k ⊕ Fin k) ord W
      (fun z => G (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))))) :
    ∃ (A₁ A₂ : Finset K),
      A₁.card = 2 ^ ((k + 1) / 2) ∧ A₂.card = 2 ^ ((k + 1) / 2) ∧
      (∀ x ∈ A₁, ∃ u, enc₁ u = x) ∧ (∀ y ∈ A₂, ∃ v, enc₂ v = y) ∧
      HasFactorRank (fun (x : {a // a ∈ A₁}) (y : {b // b ∈ A₂}) => G x.1 y.1) W := by
  classical
  let UL : Finset (Fin k) := Finset.univ.filter (fun i => (ord (Sum.inl i)).val < k)
  let UR : Finset (Fin k) := Finset.univ.filter (fun j => (ord (Sum.inr j)).val < k)
  let VL : Finset (Fin k) := Finset.univ.filter (fun i => k ≤ (ord (Sum.inl i)).val)
  let VR : Finset (Fin k) := Finset.univ.filter (fun j => k ≤ (ord (Sum.inr j)).val)
  have hUL_VL : UL.card + VL.card = k := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun i => (ord (Sum.inl i)).val < k)
    have hneg : Finset.univ.filter (fun i : Fin k => ¬ (ord (Sum.inl i)).val < k) = VL := by
      ext i; simp [VL]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hUR_VR : UR.card + VR.card = k := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (p := fun j => (ord (Sum.inr j)).val < k)
    have hneg : Finset.univ.filter (fun j : Fin k => ¬ (ord (Sum.inr j)).val < k) = VR := by
      ext j; simp [VR]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at h
    exact h
  -- Total elements with `ord v < k` equals `k`!
  have hU_total : UL.card + UR.card = k := by
    let Uall : Finset (Fin k ⊕ Fin k) := Finset.univ.filter (fun v => (ord v).val < k)
    have hUall_card : Uall.card = k := by
      have hbij : Uall.card = (Finset.univ.filter (fun x : Fin (2 * k) => x.val < k)).card := by
        refine Finset.card_bij (fun v _ => ord v)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
          (fun v₁ _ v₂ _ h => ord.injective h)
          (fun x hx => ⟨ord.symm x,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hx).2⟩,
            ord.apply_symm_apply x⟩)
      rw [hbij]
      have hfin : (Finset.univ.filter (fun x : Fin (2 * k) => x.val < k)).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin k))
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Fin.ext (congrArg (fun z : Fin k => z.val) h))
          (fun y _ => ⟨⟨y.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
      rw [hfin, Finset.card_univ, Fintype.card_fin]
    have hdisj : Uall = UL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        UR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext v
      cases v with
      | inl i => simp [Uall, UL, UR]
      | inr j => simp [Uall, UL, UR]
    have hdisj_sets : Disjoint (UL.map ⟨Sum.inl, Sum.inl_injective⟩)
        (UR.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hv1
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hv2
      have heq : (Sum.inl i : Fin k ⊕ Fin k) = Sum.inr j := by simpa using hi.trans hj.symm
      exact Sum.inl_ne_inr heq
    rw [hdisj, Finset.card_union_of_disjoint hdisj_sets, Finset.card_map, Finset.card_map] at hUall_card
    exact hUall_card
  have hcut := hro.cut k
  -- Helper: from any subset `S ⊆ Fin k` of size `m`, `enc` produces `2^m` distinct values in `K`.
  set h := (k + 1) / 2
  by_cases hcase : h ≤ UL.card
  · -- Case 1: `h ≤ UL.card` AND `VR.card = UL.card ≥ h`!
    have hVR : h ≤ VR.card := by omega
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hcase
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hVR
    let pad₁ : (S₁ → Bool) → (Fin k → Bool) := fun a i => if hi : i ∈ S₁ then a ⟨i, hi⟩ else false
    let pad₂ : (S₂ → Bool) → (Fin k → Bool) := fun b j => if hj : j ∈ S₂ then b ⟨j, hj⟩ else false
    have hpad₁_inj : Function.Injective pad₁ := by
      intro a₁ a₂ heq
      ext ⟨i, hi⟩
      have := congrFun heq i
      simpa [pad₁, hi] using this
    have hpad₂_inj : Function.Injective pad₂ := by
      intro b₁ b₂ heq
      ext ⟨j, hj⟩
      have := congrFun heq j
      simpa [pad₂, hj] using this
    let φ₁ : (S₁ → Bool) → K := fun a => enc₁ (pad₁ a)
    let φ₂ : (S₂ → Bool) → K := fun b => enc₂ (pad₂ b)
    have hφ₁_inj : Function.Injective φ₁ := h1_inj.comp hpad₁_inj
    have hφ₂_inj : Function.Injective φ₂ := h2_inj.comp hpad₂_inj
    let A₁ : Finset K := Finset.univ.image φ₁
    let A₂ : Finset K := Finset.univ.image φ₂
    have hA₁_card : A₁.card = 2 ^ h := by
      rw [Finset.card_image_of_injective _ hφ₁_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, hS₁_card]
    have hA₂_card : A₂.card = 2 ^ h := by
      rw [Finset.card_image_of_injective _ hφ₂_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, hS₂_card]
    refine ⟨A₁, A₂, hA₁_card, hA₂_card, ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨pad₁ a, rfl⟩
    · intro y hy; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨pad₂ b, rfl⟩
    · -- Map each `x ∈ A₁` to its preimage assignment on `{v | ord v < k}` (setting `UR` to `false`),
      -- and each `y ∈ A₂` to its preimage assignment on `{v | k ≤ ord v}` (setting `VL` to `false`).
      let inv₁ : {x // x ∈ A₁} → (S₁ → Bool) := fun x =>
        Classical.choose (Finset.mem_image.mp x.2)
      let inv₂ : {y // y ∈ A₂} → (S₂ → Bool) := fun y =>
        Classical.choose (Finset.mem_image.mp y.2)
      have hinv₁ : ∀ x, φ₁ (inv₁ x) = x.1 := fun x =>
        (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      have hinv₂ : ∀ y, φ₂ (inv₂ y) = y.1 := fun y =>
        (Classical.choose_spec (Finset.mem_image.mp y.2)).2
      let mapU : {x // x ∈ A₁} → ({v : Fin k ⊕ Fin k // (ord v).val < k} → Bool) :=
        fun x ⟨v, _⟩ => match v with
          | Sum.inl i => pad₁ (inv₁ x) i
          | Sum.inr _ => false
      let mapV : {y // y ∈ A₂} → ({v : Fin k ⊕ Fin k // k ≤ (ord v).val} → Bool) :=
        fun y ⟨v, _⟩ => match v with
          | Sum.inl _ => false
          | Sum.inr j => pad₂ (inv₂ y) j
      refine hasFactorRank_congr (hasFactorRank_submatrix hcut mapU mapV) fun x y => ?_
      change G (enc₁ (fun i => if hlt : (ord (Sum.inl i)).val < k then mapU x ⟨Sum.inl i, hlt⟩
          else mapV y ⟨Sum.inl i, Nat.not_lt.mp hlt⟩))
        (enc₂ (fun j => if hlt : (ord (Sum.inr j)).val < k then mapU x ⟨Sum.inr j, hlt⟩
          else mapV y ⟨Sum.inr j, Nat.not_lt.mp hlt⟩)) = G x.1 y.1
      have hleft : (fun i : Fin k =>
          if hlt : (ord (Sum.inl i)).val < k then mapU x ⟨Sum.inl i, hlt⟩
          else mapV y ⟨Sum.inl i, Nat.not_lt.mp hlt⟩) = pad₁ (inv₁ x) := by
        ext i
        by_cases hlt : (ord (Sum.inl i)).val < k
        · simp [hlt, mapU]
        · have hi_notin : i ∉ S₁ := by
            intro hiS
            have := (Finset.mem_filter.mp (hS₁_sub hiS)).2
            exact hlt this
          simp [hlt, mapV, pad₁, hi_notin]
      have hright : (fun j : Fin k =>
          if hlt : (ord (Sum.inr j)).val < k then mapU x ⟨Sum.inr j, hlt⟩
          else mapV y ⟨Sum.inr j, Nat.not_lt.mp hlt⟩) = pad₂ (inv₂ y) := by
        ext j
        by_cases hlt : (ord (Sum.inr j)).val < k
        · have hj_notin : j ∉ S₂ := by
            intro hjS
            have := (Finset.mem_filter.mp (hS₂_sub hjS)).2
            omega
          simp [hlt, mapU, pad₂, hj_notin]
        · simp [hlt, mapV]
      rw [hleft, hright, ← hinv₁ x, ← hinv₂ y]
  · -- Case 2: `UL.card < h`, so `UR.card ≥ h` AND `VL.card = UR.card ≥ h`!
    -- Here `U` controls `enc₂` and `V` controls `enc₁`; transpose using `hG_sym`!
    have hUR : h ≤ UR.card := by omega
    have hVL : h ≤ VL.card := by omega
    obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := Finset.exists_subset_card_eq hVL
    obtain ⟨S₂, hS₂_sub, hS₂_card⟩ := Finset.exists_subset_card_eq hUR
    let pad₁ : (S₁ → Bool) → (Fin k → Bool) := fun a i => if hi : i ∈ S₁ then a ⟨i, hi⟩ else false
    let pad₂ : (S₂ → Bool) → (Fin k → Bool) := fun b j => if hj : j ∈ S₂ then b ⟨j, hj⟩ else false
    have hpad₁_inj : Function.Injective pad₁ := by
      intro a₁ a₂ heq; ext ⟨i, hi⟩; have := congrFun heq i; simpa [pad₁, hi] using this
    have hpad₂_inj : Function.Injective pad₂ := by
      intro b₁ b₂ heq; ext ⟨j, hj⟩; have := congrFun heq j; simpa [pad₂, hj] using this
    let φ₁ : (S₁ → Bool) → K := fun a => enc₁ (pad₁ a)
    let φ₂ : (S₂ → Bool) → K := fun b => enc₂ (pad₂ b)
    have hφ₁_inj : Function.Injective φ₁ := h1_inj.comp hpad₁_inj
    have hφ₂_inj : Function.Injective φ₂ := h2_inj.comp hpad₂_inj
    let A₁ : Finset K := Finset.univ.image φ₁
    let A₂ : Finset K := Finset.univ.image φ₂
    have hA₁_card : A₁.card = 2 ^ h := by
      rw [Finset.card_image_of_injective _ hφ₁_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, hS₁_card]
    have hA₂_card : A₂.card = 2 ^ h := by
      rw [Finset.card_image_of_injective _ hφ₂_inj, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, hS₂_card]
    refine ⟨A₁, A₂, hA₁_card, hA₂_card, ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨pad₁ a, rfl⟩
    · intro y hy; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨pad₂ b, rfl⟩
    · let inv₁ : {x // x ∈ A₁} → (S₁ → Bool) := fun x =>
        Classical.choose (Finset.mem_image.mp x.2)
      let inv₂ : {y // y ∈ A₂} → (S₂ → Bool) := fun y =>
        Classical.choose (Finset.mem_image.mp y.2)
      have hinv₁ : ∀ x, φ₁ (inv₁ x) = x.1 := fun x =>
        (Classical.choose_spec (Finset.mem_image.mp x.2)).2
      have hinv₂ : ∀ y, φ₂ (inv₂ y) = y.1 := fun y =>
        (Classical.choose_spec (Finset.mem_image.mp y.2)).2
      let mapU : {y // y ∈ A₂} → ({v : Fin k ⊕ Fin k // (ord v).val < k} → Bool) :=
        fun y ⟨v, _⟩ => match v with
          | Sum.inl _ => false
          | Sum.inr j => pad₂ (inv₂ y) j
      let mapV : {x // x ∈ A₁} → ({v : Fin k ⊕ Fin k // k ≤ (ord v).val} → Bool) :=
        fun x ⟨v, _⟩ => match v with
          | Sum.inl i => pad₁ (inv₁ x) i
          | Sum.inr _ => false
      refine hasFactorRank_congr (hasFactorRank_transpose (hasFactorRank_submatrix hcut mapU mapV)) fun x y => ?_
      change G (enc₁ (fun i => if hlt : (ord (Sum.inl i)).val < k then mapU y ⟨Sum.inl i, hlt⟩
          else mapV x ⟨Sum.inl i, Nat.not_lt.mp hlt⟩))
        (enc₂ (fun j => if hlt : (ord (Sum.inr j)).val < k then mapU y ⟨Sum.inr j, hlt⟩
          else mapV x ⟨Sum.inr j, Nat.not_lt.mp hlt⟩)) = G x.1 y.1
      have hleft : (fun i : Fin k =>
          if hlt : (ord (Sum.inl i)).val < k then mapU y ⟨Sum.inl i, hlt⟩
          else mapV x ⟨Sum.inl i, Nat.not_lt.mp hlt⟩) = pad₁ (inv₁ x) := by
        ext i
        by_cases hlt : (ord (Sum.inl i)).val < k
        · have hi_notin : i ∉ S₁ := by
            intro hiS
            have := (Finset.mem_filter.mp (hS₁_sub hiS)).2
            omega
          simp [hlt, mapU, pad₁, hi_notin]
        · simp [hlt, mapV]
      have hright : (fun j : Fin k =>
          if hlt : (ord (Sum.inr j)).val < k then mapU y ⟨Sum.inr j, hlt⟩
          else mapV x ⟨Sum.inr j, Nat.not_lt.mp hlt⟩) = pad₂ (inv₂ y) := by
        ext j
        by_cases hlt : (ord (Sum.inr j)).val < k
        · simp [hlt, mapU]
        · have hj_notin : j ∉ S₂ := by
            intro hjS
            have := (Finset.mem_filter.mp (hS₂_sub hjS)).2
            exact hlt this
          simp [hlt, mapV, pad₂, hj_notin]
      rw [hleft, hright, ← hinv₁ x, ← hinv₂ y]

/-- Restricting an `AnyOrderRoABP` on `ι₁ ⊕ ι₂` by freezing the right block `ι₂` to a constant
`w₀ : ι₂ → Bool` yields an `AnyOrderRoABP` of the **SAME width `≤ W`** on `ι₁` in the induced
order! -/
theorem anyOrderRoABP_freeze_right {K ι₁ ι₂ : Type*} [CommSemiring K]
    [Fintype ι₁] [Fintype ι₂] {n : ℕ}
    (ord : (ι₁ ⊕ ι₂) ≃ Fin n) (W : ℕ)
    (f : (ι₁ ⊕ ι₂ → Bool) → K)
    (hro : AnyOrderRoABP K (ι₁ ⊕ ι₂) ord W f)
    (w₀ : ι₂ → Bool) :
    ∃ (ord₁ : ι₁ ≃ Fin (Fintype.card ι₁)),
      AnyOrderRoABP K ι₁ ord₁ W (fun u => f (Sum.elim u w₀)) := by
  classical
  -- Order `ι₁` by the order-preserving embedding `i ↦ (ord (Sum.inl i)).val` into `Fin n`!
  let S : Finset (Fin n) := Finset.univ.image (fun i : ι₁ => ord (Sum.inl i))
  have hS_card : S.card = Fintype.card ι₁ := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ (fun a b hab => Sum.inl_injective (ord.injective hab)),
      Finset.card_univ]
  let eFin : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let toS : ι₁ ≃ S :=
    { toFun := fun i => ⟨ord (Sum.inl i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun s => Classical.choose (Finset.mem_image.mp s.2)
      left_inv := fun i => by
        have hspec := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (fun j : ι₁ => ord (Sum.inl j)) (Finset.mem_univ i)))).2
        exact Sum.inl_injective (ord.injective hspec)
      right_inv := fun s => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp s.2)).2 }
  let ord₁ : ι₁ ≃ Fin (Fintype.card ι₁) :=
    toS.trans (eFin.symm.toEquiv.trans (finCongr hS_card))
  refine ⟨ord₁, ⟨fun c => ?_⟩⟩
  by_cases hc : c < S.card
  · let t : ℕ := (eFin ⟨c, hc⟩ : Fin n).val
    have hiff : ∀ i : ι₁, (ord₁ i).val < c ↔ (ord (Sum.inl i)).val < t := by
      intro i
      have h1 : (ord₁ i).val = (eFin.symm (toS i)).val := rfl
      rw [h1]
      have hlt_iff : (eFin.symm (toS i)).val < c ↔ eFin.symm (toS i) < ⟨c, hc⟩ := Iff.rfl
      rw [hlt_iff, ← eFin.lt_iff_lt, eFin.apply_symm_apply]
      rfl
    let mapU : ({i : ι₁ // (ord₁ i).val < c} → Bool) →
        ({v : ι₁ ⊕ ι₂ // (ord v).val < t} → Bool) :=
      fun u ⟨v, hv⟩ => match v with
        | Sum.inl i => u ⟨i, (hiff i).mpr hv⟩
        | Sum.inr j => w₀ j
    let mapV : ({i : ι₁ // c ≤ (ord₁ i).val} → Bool) →
        ({v : ι₁ ⊕ ι₂ // t ≤ (ord v).val} → Bool) :=
      fun w ⟨v, hv⟩ => match v with
        | Sum.inl i => w ⟨i, Nat.not_lt.mp (fun h => Nat.not_lt.mpr hv ((hiff i).mp h))⟩
        | Sum.inr j => w₀ j
    have hsub := hasFactorRank_submatrix (hro.cut t) mapU mapV
    have heq : (fun (u : {i : ι₁ // (ord₁ i).val < c} → Bool)
        (w : {i : ι₁ // c ≤ (ord₁ i).val} → Bool) =>
        f (Sum.elim (fun i => if h : (ord₁ i).val < c then u ⟨i, h⟩ else w ⟨i, Nat.not_lt.mp h⟩) w₀)) =
        Matrix.submatrix
          (fun (u' : {v : ι₁ ⊕ ι₂ // (ord v).val < t} → Bool)
               (w' : {v : ι₁ ⊕ ι₂ // t ≤ (ord v).val} → Bool) =>
            f (fun v => if h : (ord v).val < t then u' ⟨v, h⟩ else w' ⟨v, Nat.not_lt.mp h⟩))
          mapU mapV := by
      ext u w
      dsimp only [Matrix.submatrix]
      congr 1; funext v
      cases v with
      | inl i =>
        by_cases h1 : (ord₁ i).val < c
        · have h2 : (ord (Sum.inl i)).val < t := (hiff i).mp h1
          simp [h1, h2, mapU]
        · have h2 : ¬ (ord (Sum.inl i)).val < t := fun h => h1 ((hiff i).mpr h)
          simp [h1, h2, mapV]
      | inr j =>
        by_cases h2 : (ord (Sum.inr j)).val < t <;> simp [h2, mapU, mapV]
    rw [heq]; exact hsub
  · let mapU : ({i : ι₁ // (ord₁ i).val < c} → Bool) →
        ({v : ι₁ ⊕ ι₂ // (ord v).val < n} → Bool) :=
      fun u ⟨v, _⟩ => match v with
        | Sum.inl i => u ⟨i, lt_of_lt_of_le (ord₁ i).isLt (by omega)⟩
        | Sum.inr j => w₀ j
    let mapV : ({i : ι₁ // c ≤ (ord₁ i).val} → Bool) →
        ({v : ι₁ ⊕ ι₂ // n ≤ (ord v).val} → Bool) :=
      fun _ ⟨v, hv⟩ => absurd (ord v).isLt (Nat.not_lt.mpr hv)
    have hsub := hasFactorRank_submatrix (hro.cut n) mapU mapV
    have heq : (fun (u : {i : ι₁ // (ord₁ i).val < c} → Bool)
        (w : {i : ι₁ // c ≤ (ord₁ i).val} → Bool) =>
        f (Sum.elim (fun i => if h : (ord₁ i).val < c then u ⟨i, h⟩ else w ⟨i, Nat.not_lt.mp h⟩) w₀)) =
        Matrix.submatrix
          (fun (u' : {v : ι₁ ⊕ ι₂ // (ord v).val < n} → Bool)
               (w' : {v : ι₁ ⊕ ι₂ // n ≤ (ord v).val} → Bool) =>
            f (fun v => if h : (ord v).val < n then u' ⟨v, h⟩ else w' ⟨v, Nat.not_lt.mp h⟩))
          mapU mapV := by
      ext u w
      dsimp only [Matrix.submatrix]
      congr 1; funext v
      cases v with
      | inl i =>
        have h1 : (ord₁ i).val < c := lt_of_lt_of_le (ord₁ i).isLt (by omega)
        have h2 : (ord (Sum.inl i)).val < n := (ord (Sum.inl i)).isLt
        simp [h1, h2, mapU]
      | inr j =>
        have h2 : (ord (Sum.inr j)).val < n := (ord (Sum.inr j)).isLt
        simp [h2, mapU]
    rw [heq]; exact hsub

/-- **HEADLINE 3A — Block-Order `roABP-IPS` / Set-Multilinear `ΣΠΣ`-IPS Lockout on `S₃`
(Arbitrary Non-Affine Encodings!):**
For ANY field `K` (`2 ≠ 0`), ANY non-2-torsion `x_R`, and ANY injective (possibly arbitrarily
nonlinear!) encodings `enc₁, enc₂ : (Fin k → Bool) → K`, EVERY width-`W` block-cut `CutRoABP`
(or top-fan-in-`W` `SetMultilinearSPS`) `IPS_lin` refutation of `S₃(enc₁(u), enc₂(v), x_R) = 0`
satisfies `(2 ^ k - 1 + 2) / 3 ≤ W`! -/
theorem block_roABP_IPS_S3_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k W : ℕ} {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k → Bool) → (Fin k → Bool) → K}
    (hips : ∀ u v, C u v * semaevS3 a b (enc₁ u) (enc₂ v) x_R = 1)
    (hro : CutRoABP K (Fin k) (Fin k) W C) :
    (2 ^ k + 1) / 3 ≤ W := by
  classical
  let A₁ : Finset K := Finset.univ.image enc₁
  let A₂ : Finset K := Finset.univ.image enc₂
  have hA₁ : A₁.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hA₂ : A₂.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS3 a b x₁ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ A₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ A₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac : HasFactorRank (fun (x : {a // a ∈ A₁}) (y : {b // b ∈ A₂}) =>
      (semaevS3 a b x.1 y.1 x_R)⁻¹) W := by
    have hsub := hasFactorRank_submatrix hro.factor inv₁ inv₂
    have heq : (fun (x : {a // a ∈ A₁}) (y : {b // b ∈ A₂}) => (semaevS3 a b x.1 y.1 x_R)⁻¹) =
        Matrix.submatrix (fun u v => C u v) inv₁ inv₂ := by
      ext x y
      dsimp only [Matrix.submatrix]
      have h1 := hips (inv₁ x) (inv₂ y)
      rw [hinv₁ x, hinv₂ y] at h1
      exact (eq_inv_of_mul_eq_one_left h1).symm
    rw [heq]; exact hsub
  have hlb := semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR A₁ A₂ hnz W hfac
  have herase : A₁.card - 1 ≤ (A₁.erase x_R).card := Finset.pred_card_le_card_erase
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmin : (2 ^ k + 1) / 3 ≤ min (((A₁.erase x_R).card + 2) / 3) ((A₂.card + 1) / 2) := by
    rw [hA₁] at herase
    rw [hA₂]
    omega
  exact le_trans hmin hlb

/-- **HEADLINE 3B — UNCONDITIONAL ANY-ORDER `roABP-IPS` Lower Bound on `S₃`
(Every Variable Ordering `ord` AND Every Injective Non-Affine Encoding!):**
`(2 ^ ((k + 1) / 2) + 1) / 3 ≤ W`! -/
theorem anyOrder_roABP_IPS_S3_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k W : ℕ} (ord : (Fin k ⊕ Fin k) ≃ Fin (2 * k))
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderRoABP K (Fin k ⊕ Fin k) ord W C) :
    (2 ^ ((k + 1) / 2) + 1) / 3 ≤ W := by
  classical
  have hC_eq : C = fun z =>
      (semaevS3 a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R)⁻¹ := by
    ext z; exact functionalIPSLin_eq_inv hips z
  rw [hC_eq] at hro
  obtain ⟨A₁, A₂, hA₁, hA₂, hsub₁, hsub₂, hfac⟩ :=
    anyOrder_midpoint_split_rank ord h1_inj h2_inj
      (fun x y => (semaevS3 a b x y x_R)⁻¹) hro
  have hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS3 a b x₁ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨u, rfl⟩ := hsub₁ x₁ hx₁
    obtain ⟨v, rfl⟩ := hsub₂ x₂ hx₂
    exact functionalIPSLin_ne_zero hips (Sum.elim u v)
  have hlb := semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR A₁ A₂ hnz W hfac
  have herase : A₁.card - 1 ≤ (A₁.erase x_R).card := Finset.pred_card_le_card_erase
  have hpos : 1 ≤ 2 ^ ((k + 1) / 2) := Nat.one_le_two_pow
  have hmin : (2 ^ ((k + 1) / 2) + 1) / 3 ≤
      min (((A₁.erase x_R).card + 2) / 3) ((A₂.card + 1) / 2) := by
    rw [hA₁] at herase
    rw [hA₂]
    omega
  exact le_trans hmin hlb

/-- **HEADLINE 3C — UNCONDITIONAL ANY-ORDER `roABP-IPS` Lower Bound on Symmetrized Semaev `S₃^sym`:**
For EVERY variable ordering `ord` of `(e₁, e₂)` and EVERY injective encodings `enc₁, enc₂`:
`(2 ^ ((k + 1) / 2) + 2) / 3 ≤ W`! -/
theorem anyOrder_roABP_IPS_S3Sym_lb {K : Type*} [Field K] [DecidableEq K]
    (a b x_R : K) (hxR : x_R ≠ 0)
    {k W : ℕ} (ord : (Fin k ⊕ Fin k) ≃ Fin (2 * k))
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3Sym a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderRoABP K (Fin k ⊕ Fin k) ord W C) :
    (2 ^ ((k + 1) / 2) + 2) / 3 ≤ W := by
  classical
  -- Note `S₃^sym(e₁, e₂)` is NOT symmetric in `(e₁, e₂)`, so we handle Case 1 & Case 2 using
  -- `hasFactorRank_transpose` directly on the non-symmetric `G e₁ e₂ := (S₃^sym e₁ e₂ x_R)⁻¹`!
  -- Actually `anyOrder_midpoint_split_rank` NEVER even used `hG_sym`! Check: in Case 2,
  -- `hleft = pad₁ (inv₁ x)`, `hright = pad₂ (inv₂ y)` evaluates `G x y` directly!
  have hC_eq : C = fun z =>
      (semaevS3Sym a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R)⁻¹ := by
    ext z; exact functionalIPSLin_eq_inv hips z
  rw [hC_eq] at hro
  obtain ⟨E₁, E₂, hE₁, hE₂, hsub₁, hsub₂, hfac⟩ :=
    anyOrder_midpoint_split_rank ord h1_inj h2_inj
      (fun x y => (semaevS3Sym a b x y x_R)⁻¹) hro
  have hnz : ∀ e₁ ∈ E₁, ∀ e₂ ∈ E₂, semaevS3Sym a b e₁ e₂ x_R ≠ 0 := by
    intro e₁ he₁ e₂ he₂
    obtain ⟨u, rfl⟩ := hsub₁ e₁ he₁
    obtain ⟨v, rfl⟩ := hsub₂ e₂ he₂
    exact functionalIPSLin_ne_zero hips (Sum.elim u v)
  have hlb := semaevS3Sym_inv_evalMatrix_factorRank_lb a b x_R hxR E₁ E₂ hnz W hfac
  have hmin : (2 ^ ((k + 1) / 2) + 2) / 3 ≤
      min ((E₁.card + 2) / 3) ((E₂.card + 1) / 2) := by
    rw [hE₁, hE₂]; omega
  exact le_trans hmin hlb

/-- **HEADLINE 3D — UNCONDITIONAL ANY-ORDER `roABP-IPS` Lower Bound on `S₄`
(3 Blocks, Every Variable Ordering `ord : ((Fin k ⊕ Fin k) ⊕ Fin k) ≃ Fin (3 * k)`!):**
Freezing block 3 to any witness `w₀` with non-2-torsion `c₀ = enc₃ w₀` yields:
`((2 ^ ((k + 1) / 2) - 2) + 12) / 13 ≤ W`! -/
theorem anyOrder_roABP_IPS_S4_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k W : ℕ} (ord : ((Fin k ⊕ Fin k) ⊕ Fin k) ≃ Fin (3 * k))
    {enc₁ enc₂ enc₃ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin k → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + a * (enc₃ w₀) + b ≠ 0)
    {C : ((Fin k ⊕ Fin k) ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 a b
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : AnyOrderRoABP K ((Fin k ⊕ Fin k) ⊕ Fin k) ord W C) :
    ((2 ^ ((k + 1) / 2) - 2) + 12) / 13 ≤ W := by
  classical
  obtain ⟨ord₁₂, hro₁₂⟩ := anyOrderRoABP_freeze_right ord W C hro w₀
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let ord' : (Fin k ⊕ Fin k) ≃ Fin (2 * k) := ord₁₂.trans (finCongr hcard)
  have hro' : AnyOrderRoABP K (Fin k ⊕ Fin k) ord' W (fun u => C (Sum.elim u w₀)) :=
    ⟨fun c => hro₁₂.cut c⟩
  have hC_eq : (fun u => C (Sum.elim u w₀)) = fun u =>
      (semaevS4 a b (enc₁ (fun i => u (Sum.inl i))) (enc₃ w₀)
        (enc₂ (fun j => u (Sum.inr j))) x_R)⁻¹ := by
    ext u
    exact functionalIPSLin_eq_inv hips (Sum.elim u w₀)
  rw [hC_eq] at hro'
  obtain ⟨A₁, A₂, hA₁, hA₂, hsub₁, hsub₂, hfac⟩ :=
    anyOrder_midpoint_split_rank ord' h1_inj h2_inj
      (fun x y => (semaevS4 a b x (enc₃ w₀) y x_R)⁻¹) hro'
  have hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS4 a b x₁ (enc₃ w₀) x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨u, rfl⟩ := hsub₁ x₁ hx₁
    obtain ⟨v, rfl⟩ := hsub₂ x₂ hx₂
    exact functionalIPSLin_ne_zero hips (Sum.elim (Sum.elim u v) w₀)
  have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b (enc₃ w₀) x_R hc₀ hR A₁ A₂ hnz W hfac
  have hmin : ((2 ^ ((k + 1) / 2) - 2) + 12) / 13 ≤
      min (((A₁.card - 2) + 12) / 13) ((A₂.card + 3) / 4) := by
    rw [hA₁, hA₂]; omega
  exact le_trans hmin hlb

/-- **Block-Order `roABP-IPS` / Set-Multilinear `ΣΠΣ`-IPS Lower Bound on `S₄`:**
`((2 ^ k - 2) + 12) / 13 ≤ W`! -/
theorem block_roABP_IPS_S4_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k W : ℕ} {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k → Bool) → (Fin k → Bool) → K}
    (hips : ∀ u v, C u v * semaevS4 a b (enc₁ u) c₀ (enc₂ v) x_R = 1)
    (hro : CutRoABP K (Fin k) (Fin k) W C) :
    ((2 ^ k - 2) + 12) / 13 ≤ W := by
  classical
  let A₁ : Finset K := Finset.univ.image enc₁
  let A₂ : Finset K := Finset.univ.image enc₂
  have hA₁ : A₁.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h1_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hA₂ : A₂.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, semaevS4 a b x₁ c₀ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h1 := hips u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ A₁} → (Fin k → Bool) := fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ A₂} → (Fin k → Bool) := fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac : HasFactorRank (fun (x : {a // a ∈ A₁}) (y : {b // b ∈ A₂}) =>
      (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹) W := by
    have hsub := hasFactorRank_submatrix hro.factor inv₁ inv₂
    have heq : (fun (x : {a // a ∈ A₁}) (y : {b // b ∈ A₂}) => (semaevS4 a b x.1 c₀ y.1 x_R)⁻¹) =
        Matrix.submatrix (fun u v => C u v) inv₁ inv₂ := by
      ext x y
      dsimp only [Matrix.submatrix]
      have h1 := hips (inv₁ x) (inv₂ y)
      rw [hinv₁ x, hinv₂ y] at h1
      exact (eq_inv_of_mul_eq_one_left h1).symm
    rw [heq]; exact hsub
  have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR A₁ A₂ hnz W hfac
  have hmin : ((2 ^ k - 2) + 12) / 13 ≤
      min (((A₁.card - 2) + 12) / 13) ((A₂.card + 3) / 4) := by
    rw [hA₁, hA₂]; omega
  exact le_trans hmin hlb

/-! ## Section 4: Split Semaev (`m`-Way Auxiliary-Variable Splitting) Lockout -/

/-- Functional `IPS_lin` refutation of the **Split Semaev `S₄` system**
`{ S₃(x₁, x₂, u) = 0, S₃(x₃, x_R, u) = 0 }` with auxiliary variable `u` (encoded over any domain `U`
— either a free field variable `U = K` or a bit-encoded box `U = (Fin k_u → Bool)`!). -/
def IsSplitSemaevIPSLin {K ι₁₂ ι₃ U : Type*} [CommRing K]
    (a b x_R : K)
    (enc₁ enc₂ : ι₁₂ → K) (enc₃ : ι₃ → K) (encU : U → K)
    (C₁ C₂ : ι₁₂ → ι₃ → U → K) : Prop :=
  ∀ z₁₂ z₃ u,
    C₁ z₁₂ z₃ u * semaevS3 a b (enc₁ z₁₂) (enc₂ z₁₂) (encU u) +
    C₂ z₁₂ z₃ u * semaevS3 a b (enc₃ z₃) x_R (encU u) = 1

/-- **HEADLINE 4A — Zero-Overhead Split-Semaev Reduction (`splitSemaev_reduces_to_S3`):**
If there exists ANY witness `(z₃⁰, u⁰)` such that `S₃(a, b; enc₃ z₃⁰, x_R, encU u⁰) = 0`
(which holds automatically for EVERY curve point `P₃` with `enc₃ z₃⁰ = x(P₃)` and
`encU u⁰ = x(P₃ + R)`!), then evaluating at `(z₃⁰, u⁰)` kills `C₂ · S₃(x₃, x_R, u)` identically
and yields an EXACT functional `IPS_lin` refutation of `S₃(enc₁, enc₂, encU u⁰) = 0`! -/
theorem splitSemaev_reduces_to_S3 {K ι₁₂ ι₃ U : Type*} [CommRing K]
    {a b x_R : K}
    {enc₁ enc₂ : ι₁₂ → K} {enc₃ : ι₃ → K} {encU : U → K}
    {C₁ C₂ : ι₁₂ → ι₃ → U → K}
    (hsplit : IsSplitSemaevIPSLin a b x_R enc₁ enc₂ enc₃ encU C₁ C₂)
    (z₃₀ : ι₃) (u₀ : U)
    (hwit : semaevS3 a b (enc₃ z₃₀) x_R (encU u₀) = 0) :
    ∀ z₁₂, C₁ z₁₂ z₃₀ u₀ * semaevS3 a b (enc₁ z₁₂) (enc₂ z₁₂) (encU u₀) = 1 := by
  intro z₁₂
  have h := hsplit z₁₂ z₃₀ u₀
  rw [hwit, mul_zero, add_zero] at h
  exact h

/-- **HEADLINE 4B — UNCONDITIONAL ANY-ORDER `roABP-IPS` Lockout for Split Semaev `S₄`
(With Arbitrary Auxiliary-Variable Bit-Encoding `u : Fin k_u → Bool`!):**
Splitting `S₄` into `{S₃(x₁, x₂, u) = 0, S₃(x₃, x_R, u) = 0}` CANNOT evade the exponential
any-order `roABP-IPS` lower bound: ANY `AnyOrderRoABP` computing the `C₁` cofactor under ANY
ordering of ALL `3k + k_u` variables still has width `≥ (2 ^ ((k + 1) / 2) + 1) / 3`! -/
theorem splitSemaev_anyOrder_roABP_IPS_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K)
    {k k_u W : ℕ}
    (ord : ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k_u)) ≃ Fin (3 * k + k_u))
    {enc₁ enc₂ enc₃ : (Fin k → Bool) → K} {encU : (Fin k_u → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C₁ C₂ : ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k_u) → Bool) → K}
    (hsplit : ∀ z,
      C₁ z * semaevS3 a b
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        (encU (fun l => z (Sum.inr (Sum.inr l)))) +
      C₂ z * semaevS3 a b
        (enc₃ (fun m => z (Sum.inr (Sum.inl m))))
        x_R
        (encU (fun l => z (Sum.inr (Sum.inr l)))) = 1)
    (w₃ : Fin k → Bool) (w_u : Fin k_u → Bool)
    (hwit : semaevS3 a b (enc₃ w₃) x_R (encU w_u) = 0)
    (hu_non2 : (encU w_u) ^ 3 + a * (encU w_u) + b ≠ 0)
    (hro : AnyOrderRoABP K ((Fin k ⊕ Fin k) ⊕ (Fin k ⊕ Fin k_u)) ord W C₁) :
    (2 ^ ((k + 1) / 2) + 1) / 3 ≤ W := by
  classical
  let wRight : Fin k ⊕ Fin k_u → Bool := Sum.elim w₃ w_u
  obtain ⟨ord₁₂, hro₁₂⟩ := anyOrderRoABP_freeze_right ord W C₁ hro wRight
  have hcard : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let ord' : (Fin k ⊕ Fin k) ≃ Fin (2 * k) := ord₁₂.trans (finCongr hcard)
  have hro' : AnyOrderRoABP K (Fin k ⊕ Fin k) ord' W (fun u => C₁ (Sum.elim u wRight)) :=
    ⟨fun c => hro₁₂.cut c⟩
  have hips : IsFunctionalIPSLin
      (fun u => semaevS3 a b (enc₁ (fun i => u (Sum.inl i))) (enc₂ (fun j => u (Sum.inr j))) (encU w_u))
      (fun u => C₁ (Sum.elim u wRight)) := by
    intro u
    have h := hsplit (Sum.elim u wRight)
    simp only [Sum.elim_inl, Sum.elim_inr, wRight] at h
    rw [hwit, mul_zero, add_zero] at h
    exact h
  exact anyOrder_roABP_IPS_S3_lb h2 a b (encU w_u) hu_non2 ord' h1_inj h2_inj hips hro'

/-- **General `m`-Way Split-Semaev Tree Reduction (`splitSemaevChain_reduces_to_S3`):**
For ANY system of `1 + r` split polynomial axioms `P₀(z₁₂, u_rest) = 0` and
`Q_t(z₁₂, u_rest) = 0` (`t : Fin r`), ANY witness `u⁰` annihilating all auxiliary axioms
`∀ t, Q_t(z₁₂, u⁰) = 0` collapses any `IPS_lin` refutation directly to a single-axiom
`IPS_lin` refutation of `P₀(z₁₂, u⁰) = 0` with zero width/size overhead! -/
theorem splitSemaevChain_reduces_to_S3 {K ι₁₂ ιRest : Type*} [CommRing K]
    {r : ℕ}
    (P₀ : ι₁₂ → ιRest → K)
    (Q : Fin r → ι₁₂ → ιRest → K)
    (C₀ : ι₁₂ → ιRest → K)
    (D : Fin r → ι₁₂ → ιRest → K)
    (hsplit : ∀ z u, C₀ z u * P₀ z u + ∑ t : Fin r, D t z u * Q t z u = 1)
    (u₀ : ιRest)
    (hwit : ∀ t : Fin r, ∀ z, Q t z u₀ = 0) :
    ∀ z, C₀ z u₀ * P₀ z u₀ = 1 := by
  intro z
  have h := hsplit z u₀
  have hsum : (∑ t : Fin r, D t z u₀ * Q t z u₀) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hwit t z, mul_zero]
  rw [hsum, add_zero] at h
  exact h

/-! ## Section 5: Concrete Kernel-Certified `secp256k1` and `NIST P-521` Theorems -/

private theorem two_ne_zero_secp256k1 : (2 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
  have hmod : 2 % Secp256k1.p ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private theorem two_ne_zero_p521 : (2 : ZMod p521_p) ≠ 0 := by
  intro h0
  have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
  have hmod : 2 % p521_p ≠ 0 := by decide
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

/-- Every affine point `(x, y)` on `y² = x³ + a x + b` with `y ≠ 0` is automatically non-2-torsion
(`x³ + a x + b ≠ 0`). -/
theorem non2Torsion_of_curve_point {K : Type*} [Field K] {a b x y : K}
    (hon : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) :
    x ^ 3 + a * x + b ≠ 0 := by
  rw [← hon]; exact pow_ne_zero 2 hy

/-- **CONCRETE HEADLINE 5A — `secp256k1` Unconditional Any-Order `roABP-IPS` Floors (`S₃` & `S₄`):**
On literal `secp256k1` (`y² = x³ + 7` over `𝔽_{p_secp}`), for EVERY non-2-torsion target `x_R`
and EVERY injective (even arbitrarily nonlinear!) factor-base encoding:
* **`S₃` (`k = 85`):** block-order `roABP-IPS` width `> 2^83`; **EVERY** variable order width `> 2^41`.
* **`S₄` (`k = 64`):** block-order `roABP-IPS` width `> 2^60`; **EVERY** variable order width `> 2^28`. -/
theorem secp256k1_S3_anyOrder_roABP_IPS_gt_2_pow_41
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {W : ℕ} (ord : (Fin 85 ⊕ Fin 85) ≃ Fin 170)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7 (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderRoABP (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) ord W C) :
    2 ^ 41 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := anyOrder_roABP_IPS_S3_lb two_ne_zero_secp256k1 0 7 x_R hR ord h1_inj h2_inj hips hro
  have hnum : 2 ^ 41 < (2 ^ ((85 + 1) / 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem secp256k1_S3_block_roABP_IPS_gt_2_pow_83
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {W : ℕ} {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 → Bool) → (Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : ∀ u v, C u v * semaevS3 0 7 (enc₁ u) (enc₂ v) x_R = 1)
    (hro : CutRoABP (ZMod Secp256k1.p) (Fin 85) (Fin 85) W C) :
    2 ^ 83 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := block_roABP_IPS_S3_lb two_ne_zero_secp256k1 0 7 x_R hR h1_inj h2_inj hips hro
  have hnum : 2 ^ 83 < (2 ^ 85 + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem secp256k1_S4_anyOrder_roABP_IPS_gt_2_pow_28
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {W : ℕ} (ord : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64) ≃ Fin 192)
    {enc₁ enc₂ enc₃ : (Fin 64 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin 64 → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + 0 * (enc₃ w₀) + 7 ≠ 0)
    {C : ((Fin 64 ⊕ Fin 64) ⊕ Fin 64 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 0 7
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : AnyOrderRoABP (ZMod Secp256k1.p) ((Fin 64 ⊕ Fin 64) ⊕ Fin 64) ord W C) :
    2 ^ 28 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := anyOrder_roABP_IPS_S4_lb two_ne_zero_secp256k1 0 7 x_R hR ord
    h1_inj h2_inj w₀ hc₀ hips hro
  have hnum : 2 ^ 28 < ((2 ^ ((64 + 1) / 2) - 2) + 12) / 13 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem secp256k1_S4_block_roABP_IPS_gt_2_pow_60
    (c₀ x_R : ZMod Secp256k1.p)
    (hc₀ : c₀ ^ 3 + 0 * c₀ + 7 ≠ 0) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {W : ℕ} {enc₁ enc₂ : (Fin 64 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 64 → Bool) → (Fin 64 → Bool) → ZMod Secp256k1.p}
    (hips : ∀ u v, C u v * semaevS4 0 7 (enc₁ u) c₀ (enc₂ v) x_R = 1)
    (hro : CutRoABP (ZMod Secp256k1.p) (Fin 64) (Fin 64) W C) :
    2 ^ 60 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := block_roABP_IPS_S4_lb two_ne_zero_secp256k1 0 7 c₀ x_R hc₀ hR h1_inj h2_inj hips hro
  have hnum : 2 ^ 60 < ((2 ^ 64 - 2) + 12) / 13 := by decide
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE HEADLINE 5B — `NIST P-521` Unconditional Any-Order `roABP-IPS` Floors (`S₃` & `S₄`):**
On literal `NIST P-521` (`y² = x³ - 3 x + b₅₂₁` over `𝔽_{2^521 - 1}`), for EVERY non-2-torsion
target `x_R` and EVERY injective (even arbitrarily nonlinear!) factor-base encoding:
* **`S₃` (`k = 174`):** block-order `roABP-IPS` width `> 2^172`; **EVERY** variable order width `> 2^85`.
* **`S₄` (`k = 130`):** block-order `roABP-IPS` width `> 2^126`; **EVERY** variable order width `> 2^61`. -/
theorem p521_S3_anyOrder_roABP_IPS_gt_2_pow_85
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {W : ℕ} (ord : (Fin 174 ⊕ Fin 174) ≃ Fin 348)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderRoABP (ZMod p521_p) (Fin 174 ⊕ Fin 174) ord W C) :
    2 ^ 85 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := anyOrder_roABP_IPS_S3_lb two_ne_zero_p521 (-3) (p521_b : ZMod p521_p) x_R hR
    ord h1_inj h2_inj hips hro
  have hnum : 2 ^ 85 < (2 ^ ((174 + 1) / 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem p521_S3_block_roABP_IPS_gt_2_pow_172
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {W : ℕ} {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 → Bool) → (Fin 174 → Bool) → ZMod p521_p}
    (hips : ∀ u v, C u v * semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R = 1)
    (hro : CutRoABP (ZMod p521_p) (Fin 174) (Fin 174) W C) :
    2 ^ 172 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := block_roABP_IPS_S3_lb two_ne_zero_p521 (-3) (p521_b : ZMod p521_p) x_R hR
    h1_inj h2_inj hips hro
  have hnum : 2 ^ 172 < (2 ^ 174 + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem p521_S4_anyOrder_roABP_IPS_gt_2_pow_61
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {W : ℕ} (ord : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130) ≃ Fin 390)
    {enc₁ enc₂ enc₃ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (w₀ : Fin 130 → Bool)
    (hc₀ : (enc₃ w₀) ^ 3 + (-3 : ZMod p521_p) * (enc₃ w₀) + (p521_b : ZMod p521_p) ≠ 0)
    {C : ((Fin 130 ⊕ Fin 130) ⊕ Fin 130 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₃ (fun l => z (Sum.inr l)))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        x_R) C)
    (hro : AnyOrderRoABP (ZMod p521_p) ((Fin 130 ⊕ Fin 130) ⊕ Fin 130) ord W C) :
    2 ^ 61 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := anyOrder_roABP_IPS_S4_lb two_ne_zero_p521 (-3) (p521_b : ZMod p521_p) x_R hR
    ord h1_inj h2_inj w₀ hc₀ hips hro
  have hnum : 2 ^ 61 < ((2 ^ ((130 + 1) / 2) - 2) + 12) / 13 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem p521_S4_block_roABP_IPS_gt_2_pow_126
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {W : ℕ} {enc₁ enc₂ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 130 → Bool) → (Fin 130 → Bool) → ZMod p521_p}
    (hips : ∀ u v, C u v * semaevS4 (-3) (p521_b : ZMod p521_p) (enc₁ u) c₀ (enc₂ v) x_R = 1)
    (hro : CutRoABP (ZMod p521_p) (Fin 130) (Fin 130) W C) :
    2 ^ 126 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := block_roABP_IPS_S4_lb two_ne_zero_p521 (-3) (p521_b : ZMod p521_p) c₀ x_R
    hc₀ hR h1_inj h2_inj hips hro
  have hnum : 2 ^ 126 < ((2 ^ 130 - 2) + 12) / 13 := by decide
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE HEADLINE 5C — `NIST P-521` & `secp256k1` Split-Semaev `S₄` & Symmetrized-`S₃`
Unconditional Any-Order `roABP-IPS` Floors:**
* `NIST P-521` Split `S₄` (`k = 130`, arbitrary auxiliary bit-width `k_u`): width `> 2^63`.
* `secp256k1` Split `S₄` (`k = 64`, arbitrary auxiliary bit-width `k_u`): width `> 2^30`.
* `NIST P-521` Symmetrized `S₃^sym` (`k = 174`, any `x_R ≠ 0`): width `> 2^85`.
* `secp256k1` Symmetrized `S₃^sym` (`k = 85`, any `x_R ≠ 0`): width `> 2^41`. -/
theorem p521_splitS4_anyOrder_roABP_IPS_gt_2_pow_63
    (x_R : ZMod p521_p) {k_u W : ℕ}
    (ord : ((Fin 130 ⊕ Fin 130) ⊕ (Fin 130 ⊕ Fin k_u)) ≃ Fin (390 + k_u))
    {enc₁ enc₂ enc₃ : (Fin 130 → Bool) → ZMod p521_p}
    {encU : (Fin k_u → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C₁ C₂ : ((Fin 130 ⊕ Fin 130) ⊕ (Fin 130 ⊕ Fin k_u) → Bool) → ZMod p521_p}
    (hsplit : ∀ z,
      C₁ z * semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        (encU (fun l => z (Sum.inr (Sum.inr l)))) +
      C₂ z * semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₃ (fun m => z (Sum.inr (Sum.inl m))))
        x_R
        (encU (fun l => z (Sum.inr (Sum.inr l)))) = 1)
    (w₃ : Fin 130 → Bool) (w_u : Fin k_u → Bool)
    (hwit : semaevS3 (-3) (p521_b : ZMod p521_p) (enc₃ w₃) x_R (encU w_u) = 0)
    (hu_non2 : (encU w_u) ^ 3 + (-3 : ZMod p521_p) * (encU w_u) + (p521_b : ZMod p521_p) ≠ 0)
    (hro : AnyOrderRoABP (ZMod p521_p) ((Fin 130 ⊕ Fin 130) ⊕ (Fin 130 ⊕ Fin k_u)) ord W C₁) :
    2 ^ 63 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := splitSemaev_anyOrder_roABP_IPS_lb two_ne_zero_p521 (-3) (p521_b : ZMod p521_p) x_R
    ord h1_inj h2_inj hsplit w₃ w_u hwit hu_non2 hro
  have hnum : 2 ^ 63 < (2 ^ ((130 + 1) / 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem secp256k1_splitS4_anyOrder_roABP_IPS_gt_2_pow_30
    (x_R : ZMod Secp256k1.p) {k_u W : ℕ}
    (ord : ((Fin 64 ⊕ Fin 64) ⊕ (Fin 64 ⊕ Fin k_u)) ≃ Fin (192 + k_u))
    {enc₁ enc₂ enc₃ : (Fin 64 → Bool) → ZMod Secp256k1.p}
    {encU : (Fin k_u → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C₁ C₂ : ((Fin 64 ⊕ Fin 64) ⊕ (Fin 64 ⊕ Fin k_u) → Bool) → ZMod Secp256k1.p}
    (hsplit : ∀ z,
      C₁ z * semaevS3 0 7
        (enc₁ (fun i => z (Sum.inl (Sum.inl i))))
        (enc₂ (fun j => z (Sum.inl (Sum.inr j))))
        (encU (fun l => z (Sum.inr (Sum.inr l)))) +
      C₂ z * semaevS3 0 7
        (enc₃ (fun m => z (Sum.inr (Sum.inl m))))
        x_R
        (encU (fun l => z (Sum.inr (Sum.inr l)))) = 1)
    (w₃ : Fin 64 → Bool) (w_u : Fin k_u → Bool)
    (hwit : semaevS3 0 7 (enc₃ w₃) x_R (encU w_u) = 0)
    (hu_non2 : (encU w_u) ^ 3 + 0 * (encU w_u) + 7 ≠ 0)
    (hro : AnyOrderRoABP (ZMod Secp256k1.p) ((Fin 64 ⊕ Fin 64) ⊕ (Fin 64 ⊕ Fin k_u)) ord W C₁) :
    2 ^ 30 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := splitSemaev_anyOrder_roABP_IPS_lb two_ne_zero_secp256k1 0 7 x_R
    ord h1_inj h2_inj hsplit w₃ w_u hwit hu_non2 hro
  have hnum : 2 ^ 30 < (2 ^ ((64 + 1) / 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem p521_symS3_anyOrder_roABP_IPS_gt_2_pow_85
    (x_R : ZMod p521_p) (hxR : x_R ≠ 0)
    {W : ℕ} (ord : (Fin 174 ⊕ Fin 174) ≃ Fin 348)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3Sym (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderRoABP (ZMod p521_p) (Fin 174 ⊕ Fin 174) ord W C) :
    2 ^ 85 < W := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := anyOrder_roABP_IPS_S3Sym_lb (-3) (p521_b : ZMod p521_p) x_R hxR
    ord h1_inj h2_inj hips hro
  have hnum : 2 ^ 85 < (2 ^ ((174 + 1) / 2) + 2) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

theorem secp256k1_symS3_anyOrder_roABP_IPS_gt_2_pow_41
    (x_R : ZMod Secp256k1.p) (hxR : x_R ≠ 0)
    {W : ℕ} (ord : (Fin 85 ⊕ Fin 85) ≃ Fin 170)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3Sym 0 7
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hro : AnyOrderRoABP (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) ord W C) :
    2 ^ 41 < W := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := anyOrder_roABP_IPS_S3Sym_lb 0 7 x_R hxR ord h1_inj h2_inj hips hro
  have hnum : 2 ^ 41 < (2 ^ ((85 + 1) / 2) + 2) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

end RhoFloor.SemaevRoABPIPSAndSplitFloor
