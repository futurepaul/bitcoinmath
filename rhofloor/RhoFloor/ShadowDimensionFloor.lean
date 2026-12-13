module

public import RhoFloor.ForsterSignRankFloor
public import RhoFloor.Secp384k1CurveFloor

/-!
# The Shadow Dimension Law: Classical Nonnegative Rank, Quantum Interference PSD Rank, and Exponential LP Floors on `secp256k1` & `secp384k1`

This module promotes surviving revised **Sketch 06** (`sketches/06-shadow-dimension-law.md` and
`sketches/shadow-eraser-results.md`) into a self-contained, 100% pure-symbolic Lean 4
formalization of **Yannakakis classical nonnegative shadow rank** (`nonnegRank`),
**quantum interference PSD rank** (`psdRank`), **exponential `rank_+` vs. `O(b)` `rank_psd`
separation**, the **exact refutation of the naive nuclear/Frobenius PSD bound**, and
**unconditional exponential classical LP shadow-dimension floors** on Bitcoin's 256-bit
`secp256k1` and all five 384-bit `secp384k1` candidates.

The development is structured in four sections:

1. **Section 1 — Classical Nonnegative Shadow Rank (`HasNonnegFact`), Quantum Interference PSD
   Rank (`HasPSDFact`), & Exact Shadow-Rank Hierarchy:**
   * Defines `HasNonnegFact`, `nonnegRank`, `HasPSDFact`, `psdRank`, `IsZeroOneMatrix`,
     `signOfZeroOne`, and `boolZeroOneMatrix`.
   * Proves the Frobenius-square identity `trace_gram_mul_gram_eq_sum_sq`:
     `Tr((U Uᵀ)(V Vᵀ)) = ∑ a b, (Uᵀ V)_{ab}²`, yielding `hasPSDFact_nonneg`.
   * Proves the exact shadow-rank hierarchy:
     - `hasNonnegFact_implies_rank_le`: `M.rank ≤ r`
     - `hasNonnegFact_implies_hasPSDFact` & `psdRank_le_nonnegRank`: `psdRank M ≤ nonnegRank M`
     - `hasPSDFact_implies_rank_le_tri`: `M.rank ≤ d * (d + 1) / 2` via symmetric upper-triangle
       linearization of exact cardinality `d * (d + 1) / 2`
     - `hasNonnegFact_gives_signRank_le_add_one` (for `0/1` matrices) and
       `hasNonnegFact_support_gives_signRank_le_add_one` (for arbitrary real-valued nonnegative
       slack matrices matching a Boolean support): `signRank ≤ r + 1`.

2. **Section 2 — Yannakakis Classical Shadow Lower-Bound Engines & PSD Tensor Bounds:**
   * **Fooling-Set Theorem (`fooling_set_le_nonnegFact`):** every fooling set of size `F` forces
     `F ≤ r` for every `HasNonnegFact r M`.
   * **Fooling-Set Tensor PSD Bound (`fooling_set_le_psdFact_sq`):** every fooling set of size `F`
     forces `F ≤ d²` for every `HasPSDFact d M`, and every isolated-diagonal witness of size `D`
     forces `D ≤ d` linearly (`isolated_ones_le_psdFact`).
   * **Monochromatic 1-Rectangle Cover (`nonnegFact_induces_rect_cover`,
     `rect_area_bound_le_nonnegFact`):** every `HasNonnegFact r M` covers `matSupp M` by `r`
     monochromatic positive rectangles, forcing `|matSupp M| ≤ r * A_max`.
   * **Spectral / Discrepancy 1-Rectangle Bounds (`discrepancy_rect_bound_le_nonnegFact`,
     `opNorm_rect_bound_le_nonnegFact`, `shifted_opNorm_rect_bound_le_nonnegFact`):** connects
     directly to `ForsterSignRankFloor.HasOpNormLe` and Lindsey's rectangle lemma, proving
     `|matSupp M| ≤ r * D²` (and `|matSupp M| * (1 - α)² ≤ r * B²` for shifted spectral bounds).

3. **Section 3 — Exact Constructive Quantum Shadow Collapse (`rank_psd = O(b)`), Exponential
   `rank_+` vs. `rank_psd` Separation & Refutation of the Naive Nuclear/Frobenius Bound:**
   * **Fiorini–Rothvoß Squared-Inner-Product Linear Quantum Shadow (`sq_inner_prod_hasPSDFact`,
     `sq_inner_prod_zero_hasPSDFact`):** for arbitrary vectors `u, v` in `ℝ^b` and shift `c`,
     `sqSlack u v c i j = (⟨u_i, v_j⟩ - c)²` satisfies `HasPSDFact (b + 1)` (and `HasPSDFact b`
     at `c = 0`).
   * **Unique-Disjointness Exponential Classical vs. Linear Quantum Separation
     (`udisj_slack_linear_psd_shadow`, `kaibel_weltge_disjoint_rect_le`,
     `udisj_exponential_nonneg_vs_linear_psd_separation`):** on the `2^b × 2^b` correlation slack
     matrix `udisjSlack b x y = (⟨x, y⟩ - 1)²`, proves simultaneously:
     - `psdRank (udisjSlack b) ≤ b + 1` (linear quantum interference shadow),
     - `(udisjSlack b).rank ≤ (b + 1) * (b + 2) / 2` (quadratic real rank),
     - `3 ^ b ≤ r * 2 ^ b` (`(3 / 2)^b ≤ nonnegRank (udisjSlack b)`) via the elementary
       Kaibel–Weltge disjoint-pair rectangle induction.
   * **Formal Refutation of the Naive Nuclear/Frobenius PSD Bound (`counterexampleM4`,
     `counterexampleM4_refutes_naive_psd_bound`, `naive_nuclear_frobenius_psd_bound_false`):**
     on the explicit `4 × 4` symmetric integer matrix
     `M4 = [[4, 2, 0, 2], [2, 4, 2, 0], [0, 2, 4, 2], [2, 0, 2, 4]]`, proves `HasPSDFact 2 M4`
     (`psdRank M4 ≤ 2`), exact singular values `{8, 4, 4, 0}`, exact `nuclearNorm M4 = 16`,
     exact `frobNormSq M4 = 96`, and `(nuclearNorm M4)² = 256 > 192 = 2 * frobNormSq M4`
     (`(‖M4‖_* / ‖M4‖_F)² = 8 / 3 > 2`), alongside the true repaired bound
     `nuclearNorm_sq_le_psdFact_tri_mul_frobNormSq` (`‖M‖_*² ≤ (d(d+1)/2) * ‖M‖_F²`).

4. **Section 4 — Unconditional Exponential Classical LP Shadow Floor on Bitcoin's `secp256k1`
   (`≥ 2^126`, sharp `≥ 2^127` / `≥ 2^254`) and `secp384k1` (`≥ 2^190`, sharp `≥ 2^191` / `≥ 2^382`):**
   * Wires `hasNonnegFact_support_gives_signRank_le_add_one` into `RhoFloor.ForsterSignRankFloor`
     and `RhoFloor.Secp384k1CurveFloor`.
   * Proves `forster_signRank_implies_nonnegRank_floor`, `secp256k1_lp_shadow_dimension_ge_2_pow_126`,
     `secp256k1_lp_shadow_dimension_ge_2_pow_127` (plus sharp `2^254` via spectral 1-rectangle
     discrepancy and `2^127 < d` quantum PSD floor on the `0/1` matrix),
     `secp384k1_lp_shadow_dimension_ge_2_pow_190` / `secp384k1_lp_shadow_dimension_ge_2_pow_191`
     across all five `allSecp384k1Candidates` (and curve points of any `PrimeOrderJ0Curve` with
     `2^383 < n`), and the exact `+64`-bit Forster-shadow / `+128`-bit spectral-rectangle jump
     `secp256k1_vs_secp384k1_shadow_dimension_jump`.

### Honest Scope Note (Empirical `shadow-eraser` Findings)
* **Koblitz `k1` vs. NIST-style `r1`:** Empirical testing across `b = 5..14` (`sketches/shadow-eraser-results.md`)
  found zero shadow-rank gap between `k1` (`j = 0`, GLV) and `r1` (`a = -3`, random `j`): GLV
  symmetry induces no measurable weakness in binary-hypercube polytope shadows.
* **Prime vs. Anomalous / Smooth Curves:** Binary-hypercube shadow ranks (`rank_+`, `rank_psd`,
  Forster sign-rank, 1-rectangle bounds) do not separate prime-order curves from Smart-attackable
  anomalous (`n = p`) or smooth-order curves; that cryptographic separation lives in
  `RhoFloor.PadicTwoClockFloor` (`ℤ/p²ℤ` formal-group lifting), not binary-hypercube shadows.
* **LP Extended Formulations vs. General Boolean Circuits:** Exponential classical LP shadow
  floors (`nonnegRank ≥ 2^126`, `≥ 2^190`, `≥ 2^254`) rule out all linear-programming extended
  formulations and nonnegative shadow representations, but do not by themselves imply general
  non-monotone Boolean circuit lower bounds, because non-monotone circuits can cancel values via
  `NOT` and `XOR` gates.
-/

@[expose] public section

set_option exponentiation.threshold 512

namespace RhoFloor.ShadowDimensionFloor

open RhoFloor.ForsterSignRankFloor
open RhoFloor.CommunicationFloor
open RhoFloor.FormulaHittingFloor
open RhoFloor.GoldreichLevin
open RhoFloor.CircuitDefs
open RhoFloor.AC0Floor
open RhoFloor.AC0ECBridge
open RhoFloor.Secp384k1CurveFloor
open scoped Matrix BigOperators

/-! ## Section 1: Classical Nonnegative Shadow Rank, Quantum PSD Rank & Exact Rank Hierarchy -/

/-- A real matrix `M : Matrix X Y ℝ` has a classical nonnegative shadow factorization of dimension
`r` iff `M = A * B` for entrywise nonnegative matrices `A : Matrix X (Fin r) ℝ` and
`B : Matrix (Fin r) Y ℝ`. -/
def HasNonnegFact {X Y : Type*} (r : ℕ) (M : Matrix X Y ℝ) : Prop :=
  ∃ (A : Matrix X (Fin r) ℝ) (B : Matrix (Fin r) Y ℝ),
    (∀ i k, 0 ≤ A i k) ∧ (∀ k j, 0 ≤ B k j) ∧ M = A * B

/-- Classical nonnegative shadow rank (`rank_+`, Yannakakis LP extension complexity): the minimum
dimension `r` of a nonnegative factorization `M = A * B`. -/
noncomputable def nonnegRank {X Y : Type*} (M : Matrix X Y ℝ) : ℕ :=
  sInf {r : ℕ | HasNonnegFact r M}

/-- A real matrix `M : Matrix X Y ℝ` has a quantum interference PSD factorization of dimension `d`
iff there exist square-root factors `U : X → Matrix (Fin d) (Fin d) ℝ` and
`V : Y → Matrix (Fin d) (Fin d) ℝ` with `M i j = Tr((U i * (U i)ᵀ) * (V j * (V j)ᵀ))`. -/
def HasPSDFact {X Y : Type*} (d : ℕ) (M : Matrix X Y ℝ) : Prop :=
  ∃ (U : X → Matrix (Fin d) (Fin d) ℝ) (V : Y → Matrix (Fin d) (Fin d) ℝ),
    ∀ i j, M i j = Matrix.trace ((U i * (U i)ᵀ) * (V j * (V j)ᵀ))

/-- Quantum interference PSD rank (`rank_psd`, Lee–Raghavendra–Steurer SDP extension complexity):
the minimum matrix dimension `d` of a PSD factorization of `M`. -/
noncomputable def psdRank {X Y : Type*} (M : Matrix X Y ℝ) : ℕ :=
  sInf {d : ℕ | HasPSDFact d M}

/-- A real matrix whose every entry is `0` or `1`. -/
def IsZeroOneMatrix {X Y : Type*} (M : Matrix X Y ℝ) : Prop :=
  ∀ i j, M i j = 0 ∨ M i j = 1

/-- Map a `0/1` matrix `M` to its `±1` sign matrix `2 • M - J` (`0 ↦ -1`, `1 ↦ +1`). -/
def signOfZeroOne {X Y : Type*} (M : Matrix X Y ℝ) : Matrix X Y ℝ :=
  (2 : ℝ) • M - Matrix.of (fun _ _ => (1 : ℝ))

/-- The real `0/1` indicator matrix of a Boolean predicate `f : X → Y → Bool`
(`false ↦ 0`, `true ↦ 1`). -/
def boolZeroOneMatrix {X Y : Type*} (f : X → Y → Bool) : Matrix X Y ℝ :=
  Matrix.of fun x y => if f x y then (1 : ℝ) else 0

theorem isZeroOneMatrix_boolZeroOneMatrix {X Y : Type*} (f : X → Y → Bool) :
    IsZeroOneMatrix (boolZeroOneMatrix f) := by
  intro x y
  unfold boolZeroOneMatrix
  cases h : f x y <;> simp [h]

theorem isSignMatrix_signOfZeroOne {X Y : Type*} {M : Matrix X Y ℝ} (hM : IsZeroOneMatrix M) :
    IsSignMatrix (signOfZeroOne M) := by
  intro i j
  rcases hM i j with h | h
  · right; simp [signOfZeroOne, h]
  · left; simp [signOfZeroOne, h]; norm_num

theorem boolSignMatrix_eq_neg_signOfZeroOne {X Y : Type*} (f : X → Y → Bool) :
    boolSignMatrix f = -(signOfZeroOne (boolZeroOneMatrix f)) := by
  ext x y
  unfold boolSignMatrix boolSign signOfZeroOne boolZeroOneMatrix
  cases h : f x y
  · simp [h]
  · simp [h]; norm_num

theorem hasNonnegFact_nonneg {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (h : HasNonnegFact r M) : ∀ i j, 0 ≤ M i j := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  intro i j
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

theorem hasNonnegFact_mono {X Y : Type*} {r₁ r₂ : ℕ} {M : Matrix X Y ℝ}
    (hr : r₁ ≤ r₂) (h : HasNonnegFact r₁ M) : HasNonnegFact r₂ M := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  refine ⟨Matrix.of fun i k => if hk : k.val < r₁ then A i ⟨k.val, hk⟩ else 0,
    Matrix.of fun k j => if hk : k.val < r₁ then B ⟨k.val, hk⟩ j else 0,
    fun i k => by dsimp only [Matrix.of_apply]; split_ifs with hk; exact hA i _; exact le_rfl,
    fun k j => by dsimp only [Matrix.of_apply]; split_ifs with hk; exact hB _ j; exact le_rfl, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  symm
  have hsplit :
      (∑ k : Fin r₂, (if hk : k.val < r₁ then A i ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < r₁ then B ⟨k.val, hk⟩ j else 0)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r₂ => k.val < r₁),
        (if hk : k.val < r₁ then A i ⟨k.val, hk⟩ * B ⟨k.val, hk⟩ j else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < r₁ <;> simp [hk]
  rw [hsplit]
  refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val (n := r₁)) heq))
    (fun k _ => ⟨⟨k.val, lt_of_lt_of_le k.isLt hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
    (fun k hk => by simp [(Finset.mem_filter.mp hk).2])

theorem exists_hasNonnegFact_of_nonneg {X Y : Type*} [Fintype X] {M : Matrix X Y ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : HasNonnegFact (Fintype.card X) M := by
  classical
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  refine ⟨Matrix.of fun i k => if k = e i then (1 : ℝ) else 0,
    Matrix.of fun k j => M (e.symm k) j,
    fun i k => by dsimp only [Matrix.of_apply]; split_ifs <;> norm_num,
    fun k j => hM (e.symm k) j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Finset.sum_ite_eq']

theorem nonnegRank_le_of_hasNonnegFact {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (h : HasNonnegFact r M) : nonnegRank M ≤ r :=
  Nat.sInf_le h

theorem nonnegRank_exists_fact {X Y : Type*} [Fintype X] {M : Matrix X Y ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : HasNonnegFact (nonnegRank M) M :=
  Nat.sInf_mem (s := {r : ℕ | HasNonnegFact r M})
    ⟨Fintype.card X, exists_hasNonnegFact_of_nonneg hM⟩

theorem hasNonnegFact_submatrix_equiv {X Y X' Y' : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (eX : X' ≃ X) (eY : Y' ≃ Y) :
    HasNonnegFact r (M.submatrix eX eY) ↔ HasNonnegFact r M := by
  constructor
  · rintro ⟨A, B, hA, hB, hM⟩
    refine ⟨A.submatrix eX.symm id, B.submatrix id eY.symm,
      fun i k => hA (eX.symm i) k, fun k j => hB k (eY.symm j), ?_⟩
    ext i j
    have h := congrFun (congrFun hM (eX.symm i)) (eY.symm j)
    simpa [Matrix.submatrix_apply, Matrix.mul_apply] using h
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨A.submatrix eX id, B.submatrix id eY,
      fun i k => hA (eX i) k, fun k j => hB k (eY j), ?_⟩
    ext i j
    simp [Matrix.submatrix_apply, Matrix.mul_apply]

theorem nonnegRank_submatrix_equiv {X Y X' Y' : Type*} (M : Matrix X Y ℝ)
    (eX : X' ≃ X) (eY : Y' ≃ Y) :
    nonnegRank (M.submatrix eX eY) = nonnegRank M := by
  unfold nonnegRank
  congr 1
  ext r
  exact hasNonnegFact_submatrix_equiv eX eY

/-- **Frobenius-Square Identity for PSD Inner Products:**
`Tr((U * Uᵀ) * (V * Vᵀ)) = ∑ a b, (Uᵀ * V)_{a,b}²` for every `U, V : Matrix (Fin d) (Fin d) ℝ`. -/
theorem trace_gram_mul_gram_eq_sum_sq {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace ((U * Uᵀ) * (V * Vᵀ)) = ∑ a : Fin d, ∑ b : Fin d, (Uᵀ * V) a b ^ 2 := by
  have h1 : Matrix.trace ((U * Uᵀ) * (V * Vᵀ)) =
      ∑ p : Fin d, ∑ q : Fin d, (∑ a : Fin d, U p a * U q a) * (∑ b : Fin d, V q b * V p b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 :
      (∑ p : Fin d, ∑ q : Fin d, (∑ a : Fin d, U p a * U q a) * (∑ b : Fin d, V q b * V p b)) =
      ∑ p : Fin d, ∑ q : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        (U p a * V p b) * (U q a * V q b) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have h3 :
      (∑ p : Fin d, ∑ q : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        (U p a * V p b) * (U q a * V q b)) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (U p a * V p b) * (U q a * V q b) := by
    trans (∑ p : Fin d, ∑ a : Fin d, ∑ q : Fin d, ∑ b : Fin d, (U p a * V p b) * (U q a * V q b))
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    trans (∑ a : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ b : Fin d, (U p a * V p b) * (U q a * V q b))
    · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun a _ => ?_
    trans (∑ p : Fin d, ∑ b : Fin d, ∑ q : Fin d, (U p a * V p b) * (U q a * V q b))
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [h1, h2, h3]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sq, Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]

theorem trace_gram_mul_gram_nonneg {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ Matrix.trace ((U * Uᵀ) * (V * Vᵀ)) := by
  rw [trace_gram_mul_gram_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Every matrix with a PSD factorization is entrywise nonnegative. -/
theorem hasPSDFact_nonneg {X Y : Type*} {d : ℕ} {M : Matrix X Y ℝ}
    (h : HasPSDFact d M) : ∀ i j, 0 ≤ M i j := by
  rcases h with ⟨U, V, hUV⟩
  intro i j
  rw [hUV i j]
  exact trace_gram_mul_gram_nonneg (U i) (V j)

theorem psdRank_le_of_hasPSDFact {X Y : Type*} {d : ℕ} {M : Matrix X Y ℝ}
    (h : HasPSDFact d M) : psdRank M ≤ d :=
  Nat.sInf_le h

theorem hasPSDFact_submatrix_equiv {X Y X' Y' : Type*} {d : ℕ} {M : Matrix X Y ℝ}
    (eX : X' ≃ X) (eY : Y' ≃ Y) :
    HasPSDFact d (M.submatrix eX eY) ↔ HasPSDFact d M := by
  constructor
  · rintro ⟨U, V, hUV⟩
    refine ⟨U ∘ eX.symm, V ∘ eY.symm, fun i j => ?_⟩
    simpa [Matrix.submatrix_apply] using hUV (eX.symm i) (eY.symm j)
  · rintro ⟨U, V, hUV⟩
    exact ⟨U ∘ eX, V ∘ eY, fun i j => hUV (eX i) (eY j)⟩

theorem psdRank_submatrix_equiv {X Y X' Y' : Type*} (M : Matrix X Y ℝ)
    (eX : X' ≃ X) (eY : Y' ≃ Y) :
    psdRank (M.submatrix eX eY) = psdRank M := by
  unfold psdRank
  congr 1
  ext d
  exact hasPSDFact_submatrix_equiv eX eY

/-- **Real Rank ≤ Classical Shadow Dimension:** every `r`-dimensional nonnegative factorization
bounds the real linear rank by `r`. -/
theorem hasNonnegFact_implies_rank_le {X Y : Type*} [Fintype Y] {r : ℕ} {M : Matrix X Y ℝ}
    (h : HasNonnegFact r M) : M.rank ≤ r := by
  rcases h with ⟨A, B, _, _, rfl⟩
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

/-- **Classical Shadow Embeds into Quantum PSD Shadow (`rank_psd ≤ rank_+`):**
diagonal square-root matrices embed any `r`-dimensional nonnegative factorization into an
`r`-dimensional PSD factorization. -/
theorem hasNonnegFact_implies_hasPSDFact {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (h : HasNonnegFact r M) : HasPSDFact r M := by
  rcases h with ⟨A, B, hA, hB, rfl⟩
  refine ⟨fun i => Matrix.diagonal (fun k => Real.sqrt (A i k)),
    fun j => Matrix.diagonal (fun k => Real.sqrt (B k j)), fun i j => ?_⟩
  have hU : Matrix.diagonal (fun k => Real.sqrt (A i k)) *
      (Matrix.diagonal (fun k => Real.sqrt (A i k)))ᵀ = Matrix.diagonal (fun k => A i k) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact Real.mul_self_sqrt (hA i k)
  have hV : Matrix.diagonal (fun k => Real.sqrt (B k j)) *
      (Matrix.diagonal (fun k => Real.sqrt (B k j)))ᵀ = Matrix.diagonal (fun k => B k j) := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; exact Real.mul_self_sqrt (hB k j)
  rw [hU, hV, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Matrix.mul_apply]

theorem psdRank_exists_fact {X Y : Type*} [Fintype X] {M : Matrix X Y ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : HasPSDFact (psdRank M) M :=
  Nat.sInf_mem (s := {d : ℕ | HasPSDFact d M})
    ⟨Fintype.card X, hasNonnegFact_implies_hasPSDFact (exists_hasNonnegFact_of_nonneg hM)⟩

/-- **Quantum vs. Classical Shadow Rank (`psdRank ≤ nonnegRank`).** -/
theorem psdRank_le_nonnegRank {X Y : Type*} [Fintype X] {M : Matrix X Y ℝ}
    (hM : ∀ i j, 0 ≤ M i j) : psdRank M ≤ nonnegRank M :=
  psdRank_le_of_hasPSDFact (hasNonnegFact_implies_hasPSDFact (nonnegRank_exists_fact hM))

/-- Upper-triangular index pairs `(a, b)` in `Fin d × Fin d` with `a ≤ b`. -/
abbrev UpperTri (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Exact cardinality of the symmetric upper triangle: `|{a ≤ b : Fin d}| = d * (d + 1) / 2`. -/
theorem card_upperTri (d : ℕ) : Fintype.card (UpperTri d) = d * (d + 1) / 2 := by
  let S_le : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  let S_lt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  let S_gt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let S_diag : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 = p.2)
  have h1 : S_le.card + S_lt.card = d * d := by
    have hdisj : Disjoint S_le S_lt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S_le, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact not_lt_of_ge h1 h2
    have hunion : S_le ∪ S_lt = Finset.univ := by
      ext p
      simp only [S_le, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact le_or_gt p.1 p.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  have h2 : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun q hq => ⟨(q.2, q.1), by
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq, rfl⟩)
  have h3 : S_diag.card + S_gt.card = S_le.card := by
    have hdisj : Disjoint S_diag S_gt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S_diag, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact ne_of_lt h2 h1
    have hunion : S_diag ∪ S_gt = S_le := by
      ext p
      simp only [S_diag, S_gt, S_le, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim le_of_eq le_of_lt, fun h => eq_or_lt_of_le h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have h4 : S_diag.card = d := by
    have hcard := Finset.card_bij (s := (Finset.univ : Finset (Fin d))) (t := S_diag)
      (fun a _ => (a, a))
      (fun a _ => by simp [S_diag])
      (fun _ _ _ _ heq => congrArg Prod.fst heq)
      (fun p hp => by
        simp only [S_diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp⟩)
    rw [← hcard, Finset.card_univ, Fintype.card_fin]
  have hcard_sub : Fintype.card (UpperTri d) = S_le.card := by
    simpa [S_le, UpperTri] using Fintype.card_subtype (fun p : Fin d × Fin d => p.1 ≤ p.2)
  have h2mul : 2 * S_le.card = d * (d + 1) := by
    have : d * (d + 1) = d * d + d := by ring
    omega
  rw [hcard_sub]
  omega

/-- Symmetric upper-triangle trace linearization: for any two symmetric `d × d` real matrices
`P, Q`, `Tr(P * Q)` equals the inner product of their `d(d+1)/2`-dimensional upper-triangle
vectorizations. -/
private theorem trace_symm_mul_symm_eq_upperTri {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ)
    (hP : Pᵀ = P) (hQ : Qᵀ = Q) :
    Matrix.trace (P * Q) =
      ∑ p : UpperTri d, (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * P p.1.1 p.1.2 * Q p.1.1 p.1.2 := by
  let S_le : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  let S_lt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.2 < p.1)
  let S_gt : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 < p.2)
  let S_diag : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 = p.2)
  have hPQ_symm : ∀ a b, P b a * Q b a = P a b * Q a b := fun a b => by
    have hp : P b a = P a b := congrFun (congrFun hP a) b
    have hq : Q b a = Q a b := congrFun (congrFun hQ a) b
    rw [hp, hq]
  have htr : Matrix.trace (P * Q) = ∑ p : Fin d × Fin d, P p.1 p.2 * Q p.1 p.2 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hq : Q b a = Q a b := congrFun (congrFun hQ a) b
    rw [hq]
  have hdisj1 : Disjoint S_le S_lt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_le, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact not_lt_of_ge h1 h2
  have hunion1 : S_le ∪ S_lt = Finset.univ := by
    ext p
    simp only [S_le, S_lt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt p.1 p.2
  have hdisj2 : Disjoint S_diag S_gt := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_diag, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ne_of_lt h2 h1
  have hunion2 : S_diag ∪ S_gt = S_le := by
    ext p
    simp only [S_diag, S_gt, S_le, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim le_of_eq le_of_lt, fun h => eq_or_lt_of_le h⟩
  have hlt_eq_gt : (∑ p ∈ S_lt, P p.1 p.2 * Q p.1 p.2) = ∑ p ∈ S_gt, P p.1 p.2 * Q p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun _ _ _ _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
      (fun q hq => ⟨(q.2, q.1), by
        simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq, rfl⟩)
      (fun p _ => hPQ_symm p.2 p.1)
  have hsum_le :
      (∑ p ∈ S_le, (if p.1 = p.2 then (1 : ℝ) else 2) * P p.1 p.2 * Q p.1 p.2) =
      (∑ p ∈ S_diag, P p.1 p.2 * Q p.1 p.2) + 2 * (∑ p ∈ S_gt, P p.1 p.2 * Q p.1 p.2) := by
    rw [← hunion2, Finset.sum_union hdisj2]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [S_diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hne : p.1 ≠ p.2 := ne_of_lt hp
      simp [hne, mul_assoc]
  have hsub :
      (∑ p : UpperTri d, (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * P p.1.1 p.1.2 * Q p.1.1 p.1.2) =
      ∑ p ∈ S_le, (if p.1 = p.2 then (1 : ℝ) else 2) * P p.1 p.2 * Q p.1 p.2 := by
    rw [← Finset.sum_coe_sort S_le]
    refine Finset.sum_bij (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Subtype.ext (congrArg (Subtype.val (p := fun q : Fin d × Fin d => q ∈ S_le)) heq))
      (fun q _ => ⟨⟨q.1, (Finset.mem_filter.mp q.2).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [htr, ← hunion1, Finset.sum_union hdisj1, hlt_eq_gt, ← hunion2, Finset.sum_union hdisj2,
    hsub, hsum_le]
  ring

/-- **Symmetric Upper-Triangle Real-Rank Bound for Quantum PSD Shadows:**
Every `d`-dimensional real PSD factorization satisfies `M.rank ≤ d * (d + 1) / 2`. -/
theorem hasPSDFact_implies_rank_le_tri {X Y : Type*} [Fintype Y] {d : ℕ} {M : Matrix X Y ℝ}
    (h : HasPSDFact d M) : M.rank ≤ d * (d + 1) / 2 := by
  rcases h with ⟨U, V, hUV⟩
  let A : Matrix X (UpperTri d) ℝ :=
    Matrix.of fun i p => (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * (U i * (U i)ᵀ) p.1.1 p.1.2
  let B : Matrix (UpperTri d) Y ℝ :=
    Matrix.of fun p j => (V j * (V j)ᵀ) p.1.1 p.1.2
  have hM : M = A * B := by
    ext i j
    rw [hUV i j, Matrix.mul_apply]
    have hP : (U i * (U i)ᵀ)ᵀ = U i * (U i)ᵀ := by simp [Matrix.transpose_mul]
    have hQ : (V j * (V j)ᵀ)ᵀ = V j * (V j)ᵀ := by simp [Matrix.transpose_mul]
    simpa [A, B, Matrix.of_apply, mul_assoc] using
      trace_symm_mul_symm_eq_upperTri (U i * (U i)ᵀ) (V j * (V j)ᵀ) hP hQ
  rw [hM]
  exact (Matrix.rank_mul_le_left A B).trans
    ((Matrix.rank_le_card_width A).trans_eq (card_upperTri d))

/-- **Exact Shadow-Rank Hierarchy:**
For every finite entrywise nonnegative matrix `M`:
1. `M.rank ≤ psdRank M * (psdRank M + 1) / 2`,
2. `M.rank ≤ nonnegRank M`,
3. `psdRank M ≤ nonnegRank M`. -/
theorem shadow_rank_hierarchy {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    (hM : ∀ i j, 0 ≤ M i j) :
    M.rank ≤ psdRank M * (psdRank M + 1) / 2 ∧
    M.rank ≤ nonnegRank M ∧
    psdRank M ≤ nonnegRank M :=
  ⟨hasPSDFact_implies_rank_le_tri (psdRank_exists_fact hM),
   hasNonnegFact_implies_rank_le (nonnegRank_exists_fact hM),
   psdRank_le_nonnegRank hM⟩

/-- **Nonnegative Shadow → Sign-Rank Bridge (`0/1` Matrices):**
For ANY `0/1` matrix `M` with `HasNonnegFact r M`, the `±1` matrix `signOfZeroOne M = 2 • M - J`
has an exact `(r + 1)`-dimensional sign realization (`(2 • A) * B - 1 * 1ᵀ`), hence
`signRank (signOfZeroOne M) ≤ r + 1`. -/
theorem hasNonnegFact_gives_signRank_le_add_one {X Y : Type*} {r : ℕ} {M : Matrix X Y ℝ}
    (h01 : IsZeroOneMatrix M) (hN : HasNonnegFact r M) :
    (∃ (u : X → Fin (r + 1) → ℝ) (v : Y → Fin (r + 1) → ℝ),
      SignRealizes (r + 1) (signOfZeroOne M) u v) ∧
    signRank (signOfZeroOne M) ≤ r + 1 := by
  rcases hN with ⟨A, B, _, _, rfl⟩
  let u : X → Fin (r + 1) → ℝ := fun i => Fin.snoc (fun k => 2 * A i k) (-1)
  let v : Y → Fin (r + 1) → ℝ := fun j => Fin.snoc (fun k => B k j) 1
  have hR : SignRealizes (r + 1) (signOfZeroOne (A * B)) u v := by
    intro i j
    have hdot : (∑ t : Fin (r + 1), u i t * v j t) = signOfZeroOne (A * B) i j := by
      rw [Fin.sum_univ_castSucc]
      simp only [u, v, Fin.snoc_castSucc, Fin.snoc_last, signOfZeroOne, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
      have hsum : (∑ k : Fin r, 2 * A i k * B k j) = ∑ k : Fin r, 2 * (A i k * B k j) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      ring
    rw [hdot, ← sq, (isSignMatrix_signOfZeroOne h01).sq_eq_one i j]
    norm_num
  exact ⟨⟨u, v, hR⟩, signRank_le_of_signRealizes hR⟩

/-- **Nonnegative Shadow → `boolSignMatrix` Bridge (`0/1` Indicator Matrices):**
For any Boolean predicate `f : X → Y → Bool`, if `boolZeroOneMatrix f` has a nonnegative
factorization of dimension `r`, then `boolSignMatrix f` has an `(r + 1)`-dimensional sign
realization and `signRank (boolSignMatrix f) ≤ r + 1`. -/
theorem hasNonnegFact_boolZeroOne_gives_signRank_le_add_one {X Y : Type*} {r : ℕ}
    {f : X → Y → Bool} (hN : HasNonnegFact r (boolZeroOneMatrix f)) :
    (∃ (u : X → Fin (r + 1) → ℝ) (v : Y → Fin (r + 1) → ℝ),
      SignRealizes (r + 1) (boolSignMatrix f) u v) ∧
    signRank (boolSignMatrix f) ≤ r + 1 := by
  obtain ⟨⟨u, v, hR⟩, _⟩ :=
    hasNonnegFact_gives_signRank_le_add_one (isZeroOneMatrix_boolZeroOneMatrix f) hN
  have hR' : SignRealizes (r + 1) (boolSignMatrix f) (fun x t => -(u x t)) v := by
    intro x y
    rw [boolSignMatrix_eq_neg_signOfZeroOne]
    have hneg : (∑ t : Fin (r + 1), -u x t * v y t) = -(∑ t : Fin (r + 1), u x t * v y t) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [Matrix.neg_apply, hneg, neg_mul_neg]
    exact hR x y
  exact ⟨⟨fun x t => -(u x t), v, hR'⟩, signRank_le_of_signRealizes hR'⟩

/-- **Support-Only Nonnegative Shadow → Sign-Rank Bridge (Arbitrary Real-Valued Slack Matrices!):**
Even when `M : Matrix X Y ℝ` is NOT restricted to `{0, 1}` entries, as long as `M` is entrywise
nonnegative on finite `X × Y` and its positive support matches `f` (`∀ x y, f x y = true ↔ 0 < M x y`),
ANY `r`-dimensional nonnegative factorization `HasNonnegFact r M` yields an `(r + 1)`-dimensional
sign realization of `boolSignMatrix f` (`signRank (boolSignMatrix f) ≤ r + 1`). -/
theorem hasNonnegFact_support_gives_signRank_le_add_one {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {f : X → Y → Bool} {M : Matrix X Y ℝ}
    (hsupp : ∀ x y, f x y = true ↔ 0 < M x y)
    (hN : HasNonnegFact r M) :
    (∃ (u : X → Fin (r + 1) → ℝ) (v : Y → Fin (r + 1) → ℝ),
      SignRealizes (r + 1) (boolSignMatrix f) u v) ∧
    signRank (boolSignMatrix f) ≤ r + 1 := by
  classical
  have hMnn : ∀ x y, 0 ≤ M x y := hasNonnegFact_nonneg hN
  rcases hN with ⟨A, B, _, _, hAB⟩
  let P : Finset (X × Y) := Finset.univ.filter (fun p => 0 < M p.1 p.2)
  by_cases hP : P.Nonempty
  · let m : ℝ := P.inf' hP (fun p => M p.1 p.2)
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    let c : ℝ := m / 2
    have hc_pos : 0 < c := half_pos hm_pos
    let u : X → Fin (r + 1) → ℝ := fun x => Fin.snoc (fun k => -(A x k)) c
    let v : Y → Fin (r + 1) → ℝ := fun y => Fin.snoc (fun k => B k y) 1
    have hR : SignRealizes (r + 1) (boolSignMatrix f) u v := by
      intro x y
      have hdot : (∑ t : Fin (r + 1), u x t * v y t) = c - M x y := by
        rw [Fin.sum_univ_castSucc]
        simp only [u, v, Fin.snoc_castSucc, Fin.snoc_last, mul_one, hAB, Matrix.mul_apply]
        have hneg : (∑ k : Fin r, -A x k * B k y) = -(∑ k : Fin r, A x k * B k y) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hneg]
        ring
      rw [hdot]
      unfold boolSignMatrix boolSign
      cases hf : f x y
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, Matrix.of_apply, Int.cast_one, one_mul]
        have hnotpos : ¬ (0 < M x y) := by
          intro hlt
          have ht := (hsupp x y).mpr hlt
          rw [hf] at ht
          cases ht
        have hzero : M x y = 0 := le_antisymm (not_lt.mp hnotpos) (hMnn x y)
        linarith
      · simp only [hf, ↓reduceIte, Matrix.of_apply, Int.cast_neg, Int.cast_one]
        have hpos : 0 < M x y := (hsupp x y).mp hf
        have hmem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        have hm_le : m ≤ M x y := Finset.inf'_le (fun p : X × Y => M p.1 p.2) hmem
        dsimp only [c]
        linarith
    exact ⟨⟨u, v, hR⟩, signRank_le_of_signRealizes hR⟩
  · have hall_zero : ∀ x y, M x y = 0 := by
      intro x y
      have hnot : ¬ (0 < M x y) := by
        intro hpos
        exact hP ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
      exact le_antisymm (not_lt.mp hnot) (hMnn x y)
    let u : X → Fin (r + 1) → ℝ := fun _ => Fin.snoc (fun _ => 0) 1
    let v : Y → Fin (r + 1) → ℝ := fun _ => Fin.snoc (fun _ => 0) 1
    have hR : SignRealizes (r + 1) (boolSignMatrix f) u v := by
      intro x y
      have hdot : (∑ t : Fin (r + 1), u x t * v y t) = 1 := by
        rw [Fin.sum_univ_castSucc]
        simp [u, v]
      have hf : f x y = false := by
        cases hfx : f x y
        · rfl
        · have hpos := (hsupp x y).mp hfx
          linarith [hall_zero x y]
      rw [hdot]
      simp [boolSignMatrix, boolSign, hf]
    exact ⟨⟨u, v, hR⟩, signRank_le_of_signRealizes hR⟩

/-! ## Section 2: Yannakakis Classical Shadow Lower-Bound Engines & PSD Tensor Bounds -/

/-- A fooling set of size `F` in `M`: indexed pairs `(rIdx t, cIdx t)` whose diagonal entries are
strictly positive while every off-diagonal symmetric pair `(t, s)` (`t ≠ s`) has product zero. -/
def IsFoolingSet {X Y : Type*} (M : Matrix X Y ℝ) (F : ℕ)
    (rIdx : Fin F → X) (cIdx : Fin F → Y) : Prop :=
  (∀ t, 0 < M (rIdx t) (cIdx t)) ∧
  (∀ t s, t ≠ s → M (rIdx t) (cIdx s) * M (rIdx s) (cIdx t) = 0)

/-- **Yannakakis Fooling-Set Lower Bound for Classical Nonnegative Shadows:**
Every fooling set of size `F` unconditionally forces `F ≤ r` for every `HasNonnegFact r M`. -/
theorem fooling_set_le_nonnegFact {X Y : Type*} {M : Matrix X Y ℝ} {F r : ℕ}
    {rIdx : Fin F → X} {cIdx : Fin F → Y}
    (hF : IsFoolingSet M F rIdx cIdx) (hN : HasNonnegFact r M) :
    F ≤ r := by
  classical
  rcases hN with ⟨A, B, hA, hB, hAB⟩
  have hex : ∀ t : Fin F, ∃ k : Fin r, 0 < A (rIdx t) k ∧ 0 < B k (cIdx t) := by
    intro t
    have hpos : 0 < ∑ k : Fin r, A (rIdx t) k * B k (cIdx t) := by
      have := hF.1 t
      rwa [hAB, Matrix.mul_apply] at this
    by_contra hnone
    push Not at hnone
    have hle : (∑ k : Fin r, A (rIdx t) k * B k (cIdx t)) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      have ha0 : 0 ≤ A (rIdx t) k := hA (rIdx t) k
      have hb0 : 0 ≤ B k (cIdx t) := hB k (cIdx t)
      by_cases ha : 0 < A (rIdx t) k
      · have hb : B k (cIdx t) = 0 := le_antisymm (hnone k ha) hb0
        simp [hb]
      · have ha' : A (rIdx t) k = 0 := le_antisymm (not_lt.mp ha) ha0
        simp [ha']
    linarith
  let pick : Fin F → Fin r := fun t => Classical.choose (hex t)
  have hpick : ∀ t, 0 < A (rIdx t) (pick t) ∧ 0 < B (pick t) (cIdx t) :=
    fun t => Classical.choose_spec (hex t)
  have hinj : Function.Injective pick := by
    intro t s heq
    by_contra hne
    let k : Fin r := pick t
    have hAt : 0 < A (rIdx t) k := (hpick t).1
    have hBt : 0 < B k (cIdx t) := (hpick t).2
    have hAs : 0 < A (rIdx s) k := by simpa [k, heq] using (hpick s).1
    have hBs : 0 < B k (cIdx s) := by simpa [k, heq] using (hpick s).2
    have hMts : 0 < M (rIdx t) (cIdx s) := by
      rw [hAB, Matrix.mul_apply]
      calc (0 : ℝ) < A (rIdx t) k * B k (cIdx s) := mul_pos hAt hBs
        _ ≤ ∑ l : Fin r, A (rIdx t) l * B l (cIdx s) :=
            Finset.single_le_sum (fun l _ => mul_nonneg (hA _ l) (hB l _)) (Finset.mem_univ k)
    have hMst : 0 < M (rIdx s) (cIdx t) := by
      rw [hAB, Matrix.mul_apply]
      calc (0 : ℝ) < A (rIdx s) k * B k (cIdx t) := mul_pos hAs hBt
        _ ≤ ∑ l : Fin r, A (rIdx s) l * B l (cIdx t) :=
            Finset.single_le_sum (fun l _ => mul_nonneg (hA _ l) (hB l _)) (Finset.mem_univ k)
    have hprod_pos : 0 < M (rIdx t) (cIdx s) * M (rIdx s) (cIdx t) := mul_pos hMts hMst
    linarith [hF.2 t s hne]
  simpa using Fintype.card_le_of_injective pick hinj

/-- Helper: a biorthogonal family of size `D` in `ι → ℝ` forces `D ≤ Fintype.card ι`. -/
private theorem card_le_of_biorthogonal {ι : Type*} [Fintype ι] {D : ℕ}
    (u v : Fin D → ι → ℝ)
    (hdiag : ∀ t, ∑ i : ι, u t i * v t i ≠ 0)
    (hoff : ∀ t s, t ≠ s → ∑ i : ι, u t i * v s i = 0) :
    D ≤ Fintype.card ι := by
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have h0 : ∑ i : ι, (∑ t : Fin D, g t • u t) i * v s i = 0 := by
      rw [hg]; simp
    have hswap : (∑ i : ι, (∑ t : Fin D, g t • u t) i * v s i) =
        ∑ t : Fin D, g t * ∑ i : ι, u t i * v s i := by
      calc (∑ i : ι, (∑ t : Fin D, g t • u t) i * v s i)
          = ∑ i : ι, ∑ t : Fin D, g t * (u t i * v s i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : Fin D, ∑ i : ι, g t * (u t i * v s i) := Finset.sum_comm
        _ = ∑ t : Fin D, g t * ∑ i : ι, u t i * v s i := by
              refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hswap, Finset.sum_eq_single s] at h0
    · exact (mul_eq_zero.mp h0).resolve_right (hdiag s)
    · intro t _ hts
      rw [hoff t s hts, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hcard := hlin.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_pi_fintype ℝ] at hcard
  simpa using hcard

/-- Helper: in a PSD factorization, `M i j = 0` forces `(U i)ᵀ * V j = 0` entrywise. -/
private theorem psd_cross_zero_of_entry_zero {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (h0 : Matrix.trace ((U * Uᵀ) * (V * Vᵀ)) = 0) (a b : Fin d) :
    (Uᵀ * V) a b = 0 := by
  rw [trace_gram_mul_gram_eq_sum_sq] at h0
  have ha : ∑ b' : Fin d, (Uᵀ * V) a b' ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 a (Finset.mem_univ a)
  have hab : (Uᵀ * V) a b ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp ha b (Finset.mem_univ b)
  exact sq_eq_zero_iff.mp hab

/-- **Isolated-Diagonal Linear Lower Bound for Quantum PSD Shadows (`D ≤ d`):**
Any `D × D` diagonal witness (`M (rIdx t) (cIdx t) > 0` and `M (rIdx t) (cIdx s) = 0` for `t ≠ s`)
forces `D ≤ d` for every `HasPSDFact d M` (linear, without square root). -/
theorem isolated_ones_le_psdFact {X Y : Type*} {M : Matrix X Y ℝ} {D d : ℕ}
    {rIdx : Fin D → X} {cIdx : Fin D → Y}
    (hdiag : ∀ t, 0 < M (rIdx t) (cIdx t))
    (hoff : ∀ t s, t ≠ s → M (rIdx t) (cIdx s) = 0)
    (hP : HasPSDFact d M) :
    D ≤ d := by
  classical
  rcases hP with ⟨U, V, hUV⟩
  have hex : ∀ t : Fin D, ∃ p : Fin d × Fin d, ((U (rIdx t))ᵀ * V (cIdx t)) p.1 p.2 ≠ 0 := by
    intro t
    have hpos := hdiag t
    rw [hUV, trace_gram_mul_gram_eq_sum_sq] at hpos
    by_contra hnone
    push Not at hnone
    have hzero : (∑ a : Fin d, ∑ b : Fin d, ((U (rIdx t))ᵀ * V (cIdx t)) a b ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hnone (a, b)]
    linarith
  let aIdx : Fin D → Fin d := fun t => (Classical.choose (hex t)).1
  let bIdx : Fin D → Fin d := fun t => (Classical.choose (hex t)).2
  let u : Fin D → Fin d → ℝ := fun t k => U (rIdx t) k (aIdx t)
  let v : Fin D → Fin d → ℝ := fun t k => V (cIdx t) k (bIdx t)
  have hdot : ∀ t s, (∑ k : Fin d, u t k * v s k) =
      ((U (rIdx t))ᵀ * V (cIdx s)) (aIdx t) (bIdx s) := fun t s => by
    simp [u, v, Matrix.mul_apply, Matrix.transpose_apply]
  have hle := card_le_of_biorthogonal u v
    (fun t => by rw [hdot t t]; exact Classical.choose_spec (hex t))
    (fun t s hne => by
      rw [hdot t s]
      exact psd_cross_zero_of_entry_zero ((hUV _ _).symm.trans (hoff t s hne)) _ _)
  simpa using hle

/-- **Fooling-Set Tensor Lower Bound for Quantum PSD Shadows (`F ≤ d²`):**
Every fooling set of size `F` in `M` forces `F ≤ d²` for every `HasPSDFact d M`
(via the biorthogonal tensor family `(u_t ⊗ v_t, v_t ⊗ u_t)` in `ℝ^{d × d}`). -/
theorem fooling_set_le_psdFact_sq {X Y : Type*} {M : Matrix X Y ℝ} {F d : ℕ}
    {rIdx : Fin F → X} {cIdx : Fin F → Y}
    (hF : IsFoolingSet M F rIdx cIdx) (hP : HasPSDFact d M) :
    F ≤ d ^ 2 := by
  classical
  rcases hP with ⟨U, V, hUV⟩
  have hex : ∀ t : Fin F, ∃ p : Fin d × Fin d, ((U (rIdx t))ᵀ * V (cIdx t)) p.1 p.2 ≠ 0 := by
    intro t
    have hpos := hF.1 t
    rw [hUV, trace_gram_mul_gram_eq_sum_sq] at hpos
    by_contra hnone
    push Not at hnone
    have hzero : (∑ a : Fin d, ∑ b : Fin d, ((U (rIdx t))ᵀ * V (cIdx t)) a b ^ 2) = 0 :=
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hnone (a, b)]
    linarith
  let aIdx : Fin F → Fin d := fun t => (Classical.choose (hex t)).1
  let bIdx : Fin F → Fin d := fun t => (Classical.choose (hex t)).2
  let xVec : Fin F → (Fin d × Fin d) → ℝ :=
    fun t p => U (rIdx t) p.1 (aIdx t) * V (cIdx t) p.2 (bIdx t)
  let yVec : Fin F → (Fin d × Fin d) → ℝ :=
    fun s p => V (cIdx s) p.1 (bIdx s) * U (rIdx s) p.2 (aIdx s)
  have hdot : ∀ t s, (∑ p : Fin d × Fin d, xVec t p * yVec s p) =
      ((U (rIdx t))ᵀ * V (cIdx s)) (aIdx t) (bIdx s) *
      ((U (rIdx s))ᵀ * V (cIdx t)) (aIdx s) (bIdx t) := fun t s => by
    rw [Fintype.sum_prod_type]
    simp only [xVec, yVec, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  have hle := card_le_of_biorthogonal xVec yVec
    (fun t => by
      rw [hdot t t]
      have hne := Classical.choose_spec (hex t)
      exact mul_ne_zero hne hne)
    (fun t s hne => by
      rw [hdot t s]
      rcases mul_eq_zero.mp (hF.2 t s hne) with hts | hst
      · rw [psd_cross_zero_of_entry_zero ((hUV _ _).symm.trans hts) _ _, zero_mul]
      · rw [psd_cross_zero_of_entry_zero ((hUV _ _).symm.trans hst) _ _, mul_zero])
  simpa [sq] using hle

/-- The positive support `{(i, j) | 0 < M i j}` of a matrix on finite index sets. -/
noncomputable def matSupp {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    Finset (X × Y) :=
  letI := Classical.decPred (fun p : X × Y => 0 < M p.1 p.2)
  Finset.univ.filter (fun p : X × Y => 0 < M p.1 p.2)

theorem mem_matSupp_iff {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (p : X × Y) :
    p ∈ matSupp M ↔ 0 < M p.1 p.2 := by
  classical
  simp [matSupp]

theorem mem_matSupp_iff_eq_one {X Y : Type*} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ}
    (h01 : IsZeroOneMatrix M) (p : X × Y) :
    p ∈ matSupp M ↔ M p.1 p.2 = 1 := by
  rw [mem_matSupp_iff]
  rcases h01 p.1 p.2 with h | h <;> simp [h]

/-- A combinatorial rectangle `I × J` contained strictly inside the positive support of `M`
(equivalently a monochromatic `1`-rectangle when `M` is a `0/1` matrix). -/
def IsMonoOneRect {X Y : Type*} (M : Matrix X Y ℝ) (I : Finset X) (J : Finset Y) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, 0 < M i j

/-- **Monochromatic 1-Rectangle Cover Induced by Nonnegative Factorization:**
Every `r`-dimensional nonnegative factorization `HasNonnegFact r M` induces `r` monochromatic
positive rectangles `I k ×ˢ J k ⊆ matSupp M` whose union equals `matSupp M` identically. -/
theorem nonnegFact_induces_rect_cover {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {r : ℕ}
    {M : Matrix X Y ℝ} (hN : HasNonnegFact r M) :
    ∃ (I : Fin r → Finset X) (J : Fin r → Finset Y),
      (∀ k, IsMonoOneRect M (I k) (J k)) ∧
      matSupp M = Finset.univ.biUnion (fun k : Fin r => I k ×ˢ J k) := by
  classical
  rcases hN with ⟨A, B, hA, hB, hAB⟩
  let I : Fin r → Finset X := fun k => Finset.univ.filter (fun i => 0 < A i k)
  let J : Fin r → Finset Y := fun k => Finset.univ.filter (fun j => 0 < B k j)
  have hrect : ∀ k, IsMonoOneRect M (I k) (J k) := by
    intro k i hi j hj
    have hAi : 0 < A i k := (Finset.mem_filter.mp hi).2
    have hBj : 0 < B k j := (Finset.mem_filter.mp hj).2
    rw [hAB, Matrix.mul_apply]
    calc (0 : ℝ) < A i k * B k j := mul_pos hAi hBj
      _ ≤ ∑ l : Fin r, A i l * B l j :=
          Finset.single_le_sum (fun l _ => mul_nonneg (hA i l) (hB l j)) (Finset.mem_univ k)
  refine ⟨I, J, hrect, ?_⟩
  ext ⟨i, j⟩
  rw [mem_matSupp_iff, Finset.mem_biUnion]
  constructor
  · intro hpos
    rw [hAB, Matrix.mul_apply] at hpos
    by_contra hnone
    push Not at hnone
    have hle : (∑ k : Fin r, A i k * B k j) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      have hnotmem : (i, j) ∉ I k ×ˢ J k := hnone k (Finset.mem_univ k)
      rw [Finset.mem_product] at hnotmem
      by_cases ha : 0 < A i k
      · have hbi : ¬ (0 < B k j) := fun hb =>
          hnotmem ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
                   Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
        have hb0 : B k j = 0 := le_antisymm (not_lt.mp hbi) (hB k j)
        simp [hb0]
      · have ha0 : A i k = 0 := le_antisymm (not_lt.mp ha) (hA i k)
        simp [ha0]
    linarith
  · rintro ⟨k, _, hmem⟩
    rcases Finset.mem_product.mp hmem with ⟨hi, hj⟩
    exact hrect k i hi j hj

/-- **Yannakakis Rectangle-Area Lower Bound for Classical Nonnegative Shadows:**
If every monochromatic positive rectangle `I × J` of `M` has cardinality `|I| * |J| ≤ A_max`,
then every `HasNonnegFact r M` obeys `|matSupp M| ≤ r * A_max`. -/
theorem rect_area_bound_le_nonnegFact {X Y : Type*} [Fintype X] [Fintype Y] {r A_max : ℕ}
    {M : Matrix X Y ℝ}
    (hArea : ∀ (I : Finset X) (J : Finset Y), IsMonoOneRect M I J → I.card * J.card ≤ A_max)
    (hN : HasNonnegFact r M) :
    (matSupp M).card ≤ r * A_max := by
  classical
  obtain ⟨I, J, hrect, hcov⟩ := nonnegFact_induces_rect_cover hN
  calc (matSupp M).card
      = (Finset.univ.biUnion (fun k : Fin r => I k ×ˢ J k)).card := congrArg Finset.card hcov
    _ ≤ ∑ k : Fin r, (I k ×ˢ J k).card := Finset.card_biUnion_le
    _ = ∑ k : Fin r, (I k).card * (J k).card :=
        Finset.sum_congr rfl fun k _ => Finset.card_product (I k) (J k)
    _ ≤ ∑ _k : Fin r, A_max := Finset.sum_le_sum fun k _ => hArea (I k) (J k) (hrect k)
    _ = r * A_max := by simp

/-- **Discrepancy 1-Rectangle Lower Bound for Classical Nonnegative Shadows:**
If `M` is a `0/1` matrix whose `±1` sign matrix `S = signOfZeroOne M` satisfies rectangle
discrepancy `|∑_{i ∈ I, j ∈ J} S i j| ≤ D * √(|I| * |J|)` (`0 ≤ D`), then:
1. Every monochromatic `1`-rectangle `I × J` satisfies `|I| * |J| ≤ D²`,
2. Every `HasNonnegFact r M` obeys `|matSupp M| ≤ r * D²`. -/
theorem discrepancy_rect_bound_le_nonnegFact {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}
    {M : Matrix X Y ℝ} {D : ℝ} (h01 : IsZeroOneMatrix M)
    (hDisc : ∀ (I : Finset X) (J : Finset Y),
      |∑ i ∈ I, ∑ j ∈ J, signOfZeroOne M i j| ≤ D * Real.sqrt ((I.card : ℝ) * (J.card : ℝ)))
    (hN : HasNonnegFact r M) :
    (∀ (I : Finset X) (J : Finset Y), IsMonoOneRect M I J →
      (I.card : ℝ) * (J.card : ℝ) ≤ D ^ 2) ∧
    ((matSupp M).card : ℝ) ≤ (r : ℝ) * D ^ 2 := by
  have hrect_le : ∀ (I : Finset X) (J : Finset Y), IsMonoOneRect M I J →
      (I.card : ℝ) * (J.card : ℝ) ≤ D ^ 2 := by
    intro I J hIJ
    have hsum : (∑ i ∈ I, ∑ j ∈ J, signOfZeroOne M i j) = (I.card : ℝ) * (J.card : ℝ) := by
      have hterm : ∀ i ∈ I, ∀ j ∈ J, signOfZeroOne M i j = 1 := by
        intro i hi j hj
        have hpos := hIJ i hi j hj
        rcases h01 i j with h0 | h1
        · linarith
        · simp [signOfZeroOne, h1]; norm_num
      calc (∑ i ∈ I, ∑ j ∈ J, signOfZeroOne M i j)
          = ∑ i ∈ I, ∑ _j ∈ J, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = (I.card : ℝ) * (J.card : ℝ) := by simp
    have hd := hDisc I J
    rw [hsum, abs_of_nonneg (by positivity)] at hd
    by_cases hzero : (I.card : ℝ) * (J.card : ℝ) = 0
    · rw [hzero]; exact sq_nonneg D
    · have hpos : (0 : ℝ) < (I.card : ℝ) * (J.card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hsq : ((I.card : ℝ) * (J.card : ℝ)) ^ 2 ≤
          (D * Real.sqrt ((I.card : ℝ) * (J.card : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hpos.le hd 2
      rw [mul_pow D, Real.sq_sqrt hpos.le, sq ((I.card : ℝ) * (J.card : ℝ))] at hsq
      exact le_of_mul_le_mul_right hsq hpos
  refine ⟨hrect_le, ?_⟩
  classical
  obtain ⟨I, J, hrect, hcov⟩ := nonnegFact_induces_rect_cover hN
  have hcard_le : (matSupp M).card ≤ ∑ k : Fin r, (I k).card * (J k).card := by
    calc (matSupp M).card
        = (Finset.univ.biUnion (fun k : Fin r => I k ×ˢ J k)).card := congrArg Finset.card hcov
      _ ≤ ∑ k : Fin r, (I k ×ˢ J k).card := Finset.card_biUnion_le
      _ = ∑ k : Fin r, (I k).card * (J k).card :=
          Finset.sum_congr rfl fun k _ => Finset.card_product (I k) (J k)
  calc ((matSupp M).card : ℝ)
      ≤ ((∑ k : Fin r, (I k).card * (J k).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
    _ = ∑ k : Fin r, ((I k).card : ℝ) * ((J k).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _k : Fin r, D ^ 2 := Finset.sum_le_sum fun k _ => hrect_le (I k) (J k) (hrect k)
    _ = (r : ℝ) * D ^ 2 := by simp

/-- **Spectral Operator-Norm 1-Rectangle Bound (Lindsey + Yannakakis):**
Wires `ForsterSignRankFloor.HasOpNormLe` directly into classical nonnegative shadow rank:
if `HasOpNormLe (signOfZeroOne M) B` on a `0/1` matrix `M`, then `|matSupp M| ≤ r * B²`. -/
theorem opNorm_rect_bound_le_nonnegFact {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}
    {M : Matrix X Y ℝ} {B : ℝ} (h01 : IsZeroOneMatrix M)
    (hB : HasOpNormLe (signOfZeroOne M) B) (hN : HasNonnegFact r M) :
    ((matSupp M).card : ℝ) ≤ (r : ℝ) * B ^ 2 :=
  (discrepancy_rect_bound_le_nonnegFact h01
    (fun I J => rect_sum_abs_le_of_hasOpNormLe hB I J) hN).2

/-- **Shifted Spectral 1-Rectangle Bound (`α`-parameterized Lindsey bound):**
For ANY `α < 1` and ANY `0/1` matrix `M` with `HasOpNormLe (M - α • J) B`, every
`HasNonnegFact r M` satisfies `|matSupp M| * (1 - α)² ≤ r * B²`. -/
theorem shifted_opNorm_rect_bound_le_nonnegFact {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ}
    {M : Matrix X Y ℝ} {α B : ℝ} (h01 : IsZeroOneMatrix M) (hα : α < 1)
    (hB : HasOpNormLe (M - α • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))) B)
    (hN : HasNonnegFact r M) :
    ((matSupp M).card : ℝ) * (1 - α) ^ 2 ≤ (r : ℝ) * B ^ 2 := by
  classical
  let N : Matrix X Y ℝ := M - α • Matrix.of (fun (_ : X) (_ : Y) => (1 : ℝ))
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hrect_le : ∀ (I : Finset X) (J : Finset Y), IsMonoOneRect M I J →
      ((I.card : ℝ) * (J.card : ℝ)) * (1 - α) ^ 2 ≤ B ^ 2 := by
    intro I J hIJ
    have hsum : (∑ i ∈ I, ∑ j ∈ J, N i j) = ((I.card : ℝ) * (J.card : ℝ)) * (1 - α) := by
      have hterm : ∀ i ∈ I, ∀ j ∈ J, N i j = 1 - α := by
        intro i hi j hj
        rcases h01 i j with h0 | h1
        · linarith [hIJ i hi j hj]
        · simp [N, h1]
      calc (∑ i ∈ I, ∑ j ∈ J, N i j)
          = ∑ i ∈ I, ∑ _j ∈ J, (1 - α) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = ((I.card : ℝ) * (J.card : ℝ)) * (1 - α) := by simp; ring
    have hd := rect_sum_abs_le_of_hasOpNormLe (M := N) hB I J
    rw [hsum, abs_of_nonneg (by positivity)] at hd
    by_cases hzero : (I.card : ℝ) * (J.card : ℝ) = 0
    · rw [hzero, zero_mul]; exact sq_nonneg B
    · have hpos : (0 : ℝ) < (I.card : ℝ) * (J.card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hsq : (((I.card : ℝ) * (J.card : ℝ)) * (1 - α)) ^ 2 ≤
          (B * Real.sqrt ((I.card : ℝ) * (J.card : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd 2
      rw [mul_pow ((I.card : ℝ) * (J.card : ℝ)), mul_pow B, Real.sq_sqrt hpos.le,
        sq ((I.card : ℝ) * (J.card : ℝ))] at hsq
      have hrew : (((I.card : ℝ) * (J.card : ℝ)) * (1 - α) ^ 2) * ((I.card : ℝ) * (J.card : ℝ)) ≤
          B ^ 2 * ((I.card : ℝ) * (J.card : ℝ)) := by linarith
      exact le_of_mul_le_mul_right hrew hpos
  obtain ⟨I, J, hrect, hcov⟩ := nonnegFact_induces_rect_cover hN
  have hcard_le : (matSupp M).card ≤ ∑ k : Fin r, (I k).card * (J k).card := by
    calc (matSupp M).card
        = (Finset.univ.biUnion (fun k : Fin r => I k ×ˢ J k)).card := congrArg Finset.card hcov
      _ ≤ ∑ k : Fin r, (I k ×ˢ J k).card := Finset.card_biUnion_le
      _ = ∑ k : Fin r, (I k).card * (J k).card :=
          Finset.sum_congr rfl fun k _ => Finset.card_product (I k) (J k)
  calc ((matSupp M).card : ℝ) * (1 - α) ^ 2
      ≤ ((∑ k : Fin r, (I k).card * (J k).card : ℕ) : ℝ) * (1 - α) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg _)
    _ = ∑ k : Fin r, (((I k).card : ℝ) * ((J k).card : ℝ)) * (1 - α) ^ 2 := by
        push_cast; rw [Finset.sum_mul]
    _ ≤ ∑ _k : Fin r, B ^ 2 := Finset.sum_le_sum fun k _ => hrect_le (I k) (J k) (hrect k)
    _ = (r : ℝ) * B ^ 2 := by simp

/-! ## Section 3: Constructive Quantum Shadow Collapse, Exponential Separation & Naive Bound Refutation -/

/-- Squared shifted inner-product slack matrix `M i j = (⟨u_i, v_j⟩ - c)²`. -/
def sqSlack {X Y : Type*} {b : ℕ} (u : X → Fin b → ℝ) (v : Y → Fin b → ℝ) (c : ℝ) :
    Matrix X Y ℝ :=
  Matrix.of fun i j => (∑ t : Fin b, u i t * v j t - c) ^ 2

/-- Rank-1 square-root factor placing vector `w : Fin d → ℝ` in column `0` (zero elsewhere). -/
private def colZeroMat {d : ℕ} (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b => if b.val = 0 then w a else 0

private theorem trace_colZeroMat_sq {d : ℕ} (w z : Fin d → ℝ) :
    Matrix.trace ((colZeroMat w * (colZeroMat w)ᵀ) * (colZeroMat z * (colZeroMat z)ᵀ)) =
      (∑ t : Fin d, w t * z t) ^ 2 := by
  rw [trace_gram_mul_gram_eq_sum_sq]
  cases d with
  | zero => simp
  | succ d =>
    have hprod : ∀ a b : Fin (d + 1),
        ((colZeroMat w)ᵀ * colZeroMat z) a b =
          if a = 0 ∧ b = 0 then ∑ t : Fin (d + 1), w t * z t else 0 := by
      intro a b
      rw [Matrix.mul_apply]
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · subst ha hb
          simp [colZeroMat]
        · simp [colZeroMat, hb]
      · simp [colZeroMat, ha]
    simp_rw [hprod]
    rw [Finset.sum_eq_single (0 : Fin (d + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Unshifted Squared Inner Product Has `b`-Dimensional Quantum PSD Shadow:**
`HasPSDFact b (sqSlack u v 0)` for all `u : X → Fin b → ℝ`, `v : Y → Fin b → ℝ`. -/
theorem sq_inner_prod_zero_hasPSDFact {X Y : Type*} {b : ℕ}
    (u : X → Fin b → ℝ) (v : Y → Fin b → ℝ) :
    HasPSDFact b (sqSlack u v 0) :=
  ⟨fun i => colZeroMat (u i), fun j => colZeroMat (v j), fun i j => by
    simp [sqSlack, trace_colZeroMat_sq]⟩

/-- **Fiorini–Rothvoß Squared-Inner-Product Linear Quantum Shadow (`rank_psd ≤ b + 1`):**
For ANY vectors `u : X → Fin b → ℝ`, `v : Y → Fin b → ℝ`, and ANY shift `c : ℝ`,
`sqSlack u v c i j = (⟨u_i, v_j⟩ - c)²` has a `(b + 1)`-dimensional rank-1 PSD factorization. -/
theorem sq_inner_prod_hasPSDFact {X Y : Type*} {b : ℕ}
    (u : X → Fin b → ℝ) (v : Y → Fin b → ℝ) (c : ℝ) :
    HasPSDFact (b + 1) (sqSlack u v c) := by
  let w : X → Fin (b + 1) → ℝ := fun i => Fin.snoc (u i) (-c)
  let z : Y → Fin (b + 1) → ℝ := fun j => Fin.snoc (v j) 1
  refine ⟨fun i => colZeroMat (w i), fun j => colZeroMat (z j), fun i j => ?_⟩
  rw [trace_colZeroMat_sq, Fin.sum_univ_castSucc]
  simp only [w, z, Fin.snoc_castSucc, Fin.snoc_last, sqSlack, Matrix.of_apply]
  ring

/-- Embed a Boolean vector `x : Cube b` as a `{0, 1}`-valued vector in `ℝ^b`. -/
def cubeVec {b : ℕ} (x : Cube b) : Fin b → ℝ :=
  fun t => if x t then 1 else 0

/-- The Fiorini–Massar–Pokutta–Tiwary–de Wolf (2012) unique-disjointness correlation slack matrix
on `{0, 1}^b × {0, 1}^b`: `udisjSlack b x y = (⟨x, y⟩ - 1)²`. -/
def udisjSlack (b : ℕ) : Matrix (Cube b) (Cube b) ℝ :=
  sqSlack (cubeVec (b := b)) (cubeVec (b := b)) 1

/-- **Linear Quantum PSD Shadow Collapse of Unique-Disjointness (`udisjSlack b`):**
The `2^b × 2^b` correlation slack matrix `udisjSlack b` satisfies `HasPSDFact (b + 1)`,
`psdRank ≤ b + 1`, and real linear rank `≤ (b + 1) * (b + 2) / 2`. -/
theorem udisj_slack_linear_psd_shadow (b : ℕ) :
    HasPSDFact (b + 1) (udisjSlack b) ∧
    psdRank (udisjSlack b) ≤ b + 1 ∧
    (udisjSlack b).rank ≤ (b + 1) * (b + 2) / 2 := by
  have hP : HasPSDFact (b + 1) (udisjSlack b) :=
    sq_inner_prod_hasPSDFact (cubeVec (b := b)) (cubeVec (b := b)) 1
  exact ⟨hP, psdRank_le_of_hasPSDFact hP, hasPSDFact_implies_rank_le_tri hP⟩

/-! ### Elementary Kaibel–Weltge (2015) Exponential Classical Lower Bound on `udisjSlack b` -/

/-- Number of coordinates where both `x` and `y` equal `true`. -/
def interCard {b : ℕ} (x y : Cube b) : ℕ :=
  (Finset.univ.filter fun t : Fin b => x t = true ∧ y t = true).card

/-- Set of all disjoint Boolean vector pairs `{(x, y) ∈ Cube b × Cube b | interCard x y = 0}`. -/
def disjointPairs (b : ℕ) : Finset (Cube b × Cube b) :=
  Finset.univ.filter fun p => ∀ t : Fin b, ¬ (p.1 t = true ∧ p.2 t = true)

private theorem sum_cubeVec_eq_interCard {b : ℕ} (x y : Cube b) :
    (∑ t : Fin b, cubeVec x t * cubeVec y t) = (interCard x y : ℝ) := by
  unfold interCard cubeVec
  have hterm : ∀ t : Fin b,
      (if x t then (1 : ℝ) else 0) * (if y t then (1 : ℝ) else 0) =
        if x t = true ∧ y t = true then 1 else 0 := fun t => by
    cases x t <;> cases y t <;> simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem interCard_snoc {b : ℕ} (x y : Cube b) (a c : Bool) :
    interCard (Fin.snoc x a) (Fin.snoc y c) =
      interCard x y + (if a = true ∧ c = true then 1 else 0) := by
  unfold interCard
  let f : Fin (b + 1) → Prop :=
    fun t => (Fin.snoc x a : Cube (b + 1)) t = true ∧ (Fin.snoc y c : Cube (b + 1)) t = true
  have hsum : (Finset.univ.filter f).card = ∑ t : Fin (b + 1), if f t then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum0 : (Finset.univ.filter fun t : Fin b => x t = true ∧ y t = true).card =
      ∑ t : Fin b, if x t = true ∧ y t = true then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum, hsum0, Fin.sum_univ_castSucc]
  simp only [f, Fin.snoc_castSucc, Fin.snoc_last]

private theorem mem_disjointPairs_iff_interCard_zero {b : ℕ} (x y : Cube b) :
    (x, y) ∈ disjointPairs b ↔ interCard x y = 0 := by
  simp only [disjointPairs, interCard, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, true_implies]

/-- Exact cardinality of disjoint pairs in `{0, 1}^b × {0, 1}^b`: `|disjointPairs b| = 3 ^ b`. -/
theorem card_disjointPairs (b : ℕ) : (disjointPairs b).card = 3 ^ b := by
  induction b with
  | zero =>
    have huniv : disjointPairs 0 = Finset.univ := by
      ext p; simp [disjointPairs]
    rw [huniv, Finset.card_univ, Fintype.card_prod]
    simp [Cube]
  | succ b ih =>
    let D00 := (disjointPairs (b + 1)).filter
      (fun p => p.1 (Fin.last b) = false ∧ p.2 (Fin.last b) = false)
    let D01 := (disjointPairs (b + 1)).filter
      (fun p => p.1 (Fin.last b) = false ∧ p.2 (Fin.last b) = true)
    let D10 := (disjointPairs (b + 1)).filter
      (fun p => p.1 (Fin.last b) = true ∧ p.2 (Fin.last b) = false)
    have hbij : ∀ (a c : Bool), ¬ (a = true ∧ c = true) →
        ((disjointPairs (b + 1)).filter
          (fun p => p.1 (Fin.last b) = a ∧ p.2 (Fin.last b) = c)).card =
        (disjointPairs b).card := by
      intro a c hac
      refine Finset.card_bij (fun p _ => (Fin.init p.1, Fin.init p.2))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hdisj, _, _⟩
          rw [disjointPairs, Finset.mem_filter] at hdisj ⊢
          refine ⟨Finset.mem_univ _, fun t => ?_⟩
          simpa [Fin.init] using hdisj.2 t.castSucc)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          rcases Finset.mem_filter.mp hp₁ with ⟨_, h1a, h1c⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨_, h2a, h2c⟩
          have hinit1 : Fin.init p₁.1 = Fin.init p₂.1 := congrArg Prod.fst heq
          have hinit2 : Fin.init p₁.2 = Fin.init p₂.2 := congrArg Prod.snd heq
          refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
          · refine Fin.lastCases ?_ (fun i => ?_) t
            · rw [h1a, h2a]
            · exact congrFun hinit1 i
          · refine Fin.lastCases ?_ (fun i => ?_) t
            · rw [h1c, h2c]
            · exact congrFun hinit2 i)
        (fun q hq => by
          refine ⟨(Fin.snoc q.1 a, Fin.snoc q.2 c), ?_,
            Prod.ext (by ext i; simp [Fin.init]) (by ext i; simp [Fin.init])⟩
          rw [Finset.mem_filter]
          refine ⟨?_, by simp⟩
          rw [disjointPairs, Finset.mem_filter] at hq ⊢
          refine ⟨Finset.mem_univ _, fun t => ?_⟩
          refine Fin.lastCases ?_ (fun i => ?_) t
          · simpa using hac
          · simpa using hq.2 i)
    have hpart : disjointPairs (b + 1) = D00 ∪ (D01 ∪ D10) := by
      ext p
      simp only [D00, D01, D10, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hnot : ¬ (p.1 (Fin.last b) = true ∧ p.2 (Fin.last b) = true) :=
          (Finset.mem_filter.mp hp).2 (Fin.last b)
        cases h1 : p.1 (Fin.last b) <;> cases h2 : p.2 (Fin.last b)
        · exact Or.inl ⟨hp, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hp, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hp, rfl, rfl⟩)
        · exact absurd ⟨h1, h2⟩ hnot
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint D01 D10 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [D01, D10, Finset.mem_filter] at h1 h2
      rw [h1.2.1] at h2
      exact Bool.false_ne_true h2.2.1
    have hd2 : Disjoint D00 (D01 ∪ D10) := by
      rw [Finset.disjoint_left]
      intro p h0 h12
      simp only [D00, D01, D10, Finset.mem_union, Finset.mem_filter] at h0 h12
      rcases h12 with h1 | h2
      · rw [h0.2.2] at h1; exact Bool.false_ne_true h1.2.2
      · rw [h0.2.1] at h2; exact Bool.false_ne_true h2.2.1
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hbij false false (by simp), hbij false true (by simp), hbij true false (by simp), ih, pow_succ]
    ring

/-- **Kaibel–Weltge (2015) Disjoint-Pair Rectangle Bound:**
Every combinatorial rectangle `I × J ⊆ Cube b × Cube b` avoiding single-coordinate intersections
(`∀ x ∈ I, ∀ y ∈ J, interCard x y ≠ 1`) contains at most `2 ^ b` disjoint pairs. -/
theorem kaibel_weltge_disjoint_rect_le :
    ∀ (b : ℕ) (I J : Finset (Cube b)),
      (∀ x ∈ I, ∀ y ∈ J, interCard x y ≠ 1) →
      ((I ×ˢ J) ∩ disjointPairs b).card ≤ 2 ^ b := by
  intro b
  induction b with
  | zero =>
    intro I J _
    calc ((I ×ˢ J) ∩ disjointPairs 0).card
        ≤ (Finset.univ : Finset (Cube 0 × Cube 0)).card := Finset.card_le_univ _
      _ = 2 ^ 0 := by simp [Cube]
  | succ b ih =>
    intro I J hIJ
    let I₀ : Finset (Cube b) := (I.filter fun x => x (Fin.last b) = false).image Fin.init
    let I₁ : Finset (Cube b) := (I.filter fun x => x (Fin.last b) = true).image Fin.init
    let J₀ : Finset (Cube b) := (J.filter fun y => y (Fin.last b) = false).image Fin.init
    let J₁ : Finset (Cube b) := (J.filter fun y => y (Fin.last b) = true).image Fin.init
    have hmemI : ∀ (S : Finset (Cube (b + 1))) (a : Bool) (x' : Cube b),
        x' ∈ (S.filter fun x => x (Fin.last b) = a).image Fin.init ↔ Fin.snoc x' a ∈ S := by
      intro S a x'
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨hxS, hxa⟩, rfl⟩
        have heq : Fin.snoc (Fin.init x) a = x := by
          ext t
          refine Fin.lastCases ?_ (fun i => by simp [Fin.init]) t
          simpa using hxa.symm
        rwa [heq]
      · intro hsnoc
        exact ⟨Fin.snoc x' a, ⟨hsnoc, by simp⟩, by ext i; simp [Fin.init]⟩
    -- Valid `(b)`-bit rectangle 1: `I₀ × (J₀ ∪ J₁)`
    have hR1 : ∀ x' ∈ I₀, ∀ y' ∈ J₀ ∪ J₁, interCard x' y' ≠ 1 := by
      intro x' hx' y' hy'
      have hx : Fin.snoc x' false ∈ I := (hmemI I false x').mp hx'
      rcases Finset.mem_union.mp hy' with hy0 | hy1
      · have hy : Fin.snoc y' false ∈ J := (hmemI J false y').mp hy0
        simpa [interCard_snoc] using hIJ _ hx _ hy
      · have hy : Fin.snoc y' true ∈ J := (hmemI J true y').mp hy1
        simpa [interCard_snoc] using hIJ _ hx _ hy
    -- Valid `(b)`-bit rectangle 2: `(I₀ ∪ I₁) × J₀`
    have hR2 : ∀ x' ∈ I₀ ∪ I₁, ∀ y' ∈ J₀, interCard x' y' ≠ 1 := by
      intro x' hx' y' hy'
      have hy : Fin.snoc y' false ∈ J := (hmemI J false y').mp hy'
      rcases Finset.mem_union.mp hx' with hx0 | hx1
      · have hx : Fin.snoc x' false ∈ I := (hmemI I false x').mp hx0
        simpa [interCard_snoc] using hIJ _ hx _ hy
      · have hx : Fin.snoc x' true ∈ I := (hmemI I true x').mp hx1
        simpa [interCard_snoc] using hIJ _ hx _ hy
    -- Forbidden diagonal intersection: no disjoint pair lies in `I₁ × J₁`
    have hNo11 : ∀ p, p ∈ (I₁ ×ˢ J₁) ∩ disjointPairs b → False := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpIJ, hdisj⟩
      rcases Finset.mem_product.mp hpIJ with ⟨hx1, hy1⟩
      have hx : Fin.snoc p.1 true ∈ I := (hmemI I true p.1).mp hx1
      have hy : Fin.snoc p.2 true ∈ J := (hmemI J true p.2).mp hy1
      have h0 : interCard p.1 p.2 = 0 := (mem_disjointPairs_iff_interCard_zero p.1 p.2).mp hdisj
      have h1 : interCard (Fin.snoc p.1 true) (Fin.snoc p.2 true) = 1 := by
        rw [interCard_snoc, h0]; simp
      exact hIJ _ hx _ hy h1
    let A : Finset (Cube b × Cube b) := (I₀ ×ˢ J₀) ∩ disjointPairs b
    let B : Finset (Cube b × Cube b) := (I₀ ×ˢ J₁) ∩ disjointPairs b
    let C : Finset (Cube b × Cube b) := (I₁ ×ˢ J₀) ∩ disjointPairs b
    -- Bijection between each last-bit slice of `S := (I ×ˢ J) ∩ disjointPairs (b + 1)` and `A, B, C`
    let S : Finset (Cube (b + 1) × Cube (b + 1)) := (I ×ˢ J) ∩ disjointPairs (b + 1)
    let S00 := S.filter fun p => p.1 (Fin.last b) = false ∧ p.2 (Fin.last b) = false
    let S01 := S.filter fun p => p.1 (Fin.last b) = false ∧ p.2 (Fin.last b) = true
    let S10 := S.filter fun p => p.1 (Fin.last b) = true ∧ p.2 (Fin.last b) = false
    have hslice : ∀ (a c : Bool) (I' J' : Finset (Cube b)),
        ¬ (a = true ∧ c = true) →
        (∀ x', x' ∈ I' ↔ Fin.snoc x' a ∈ I) →
        (∀ y', y' ∈ J' ↔ Fin.snoc y' c ∈ J) →
        (S.filter fun p => p.1 (Fin.last b) = a ∧ p.2 (Fin.last b) = c).card =
          ((I' ×ˢ J') ∩ disjointPairs b).card := by
      intro a c I' J' hac hI' hJ'
      refine Finset.card_bij (fun p _ => (Fin.init p.1, Fin.init p.2))
        (fun p hp => by
          rcases Finset.mem_filter.mp hp with ⟨hpS, hpa, hpc⟩
          rcases Finset.mem_inter.mp hpS with ⟨hpIJ, hdisj⟩
          rcases Finset.mem_product.mp hpIJ with ⟨hxI, hyJ⟩
          refine Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [hI']
            have heq : Fin.snoc (Fin.init p.1) a = p.1 := by
              ext t; refine Fin.lastCases ?_ (fun i => by simp [Fin.init]) t
              simpa using hpa.symm
            rwa [heq]
          · rw [hJ']
            have heq : Fin.snoc (Fin.init p.2) c = p.2 := by
              ext t; refine Fin.lastCases ?_ (fun i => by simp [Fin.init]) t
              simpa using hpc.symm
            rwa [heq]
          · rw [disjointPairs, Finset.mem_filter] at hdisj ⊢
            refine ⟨Finset.mem_univ _, fun t => ?_⟩
            simpa [Fin.init] using hdisj.2 t.castSucc)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          rcases Finset.mem_filter.mp hp₁ with ⟨_, h1a, h1c⟩
          rcases Finset.mem_filter.mp hp₂ with ⟨_, h2a, h2c⟩
          have hinit1 : Fin.init p₁.1 = Fin.init p₂.1 := congrArg Prod.fst heq
          have hinit2 : Fin.init p₁.2 = Fin.init p₂.2 := congrArg Prod.snd heq
          refine Prod.ext (funext fun t => ?_) (funext fun t => ?_)
          · refine Fin.lastCases ?_ (fun i => congrFun hinit1 i) t
            rw [h1a, h2a]
          · refine Fin.lastCases ?_ (fun i => congrFun hinit2 i) t
            rw [h1c, h2c])
        (fun q hq => by
          rcases Finset.mem_inter.mp hq with ⟨hqIJ, hdisj⟩
          rcases Finset.mem_product.mp hqIJ with ⟨hx', hy'⟩
          refine ⟨(Fin.snoc q.1 a, Fin.snoc q.2 c), ?_,
            Prod.ext (by ext i; simp [Fin.init]) (by ext i; simp [Fin.init])⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨(hI' _).mp hx', (hJ' _).mp hy'⟩,
            ?_⟩, by simp⟩
          rw [disjointPairs, Finset.mem_filter] at hdisj ⊢
          refine ⟨Finset.mem_univ _, fun t => ?_⟩
          refine Fin.lastCases ?_ (fun i => ?_) t
          · simpa using hac
          · simpa using hdisj.2 i)
    have hSpart : S = S00 ∪ (S01 ∪ S10) := by
      ext p
      simp only [S00, S01, S10, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hdisj := (Finset.mem_inter.mp hp).2
        have hnot : ¬ (p.1 (Fin.last b) = true ∧ p.2 (Fin.last b) = true) :=
          (Finset.mem_filter.mp hdisj).2 (Fin.last b)
        cases h1 : p.1 (Fin.last b) <;> cases h2 : p.2 (Fin.last b)
        · exact Or.inl ⟨hp, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hp, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨hp, rfl, rfl⟩)
        · exact absurd ⟨h1, h2⟩ hnot
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint S01 S10 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [S01, S10, Finset.mem_filter] at h1 h2
      rw [h1.2.1] at h2
      exact Bool.false_ne_true h2.2.1
    have hd2 : Disjoint S00 (S01 ∪ S10) := by
      rw [Finset.disjoint_left]
      intro p h0 h12
      simp only [S00, S01, S10, Finset.mem_union, Finset.mem_filter] at h0 h12
      rcases h12 with h1 | h2
      · rw [h0.2.2] at h1; exact Bool.false_ne_true h1.2.2
      · rw [h0.2.1] at h2; exact Bool.false_ne_true h2.2.1
    have hScard : S.card = A.card + B.card + C.card := by
      have hA_eq : S00.card = A.card :=
        hslice false false I₀ J₀ (by simp) (hmemI I false) (hmemI J false)
      have hB_eq : S01.card = B.card :=
        hslice false true I₀ J₁ (by simp) (hmemI I false) (hmemI J true)
      have hC_eq : S10.card = C.card :=
        hslice true false I₁ J₀ (by simp) (hmemI I true) (hmemI J false)
      rw [hSpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        hA_eq, hB_eq, hC_eq]
      omega
    have hAB_eq : A ∪ B = (I₀ ×ˢ (J₀ ∪ J₁)) ∩ disjointPairs b := by
      ext p
      simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_product]
      tauto
    have hAC_eq : A ∪ C = ((I₀ ∪ I₁) ×ˢ J₀) ∩ disjointPairs b := by
      ext p
      simp only [A, C, Finset.mem_union, Finset.mem_inter, Finset.mem_product]
      tauto
    have hdisj_inter : Disjoint (A ∩ B) (A ∩ C) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hBmem : p ∈ B := (Finset.mem_inter.mp h1).2
      have hCmem : p ∈ C := (Finset.mem_inter.mp h2).2
      have hx1 : p.1 ∈ I₁ := (Finset.mem_product.mp (Finset.mem_inter.mp hCmem).1).1
      have hy1 : p.2 ∈ J₁ := (Finset.mem_product.mp (Finset.mem_inter.mp hBmem).1).2
      have hdisj : p ∈ disjointPairs b := (Finset.mem_inter.mp hBmem).2
      exact hNo11 p (Finset.mem_inter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy1⟩, hdisj⟩)
    have hsubA : (A ∩ B) ∪ (A ∩ C) ⊆ A := by
      intro p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · exact (Finset.mem_inter.mp h2).1
    have hinter_le : (A ∩ B).card + (A ∩ C).card ≤ A.card := by
      rw [← Finset.card_union_of_disjoint hdisj_inter]
      exact Finset.card_le_card hsubA
    have hinc1 := Finset.card_union_add_card_inter A B
    have hinc2 := Finset.card_union_add_card_inter A C
    have hbound1 : (A ∪ B).card ≤ 2 ^ b := by
      rw [hAB_eq]; exact ih I₀ (J₀ ∪ J₁) hR1
    have hbound2 : (A ∪ C).card ≤ 2 ^ b := by
      rw [hAC_eq]; exact ih (I₀ ∪ I₁) J₀ hR2
    change S.card ≤ 2 ^ (b + 1)
    rw [hScard, pow_succ]
    omega

/-- **Exponential Classical LP Shadow Lower Bound on `udisjSlack b`:**
Every nonnegative factorization `HasNonnegFact r (udisjSlack b)` requires `3 ^ b ≤ r * 2 ^ b`
(equivalently `(3 / 2)^b ≤ r`). -/
theorem udisj_nonnegFact_exp_lower {b r : ℕ} (hN : HasNonnegFact r (udisjSlack b)) :
    3 ^ b ≤ r * 2 ^ b := by
  obtain ⟨I, J, hrect, hcov⟩ := nonnegFact_induces_rect_cover hN
  have hsub : disjointPairs b ⊆ matSupp (udisjSlack b) := by
    intro p hp
    rw [mem_matSupp_iff]
    have h0 : interCard p.1 p.2 = 0 := (mem_disjointPairs_iff_interCard_zero p.1 p.2).mp hp
    simp only [udisjSlack, sqSlack, Matrix.of_apply, sum_cubeVec_eq_interCard, h0]
    norm_num
  have hrect_ne1 : ∀ k (x : Cube b), x ∈ I k → ∀ y, y ∈ J k → interCard x y ≠ 1 := by
    intro k x hx y hy h1
    have hpos := hrect k x hx y hy
    simp only [udisjSlack, sqSlack, Matrix.of_apply, sum_cubeVec_eq_interCard, h1] at hpos
    norm_num at hpos
  have hcovD : disjointPairs b ⊆ Finset.univ.biUnion (fun k : Fin r => (I k ×ˢ J k) ∩ disjointPairs b) := by
    intro p hp
    have hmem := hsub hp
    rw [hcov, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨k, hk, hIJ⟩
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_inter.mpr ⟨hIJ, hp⟩⟩
  calc 3 ^ b
      = (disjointPairs b).card := (card_disjointPairs b).symm
    _ ≤ (Finset.univ.biUnion (fun k : Fin r => (I k ×ˢ J k) ∩ disjointPairs b)).card :=
        Finset.card_le_card hcovD
    _ ≤ ∑ k : Fin r, ((I k ×ˢ J k) ∩ disjointPairs b).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin r, 2 ^ b :=
        Finset.sum_le_sum fun k _ => kaibel_weltge_disjoint_rect_le b (I k) (J k) (hrect_ne1 k)
    _ = r * 2 ^ b := by simp

/-- **Unconditional Exponential `rank_+` vs. Linear `O(b)` `rank_psd` Separation:**
On the exact same `2^b × 2^b` correlation slack matrix `udisjSlack b`:
1. Quantum interference PSD shadow rank is **linear**: `psdRank (udisjSlack b) ≤ b + 1`,
2. Real linear rank is **quadratic**: `(udisjSlack b).rank ≤ (b + 1) * (b + 2) / 2`,
3. Classical nonnegative LP shadow rank is **exponential**:
   `3 ^ b ≤ nonnegRank (udisjSlack b) * 2 ^ b` and `((3 : ℝ) / 2) ^ b ≤ nonnegRank (udisjSlack b)`. -/
theorem udisj_exponential_nonneg_vs_linear_psd_separation (b : ℕ) :
    psdRank (udisjSlack b) ≤ b + 1 ∧
    (udisjSlack b).rank ≤ (b + 1) * (b + 2) / 2 ∧
    3 ^ b ≤ nonnegRank (udisjSlack b) * 2 ^ b ∧
    ((3 : ℝ) / 2) ^ b ≤ (nonnegRank (udisjSlack b) : ℝ) := by
  have hlin := udisj_slack_linear_psd_shadow b
  have hnn : ∀ x y, 0 ≤ udisjSlack b x y := hasPSDFact_nonneg hlin.1
  have hexp : 3 ^ b ≤ nonnegRank (udisjSlack b) * 2 ^ b :=
    udisj_nonnegFact_exp_lower (nonnegRank_exists_fact hnn)
  have hreal : ((3 : ℝ) / 2) ^ b ≤ (nonnegRank (udisjSlack b) : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)]
    exact_mod_cast hexp
  exact ⟨hlin.2.1, hlin.2.2, hexp, hreal⟩

/-! ### Exact Singular Values, Nuclear Norm, Frobenius Norm & Refutation of Naive PSD Bound -/

/-- Exact singular values `σ_j(M) = √(λ_j(Mᵀ M))` of a real `m × n` matrix via Mathlib's
spectral theorem on the symmetric PSD Gram matrix `Mᴴ * M`. -/
noncomputable def singularValues {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Fin n → ℝ :=
  fun j => Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues j)

/-- Exact Schatten-1 nuclear norm `‖M‖_* = ∑ j, σ_j(M)`. -/
noncomputable def nuclearNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, singularValues M j

/-- Exact squared Frobenius norm `‖M‖_F² = ∑ i j, M_{i,j}²`. -/
def frobNormSq {X Y : Type*} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) : ℝ :=
  ∑ i : X, ∑ j : Y, M i j ^ 2

/-- **Squared Singular-Value Sum Equals Squared Frobenius Norm (`∑ σ_j² = ‖M‖_F²`).** -/
theorem sum_sq_singularValues_eq_frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ j : Fin n, singularValues M j ^ 2 = frobNormSq M := by
  have hsq : ∀ j : Fin n, singularValues M j ^ 2 =
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues j := fun j =>
    Real.sq_sqrt ((Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg j)
  simp_rw [hsq]
  have htr : (Mᴴ * M).trace = ∑ j : Fin n,
      (Matrix.isHermitian_conjTranspose_mul_self M).eigenvalues j := by
    simpa using (Matrix.isHermitian_conjTranspose_mul_self M).trace_eq_sum_eigenvalues
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, frobNormSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (M i j)).symm

/-- **Exact Cauchy–Schwarz Stable-Rank Bound (`‖M‖_*² ≤ rank(M) * ‖M‖_F²`):**
holds unconditionally for every real `m × n` matrix `M`. -/
theorem nuclearNorm_sq_le_rank_mul_frobNormSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    nuclearNorm M ^ 2 ≤ (M.rank : ℝ) * frobNormSq M := by
  classical
  let hH := Matrix.isHermitian_conjTranspose_mul_self M
  let S : Finset (Fin n) := Finset.univ.filter (fun j => hH.eigenvalues j ≠ 0)
  have hScard : S.card = M.rank := by
    have h1 : (Mᴴ * M).rank = Fintype.card {j : Fin n // hH.eigenvalues j ≠ 0} :=
      hH.rank_eq_card_non_zero_eigs
    rw [Matrix.rank_conjTranspose_mul_self] at h1
    rw [h1]
    exact (Fintype.card_subtype (fun j : Fin n => hH.eigenvalues j ≠ 0)).symm
  have hnuc : nuclearNorm M = ∑ j ∈ S, 1 * singularValues M j := by
    unfold nuclearNorm
    rw [Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j _ => (one_mul _).symm
    · intro j _ hj
      have h0 : hH.eigenvalues j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      change (1 : ℝ) * Real.sqrt (hH.eigenvalues j) = 0
      rw [h0, Real.sqrt_zero, mul_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (singularValues M)
  rw [← hnuc] at hcs
  have hones : (∑ _j ∈ S, (1 : ℝ) ^ 2) = (M.rank : ℝ) := by
    simp [hScard]
  have hsub : (∑ j ∈ S, singularValues M j ^ 2) ≤ frobNormSq M := by
    rw [← sum_sq_singularValues_eq_frobNormSq M]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
  rw [hones] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))

/-- **Repaired Sharp Spectral PSD Lower Bound (`‖M‖_*² ≤ (d(d+1)/2) * ‖M‖_F²`):**
Every `d`-dimensional real PSD factorization satisfies `nuclearNorm M ^ 2 ≤ (d * (d + 1) / 2) * frobNormSq M`
(the exact quadratic correction to the false linear bound `d * frobNormSq M`). -/
theorem nuclearNorm_sq_le_psdFact_tri_mul_frobNormSq {m n d : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hP : HasPSDFact d M) :
    nuclearNorm M ^ 2 ≤ ((d * (d + 1) / 2 : ℕ) : ℝ) * frobNormSq M := by
  have h1 := nuclearNorm_sq_le_rank_mul_frobNormSq M
  have h2 : (M.rank : ℝ) ≤ ((d * (d + 1) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hasPSDFact_implies_rank_le_tri hP
  have hfrob : 0 ≤ frobNormSq M :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hfrob)

/-- Explicit `4 × 4` symmetric integer counterexample matrix
`M4 = [[4, 2, 0, 2], [2, 4, 2, 0], [0, 2, 4, 2], [2, 0, 2, 4]]` (`M4_{ij} = ⟨w_i, w_j⟩²` for four
45°-spaced vectors of norm `√2` in `ℝ²`). -/
def counterexampleM4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(4 : ℝ), 2, 0, 2;
     2, 4, 2, 0;
     0, 2, 4, 2;
     2, 0, 2, 4]

/-- Rational `4 × 4` involutive orthogonal Walsh–Hadamard matrix diagonalizing `counterexampleM4`. -/
private noncomputable def hadamardQ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1 / 2 : ℝ),  1 / 2,  1 / 2,  1 / 2;
      1 / 2,  1 / 2, -1 / 2, -1 / 2;
      1 / 2, -1 / 2, -1 / 2,  1 / 2;
      1 / 2, -1 / 2,  1 / 2, -1 / 2]

private theorem counterexampleM4_hasPSDFact_two : HasPSDFact 2 counterexampleM4 := by
  let w : Fin 4 → Fin 2 → ℝ :=
    ![ ![Real.sqrt 2, 0],
       ![1, 1],
       ![0, Real.sqrt 2],
       ![-1, 1] ]
  have heq : counterexampleM4 = sqSlack w w 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleM4, sqSlack, w, Fin.sum_univ_two] <;>
      norm_num [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [heq]
  exact sq_inner_prod_zero_hasPSDFact w w

private theorem counterexampleM4_frobNormSq : frobNormSq counterexampleM4 = 96 := by
  simp [frobNormSq, counterexampleM4, Fin.sum_univ_four]
  norm_num

private theorem counterexampleM4_nuclearNorm : nuclearNorm counterexampleM4 = 16 := by
  let d : Fin 4 → ℝ := ![64, 16, 16, 0]
  have hQsq : hadamardQ4 * hadamardQ4 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardQ4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  let M4sq : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(24 : ℝ), 16, 8, 16;
       16, 24, 16, 8;
       8, 16, 24, 16;
       16, 8, 16, 24]
  have hMsq : counterexampleM4ᴴ * counterexampleM4 = M4sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [counterexampleM4, M4sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  let QM4sq : Matrix (Fin 4) (Fin 4) ℝ :=
    !![(32 : ℝ), 32, 32, 32;
       8, 8, -8, -8;
       8, -8, -8, 8;
       0, 0, 0, 0]
  have hQM : hadamardQ4 * M4sq = QM4sq := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardQ4, M4sq, QM4sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hdiag : hadamardQ4 * (counterexampleM4ᴴ * counterexampleM4) * hadamardQ4 =
      Matrix.diagonal d := by
    rw [hMsq, hQM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamardQ4, QM4sq, d, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hchar : (counterexampleM4ᴴ * counterexampleM4).charpoly = (Matrix.diagonal d).charpoly := by
    calc (counterexampleM4ᴴ * counterexampleM4).charpoly
        = ((counterexampleM4ᴴ * counterexampleM4) * (hadamardQ4 * hadamardQ4)).charpoly := by
          rw [hQsq, Matrix.mul_one]
      _ = (((counterexampleM4ᴴ * counterexampleM4) * hadamardQ4) * hadamardQ4).charpoly := by
          congr 1; exact (Matrix.mul_assoc _ _ _).symm
      _ = (hadamardQ4 * ((counterexampleM4ᴴ * counterexampleM4) * hadamardQ4)).charpoly :=
          Matrix.charpoly_mul_comm _ _
      _ = (hadamardQ4 * (counterexampleM4ᴴ * counterexampleM4) * hadamardQ4).charpoly := by
          congr 1; exact (Matrix.mul_assoc _ _ _).symm
      _ = (Matrix.diagonal d).charpoly := by rw [hdiag]
  let hH := Matrix.isHermitian_conjTranspose_mul_self counterexampleM4
  have hroots : Multiset.map hH.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hH.roots_charpoly_eq_eigenvalues
    have h2 : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
      rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    rw [hchar, h2] at h1
    simpa [Function.comp_def] using h1.symm
  have hsum : nuclearNorm counterexampleM4 = ∑ j : Fin 4, Real.sqrt (d j) := by
    change (Multiset.map (Real.sqrt ∘ hH.eigenvalues) Finset.univ.val).sum =
      (Multiset.map (Real.sqrt ∘ d) Finset.univ.val).sum
    rw [← Multiset.map_map, ← Multiset.map_map, hroots]
  rw [hsum, Fin.sum_univ_four]
  simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h64 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h64, h16, Real.sqrt_zero]
  norm_num

/-- **Explicit Counterexample Witness (`counterexampleM4`):**
`counterexampleM4` has `HasPSDFact 2` (`psdRank ≤ 2`), exact `nuclearNorm = 16`, exact
`frobNormSq = 96`, and `(nuclearNorm)² = 256 > 192 = 2 * frobNormSq` (`(‖M4‖_* / ‖M4‖_F)² = 8 / 3 > 2`). -/
theorem counterexampleM4_refutes_naive_psd_bound :
    HasPSDFact 2 counterexampleM4 ∧
    psdRank counterexampleM4 ≤ 2 ∧
    nuclearNorm counterexampleM4 = 16 ∧
    frobNormSq counterexampleM4 = 96 ∧
    (2 : ℝ) * frobNormSq counterexampleM4 < nuclearNorm counterexampleM4 ^ 2 ∧
    (2 : ℝ) < (nuclearNorm counterexampleM4 / Real.sqrt (frobNormSq counterexampleM4)) ^ 2 := by
  have hP := counterexampleM4_hasPSDFact_two
  have hnuc := counterexampleM4_nuclearNorm
  have hfrob := counterexampleM4_frobNormSq
  refine ⟨hP, psdRank_le_of_hasPSDFact hP, hnuc, hfrob, ?_, ?_⟩
  · rw [hnuc, hfrob]; norm_num
  · rw [hnuc, hfrob, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 96)]
    norm_num

/-- **Formal Refutation of the Naive Nuclear/Frobenius PSD Bound:**
The naive inequality `(‖M‖_* / ‖M‖_F)² ≤ d` (equivalently `‖M‖_*² ≤ d * ‖M‖_F²`) for
`d`-dimensional PSD factorizations is **FALSE**. -/
theorem naive_nuclear_frobenius_psd_bound_false :
    ¬ (∀ (n d : ℕ) (M : Matrix (Fin n) (Fin n) ℝ),
      HasPSDFact d M → nuclearNorm M ^ 2 ≤ (d : ℝ) * frobNormSq M) := by
  intro hall
  have h := hall 4 2 counterexampleM4 counterexampleM4_hasPSDFact_two
  have hlt := counterexampleM4_refutes_naive_psd_bound.2.2.2.2.1
  norm_num at h
  linarith

/-! ## Section 4: Unconditional Exponential Classical LP Shadow Floor on `secp256k1` & `secp384k1` -/

/-- **General `Forster → nonnegRank` Transfer Theorem (`0/1` Matrices):**
Any `0/1` matrix `M` whose sign matrix `signOfZeroOne M` has spectral operator norm `≤ B` obeys
`√(|X| · |Y|) ≤ (r + 1) · B` for every `HasNonnegFact r M`. -/
theorem forster_signRank_implies_nonnegRank_floor {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {M : Matrix X Y ℝ} {B : ℝ}
    (h01 : IsZeroOneMatrix M) (hB : HasOpNormLe (signOfZeroOne M) B)
    (hN : HasNonnegFact r M) :
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) * B := by
  obtain ⟨⟨u, v, hR⟩, _⟩ := hasNonnegFact_gives_signRank_le_add_one h01 hN
  exact forster_signRank_lower_bound (isSignMatrix_signOfZeroOne h01) hB hR

/-- **General `Forster → nonnegRank` Transfer Theorem (Arbitrary Real-Valued Nonnegative Support):**
Any nonnegative matrix `M` (not restricted to `0/1` entries!) whose positive support matches a
Boolean predicate `f` with `HasOpNormLe (boolSignMatrix f) B` obeys
`signRank (boolSignMatrix f) ≤ r + 1` and `√(|X| · |Y|) ≤ (r + 1) · B` for every `HasNonnegFact r M`. -/
theorem forster_support_implies_nonnegRank_floor {X Y : Type*} [Fintype X] [Fintype Y]
    {r : ℕ} {f : X → Y → Bool} {M : Matrix X Y ℝ} {B : ℝ}
    (hsupp : ∀ x y, f x y = true ↔ 0 < M x y)
    (hB : HasOpNormLe (boolSignMatrix f) B)
    (hN : HasNonnegFact r M) :
    signRank (boolSignMatrix f) ≤ r + 1 ∧
    Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) * B := by
  obtain ⟨⟨u, v, hR⟩, hle⟩ := hasNonnegFact_support_gives_signRank_le_add_one hsupp hN
  exact ⟨hle, forster_signRank_lower_bound (isSignMatrix_boolSignMatrix f) hB hR⟩

/-- **General `b`-Bit Binary Inner-Product Forster Classical LP Shadow Floor:**
For ANY `b : ℕ` and ANY real-valued nonnegative matrix `M : Matrix (Cube b) (Cube b) ℝ` whose
positive support equals `innerProdMod2`, every `HasNonnegFact r M` satisfies
`2 ^ b ≤ (r + 1) ^ 2` and `2 ^ (b / 2) ≤ r + 1` (and when `b` is odd, `2 ^ (b / 2) ≤ r`!). -/
theorem ip_nonnegFact_forster_floor {b r : ℕ} {M : Matrix (Cube b) (Cube b) ℝ}
    (hsupp : ∀ x y, innerProdMod2 x y = true ↔ 0 < M x y)
    (hN : HasNonnegFact r M) :
    2 ^ b ≤ (r + 1) ^ 2 ∧ 2 ^ (b / 2) ≤ r + 1 ∧ (b % 2 = 1 → 2 ^ (b / 2) ≤ r) := by
  obtain ⟨⟨u, v, hR⟩, _⟩ := hasNonnegFact_support_gives_signRank_le_add_one hsupp hN
  have hsq : 2 ^ b ≤ (r + 1) ^ 2 := ip_signRank_sq_ge hR
  have hhalf : 2 ^ (b / 2) ≤ r + 1 := by
    have hpow : (2 ^ (b / 2)) ^ 2 ≤ (r + 1) ^ 2 := by
      rw [← pow_mul, mul_comm (b / 2) 2]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hsq
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hpow
  refine ⟨hsq, hhalf, fun hodd => ?_⟩
  have hlt : (2 ^ (b / 2)) ^ 2 < (r + 1) ^ 2 := by
    have hstrict : (2 ^ (b / 2)) ^ 2 < 2 ^ b := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact lt_of_lt_of_le hstrict hsq
  have hstrict_r : 2 ^ (b / 2) < r + 1 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt
  omega

/-- Exact support cardinality of `boolZeroOneMatrix (innerProdMod2 (m := b))`:
`2 * |matSupp| = 2 ^ (2 * b) - 2 ^ b`. -/
private theorem two_mul_card_matSupp_ip (b : ℕ) :
    2 * (matSupp (boolZeroOneMatrix (innerProdMod2 (m := b)))).card + 2 ^ b = 2 ^ (2 * b) := by
  classical
  have hsum_ip : (∑ x : Cube b, ∑ y : Cube b, ipMatrix b x y) = (2 : ℝ) ^ b := by
    have h1 : ∀ x : Cube b, (∑ y : Cube b, ipMatrix b x y) =
        if x = fun _ => false then (2 : ℝ) ^ b else 0 := fun x => by
      have hterm : ∀ y : Cube b, ipMatrix b x y = (walshChar x y : ℝ) := fun y => by
        simp [ipMatrix, boolSignMatrix, walshChar_eq_boolSign]
      simp_rw [hterm]
      rw [← Int.cast_sum, sum_walshChar]
      split_ifs <;> simp
    simp_rw [h1]
    simp
  have hsum_supp :
      (∑ x : Cube b, ∑ y : Cube b, ipMatrix b x y) =
      (2 : ℝ) ^ (2 * b) - 2 * ((matSupp (boolZeroOneMatrix (innerProdMod2 (m := b)))).card : ℝ) := by
    have hrew : ∀ x y : Cube b,
        ipMatrix b x y = 1 - 2 * boolZeroOneMatrix (innerProdMod2 (m := b)) x y := fun x y => by
      rw [ipMatrix, boolSignMatrix_eq_neg_signOfZeroOne]
      simp [signOfZeroOne]
    simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hcard : (Fintype.card (Cube b) : ℝ) = (2 : ℝ) ^ b := by simp [Cube]
    have hsupp_eq :
        (∑ x : Cube b, ∑ y : Cube b, boolZeroOneMatrix (innerProdMod2 (m := b)) x y) =
        ((matSupp (boolZeroOneMatrix (innerProdMod2 (m := b)))).card : ℝ) := by
      rw [← Fintype.sum_prod_type (f := fun p : Cube b × Cube b =>
        boolZeroOneMatrix (innerProdMod2 (m := b)) p.1 p.2)]
      have hterm : ∀ p : Cube b × Cube b,
          boolZeroOneMatrix (innerProdMod2 (m := b)) p.1 p.2 =
          if p ∈ matSupp (boolZeroOneMatrix (innerProdMod2 (m := b))) then (1 : ℝ) else 0 := fun p => by
        by_cases hp : p ∈ matSupp (boolZeroOneMatrix (innerProdMod2 (m := b)))
        · simp only [hp, ↓reduceIte]
          exact (mem_matSupp_iff_eq_one (isZeroOneMatrix_boolZeroOneMatrix _) p).mp hp
        · simp only [hp, ↓reduceIte]
          have hne1 : boolZeroOneMatrix (innerProdMod2 (m := b)) p.1 p.2 ≠ 1 :=
            mt (mem_matSupp_iff_eq_one (isZeroOneMatrix_boolZeroOneMatrix _) p).mpr hp
          rcases isZeroOneMatrix_boolZeroOneMatrix (innerProdMod2 (m := b)) p.1 p.2 with h0 | h1
          · exact h0
          · exact absurd h1 hne1
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      simp
    rw [hsupp_eq]
    have hcard_univ : ((Finset.univ : Finset (Cube b)).card : ℝ) = (2 : ℝ) ^ b := by
      simp [Cube]
    rw [hcard_univ]
    have hpow : (2 : ℝ) ^ b * (2 : ℝ) ^ b = (2 : ℝ) ^ (2 * b) := by
      rw [← pow_add, two_mul]
    linarith
  have hreal : 2 * ((matSupp (boolZeroOneMatrix (innerProdMod2 (m := b)))).card : ℝ) + (2 : ℝ) ^ b =
      (2 : ℝ) ^ (2 * b) := by linarith
  exact_mod_cast hreal

/-- **Sharp Spectral 1-Rectangle Classical LP Shadow Floor on `IP_b` (`2 ^ (b - 1) ≤ r`):**
Combining Section 2's Lindsey 1-rectangle bound with `ipMatrix_hasOpNormLe`, ANY real-valued
nonnegative matrix `M` whose positive support equals `innerProdMod2` (`1 ≤ b`) requires
`2 ^ (b - 1) ≤ r` (nearly squaring Forster's `2 ^ (b / 2)` bound for classical LP shadows!). -/
theorem ip_nonnegFact_spectral_rect_floor {b r : ℕ} (hb : 1 ≤ b)
    {M : Matrix (Cube b) (Cube b) ℝ}
    (hsupp : ∀ x y, innerProdMod2 x y = true ↔ 0 < M x y)
    (hN : HasNonnegFact r M) :
    2 ^ (b - 1) ≤ r := by
  classical
  have hArea : ∀ (I J : Finset (Cube b)), IsMonoOneRect M I J → I.card * J.card ≤ 2 ^ b := by
    intro I J hIJ
    have hsum : (∑ x ∈ I, ∑ y ∈ J, ipMatrix b x y) = -((I.card : ℝ) * (J.card : ℝ)) := by
      have hterm : ∀ x ∈ I, ∀ y ∈ J, ipMatrix b x y = -1 := by
        intro x hx y hy
        have ht : innerProdMod2 x y = true := (hsupp x y).mpr (hIJ x hx y hy)
        simp [ipMatrix, boolSignMatrix, boolSign, ht]
      calc (∑ x ∈ I, ∑ y ∈ J, ipMatrix b x y)
          = ∑ x ∈ I, ∑ _y ∈ J, (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
        _ = -((I.card : ℝ) * (J.card : ℝ)) := by simp
    have hdisc := rect_sum_abs_le_of_hasOpNormLe (ipMatrix_hasOpNormLe b) I J
    rw [hsum, abs_neg, abs_of_nonneg (by positivity)] at hdisc
    have hreal : (I.card : ℝ) * (J.card : ℝ) ≤ (2 : ℝ) ^ b := by
      by_cases h0 : (I.card : ℝ) * (J.card : ℝ) = 0
      · rw [h0]; positivity
      · have hpos : (0 : ℝ) < (I.card : ℝ) * (J.card : ℝ) :=
          lt_of_le_of_ne (by positivity) (Ne.symm h0)
        have hsq : ((I.card : ℝ) * (J.card : ℝ)) ^ 2 ≤
            (Real.sqrt ((2 : ℝ) ^ b) * Real.sqrt ((I.card : ℝ) * (J.card : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hpos.le hdisc 2
        rw [mul_pow (Real.sqrt ((2 : ℝ) ^ b)), Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ b),
          Real.sq_sqrt hpos.le, sq ((I.card : ℝ) * (J.card : ℝ))] at hsq
        exact le_of_mul_le_mul_right hsq hpos
    exact_mod_cast hreal
  have hrect := rect_area_bound_le_nonnegFact hArea hN
  have hsupp_eq : matSupp M = matSupp (boolZeroOneMatrix (innerProdMod2 (m := b))) := by
    ext ⟨x, y⟩
    rw [mem_matSupp_iff, mem_matSupp_iff_eq_one (isZeroOneMatrix_boolZeroOneMatrix _), ← hsupp x y]
    unfold boolZeroOneMatrix
    cases h : innerProdMod2 x y <;> simp [h]
  rw [hsupp_eq] at hrect
  have hcard := two_mul_card_matSupp_ip b
  have hmul : 2 ^ (2 * b) ≤ (2 * r + 1) * 2 ^ b := by
    have h2rect : 2 * (matSupp (boolZeroOneMatrix (innerProdMod2 (m := b)))).card ≤ 2 * (r * 2 ^ b) :=
      Nat.mul_le_mul_left 2 hrect
    have hrew : (2 * r + 1) * 2 ^ b = 2 * (r * 2 ^ b) + 2 ^ b := by ring
    omega
  have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [← pow_add, two_mul]
  rw [h2b] at hmul
  have hle : 2 ^ b ≤ 2 * r + 1 := Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hpow_split : 2 ^ b = 2 * 2 ^ (b - 1) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Subadditivity of real matrix rank: `(A + B).rank ≤ A.rank + B.rank`. -/
private theorem matrix_rank_add_le {X Y : Type*} [Fintype Y] (A B : Matrix X Y ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    have hadd : (A + B).mulVecLin v = A.mulVecLin v + B.mulVecLin v := by simp
    rw [hadd]
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have : Module.Finite ℝ (LinearMap.range A.mulVecLin) := Module.Finite.range A.mulVecLin
  have : Module.Finite ℝ (LinearMap.range B.mulVecLin) := Module.Finite.range B.mulVecLin
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- **Quantum PSD Shadow Floor on the `0/1` Binary Inner-Product Matrix (`IP_b`):**
Because `ipMatrix b` has full real rank `2^b` and `ipMatrix b = J - 2 • M`, the `0/1` indicator
matrix `M = boolZeroOneMatrix (innerProdMod2 (m := b))` has `2 ^ b - 1 ≤ M.rank` and hence
`2 ^ b - 1 ≤ d * (d + 1) / 2` for every quantum PSD factorization `HasPSDFact d M`. -/
theorem ip_psdFact_rank_floor {b d : ℕ}
    (hP : HasPSDFact d (boolZeroOneMatrix (innerProdMod2 (m := b)))) :
    2 ^ b - 1 ≤ (boolZeroOneMatrix (innerProdMod2 (m := b))).rank ∧
    2 ^ b - 1 ≤ d * (d + 1) / 2 := by
  classical
  let H := ipMatrix b
  let M := boolZeroOneMatrix (innerProdMod2 (m := b))
  have hH_orth : H * Hᵀ = Matrix.diagonal (fun _ : Cube b => (2 : ℝ) ^ b) := by
    ext x y
    rw [Matrix.mul_apply]
    have hterm : ∀ z : Cube b, H x z * Hᵀ z y = ((walshChar x z * walshChar y z : ℤ) : ℝ) := fun z => by
      simp [H, ipMatrix, boolSignMatrix, Matrix.transpose_apply, ← walshChar_eq_boolSign]
    simp_rw [hterm]
    rw [← Int.cast_sum, walshChar_orthogonality x y]
    split_ifs with hxy <;> simp [hxy]
  have hdet_mul : (H * Hᵀ).det ≠ 0 := by
    rw [hH_orth, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero b (by norm_num)
  have hdet : H.det ≠ 0 := fun h0 => hdet_mul (by rw [Matrix.det_mul, h0, zero_mul])
  have hrankH : H.rank = 2 ^ b := by
    simpa [Cube] using Matrix.rank_of_det_ne_zero hdet
  let J : Matrix (Cube b) (Cube b) ℝ := Matrix.vecMulVec (fun _ => (1 : ℝ)) (fun _ => 1)
  have hJrank : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hdecomp : H = J + ((-2 : ℝ) • M) := by
    ext x y
    simp only [H, J, M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, mul_one, ipMatrix, boolSignMatrix_eq_neg_signOfZeroOne,
      Matrix.neg_apply, signOfZeroOne, Matrix.sub_apply, Matrix.of_apply]
    ring
  have hsmul : ((-2 : ℝ) • M).rank ≤ M.rank := by
    have hfac : (-2 : ℝ) • M = Matrix.diagonal (fun _ : Cube b => (-2 : ℝ)) * M := by
      ext x y; simp [Matrix.diagonal_mul]
    rw [hfac]
    exact Matrix.rank_mul_le_right _ M
  have hrankM : 2 ^ b - 1 ≤ M.rank := by
    have hadd := matrix_rank_add_le J ((-2 : ℝ) • M)
    rw [← hdecomp, hrankH] at hadd
    omega
  exact ⟨hrankM, hrankM.trans (hasPSDFact_implies_rank_le_tri hP)⟩

/-! ### Concrete Bitcoin `secp256k1` Classical LP & Quantum PSD Shadow Floors -/

/-- The `2^255 × 2^255` `0/1` indicator matrix of Bitcoin's split-key `secp256k1` inner product
on `(x • G, y • G)` (`ShortKeys × ShortKeys`). -/
noncomputable def secpSplitInnerProdZeroOne : Matrix ShortKeys ShortKeys ℝ :=
  boolZeroOneMatrix secpSplitInnerProd

/-- The `2^255 × 2^255` `0/1` indicator matrix of `CommunicationFloor.splitKeyInnerProd`
on `(x • G, r)` (`ShortKeys × Cube 255`). -/
noncomputable def secpSplitKeyInnerProdZeroOne : Matrix ShortKeys (Cube 255) ℝ :=
  boolZeroOneMatrix splitKeyInnerProd

/-- **Bitcoin `secp256k1` Unconditional Classical LP Shadow-Dimension Floor (`≥ 2^127` Forster,
`≥ 2^254` Spectral 1-Rectangle):**
For ANY real-valued nonnegative matrix `M : Matrix ShortKeys ShortKeys ℝ` whose positive support
matches Bitcoin's split-key `secp256k1` inner product `secpSplitInnerProd` (in particular
`M = secpSplitInnerProdZeroOne`), EVERY nonnegative LP extended formulation `HasNonnegFact r M`
requires `2 ^ 127 ≤ r` (via `ForsterSignRankFloor.secp256k1_split_innerProd_signRank_ge_2pow127`)
AND `2 ^ 254 ≤ r` (via Section 2's spectral 1-rectangle theorem)! -/
theorem secp256k1_lp_shadow_dimension_ge_2_pow_127 {r : ℕ}
    {M : Matrix ShortKeys ShortKeys ℝ}
    (hsupp : ∀ P Q, secpSplitInnerProd P Q = true ↔ 0 < M P Q)
    (hN : HasNonnegFact r M) :
    2 ^ 127 ≤ r ∧ 2 ^ 254 ≤ r := by
  -- 1. Direct Forster sign-rank transfer (`2^127 < signRank ≤ r + 1 ⇒ 2^127 ≤ r`)
  obtain ⟨⟨u, v, hR⟩, _⟩ := hasNonnegFact_support_gives_signRank_le_add_one hsupp hN
  have hgt127 : 2 ^ 127 < r + 1 :=
    secp256k1_split_innerProd_signRank_ge_2pow127.2 (r + 1) u v hR
  -- 2. Spectral 1-rectangle floor (`2^254 ≤ r`) via `shortKeyEquiv`
  have hN' : HasNonnegFact r (M.submatrix shortKeyEquiv shortKeyEquiv) :=
    (hasNonnegFact_submatrix_equiv shortKeyEquiv shortKeyEquiv).mpr hN
  have hsupp' : ∀ x y : Cube 255,
      innerProdMod2 x y = true ↔ 0 < (M.submatrix shortKeyEquiv shortKeyEquiv) x y := fun x y => by
    rw [Matrix.submatrix_apply, ← hsupp, secpSplitInnerProd_shortKeyEquiv]
  have h254 : 2 ^ 254 ≤ r :=
    ip_nonnegFact_spectral_rect_floor (b := 255) (by decide) hsupp' hN'
  exact ⟨by omega, h254⟩

/-- **Headline Bitcoin `secp256k1` `≥ 2^126` Classical LP Shadow-Dimension Floor:**
Bundles `2 ^ 126 ≤ r` (and sharp `2 ^ 127 ≤ r`, `2 ^ 254 ≤ r`) for every nonnegative factorization
of `secpSplitInnerProdZeroOne`, plus `2 ^ 126 ≤ nonnegRank secpSplitInnerProdZeroOne` and
`2 ^ 127 ≤ nonnegRank secpSplitInnerProdZeroOne`. -/
theorem secp256k1_lp_shadow_dimension_ge_2_pow_126 :
    (∀ r : ℕ, HasNonnegFact r secpSplitInnerProdZeroOne →
      2 ^ 126 ≤ r ∧ 2 ^ 127 ≤ r ∧ 2 ^ 254 ≤ r) ∧
    2 ^ 126 ≤ nonnegRank secpSplitInnerProdZeroOne ∧
    2 ^ 127 ≤ nonnegRank secpSplitInnerProdZeroOne ∧
    2 ^ 254 ≤ nonnegRank secpSplitInnerProdZeroOne := by
  have hsupp : ∀ P Q, secpSplitInnerProd P Q = true ↔ 0 < secpSplitInnerProdZeroOne P Q := by
    intro P Q
    unfold secpSplitInnerProdZeroOne boolZeroOneMatrix
    cases h : secpSplitInnerProd P Q <;> simp [h]
  have hall : ∀ r : ℕ, HasNonnegFact r secpSplitInnerProdZeroOne →
      2 ^ 126 ≤ r ∧ 2 ^ 127 ≤ r ∧ 2 ^ 254 ≤ r := by
    intro r hN
    have ⟨h127, h254⟩ := secp256k1_lp_shadow_dimension_ge_2_pow_127 hsupp hN
    exact ⟨le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 126 ≤ 127)) h127,
      h127, h254⟩
  have hnn : ∀ P Q, 0 ≤ secpSplitInnerProdZeroOne P Q := fun P Q => by
    unfold secpSplitInnerProdZeroOne
    rcases isZeroOneMatrix_boolZeroOneMatrix secpSplitInnerProd P Q with h0 | h1 <;> linarith
  have hmin := hall _ (nonnegRank_exists_fact hnn)
  exact ⟨hall, hmin.1, hmin.2.1, hmin.2.2⟩

/-- Matching `secp256k1` classical LP shadow-dimension floor on `CommunicationFloor.splitKeyInnerProd`
`(x • G, r)`: every nonnegative factorization of support `splitKeyInnerProd` requires
`2 ^ 127 ≤ r` and `2 ^ 254 ≤ r`. -/
theorem secp256k1_splitKey_lp_shadow_dimension_ge_2_pow_127 {r : ℕ}
    {M : Matrix ShortKeys (Cube 255) ℝ}
    (hsupp : ∀ P y, splitKeyInnerProd P y = true ↔ 0 < M P y)
    (hN : HasNonnegFact r M) :
    2 ^ 127 ≤ r ∧ 2 ^ 254 ≤ r := by
  obtain ⟨_, hle⟩ := hasNonnegFact_support_gives_signRank_le_add_one hsupp hN
  have hgt127 : 2 ^ 127 < r + 1 :=
    lt_of_lt_of_le secp256k1_splitKeyInnerProd_signRank_ge_2pow127 hle
  have hN' : HasNonnegFact r (M.submatrix shortKeyEquiv (Equiv.refl _)) :=
    (hasNonnegFact_submatrix_equiv shortKeyEquiv (Equiv.refl _)).mpr hN
  have hsupp' : ∀ x y : Cube 255,
      innerProdMod2 x y = true ↔ 0 < (M.submatrix shortKeyEquiv (Equiv.refl _)) x y := fun x y => by
    rw [Matrix.submatrix_apply, Equiv.refl_apply, ← hsupp, splitKeyInnerProd_shortKeyEquiv]
  exact ⟨by omega, ip_nonnegFact_spectral_rect_floor (b := 255) (by decide) hsupp' hN'⟩

/-- **Bitcoin `secp256k1` Quantum PSD Shadow Floor on `secpSplitInnerProdZeroOne` (`2^127 < d`):**
Even quantum interference PSD shadows of the `0/1` matrix `secpSplitInnerProdZeroOne` require
`2 ^ 127 < d` (in contrast to `udisjSlack 255`, which collapses to `d ≤ 256`!). -/
theorem secp256k1_psd_shadow_dimension_ge_2_pow_127 {d : ℕ}
    (hP : HasPSDFact d secpSplitInnerProdZeroOne) :
    2 ^ 127 < d := by
  have hsub : secpSplitInnerProdZeroOne.submatrix shortKeyEquiv shortKeyEquiv =
      boolZeroOneMatrix (innerProdMod2 (m := 255)) := by
    ext x y
    simp [secpSplitInnerProdZeroOne, boolZeroOneMatrix, secpSplitInnerProd_shortKeyEquiv]
  have hP' : HasPSDFact d (boolZeroOneMatrix (innerProdMod2 (m := 255))) := by
    rw [← hsub]
    exact (hasPSDFact_submatrix_equiv shortKeyEquiv shortKeyEquiv).mpr hP
  have htri := (ip_psdFact_rank_floor hP').2
  by_contra hle
  push Not at hle
  have hmul : d * (d + 1) ≤ 2 ^ 127 * (2 ^ 127 + 1) :=
    Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
  have hdiv : d * (d + 1) / 2 ≤ 2 ^ 127 * (2 ^ 127 + 1) / 2 := Nat.div_le_div_right hmul
  have hsmall : 2 ^ 127 * (2 ^ 127 + 1) / 2 < 2 ^ 255 - 1 := by
    have h1 : 2 ^ 127 * (2 ^ 127 + 1) = 2 ^ 254 + 2 ^ 127 := by
      rw [mul_add, ← pow_add, mul_one]
    have h2 : 2 ^ 255 = 2 * 2 ^ 254 := by rw [pow_succ, mul_comm]
    have h3 : 2 ^ 127 < 2 ^ 254 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 127 < 254)
    have h4 : 2 ^ 254 + 2 ^ 127 < 2 * (2 ^ 255 - 1) := by omega
    omega
  omega

/-! ### `secp384k1` (`+64`-Bit Forster Shadow & `+128`-Bit Spectral Rectangle) Upgrade -/

/-- The `2^b` short scalar subset `{k : ZMod N // k.val < 2^b}` for any modulus `N` with `2^b < N`. -/
abbrev ShortScalars (N b : ℕ) := {k : ZMod N // k.val < 2 ^ b}

/-- Canonical bijection `Cube b ≃ ShortScalars N b` whenever `2 ^ b < N`. -/
def shortScalarEquiv {N b : ℕ} (hN : 2 ^ b < N) : Cube b ≃ ShortScalars N b where
  toFun x := ⟨(decodeNat x : ZMod N), by
    have hlt : decodeNat x < 2 ^ b := NaturalProofs.decodeNat_lt_two_pow x
    have hNpos : 0 < N := lt_trans (by positivity) hN
    have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt.trans hN)]
    exact hlt⟩
  invFun k := encodeNat b k.val.val
  left_inv x := by
    have hlt : decodeNat x < 2 ^ b := NaturalProofs.decodeNat_lt_two_pow x
    have hNpos : 0 < N := lt_trans (by positivity) hN
    have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt.trans hN), encodeNat_decodeNat]
  right_inv k := by
    apply Subtype.ext
    dsimp only
    have hNpos : 0 < N := lt_trans (by positivity) hN
    have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
    rw [decodeNat_encodeNat b k.val.val k.property]
    exact ZMod.natCast_zmod_val k.val

/-- Split-key 383-bit binary inner product on `ShortScalars c.n 383 × ShortScalars c.n 383`
for any 384-bit curve parameter bundle `c : J0CurveParams`. -/
def secp384k1SplitInnerProd (c : J0CurveParams) (x y : ShortScalars c.n 383) : Bool :=
  innerProdMod2 (encodeNat 383 x.val.val) (encodeNat 383 y.val.val)

/-- The `2^383 × 2^383` sign matrix of `secp384k1SplitInnerProd c`. -/
def secp384k1SplitInnerProdMatrix (c : J0CurveParams) :
    Matrix (ShortScalars c.n 383) (ShortScalars c.n 383) ℝ :=
  boolSignMatrix (secp384k1SplitInnerProd c)

/-- The `2^383 × 2^383` `0/1` indicator matrix of `secp384k1SplitInnerProd c`. -/
def secp384k1SplitInnerProdZeroOne (c : J0CurveParams) :
    Matrix (ShortScalars c.n 383) (ShortScalars c.n 383) ℝ :=
  boolZeroOneMatrix (secp384k1SplitInnerProd c)

private theorem secp384k1SplitInnerProd_equiv {c : J0CurveParams} (hN : 2 ^ 383 < c.n)
    (x y : Cube 383) :
    secp384k1SplitInnerProd c (shortScalarEquiv hN x) (shortScalarEquiv hN y) =
      innerProdMod2 x y := by
  unfold secp384k1SplitInnerProd
  exact congrArg₂ innerProdMod2
    ((shortScalarEquiv hN).left_inv x) ((shortScalarEquiv hN).left_inv y)

/-- **Unconditional `secp384k1` Classical LP Shadow-Dimension Floor (`≥ 2^191` Forster,
`≥ 2^382` Spectral 1-Rectangle) across All Five Audited 384-Bit Candidates:**
For EVERY `c384 ∈ allSecp384k1Candidates` and EVERY nonnegative matrix `M` whose positive support
matches `secp384k1SplitInnerProd c384`, every `HasNonnegFact r M` requires `2 ^ 191 ≤ r` and
`2 ^ 382 ≤ r` (plus `2 ^ 191 < signRank (secp384k1SplitInnerProdMatrix c384)`). -/
theorem secp384k1_lp_shadow_dimension_ge_2_pow_191
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates)
    {r : ℕ} {M : Matrix (ShortScalars c384.n 383) (ShortScalars c384.n 383) ℝ}
    (hsupp : ∀ x y, secp384k1SplitInnerProd c384 x y = true ↔ 0 < M x y)
    (hN : HasNonnegFact r M) :
    2 ^ 191 ≤ r ∧ 2 ^ 382 ≤ r := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  have hN' : HasNonnegFact r (M.submatrix e e) := (hasNonnegFact_submatrix_equiv e e).mpr hN
  have hsupp' : ∀ x y : Cube 383, innerProdMod2 x y = true ↔ 0 < (M.submatrix e e) x y := fun x y => by
    rw [Matrix.submatrix_apply, ← hsupp, secp384k1SplitInnerProd_equiv h383]
  have hforster := (ip_nonnegFact_forster_floor hsupp' hN').2.2 (by decide : 383 % 2 = 1)
  have hspec := ip_nonnegFact_spectral_rect_floor (b := 383) (by decide) hsupp' hN'
  exact ⟨hforster, hspec⟩

/-- **Headline `secp384k1` `≥ 2^190` Classical LP Shadow-Dimension Floor (All Five Candidates):**
For EVERY `c384 ∈ allSecp384k1Candidates`:
1. `2 ^ 191 < signRank (secp384k1SplitInnerProdMatrix c384)`,
2. Every `HasNonnegFact r (secp384k1SplitInnerProdZeroOne c384)` obeys
   `2 ^ 190 ≤ r ∧ 2 ^ 191 ≤ r ∧ 2 ^ 382 ≤ r`,
3. `2 ^ 190 ≤ nonnegRank (secp384k1SplitInnerProdZeroOne c384)` (and sharp `2 ^ 191 ≤`, `2 ^ 382 ≤`). -/
theorem secp384k1_lp_shadow_dimension_ge_2_pow_190
    (c384 : J0CurveParams) (hc : c384 ∈ allSecp384k1Candidates) :
    2 ^ 191 < signRank (secp384k1SplitInnerProdMatrix c384) ∧
    (∀ r : ℕ, HasNonnegFact r (secp384k1SplitInnerProdZeroOne c384) →
      2 ^ 190 ≤ r ∧ 2 ^ 191 ≤ r ∧ 2 ^ 382 ≤ r) ∧
    2 ^ 190 ≤ nonnegRank (secp384k1SplitInnerProdZeroOne c384) ∧
    2 ^ 191 ≤ nonnegRank (secp384k1SplitInnerProdZeroOne c384) ∧
    2 ^ 382 ≤ nonnegRank (secp384k1SplitInnerProdZeroOne c384) := by
  have h383 : 2 ^ 383 < c384.n := all_secp384k1_n_gt_2pow383 c384 hc
  let e := shortScalarEquiv h383
  let _ : Fintype (ShortScalars c384.n 383) := Fintype.ofEquiv (Cube 383) e
  have hsub_sign : (secp384k1SplitInnerProdMatrix c384).submatrix e e = ipMatrix 383 := by
    ext x y
    simp [e, secp384k1SplitInnerProdMatrix, ipMatrix, boolSignMatrix,
      secp384k1SplitInnerProd_equiv h383]
  have hsr : 2 ^ 191 < signRank (secp384k1SplitInnerProdMatrix c384) := by
    have heq : signRank (secp384k1SplitInnerProdMatrix c384) = signRank (ipMatrix 383) := by
      rw [← hsub_sign, signRank_submatrix_equiv]
    rw [heq]
    obtain ⟨u, v, hR⟩ := signRank_exists_realization (ipMatrix_isSignMatrix 383)
    have hsq : 2 ^ 383 ≤ (signRank (ipMatrix 383)) ^ 2 := ip_signRank_sq_ge hR
    have hlt : (2 ^ 191) ^ 2 < (signRank (ipMatrix 383)) ^ 2 := by
      have h382 : (2 ^ 191) ^ 2 < 2 ^ 383 := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 191 * 2 < 383)
      exact lt_of_lt_of_le h382 hsq
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hlt
  have hsupp : ∀ x y, secp384k1SplitInnerProd c384 x y = true ↔
      0 < secp384k1SplitInnerProdZeroOne c384 x y := by
    intro x y
    unfold secp384k1SplitInnerProdZeroOne boolZeroOneMatrix
    cases h : secp384k1SplitInnerProd c384 x y <;> simp [h]
  have hall : ∀ r : ℕ, HasNonnegFact r (secp384k1SplitInnerProdZeroOne c384) →
      2 ^ 190 ≤ r ∧ 2 ^ 191 ≤ r ∧ 2 ^ 382 ≤ r := by
    intro r hN
    have ⟨h191, h382⟩ := secp384k1_lp_shadow_dimension_ge_2_pow_191 c384 hc hsupp hN
    exact ⟨le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 190 ≤ 191)) h191,
      h191, h382⟩
  have hnn : ∀ x y, 0 ≤ secp384k1SplitInnerProdZeroOne c384 x y := fun x y => by
    unfold secp384k1SplitInnerProdZeroOne
    rcases isZeroOneMatrix_boolZeroOneMatrix (secp384k1SplitInnerProd c384) x y with h0 | h1 <;>
      linarith
  have hmin := hall _ (nonnegRank_exists_fact hnn)
  exact ⟨hsr, hall, hmin.1, hmin.2.1, hmin.2.2⟩

/-- **Curve-Point `secp384k1` LP Shadow-Dimension Floor for Any `PrimeOrderJ0Curve`:**
Wires directly into `PrimeOrderJ0Curve.curve_bijective_zmod`: for ANY prime-order `j = 0` curve
`C` with `2 ^ 383 < C.params.n` and generator `G` (`G ≠ 0`, `C.params.n • G = 0`), every
nonnegative shadow factorization on the `2^383 × 2^383` short-key curve-point inner product
requires `2 ^ 191 ≤ r` and `2 ^ 382 ≤ r`. -/
theorem secp384k1_curve_points_lp_shadow_dimension_ge_2_pow_191
    (C : PrimeOrderJ0Curve) [Fact C.params.p.Prime]
    [Fintype C.params.curve.toAffine.Point]
    (h383 : 2 ^ 383 < C.params.n)
    (G : C.params.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : C.params.n • G = 0)
    (r : ℕ)
    (M : Matrix {P : C.params.curve.toAffine.Point //
        ((Equiv.ofBijective _ (C.curve_bijective_zmod G hG_ne hG_ord)).symm P).val < 2 ^ 383}
      {P : C.params.curve.toAffine.Point //
        ((Equiv.ofBijective _ (C.curve_bijective_zmod G hG_ne hG_ord)).symm P).val < 2 ^ 383} ℝ)
    (hsupp : ∀ P Q,
      innerProdMod2
        (encodeNat 383 ((Equiv.ofBijective _ (C.curve_bijective_zmod G hG_ne hG_ord)).symm P.1).val)
        (encodeNat 383 ((Equiv.ofBijective _ (C.curve_bijective_zmod G hG_ne hG_ord)).symm Q.1).val) =
          true ↔ 0 < M P Q)
    (hN : HasNonnegFact r M) :
    2 ^ 191 ≤ r ∧ 2 ^ 382 ≤ r := by
  let eCurve := Equiv.ofBijective _ (C.curve_bijective_zmod G hG_ne hG_ord)
  let ePt : ShortScalars C.params.n 383 ≃
      {P : C.params.curve.toAffine.Point // (eCurve.symm P).val < 2 ^ 383} :=
    { toFun := fun k => ⟨eCurve k.1, by simpa [eCurve] using k.2⟩
      invFun := fun P => ⟨eCurve.symm P.1, P.2⟩
      left_inv := fun k => Subtype.ext (eCurve.symm_apply_apply k.1)
      right_inv := fun P => Subtype.ext (eCurve.apply_symm_apply P.1) }
  let eAll := (shortScalarEquiv h383).trans ePt
  have hN' : HasNonnegFact r (M.submatrix eAll eAll) :=
    (hasNonnegFact_submatrix_equiv eAll eAll).mpr hN
  have hsupp' : ∀ x y : Cube 383, innerProdMod2 x y = true ↔ 0 < (M.submatrix eAll eAll) x y := by
    intro x y
    rw [Matrix.submatrix_apply, ← hsupp]
    have hinv : ∀ z : Cube 383,
        encodeNat 383 (eCurve.symm (eAll z).1).val = z := fun z => by
      have h1 : eCurve.symm (eAll z).1 = (shortScalarEquiv h383 z).1 := by
        simp [eAll, ePt]
      rw [h1]
      exact (shortScalarEquiv h383).left_inv z
    rw [hinv x, hinv y]
  exact ⟨(ip_nonnegFact_forster_floor hsupp' hN').2.2 (by decide : 383 % 2 = 1),
    ip_nonnegFact_spectral_rect_floor (b := 383) (by decide) hsupp' hN'⟩

/-- **Exact `+64`-Bit Forster / `+128`-Bit Spectral Classical Shadow-Dimension Upgrade
(`secp256k1 → secp384k1`):**
Certifies side-by-side:
1. Exact exponent jump identities: `2 ^ 64 * 2 ^ 126 = 2 ^ 190`, `2 ^ 64 * 2 ^ 127 = 2 ^ 191`,
   `2 ^ 128 * 2 ^ 254 = 2 ^ 382`, and `√(2^383) = 2^64 * √(2^255)`,
2. Bitcoin's 256-bit `secp256k1` floors: `2 ^ 127 < signRank`, `2 ^ 127 ≤ nonnegRank`,
   `2 ^ 254 ≤ nonnegRank`,
3. Every 384-bit candidate `c384 ∈ allSecp384k1Candidates` achieves the full `+64`-bit
   Forster-shadow upgrade (`2 ^ 64 * 2 ^ 127 < signRank`, `2 ^ 64 * 2 ^ 127 ≤ nonnegRank`) and
   `+128`-bit spectral-rectangle upgrade (`2 ^ 128 * 2 ^ 254 ≤ nonnegRank`). -/
theorem secp256k1_vs_secp384k1_shadow_dimension_jump :
    (2 ^ 64 * 2 ^ 126 = 2 ^ 190 ∧
     2 ^ 64 * 2 ^ 127 = 2 ^ 191 ∧
     2 ^ 128 * 2 ^ 254 = 2 ^ 382 ∧
     Real.sqrt ((2 : ℝ) ^ 383) = (2 : ℝ) ^ 64 * Real.sqrt ((2 : ℝ) ^ 255)) ∧
    (2 ^ 127 < signRank secpSplitInnerProdMatrix ∧
     2 ^ 127 ≤ nonnegRank secpSplitInnerProdZeroOne ∧
     2 ^ 254 ≤ nonnegRank secpSplitInnerProdZeroOne) ∧
    (∀ c384 ∈ allSecp384k1Candidates,
      2 ^ 64 * 2 ^ 127 < signRank (secp384k1SplitInnerProdMatrix c384) ∧
      2 ^ 64 * 2 ^ 127 ≤ nonnegRank (secp384k1SplitInnerProdZeroOne c384) ∧
      2 ^ 128 * 2 ^ 254 ≤ nonnegRank (secp384k1SplitInnerProdZeroOne c384)) := by
  have h190 : 2 ^ 64 * 2 ^ 126 = 2 ^ 190 := by rw [← pow_add]
  have h191 : 2 ^ 64 * 2 ^ 127 = 2 ^ 191 := by rw [← pow_add]
  have h382 : 2 ^ 128 * 2 ^ 254 = 2 ^ 382 := by rw [← pow_add]
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 383) = (2 : ℝ) ^ 64 * Real.sqrt ((2 : ℝ) ^ 255) := by
    have hpow : (2 : ℝ) ^ 383 = ((2 : ℝ) ^ 64) ^ 2 * (2 : ℝ) ^ 255 := by
      rw [← pow_mul, ← pow_add]
    rw [hpow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  refine ⟨⟨h190, h191, h382, hsqrt⟩,
    ⟨secp256k1_split_innerProd_signRank_ge_2pow127.1,
     secp256k1_lp_shadow_dimension_ge_2_pow_126.2.2.1,
     secp256k1_lp_shadow_dimension_ge_2_pow_126.2.2.2⟩, ?_⟩
  intro c384 hc
  have h384 := secp384k1_lp_shadow_dimension_ge_2_pow_190 c384 hc
  rw [h191, h382]
  exact ⟨h384.1, h384.2.2.2.1, h384.2.2.2.2⟩

end RhoFloor.ShadowDimensionFloor
