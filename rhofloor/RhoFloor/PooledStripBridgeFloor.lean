module

public import RhoFloor.DualLimbBridgeFloor

/-!
# Wave 25C: Pooled Same-Strip Difference Cancellation — Shattering Smuggler #1's `k = 128` Wall to `B = 2^{160}` (and `B · K ≤ 2^{251}`)

Wave 21 (`RhoFloor.LSBStripAlgebraBridgeFloor`) proved the exact **`k = 128` single-strip wall**:
once a circuit splits Bitcoin's `secp256k1` into `B ≥ 2^{128}` balanced pasta strips (`M_j ≤ 2^{128}`),
single-strip Lange–Winterhof on any individual strip has ratio `M_j (M_j - 1) / (2 (n - 1)) < 1`
and collapses to `D = 0`.

This module promotes **Sketch 17 Experiment 1** (`sketches/17-three-bounty-eraser-workbench.md`,
`sketches/three-bounty-workbench-results.md`) into a zero-`sorry` Lean 4 formalization shattering
that `B = √n` (`k = 128`) wall by **`2^{32}×` to `B = 2^{160}`** — and all the way to **`B · K ≤ 2^{251}`**
on Bitcoin's `secp256k1` (and **`B = 2^{256}`** across all five 384-bit `secp384k1` candidates) —
while passing **Paul's `n = p` and smooth `#E = 6` Loophole Tests** and establishing exact sharpness
boundaries!

## Four-Section Architecture

1. **Section 1 — Exact Cauchy–Schwarz Pooled Same-Strip Pair Counting & `(K, δ)` Shift Pigeonhole:**
   * `finset_cauchy_schwarz_sq` & `pooled_ordered_pairs_ge`: for ANY finite set `S` and ANY
     unrestricted router `router : α → Fin B` (zero restriction on Boolean depth or bit dependencies),
     `S.card * (S.card - B) ≤ B * ∑ j : Fin B, M_j * (M_j - 1)` and
     `S.card * (S.card - B) ≤ 2 * B * (pooledSameStripPairs S router).card`.
   * `exists_class_shift_with_many_pooled_pairs` & `exists_class_goodShift_with_many_pooled_pairs`:
     pooling unordered same-strip pairs `1 ≤ m₁ < m₂ ≤ n - 1` across ALL `B` strips simultaneously
     and pigeonholing over `(k, δ) ∈ Fin K × Finset.Icc 1 (n - 2)` produces ONE formula class `k₀`
     and ONE shift `δ₀` (`δ₀ ≠ p`, zero `mod n` wrap-around since `m₁ + δ₀ < n`) with
     `n - 1 - B ≤ 2 * K * B * W_{k₀, δ₀}.card` (when `n < p`) and
     `n - 1 - 3 * B ≤ 2 * K * B * W_{k₀, δ₀}.card` (for all `n < 2 * p`, covering `roasbeefLeanCert384k1`!).

2. **Section 2 — General Prime-Order `j = 0` Pooled Difference Cancellation & Affine-Offset Circuits:**
   * Proves `j0_sameSheet_crossShiftPoly_not_isZeroOnCurve` and `j0_sameSheet_shift_diff_card_le`
     for ANY non-anomalous (`n ≠ p`) prime-order `j = 0` curve `y² = x³ + b` (`p ≥ 5`, `b ≠ 0`,
     `n` prime `> 3`), wiring directly into `DualLimbBridgeFloor.j0_cross_shift_pair_card_le`
     (`≤ 12 * D + 2`) with zero duplication of Weierstrass Bézout algebra.
   * Formalizes `PooledOffsetStripCircuit p K B`, `PooledOffsetStripExprCircuit p K B`, and the
     class-scaled affine generalization `PooledAffineStripCircuit p K B`, proving
     `j0_pooled_offset_strip_deg_floor`, `j0_pooled_offset_expr_depth_floor`, and
     `j0_pooled_affine_strip_deg_floor`:
     * Always (`n < 2 * p`): `n - 1 - 3 * B ≤ 2 * K * B * (12 * D + 2)`;
     * When `n < p`: `n - 1 - B ≤ 2 * K * B * (12 * D + 2)`!
   * Also proves `same_strip_triple_ratio_cancels_affine` explaining why arbitrary per-strip scaling
     `a_j` cancels on same-strip triples (`∑ C(M_j, 3) / n² ≈ n / B²`, re-hitting `√n`).

3. **Section 3 — Concrete Bitcoin `secp256k1` & All-Five `secp384k1` Milestones (`2^{32}×` Past `k = 128`!):**
   * General `secp256k1` regime (`secp256k1_pooled_offset_strip_regime`): for EVERY `1 ≤ K, 1 ≤ B`
     with `B ≤ 2^{254}` and `K * B ≤ 2^{251}`, `2^{255} < 24 * K * B * D`, `2^{255} / (24 * K * B) ≤ D`,
     `1 ≤ D`, and for `B ≤ 2^{logB}, K ≤ 2^{logK}, logB + logK ≤ 250`,
     `2 ^ (250 - logB - logK) < D` and `251 - logB - logK ≤ maxDepth`!
   * Concrete Bitcoin `secp256k1` milestones (`secp256k1_pooled_offset_strip_milestones`):
     * `B = 2^{128}, K = 1` (right at the dead `k = 128` wall!): `2^{122} < D`, `123 ≤ depth`;
     * `B = 2^{160}, K = 1` (`2^{32}×` past `k = 128`!): `2^{90} < D`, `91 ≤ depth`;
     * `B = 2^{160}, K = 2^{16}` (`65,536` formulas × `2^{160}` strips!): `2^{74} < D`, `75 ≤ depth`;
     * `B = 2^{200}, K = 2^{16}` (`2^{72}×` past `k = 128`!): `2^{34} < D`, `35 ≤ depth`;
     * `B = 2^{240}, K = 1` (`2^{112}×` past `k = 128`!): `2^{10} < D`, `11 ≤ depth`!
   * All five 384-bit `secp384k1` candidates (`secp384k1_pooled_offset_strip_milestones`):
     * `B = 2^{192}, K = 1`: `2^{186} < D`, `187 ≤ depth`;
     * `B = 2^{256}, K = 2^{16}` (`2^{64}×` past `k = 192`!): `2^{106} < D`, `107 ≤ depth`!

4. **Section 4 — Sharp `B = n - 1` Boundary, Paul's `n = p` & Smooth `#E = 6` Loophole Tests, Honest Linear-Combiner Contrast, & Unified Capstone (`wave25c_pooled_strip_bridge_master`):**
   * `pooled_offset_strip_trivial_at_n_sub_1`: exact `K = 1, B = n - 1, maxDeg = 0, maxDepth = 0`
     witness on any prime-order `j = 0` curve (and concretely Bitcoin's `secp256k1`), proving our
     `B < n - 1` boundary is 100% sharp.
   * `pooled_offset_strip_anomalous_n_eq_p_collapse`: exact `K = 1, B = 1, maxDeg = 1, maxDepth = 1`
     collapse on `(ZMod p, +)`, Smart's non-split `ℤ/p²ℤ` lift `PadicTwoClockFloor.oneClockNonSplitExt`,
     and `WeakCurveEdge.anomCurve5` (post-isomorphism additive coordinate).
   * `pooled_offset_strip_smooth_collapse`: exact `K = 1, B = 5, maxDeg = 0, maxDepth = 0` collapse
     on `WeakCurveEdge.smoothCurve5` (`#E = 6 = 2 * 3`, raw affine `(x, y)`).
   * `arbitrary_linear_combiner_interpolation_upper_bound`: honest Sketch 17 contrast proving that
     when each of `B` strips picks `S + 1` arbitrary linear coefficients on `S` shared monomial wires
     `{X, X², ..., X^S}`, exact ECDLP interpolation already succeeds at `B = 2 * ⌈((n - 1)/2)/(S + 1)⌉`
     (via explicit Lagrange interpolation on both `x`-injective halves of `[1, n - 1]`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 1024

namespace RhoFloor.PooledStripBridgeFloor

open scoped Polynomial
open RhoFloor.AlgebraicBooleanBridgeFloor
open RhoFloor.StructuredScissorBridgeFloor
open RhoFloor.LSBStripAlgebraBridgeFloor
open RhoFloor.DualLimbBridgeFloor

/-! ## Section 1: Exact Cauchy–Schwarz Pooled Same-Strip Pair Counting & `(K, δ)` Shift Pigeonhole -/

section Section1CauchySchwarzPooling

/-- **Exact Integer Cauchy–Schwarz Inequality (`finset_cauchy_schwarz_sq`):**
For any finite index set `I` and any `f : ι → ℕ`, `(∑ j ∈ I, f j) ^ 2 ≤ I.card * ∑ j ∈ I, (f j) ^ 2`. -/
theorem finset_cauchy_schwarz_sq {ι : Type*} (I : Finset ι) (f : ι → ℕ) :
    (∑ j ∈ I, f j) ^ 2 ≤ I.card * ∑ j ∈ I, (f j) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ I, ∑ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hid : ∑ i ∈ I, ∑ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
      2 * ((I.card : ℤ) * (∑ j ∈ I, (f j : ℤ) ^ 2) - (∑ j ∈ I, (f j : ℤ)) ^ 2) := by
    have hexp : ∀ i ∈ I, ∑ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
        (I.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ I, (f j : ℤ)) +
          ∑ j ∈ I, (f j : ℤ) ^ 2 := by
      intro i _
      have hterm : ∀ j ∈ I, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ j ∈ I, 2 * (f i : ℤ) * (f j : ℤ) =
          2 * (f i : ℤ) * ∑ j ∈ I, (f j : ℤ) := by
        rw [Finset.mul_sum]
      rw [hmid]
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have hmul : ∑ i ∈ I, 2 * (f i : ℤ) = 2 * ∑ i ∈ I, (f i : ℤ) := by
      rw [Finset.mul_sum]
    rw [hmul]
    ring
  have hint : (∑ j ∈ I, (f j : ℤ)) ^ 2 ≤ (I.card : ℤ) * ∑ j ∈ I, (f j : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hint

/-- **Cauchy–Schwarz Sum-of-Pairs Lemma (`pooled_ordered_pairs_ge`):**
For ANY finite set `S` partitioned into `B` completely arbitrary strips `router : α → Fin B`,
letting `M j := (S.filter fun x => router x = j).card`,
`S.card * (S.card - B) ≤ B * ∑ j : Fin B, M j * (M j - 1)`.
(Holds unconditionally for every `B : ℕ`, including when `S.card < B` where `S.card - B = 0`!) -/
theorem pooled_ordered_pairs_ge {α : Type*} [DecidableEq α] {B : ℕ}
    (S : Finset α) (router : α → Fin B) :
    let M : Fin B → ℕ := fun j => (S.filter fun x => router x = j).card
    S.card * (S.card - B) ≤ B * ∑ j : Fin B, M j * (M j - 1) := by
  intro M
  have hsumM : ∑ j : Fin B, M j = S.card := by
    have hbi : S = Finset.univ.biUnion fun j : Fin B => S.filter fun x => router x = j := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hx => ⟨router x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hsq_split : (∑ j : Fin B, M j * (M j - 1)) + S.card = ∑ j : Fin B, (M j) ^ 2 := by
    rw [← hsumM, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hMj : M j with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  have hcs := finset_cauchy_schwarz_sq (Finset.univ : Finset (Fin B)) M
  rw [Finset.card_univ, Fintype.card_fin, hsumM] at hcs
  by_cases hlt : S.card < B
  · rw [Nat.sub_eq_zero_of_le (le_of_lt hlt), mul_zero]
    exact Nat.zero_le _
  · push Not at hlt
    have hmul : B * (∑ j : Fin B, M j * (M j - 1)) + B * S.card =
        B * ∑ j : Fin B, (M j) ^ 2 := by
      rw [← mul_add, hsq_split]
    have hlhs : S.card * (S.card - B) + B * S.card = S.card ^ 2 := by
      have hsub : S.card - B + B = S.card := Nat.sub_add_cancel hlt
      calc S.card * (S.card - B) + B * S.card
          = S.card * (S.card - B + B) := by ring
        _ = S.card * S.card := by rw [hsub]
        _ = S.card ^ 2 := (sq S.card).symm
    omega

/-- Unordered same-strip pairs `{(m₁, m₂) ∈ S × S | m₁ < m₂ ∧ router m₁ = router m₂}`. -/
def pooledSameStripPairs {B : ℕ} (S : Finset ℕ) (router : ℕ → Fin B) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun ab => ab.1 < ab.2 ∧ router ab.1 = router ab.2

private theorem two_mul_ordered_lt_pairs (T : Finset ℕ) :
    2 * ((T ×ˢ T).filter fun ab => ab.1 < ab.2).card = T.card * (T.card - 1) := by
  let ltSet := (T ×ˢ T).filter fun ab => ab.1 < ab.2
  let gtSet := (T ×ˢ T).filter fun ab => ab.2 < ab.1
  let offDiag := (T ×ˢ T).filter fun ab => ab.1 ≠ ab.2
  have hswap : gtSet = ltSet.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hlt⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hlt⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hlt⟩
  have hgt_card : gtSet.card = ltSet.card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hunion : offDiag = ltSet ∪ gtSet := by
    ext ⟨a, b⟩
    simp only [offDiag, ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr ⟨⟨ha, hb⟩, h⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨⟨ha, hb⟩, ne_of_lt h⟩
      · exact ⟨⟨ha, hb⟩, ne_of_gt h⟩
  have hdisj : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [ltSet, gtSet, Finset.mem_filter] at h1 h2
    omega
  have hoff_card : offDiag.card = 2 * ltSet.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hgt_card]; ring
  let diag := (T ×ˢ T).filter fun ab => ab.1 = ab.2
  have hdiag_card : diag.card = T.card := by
    have hbi : diag = T.image fun x => (x, x) := by
      ext ⟨a, b⟩
      simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨ha, _⟩, heq⟩ => ⟨a, ha, rfl, heq⟩,
        fun ⟨x, hx, h1, h2⟩ => ⟨⟨h1 ▸ hx, h2 ▸ hx⟩, h1.symm.trans h2⟩⟩
    rw [hbi, Finset.card_image_of_injective]
    intro a b h; exact (Prod.mk.inj h).1
  have hprod_split : (T ×ˢ T).card = offDiag.card + diag.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨a, b⟩
      simp only [offDiag, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      by_cases h : a = b <;> simp [h]
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [offDiag, diag, Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
  rw [Finset.card_product] at hprod_split
  have hsub : T.card * (T.card - 1) + T.card = T.card * T.card := by
    cases h : T.card with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one]; ring
  change 2 * ltSet.card = T.card * (T.card - 1)
  omega

/-- Exact identity relating `2 * (pooledSameStripPairs S router).card` to `∑ j, M_j * (M_j - 1)`. -/
theorem two_mul_pooledSameStripPairs_card {B : ℕ} (S : Finset ℕ) (router : ℕ → Fin B) :
    let M : Fin B → ℕ := fun j => (S.filter fun x => router x = j).card
    2 * (pooledSameStripPairs S router).card = ∑ j : Fin B, M j * (M j - 1) := by
  intro M
  have hbi : pooledSameStripPairs S router =
      Finset.univ.biUnion fun j : Fin B =>
        ((S.filter fun x => router x = j) ×ˢ (S.filter fun x => router x = j)).filter
          fun ab => ab.1 < ab.2 := by
    ext ⟨a, b⟩
    simp only [pooledSameStripPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hreq⟩
      exact ⟨router a, ⟨⟨ha, rfl⟩, ⟨hb, hreq.symm⟩⟩, hlt⟩
    · rintro ⟨j, ⟨⟨ha, hja⟩, ⟨hb, hjb⟩⟩, hlt⟩
      exact ⟨⟨ha, hb⟩, hlt, hja.trans hjb.symm⟩
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact two_mul_ordered_lt_pairs (S.filter fun x => router x = j)
  · intro j₁ _ j₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
    exact hne (h1.1.1.2.symm.trans h2.1.1.2)

/-- **Cauchy–Schwarz Unordered Same-Strip Pair Floor (`pooled_sameStrip_pairs_ge`):**
For ANY `S : Finset ℕ` and ANY router `router : ℕ → Fin B`,
`S.card * (S.card - B) ≤ 2 * B * (pooledSameStripPairs S router).card`. -/
theorem pooled_sameStrip_pairs_ge {B : ℕ} (S : Finset ℕ) (router : ℕ → Fin B) :
    S.card * (S.card - B) ≤ 2 * B * (pooledSameStripPairs S router).card := by
  have hcs := pooled_ordered_pairs_ge S router
  have h2 := two_mul_pooledSameStripPairs_card S router
  calc S.card * (S.card - B)
      ≤ B * ∑ j : Fin B,
          (S.filter fun x => router x = j).card * ((S.filter fun x => router x = j).card - 1) := hcs
    _ = B * (2 * (pooledSameStripPairs S router).card) := by rw [← h2]
    _ = 2 * B * (pooledSameStripPairs S router).card := by ring

/-- Pooled same-strip shift witness set for formula class `k : Fin K` and shift `δ : ℕ`:
all `m₁ ∈ [1, n - 1]` such that `m₁ + δ < n`, `router m₁ = router (m₁ + δ)`, and
`cls (router m₁) = k`. Notice `m₂ = m₁ + δ` stays strictly inside `[1, n - 1]` with **ZERO `mod n`
wrap-around**! -/
def pooledWitnessSet (n : ℕ) {B K : ℕ} (router : ℕ → Fin B) (cls : Fin B → Fin K)
    (k : Fin K) (δ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun m =>
    m + δ < n ∧ router m = router (m + δ) ∧ cls (router m) = k

/-- Exact double-counting decomposition of `pooledSameStripPairs (Finset.Icc 1 (n - 1)) router`
across ALL `(k, δ) ∈ Fin K × Finset.Icc 1 (n - 2)`! -/
theorem pooledSameStripPairs_card_eq_sum_witness {n B K : ℕ}
    (router : ℕ → Fin B) (cls : Fin B → Fin K) :
    (pooledSameStripPairs (Finset.Icc 1 (n - 1)) router).card =
      ∑ k : Fin K, ∑ δ ∈ Finset.Icc 1 (n - 2), (pooledWitnessSet n router cls k δ).card := by
  let idx : Finset (Fin K × ℕ) := Finset.univ ×ˢ Finset.Icc 1 (n - 2)
  have hbi : pooledSameStripPairs (Finset.Icc 1 (n - 1)) router =
      idx.biUnion fun p => (pooledWitnessSet n router cls p.1 p.2).image fun m => (m, m + p.2) := by
    ext ⟨a, b⟩
    simp only [pooledSameStripPairs, pooledWitnessSet, idx, Finset.mem_biUnion, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_Icc, Finset.mem_filter, Finset.mem_image,
      Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hlt, hreq⟩
      refine ⟨cls (router a), b - a, ⟨by omega, by omega⟩, a,
        ⟨⟨ha1, ha2⟩, by omega, by rwa [Nat.add_sub_of_le (le_of_lt hlt)], rfl⟩,
        rfl, Nat.add_sub_of_le (le_of_lt hlt)⟩
    · rintro ⟨k, δ, ⟨hδ1, hδ2⟩, m, ⟨⟨hm1, hm2⟩, hmd, hreq, _⟩, rfl, rfl⟩
      exact ⟨⟨⟨hm1, hm2⟩, ⟨by omega, by omega⟩⟩, by omega, hreq⟩
  rw [hbi, Finset.card_biUnion]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.card_image_of_injective]
    intro m₁ m₂ h; exact (Prod.mk.inj h).1
  · intro ⟨k₁, δ₁⟩ _ ⟨k₂, δ₂⟩ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [pooledWitnessSet, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨m₁, ⟨_, _, _, hk₁⟩, rfl, hb₁⟩
    rcases h2 with ⟨m₂, ⟨_, _, _, hk₂⟩, hmEq, hb₂⟩
    subst hmEq
    have hδ : δ₁ = δ₂ := by omega
    have hk : k₁ = k₂ := hk₁.symm.trans hk₂
    exact hne (Prod.ext hk hδ)

private theorem finset_exists_ge_avg {α : Type*} [DecidableEq α] (I : Finset α) (hI : I.Nonempty)
    (g : α → ℕ) :
    ∃ x ∈ I, ∑ y ∈ I, g y ≤ I.card * g x := by
  obtain ⟨x, hxI, hmax⟩ := I.exists_max_image g hI
  refine ⟨x, hxI, ?_⟩
  calc ∑ y ∈ I, g y
      ≤ ∑ _y ∈ I, g x := Finset.sum_le_sum fun y hy => hmax y hy
    _ = I.card * g x := by rw [Finset.sum_const, smul_eq_mul]

/-- **Two-Level (`K`-Formula Class × Shift `δ`) Pooled Pigeonhole (`exists_class_shift_with_many_pooled_pairs`):**
For ANY `n ≥ 3`, ANY `K ≥ 1`, ANY `B ≥ 1`, ANY unrestricted router `router : ℕ → Fin B`, and ANY
class map `cls : Fin B → Fin K`, there exists a single formula class `k₀ : Fin K` and a single
nonzero shift `δ₀ ∈ Finset.Icc 1 (n - 2)` such that:
1. `(n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card`, AND
2. `n - 1 - B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card`! -/
theorem exists_class_shift_with_many_pooled_pairs {n K B : ℕ}
    (hn3 : 3 ≤ n) (hK : 1 ≤ K) (router : ℕ → Fin B) (cls : Fin B → Fin K) :
    ∃ (k₀ : Fin K) (δ₀ : ℕ), δ₀ ∈ Finset.Icc 1 (n - 2) ∧
      (n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card ∧
      n - 1 - B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card := by
  let idx : Finset (Fin K × ℕ) := Finset.univ ×ˢ Finset.Icc 1 (n - 2)
  have hidx_ne : idx.Nonempty :=
    ⟨(⟨0, by omega⟩, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  have hidx_card : idx.card = K * (n - 2) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    have hsub : n - 2 + 1 - 1 = n - 2 := by omega
    rw [hsub]
  obtain ⟨⟨k₀, δ₀⟩, hmem, havg⟩ :=
    finset_exists_ge_avg idx hidx_ne (fun p => (pooledWitnessSet n router cls p.1 p.2).card)
  have hδ₀ : δ₀ ∈ Finset.Icc 1 (n - 2) := (Finset.mem_product.mp hmem).2
  have hsum_eq : ∑ p ∈ idx, (pooledWitnessSet n router cls p.1 p.2).card =
      (pooledSameStripPairs (Finset.Icc 1 (n - 1)) router).card := by
    rw [pooledSameStripPairs_card_eq_sum_witness router cls, Finset.sum_product]
  rw [hsum_eq, hidx_card] at havg
  have hcs := pooled_sameStrip_pairs_ge (Finset.Icc 1 (n - 1)) router
  have hcard_icc : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
  rw [hcard_icc] at hcs
  have hmain : (n - 1) * (n - 1 - B) ≤
      2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card := by
    calc (n - 1) * (n - 1 - B)
        ≤ 2 * B * (pooledSameStripPairs (Finset.Icc 1 (n - 1)) router).card := hcs
      _ ≤ 2 * B * (K * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card) :=
          Nat.mul_le_mul_left _ havg
      _ = 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card := by ring
  have hlin : n - 1 - B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card := by
    have h1 : (n - 2) * (n - 1 - B) ≤
        (n - 2) * (2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card) := by
      calc (n - 2) * (n - 1 - B)
          ≤ (n - 1) * (n - 1 - B) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card := hmain
        _ = (n - 2) * (2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  exact ⟨k₀, δ₀, hδ₀, hmain, hlin⟩

/-- **Good-Shift (`δ₀ ≠ p`) Pooled Pigeonhole Covering BOTH `n < p` AND `p < n < 2 * p`:**
Excludes the lone potentially zero-mod-`p` shift `δ = p` (which carries at most `n - 1` pairs total
across all strips, and `0` pairs whenever `n < p`), producing ONE class `k₀ : Fin K` and ONE shift
`δ₀ ∈ Finset.Icc 1 (n - 2)` with `δ₀ ≠ p` such that:
1. Always (`n ≥ 4`, `p ≥ 5`):
   `(n - 1) * (n - 1 - 3 * B) ≤ 2 * K * B * (n - 2) * W(k₀, δ₀).card` and
   `n - 1 - 3 * B ≤ 2 * K * B * W(k₀, δ₀).card`;
2. When `n < p`:
   `(n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * W(k₀, δ₀).card` and
   `n - 1 - B ≤ 2 * K * B * W(k₀, δ₀).card`! -/
theorem exists_class_goodShift_with_many_pooled_pairs {p n K B : ℕ}
    (hp5 : 5 ≤ p) (hn3 : 3 < n) (hK : 1 ≤ K) (router : ℕ → Fin B) (cls : Fin B → Fin K) :
    ∃ (k₀ : Fin K) (δ₀ : ℕ), δ₀ ∈ Finset.Icc 1 (n - 2) ∧ δ₀ ≠ p ∧
      (n - 1) * (n - 1 - 3 * B) ≤ 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card ∧
      n - 1 - 3 * B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card ∧
      (n < p →
        (n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card ∧
        n - 1 - B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card) := by
  by_cases hn_lt_p : n < p
  · obtain ⟨k₀, δ₀, hδ₀, hmain, hlin⟩ :=
      exists_class_shift_with_many_pooled_pairs (n := n) (by omega) hK router cls
    have hδ₀_i := Finset.mem_Icc.mp hδ₀
    have hne : δ₀ ≠ p := by omega
    have h3 : n - 1 - 3 * B ≤ n - 1 - B := by omega
    exact ⟨k₀, δ₀, hδ₀, hne,
      le_trans (Nat.mul_le_mul_left (n - 1) h3) hmain,
      le_trans h3 hlin,
      fun _ => ⟨hmain, hlin⟩⟩
  · let goodShifts : Finset ℕ := (Finset.Icc 1 (n - 2)).filter fun δ => δ ≠ p
    have h1_mem : 1 ∈ goodShifts :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩
    let idx : Finset (Fin K × ℕ) := Finset.univ ×ˢ goodShifts
    have hidx_ne : idx.Nonempty := ⟨(⟨0, by omega⟩, 1), Finset.mem_product.mpr ⟨Finset.mem_univ _, h1_mem⟩⟩
    have hidx_card_le : idx.card ≤ K * (n - 2) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      refine Nat.mul_le_mul_left K ?_
      calc goodShifts.card
          ≤ (Finset.Icc 1 (n - 2)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n - 2 := by rw [Nat.card_Icc]; omega
    obtain ⟨⟨k₀, δ₀⟩, hmem, havg⟩ :=
      finset_exists_ge_avg idx hidx_ne (fun q => (pooledWitnessSet n router cls q.1 q.2).card)
    have hδ₀f := Finset.mem_filter.mp (Finset.mem_product.mp hmem).2
    have hp_sum_le : ∑ k : Fin K, (pooledWitnessSet n router cls k p).card ≤ n - 1 := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)))
          (fun k => pooledWitnessSet n router cls k p) := by
        intro k₁ _ k₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro m h1 h2
        simp only [pooledWitnessSet, Finset.mem_filter] at h1 h2
        exact hne (h1.2.2.2.symm.trans h2.2.2.2)
      rw [← Finset.card_biUnion hdisj]
      calc (Finset.univ.biUnion fun k : Fin K => pooledWitnessSet n router cls k p).card
          ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card (by
            intro m hm
            rcases Finset.mem_biUnion.mp hm with ⟨k, _, hmk⟩
            exact (Finset.mem_filter.mp hmk).1)
        _ = n - 1 := by rw [Nat.card_Icc]; simp
    have hsplit : (pooledSameStripPairs (Finset.Icc 1 (n - 1)) router).card ≤
        (∑ q ∈ idx, (pooledWitnessSet n router cls q.1 q.2).card) + (n - 1) := by
      rw [pooledSameStripPairs_card_eq_sum_witness router cls, Finset.sum_product]
      dsimp only
      by_cases hp_in : p ∈ Finset.Icc 1 (n - 2)
      · have hIcc : Finset.Icc 1 (n - 2) = insert p goodShifts := by
          ext δ
          simp only [goodShifts, Finset.mem_insert, Finset.mem_filter]
          by_cases hδp : δ = p
          · subst hδp; simp [hp_in]
          · simp [hδp]
        have hp_not : p ∉ goodShifts := by simp [goodShifts]
        have hsum_split : ∑ k : Fin K, ∑ δ ∈ Finset.Icc 1 (n - 2),
            (pooledWitnessSet n router cls k δ).card =
            (∑ k : Fin K, ∑ δ ∈ goodShifts, (pooledWitnessSet n router cls k δ).card) +
              ∑ k : Fin K, (pooledWitnessSet n router cls k p).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hIcc, Finset.sum_insert hp_not, add_comm]
        omega
      · have hgood_eq : goodShifts = Finset.Icc 1 (n - 2) := by
          ext δ
          simp only [goodShifts, Finset.mem_filter]
          exact ⟨fun h => h.1, fun h => ⟨h, fun hEq => hp_in (hEq ▸ h)⟩⟩
        rw [hgood_eq]; omega
    have hcs := pooled_sameStrip_pairs_ge (Finset.Icc 1 (n - 1)) router
    have hcard_icc : (Finset.Icc 1 (n - 1)).card = n - 1 := by rw [Nat.card_Icc]; simp
    rw [hcard_icc] at hcs
    have hgood_bound : (n - 1) * (n - 1 - 3 * B) ≤
        2 * B * ∑ q ∈ idx, (pooledWitnessSet n router cls q.1 q.2).card := by
      by_cases hsmall : n - 1 < 3 * B
      · rw [Nat.sub_eq_zero_of_le (le_of_lt hsmall), mul_zero]; exact Nat.zero_le _
      · push Not at hsmall
        have hstep1 : (n - 1) * (n - 1 - B) ≤
            2 * B * (∑ q ∈ idx, (pooledWitnessSet n router cls q.1 q.2).card) + 2 * B * (n - 1) := by
          calc (n - 1) * (n - 1 - B)
              ≤ 2 * B * (pooledSameStripPairs (Finset.Icc 1 (n - 1)) router).card := hcs
            _ ≤ 2 * B * ((∑ q ∈ idx, (pooledWitnessSet n router cls q.1 q.2).card) + (n - 1)) :=
                Nat.mul_le_mul_left _ hsplit
            _ = 2 * B * (∑ q ∈ idx, (pooledWitnessSet n router cls q.1 q.2).card) +
                  2 * B * (n - 1) := by ring
        have hstep2 : (n - 1) * (n - 1 - 3 * B) + 2 * B * (n - 1) = (n - 1) * (n - 1 - B) := by
          have hsub : n - 1 - 3 * B + 2 * B = n - 1 - B := by omega
          calc (n - 1) * (n - 1 - 3 * B) + 2 * B * (n - 1)
              = (n - 1) * (n - 1 - 3 * B + 2 * B) := by ring
            _ = (n - 1) * (n - 1 - B) := by rw [hsub]
        omega
    have hmain : (n - 1) * (n - 1 - 3 * B) ≤
        2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card := by
      calc (n - 1) * (n - 1 - 3 * B)
          ≤ 2 * B * ∑ q ∈ idx, (pooledWitnessSet n router cls q.1 q.2).card := hgood_bound
        _ ≤ 2 * B * (idx.card * (pooledWitnessSet n router cls k₀ δ₀).card) :=
            Nat.mul_le_mul_left _ havg
        _ ≤ 2 * B * (K * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hidx_card_le)
        _ = 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card := by ring
    have hlin : n - 1 - 3 * B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card := by
      have h1 : (n - 2) * (n - 1 - 3 * B) ≤
          (n - 2) * (2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card) := by
        calc (n - 2) * (n - 1 - 3 * B)
            ≤ (n - 1) * (n - 1 - 3 * B) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 * K * B * (n - 2) * (pooledWitnessSet n router cls k₀ δ₀).card := hmain
          _ = (n - 2) * (2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    exact ⟨k₀, δ₀, hδ₀f.1, hδ₀f.2, hmain, hlin, fun h => absurd h hn_lt_p⟩

end Section1CauchySchwarzPooling

/-! ## Section 2: General `j = 0` Pooled Difference Cancellation & Affine-Offset Strip Circuits -/

section Section2J0PooledBridge

/-! ### 2A. General Prime-Order `j = 0` Same-Sheet Cross-Shift Non-Degeneracy -/

private theorem two_ne_zero_of_ge5 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem three_ne_zero_of_ge5 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (3 : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
  have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem j0_disc_ne_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {b : ZMod p} (hb : b ≠ 0) :
    (j0AffCurve p b).Δ ≠ 0 := by
  have hΔ : (j0AffCurve p b).Δ = -(432 : ZMod p) * b ^ 2 := by
    change (j0Curve p b).Δ = -(432 : ZMod p) * b ^ 2
    simp only [WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  have h432 : -(432 : ZMod p) ≠ 0 := by
    have heq : -(432 : ZMod p) = -((2 : ZMod p) ^ 4 * (3 : ZMod p) ^ 3) := by norm_num
    rw [heq]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 (two_ne_zero_of_ge5 hp5))
      (pow_ne_zero 3 (three_ne_zero_of_ge5 hp5)))
  exact mul_ne_zero h432 (pow_ne_zero 2 hb)

private noncomputable def j0CubicPoly {p : ℕ} (b : ZMod p) : (ZMod p)[X] :=
  Polynomial.X ^ 3 + Polynomial.C b

private theorem j0CubicPoly_natDegree {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    (j0CubicPoly b).natDegree = 3 := by
  unfold j0CubicPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp

private theorem j0CubicPoly_ne_zero {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    j0CubicPoly b ≠ 0 := by
  intro h
  have := congrArg Polynomial.natDegree h
  rw [j0CubicPoly_natDegree b, Polynomial.natDegree_zero] at this
  omega

private theorem j0_norm_poly_ne_zero {p : ℕ} [Fact p.Prime] (b : ZMod p)
    {L₀ L₁ : (ZMod p)[X]} (h : L₀ ≠ 0 ∨ L₁ ≠ 0) :
    L₀ ^ 2 - j0CubicPoly b * L₁ ^ 2 ≠ 0 := by
  by_cases hL₁ : L₁ = 0
  · rcases h with hL₀ | hL₁'
    · subst hL₁; simpa using pow_ne_zero 2 hL₀
    · exact absurd hL₁ hL₁'
  · intro h0
    have hEq : L₀ ^ 2 = j0CubicPoly b * L₁ ^ 2 := sub_eq_zero.mp h0
    have hRHS_ne : j0CubicPoly b * L₁ ^ 2 ≠ 0 :=
      mul_ne_zero (j0CubicPoly_ne_zero b) (pow_ne_zero 2 hL₁)
    have hL₀ : L₀ ≠ 0 := by
      intro h0'
      rw [h0', zero_pow (by decide)] at hEq
      exact hRHS_ne hEq.symm
    have hdeg := congrArg Polynomial.natDegree hEq
    rw [Polynomial.natDegree_mul (j0CubicPoly_ne_zero b) (pow_ne_zero 2 hL₁),
      j0CubicPoly_natDegree b, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
    omega

private noncomputable def j0IrredPoly {p : ℕ} [Fact p.Prime] (b : ZMod p) : (RatFunc (ZMod p))[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (j0CubicPoly b))

private theorem j0IrredPoly_irreducible {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    Irreducible (j0IrredPoly b) := by
  have hmon : (j0IrredPoly b).Monic :=
    Polynomial.monic_X_pow_sub_C (R := RatFunc (ZMod p)) _ (by decide)
  have hdeg : (j0IrredPoly b).natDegree = 2 :=
    Polynomial.natDegree_X_pow_sub_C (R := RatFunc (ZMod p)) _
  have hne : j0IrredPoly b ≠ 0 := hmon.ne_zero
  refine ⟨fun hu => ?_, fun a₁ a₂ hab => ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  · by_cases ha : a₁.natDegree = 0
    · left
      have ha_ne : a₁ ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc; apply ha_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, hc, map_zero]))
    · by_cases hb' : a₂.natDegree = 0
      · right
        have hb_ne : a₂ ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb']
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc; apply hb_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hb', hc, map_zero]))
      · exfalso
        have ha_ne : a₁ ≠ 0 := fun h0 => hne (by rw [hab, h0, zero_mul])
        have hb_ne : a₂ ≠ 0 := fun h0 => hne (by rw [hab, h0, mul_zero])
        have hsum : a₁.natDegree + a₂.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul ha_ne hb_ne, ← hab, hdeg]
        have ha1 : a₁.natDegree = 1 := by omega
        obtain ⟨u, hu⟩ := Polynomial.exists_root_of_degree_eq_one
          (by rw [Polynomial.degree_eq_natDegree ha_ne, ha1]; rfl)
        have hroot : (j0IrredPoly b).eval u = 0 := by
          rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hu, zero_mul]
        simp only [j0IrredPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        have hnum_div : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u.num /
            algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u.denom = u := RatFunc.num_div_denom u
        have hden_ne : u.denom ≠ 0 := RatFunc.denom_ne_zero u
        have hdenF_ne : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) u.denom ≠ 0 :=
          RatFunc.algebraMap_ne_zero hden_ne
        rw [← hnum_div] at hroot
        have heqF : algebraMap (ZMod p)[X] (RatFunc (ZMod p))
            (u.num ^ 2 - j0CubicPoly b * u.denom ^ 2) = 0 := by
          rw [map_sub, map_pow, map_mul, map_pow, ← hroot]
          field_simp [hdenF_ne]
          ring
        have heqP : u.num ^ 2 - j0CubicPoly b * u.denom ^ 2 = 0 :=
          RatFunc.algebraMap_injective (K := ZMod p) (heqF.trans (map_zero _).symm)
        exact j0_norm_poly_ne_zero b (Or.inr hden_ne) heqP

private theorem j0_generic_orbit_transcendental {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) (G : (j0AffCurve p b).Point) (s m : ℕ) :
    letI : Fact (Irreducible (j0IrredPoly b)) := ⟨j0IrredPoly_irreducible b⟩
    let K := AdjoinRoot (j0IrredPoly b)
    let E_K := (j0AffCurve p b).baseChange K
    let ι : ZMod p →+* K := algebraMap (ZMod p) K
    let X_K : K := AdjoinRoot.of (j0IrredPoly b) RatFunc.X
    let Y_K : K := AdjoinRoot.root (j0IrredPoly b)
    have hYK : Y_K ^ 2 = X_K ^ 3 + ι b := by
      have h0 : Polynomial.eval₂ (AdjoinRoot.of (j0IrredPoly b)) Y_K
          (Polynomial.X ^ 2 - Polynomial.C (algebraMap (ZMod p)[X] (RatFunc (ZMod p))
            (j0CubicPoly b))) = 0 := AdjoinRoot.eval₂_root (j0IrredPoly b)
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
        sub_eq_zero] at h0
      have hhP_F : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) (j0CubicPoly b) =
          RatFunc.X ^ 3 + RatFunc.C b := by
        simp only [j0CubicPoly, map_add, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      rw [hhP_F, map_add, map_pow] at h0
      exact h0
    have hEK_Δ : E_K.Δ ≠ 0 := by
      have hmap : E_K.Δ = ι (j0AffCurve p b).Δ := WeierstrassCurve.map_Δ (j0AffCurve p b) ι
      rw [hmap]
      intro h0
      exact j0_disc_ne_zero hp5 hb (ι.injective (h0.trans (map_zero ι).symm))
    have hPgen_ns : E_K.Nonsingular X_K Y_K :=
      (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hEK_Δ).mp (by
        rw [WeierstrassCurve.Affine.equation_iff]
        change Y_K ^ 2 + ι 0 * X_K * Y_K + ι 0 * Y_K =
          X_K ^ 3 + ι 0 * X_K ^ 2 + ι 0 * X_K + ι b
        simp only [map_zero, zero_mul, add_zero]
        exact hYK)
    let P_gen : E_K.Point := .some X_K Y_K hPgen_ns
    let liftPt : (j0AffCurve p b).Point →+ E_K.Point :=
      WeierstrassCurve.Affine.Point.baseChange (W' := j0AffCurve p b) (ZMod p) K
    ∃ (x y : K) (hns : E_K.Nonsingular x y),
      P_gen + m • liftPt (s • G) = .some x y hns ∧ ¬ IsAlgebraic (ZMod p) x := by
  let _instIrred : Fact (Irreducible (j0IrredPoly b)) := ⟨j0IrredPoly_irreducible b⟩
  set K := AdjoinRoot (j0IrredPoly b)
  set E_K := (j0AffCurve p b).baseChange K
  set ι : ZMod p →+* K := algebraMap (ZMod p) K
  set X_K : K := AdjoinRoot.of (j0IrredPoly b) RatFunc.X
  set Y_K : K := AdjoinRoot.root (j0IrredPoly b)
  have hXK_tr : ¬ IsAlgebraic (ZMod p) X_K := by
    rintro ⟨q, hq_ne, hq_eval⟩
    have haeval_F : Polynomial.aeval RatFunc.X q = algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q := by
      have hhom : Polynomial.aeval (R := ZMod p) RatFunc.X =
          IsScalarTower.toAlgHom (ZMod p) (ZMod p)[X] (RatFunc (ZMod p)) := by
        apply Polynomial.algHom_ext; simp [RatFunc.algebraMap_X]
      exact congrArg (fun φ => φ q) hhom
    have haeval_K : Polynomial.aeval X_K q =
        algebraMap (RatFunc (ZMod p)) K (Polynomial.aeval RatFunc.X q) := by
      have hX : X_K = algebraMap (RatFunc (ZMod p)) K RatFunc.X := rfl
      rw [hX, Polynomial.aeval_algebraMap_apply]
    rw [haeval_K, haeval_F] at hq_eval
    have hF0 : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) q = 0 :=
      (RingHom.injective (algebraMap (RatFunc (ZMod p)) K)) (hq_eval.trans (map_zero _).symm)
    exact hq_ne (RatFunc.algebraMap_injective (K := ZMod p) (hF0.trans (map_zero _).symm))
  have hEK_a₁ : E_K.a₁ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₂ : E_K.a₂ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₃ : E_K.a₃ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₄ : E_K.a₄ = 0 := by change ι 0 = 0; exact map_zero ι
  have hEK_a₆ : E_K.a₆ = ι b := rfl
  have hEK_negY : ∀ x y : K, E_K.negY x y = -y := fun x y => by
    rw [WeierstrassCurve.Affine.negY, hEK_a₁, hEK_a₃]; ring
  have hEK_eq : ∀ x y : K, E_K.Equation x y ↔ y ^ 2 = x ^ 3 + ι b := fun x y => by
    rw [WeierstrassCurve.Affine.equation_iff, hEK_a₁, hEK_a₂, hEK_a₃, hEK_a₄, hEK_a₆]; simp
  let IsAlgPt : E_K.Point → Prop := fun P =>
    match P with
    | 0 => True
    | .some x y _ => IsAlgebraic (ZMod p) x ∧ IsAlgebraic (ZMod p) y
  have hAlg_div : ∀ {x₁ x₂ : K}, IsAlgebraic (ZMod p) x₁ → IsAlgebraic (ZMod p) x₂ →
      IsAlgebraic (ZMod p) (x₁ / x₂) := fun h₁ h₂ => by rw [div_eq_mul_inv]; exact h₁.mul h₂.inv
  have hAlg_sq : ∀ {x y : K}, IsAlgebraic (ZMod p) x → y ^ 2 = x ^ 3 + ι b →
      IsAlgebraic (ZMod p) y := by
    intro x y hx hc
    have hsq : IsAlgebraic (ZMod p) (y ^ 2) := by
      rw [hc]; exact (hx.pow 3).add (isAlgebraic_algebraMap b)
    rcases hsq with ⟨q, hq_ne, hq_eval⟩
    refine ⟨q.comp (Polynomial.X ^ 2), ?_, ?_⟩
    · intro h0
      by_cases hdeg : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.C_comp] at h0
        exact hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0])
      · have hcd := Polynomial.natDegree_comp (p := q) (q := (Polynomial.X ^ 2 : (ZMod p)[X]))
        rw [h0, Polynomial.natDegree_zero, Polynomial.natDegree_X_pow] at hcd; omega
    · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]; exact hq_eval
  have hAlg_neg : ∀ {P : E_K.Point}, IsAlgPt P → IsAlgPt (-P) := by
    intro P hP
    cases P with
    | zero => trivial
    | some x y h =>
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact ⟨hP.1, by rw [hEK_negY]; exact hP.2.neg⟩
  have hAlg_add : ∀ {P₁ P₂ : E_K.Point}, IsAlgPt P₁ → IsAlgPt P₂ → IsAlgPt (P₁ + P₂) := by
    intro P₁ P₂ h₁ h₂
    cases P₁ with
    | zero => rw [show (WeierstrassCurve.Affine.Point.zero : E_K.Point) = 0 from rfl, zero_add]; exact h₂
    | some x₁ y₁ hn₁ =>
      cases P₂ with
      | zero => rw [show (WeierstrassCurve.Affine.Point.zero : E_K.Point) = 0 from rfl, add_zero]; exact h₁
      | some x₂ y₂ hn₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = E_K.negY x₂ y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]; trivial
        · rw [WeierstrassCurve.Affine.Point.add_some hxy]
          have hslope : IsAlgebraic (ZMod p) (E_K.slope x₁ x₂ y₁ y₂) := by
            unfold WeierstrassCurve.Affine.slope
            split_ifs
            · exact isAlgebraic_zero
            · rw [hEK_a₁, hEK_a₂, hEK_a₄, hEK_negY]
              exact hAlg_div
                ((((isAlgebraic_natCast 3).mul (h₁.1.pow 2)).add
                  (((isAlgebraic_natCast 2).mul isAlgebraic_zero).mul h₁.1)).add
                  isAlgebraic_zero |>.sub (isAlgebraic_zero.mul h₁.2))
                (h₁.2.sub h₁.2.neg)
            · exact hAlg_div (h₁.2.sub h₂.2) (h₁.1.sub h₂.1)
          have haddX : IsAlgebraic (ZMod p) (E_K.addX x₁ x₂ (E_K.slope x₁ x₂ y₁ y₂)) := by
            rw [WeierstrassCurve.Affine.addX, hEK_a₁, hEK_a₂]
            exact (((hslope.pow 2).add (isAlgebraic_zero.mul hslope)).sub isAlgebraic_zero).sub
              h₁.1 |>.sub h₂.1
          have haddY : IsAlgebraic (ZMod p) (E_K.addY x₁ x₂ y₁ (E_K.slope x₁ x₂ y₁ y₂)) := by
            rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, hEK_negY]
            exact ((hslope.mul (haddX.sub h₁.1)).add h₁.2).neg
          exact ⟨haddX, haddY⟩
  dsimp only
  set liftPt : (j0AffCurve p b).Point →+ E_K.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := j0AffCurve p b) (ZMod p) K
  have hAlg_lift : ∀ Q : (j0AffCurve p b).Point, IsAlgPt (liftPt Q) := by
    intro Q
    cases Q with
    | zero => trivial
    | some x y _ => exact ⟨isAlgebraic_algebraMap x, isAlgebraic_algebraMap y⟩
  have hshift_alg : IsAlgPt (-(m • liftPt (s • G))) := by
    apply hAlg_neg
    rw [← map_nsmul]
    exact hAlg_lift _
  set P_gen : E_K.Point := .some X_K Y_K _
  have hgen_not_alg : ¬ IsAlgPt P_gen := fun h => hXK_tr h.1
  have hPm_not_alg : ¬ IsAlgPt (P_gen + m • liftPt (s • G)) := by
    intro hPm
    apply hgen_not_alg
    have hrec : P_gen = (P_gen + m • liftPt (s • G)) + -(m • liftPt (s • G)) :=
      (add_neg_cancel_right _ _).symm
    rw [hrec]
    exact hAlg_add hPm hshift_alg
  cases hPm : P_gen + m • liftPt (s • G) with
  | zero => exact absurd (by rw [hPm]; trivial) hPm_not_alg
  | some x y hns =>
    refine ⟨x, y, hns, rfl, fun hx => ?_⟩
    apply hPm_not_alg
    rw [hPm]
    exact ⟨hx, hAlg_sq hx ((hEK_eq x y).mp hns.1)⟩

private theorem eval₂_curveReduce_eq_local {p : ℕ} {L : Type*} [CommRing L] (φ : ZMod p →+* L)
    (b : ZMod p) (P : MvPolynomial (Fin 2) (ZMod p)) {x y : L} (hcurve : y ^ 2 = x ^ 3 + φ b) :
    MvPolynomial.eval₂ φ ![x, y] P =
      (curveReduceA b P).eval₂ φ x + y * (curveReduceB b P).eval₂ φ x := by
  rw [MvPolynomial.eval₂_eq', curveReduceA, curveReduceB, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_finsetSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hprod : (∏ i : Fin 2, ![x, y] i ^ m i) = x ^ (m 0) * y ^ (m 1) := by
    rw [Fin.prod_univ_two]; rfl
  rw [hprod]
  have hdiv : m 1 = 2 * (m 1 / 2) + m 1 % 2 := (Nat.div_add_mod (m 1) 2).symm
  have hypow : y ^ (m 1) = (x ^ 3 + φ b) ^ (m 1 / 2) * y ^ (m 1 % 2) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, hcurve]
  rw [hypow]
  rcases Nat.mod_two_eq_zero_or_one (m 1) with h0 | h1
  · simp [h0, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_zero, mul_assoc]
  · simp [h1, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_zero]
    ring

private theorem j0_weierstrass_add_shiftPoly_coords_local {p : ℕ} {b : ZMod p}
    {L : Type*} [Field L] [DecidableEq L] (φ : ZMod p →+* L)
    (W : WeierstrassCurve.Affine L)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = φ b)
    {x y : L} {xR yR : ZMod p}
    (h₁ : W.Nonsingular x y) (h₂ : W.Nonsingular (φ xR) (φ yR)) (hxne : x ≠ φ xR) :
    ∃ h₃ : W.Nonsingular
      (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2)
      (MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3),
      WeierstrassCurve.Affine.Point.some x y h₁ +
          WeierstrassCurve.Affine.Point.some (φ xR) (φ yR) h₂ =
        WeierstrassCurve.Affine.Point.some
          (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2)
          (MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3) h₃ := by
  have hck : y ^ 2 = x ^ 3 + φ b := by
    have := (WeierstrassCurve.Affine.equation_iff (W := W) x y).mp h₁.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this; linear_combination this
  have hcr : (φ yR) ^ 2 = (φ xR) ^ 3 + φ b := by
    have := (WeierstrassCurve.Affine.equation_iff (W := W) (φ xR) (φ yR)).mp h₂.1
    rw [ha₁, ha₂, ha₃, ha₄, ha₆] at this; linear_combination this
  have hdx : x - φ xR ≠ 0 := sub_ne_zero.mpr hxne
  have hsl : W.slope x (φ xR) y (φ yR) = (y - φ yR) / (x - φ xR) :=
    WeierstrassCurve.Affine.slope_of_X_ne hxne
  have hNx_val : MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) =
      φ xR * x ^ 2 + (φ xR) ^ 2 * x - 2 * φ yR * y + 2 * φ b := by
    unfold shiftNx
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, map_ofNat]
  have hNy_val : MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) =
      (y - φ yR) * (φ xR * (x - φ xR) ^ 2 - MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR)) -
        φ yR * (x - φ xR) ^ 3 := by
    rw [hNx_val]
    unfold shiftNy
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, map_pow, map_neg,
      map_ofNat]
    ring
  have hx' : W.addX x (φ xR) (W.slope x (φ xR) y (φ yR)) =
      MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 := by
    rw [hsl, WeierstrassCurve.Affine.addX, ha₁, ha₂, hNx_val]
    apply mul_right_cancel₀ (pow_ne_zero 2 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    have hsq : ((y - φ yR) / (x - φ xR)) ^ 2 * (x - φ xR) ^ 2 = (y - φ yR) ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
    linear_combination hsq + hck + hcr
  have hy' : W.addY x (φ xR) y (W.slope x (φ xR) y (φ yR)) =
      MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3 := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ha₁, ha₃, hx', hsl, hNy_val]
    apply mul_right_cancel₀ (pow_ne_zero 3 hdx)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hdx)]
    have h1 : (y - φ yR) / (x - φ xR) * (x - φ xR) = y - φ yR := div_mul_cancel₀ _ hdx
    have h2 : MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 * (x - φ xR) ^ 2 =
        MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) := div_mul_cancel₀ _ (pow_ne_zero 2 hdx)
    have hprod : (y - φ yR) / (x - φ xR) *
        (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3 =
        (y - φ yR) * (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) - x * (x - φ xR) ^ 2) := by
      calc (y - φ yR) / (x - φ xR) *
            (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 - x) * (x - φ xR) ^ 3
          = ((y - φ yR) / (x - φ xR) * (x - φ xR)) *
              ((MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2 * (x - φ xR) ^ 2) -
                x * (x - φ xR) ^ 2) := by ring
        _ = (y - φ yR) * (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) - x * (x - φ xR) ^ 2) := by
            rw [h1, h2]
    linear_combination -hprod
  have hns₃ : W.Nonsingular
      (MvPolynomial.eval₂ φ ![x, y] (shiftNx b xR yR) / (x - φ xR) ^ 2)
      (MvPolynomial.eval₂ φ ![x, y] (shiftNy b xR yR) / (x - φ xR) ^ 3) := by
    rw [← hx', ← hy']
    exact W.nonsingular_add h₁ h₂ (fun h => hxne h.1)
  refine ⟨hns₃, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hxne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  exact ⟨hx', hy'⟩

private theorem j0Pt_spec_pooled {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    ∃ hns : (j0AffCurve p b).Nonsingular (j0PtX G m) (j0PtY G m),
      m • G = WeierstrassCurve.Affine.Point.some (j0PtX G m) (j0PtY G m) hns ∧
      j0PtY G m ^ 2 = j0PtX G m ^ 3 + b := by
  have hne : m • G ≠ 0 := by
    intro h0
    have hdvd : n ∣ m := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold j0PtX j0PtY
  cases hP : m • G with
  | zero => exact absurd hP hne
  | some x y hns =>
    refine ⟨hns, rfl, ?_⟩
    have heq := (WeierstrassCurve.Affine.equation_iff (W := j0AffCurve p b) x y).mp hns.1
    change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 0 * x ^ 2 + 0 * x + b at heq
    linear_combination heq

/-- **Universal Non-Anomalous Same-Sheet Shift Non-Degeneracy on ANY Prime-Order `j = 0` Curve
(`j0_sameSheet_crossShiftPoly_not_isZeroOnCurve`):**
Explicitly uses **`hn_ne_zero : (n : ZMod p) ≠ 0`** (`n ≠ p`, passing Paul's `n = p` Loophole Test!):
for ANY `p ≥ 5`, `b ≠ 0`, generator `G` of order `n`, shift `1 ≤ s < n`, nonzero constant
`c ≠ 0` in `ZMod p`, and rational function `(P₀, Q₀)` of degree `≤ D` with `¬ IsZeroOnCurve b Q₀`,
the shift-difference polynomial `j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D P₀ Q₀ P₀ Q₀ c`
NEVER vanishes identically on `y² = x³ + b`! -/
theorem j0_sameSheet_crossShiftPoly_not_isZeroOnCurve {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hord : addOrderOf G = n) (hn_ne_zero : (n : ZMod p) ≠ 0)
    {s D : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (P₀ Q₀ : MvPolynomial (Fin 2) (ZMod p))
    (hP₀ : P₀.totalDegree ≤ D) (hQ₀ : Q₀.totalDegree ≤ D)
    (hQ₀_ne : ¬ IsZeroOnCurve b Q₀)
    {c : ZMod p} (hc : c ≠ 0) :
    ¬ IsZeroOnCurve b (j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D P₀ Q₀ P₀ Q₀ c) := by
  classical
  intro hzero
  let _instIrred : Fact (Irreducible (j0IrredPoly b)) := ⟨j0IrredPoly_irreducible b⟩
  set K := AdjoinRoot (j0IrredPoly b)
  set E_K := (j0AffCurve p b).baseChange K
  set ι : ZMod p →+* K := algebraMap (ZMod p) K
  set liftPt : (j0AffCurve p b).Point →+ E_K.Point :=
    WeierstrassCurve.Affine.Point.baseChange (W' := j0AffCurve p b) (ZMod p) K
  obtain ⟨hns_s, hPs, _⟩ := j0Pt_spec_pooled hord hs1 hsn
  have horb := fun m => j0_generic_orbit_transcendental hp5 hb G s m
  dsimp only at horb
  choose xm ym hnsm hPm htrm using horb
  have ha1 : E_K.a₁ = 0 := by change ι 0 = 0; exact map_zero ι
  have ha2 : E_K.a₂ = 0 := by change ι 0 = 0; exact map_zero ι
  have ha3 : E_K.a₃ = 0 := by change ι 0 = 0; exact map_zero ι
  have ha4 : E_K.a₄ = 0 := by change ι 0 = 0; exact map_zero ι
  have ha6 : E_K.a₆ = ι b := rfl
  have htr_eval : ∀ {x : K}, ¬ IsAlgebraic (ZMod p) x →
      ∀ {q : (ZMod p)[X]}, q ≠ 0 → q.eval₂ ι x ≠ 0 :=
    fun {_x} hx {q} hq h0 => hx ⟨q, hq, by simpa [Polynomial.aeval_def] using h0⟩
  have htr_ne : ∀ {x : K}, ¬ IsAlgebraic (ZMod p) x → ∀ a : ZMod p, x ≠ ι a := by
    intro x hx a heq
    have hval := htr_eval hx (Polynomial.X_sub_C_ne_zero a)
    simp [heq] at hval
  have hcm_all : ∀ m : ℕ, ym m ^ 2 = xm m ^ 3 + ι b := fun m => by
    have heq := (WeierstrassCurve.Affine.equation_iff (W := E_K) (xm m) (ym m)).mp (hnsm m).1
    rw [ha1, ha2, ha3, ha4, ha6] at heq
    linear_combination heq
  have hQ0_ne_K : ∀ m : ℕ, MvPolynomial.eval₂ ι ![xm m, ym m] Q₀ ≠ 0 := by
    intro m h0
    have hcm := hcm_all m
    rw [eval₂_curveReduce_eq_local ι b Q₀ hcm] at h0
    have hnorm_ne : curveNorm b Q₀ ≠ 0 := curveNorm_ne_zero b hQ₀_ne
    have hval_ne := htr_eval (htrm m) hnorm_ne
    apply hval_ne
    unfold curveNorm
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    linear_combination
      ((curveReduceA b Q₀).eval₂ ι (xm m) - ym m * (curveReduceB b Q₀).eval₂ ι (xm m)) * h0 +
        ((curveReduceB b Q₀).eval₂ ι (xm m)) ^ 2 * hcm
  let f : ℕ → K := fun m =>
    MvPolynomial.eval₂ ι ![xm m, ym m] P₀ / MvPolynomial.eval₂ ι ![xm m, ym m] Q₀
  have hstep : ∀ m : ℕ, f (m + 1) = f m + ι c := by
    intro m
    have hcm := hcm_all m
    have hxne : xm m ≠ ι (j0PtX G s) := htr_ne (htrm m) (j0PtX G s)
    have hdx_ne : xm m - ι (j0PtX G s) ≠ 0 := sub_ne_zero.mpr hxne
    have hns_sK : E_K.Nonsingular (ι (j0PtX G s)) (ι (j0PtY G s)) :=
      ((j0AffCurve p b).baseChange_nonsingular (A := ZMod p) (B := K)
        (f := Algebra.ofId (ZMod p) K) (RingHom.injective ι) (j0PtX G s) (j0PtY G s)).mpr hns_s
    obtain ⟨hns_next, hadd_coords⟩ := j0_weierstrass_add_shiftPoly_coords_local ι E_K
      ha1 ha2 ha3 ha4 ha6 (hnsm m) hns_sK hxne
    have hRK_eq : liftPt (s • G) =
        WeierstrassCurve.Affine.Point.some (ι (j0PtX G s)) (ι (j0PtY G s)) hns_sK := by
      dsimp only [liftPt]; rw [hPs]; rfl
    have hsome_eq : WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1)) =
        WeierstrassCurve.Affine.Point.some
          (MvPolynomial.eval₂ ι ![xm m, ym m] (shiftNx b (j0PtX G s) (j0PtY G s)) /
            (xm m - ι (j0PtX G s)) ^ 2)
          (MvPolynomial.eval₂ ι ![xm m, ym m] (shiftNy b (j0PtX G s) (j0PtY G s)) /
            (xm m - ι (j0PtX G s)) ^ 3) hns_next := by
      have hadd_pt : WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1)) =
          WeierstrassCurve.Affine.Point.some (xm m) (ym m) (hnsm m) + liftPt (s • G) := by
        calc WeierstrassCurve.Affine.Point.some (xm (m + 1)) (ym (m + 1)) (hnsm (m + 1))
            = _ + (m + 1) • liftPt (s • G) := (hPm (m + 1)).symm
          _ = _ + (m • liftPt (s • G) + liftPt (s • G)) := by rw [succ_nsmul]
          _ = (_ + m • liftPt (s • G)) + liftPt (s • G) := (add_assoc _ _ _).symm
          _ = WeierstrassCurve.Affine.Point.some (xm m) (ym m) (hnsm m) + liftPt (s • G) := by
              rw [hPm m]
      rw [hadd_pt, hRK_eq]
      exact hadd_coords
    have hcoords := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hsome_eq
    have hPhi0 : MvPolynomial.eval₂ ι ![xm m, ym m]
        (j0CrossShiftPoly b (j0PtX G s) (j0PtY G s) D P₀ Q₀ P₀ Q₀ c) = 0 := by
      rw [eval₂_curveReduce_eq_local ι b _ hcm, hzero.1, hzero.2]; simp
    unfold j0CrossShiftPoly at hPhi0
    simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_C] at hPhi0
    rw [eval₂_j0ShiftPoly ι b _ _ hP₀ (y := ym m) hxne,
      eval₂_j0ShiftPoly ι b _ _ hQ₀ (y := ym m) hxne, ← hcoords.1, ← hcoords.2] at hPhi0
    have hfac : (xm m - ι (j0PtX G s)) ^ (3 * D) *
        (MvPolynomial.eval₂ ι ![xm (m + 1), ym (m + 1)] P₀ * MvPolynomial.eval₂ ι ![xm m, ym m] Q₀ -
          MvPolynomial.eval₂ ι ![xm (m + 1), ym (m + 1)] Q₀ *
            (MvPolynomial.eval₂ ι ![xm m, ym m] P₀ + ι c * MvPolynomial.eval₂ ι ![xm m, ym m] Q₀)) = 0 := by
      linear_combination hPhi0
    have hinner := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hdx_ne)
    have hqm := hQ0_ne_K m
    have hqm1 := hQ0_ne_K (m + 1)
    dsimp only [f]
    field_simp [hqm, hqm1]
    linear_combination hinner
  have htelescope : ∀ m : ℕ, f m = f 0 + (m : K) * ι c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [hstep m, ih, Nat.cast_succ]; ring
  have hn_sG : n • liftPt (s • G) = 0 := by
    rw [← map_nsmul, ← mul_nsmul', mul_comm n s, mul_nsmul', ← hord, addOrderOf_nsmul_eq_zero,
      nsmul_zero, map_zero]
  have hPn0 : WeierstrassCurve.Affine.Point.some (xm n) (ym n) (hnsm n) =
      WeierstrassCurve.Affine.Point.some (xm 0) (ym 0) (hnsm 0) := by
    rw [← hPm n, ← hPm 0, hn_sG, zero_nsmul]
  have hxy := (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mp hPn0
  have hfn0 : f n = f 0 := by dsimp only [f]; rw [hxy.1, hxy.2]
  have htel := htelescope n
  rw [hfn0] at htel
  have hmul0 : (n : K) * ι c = 0 := add_left_cancel (a := f 0) (by rw [← htel, add_zero])
  have hcast_eq : (n : K) * ι c = ι ((n : ZMod p) * c) := by rw [map_mul, map_natCast]
  rw [hcast_eq] at hmul0
  have hzp : (n : ZMod p) * c = 0 := (RingHom.injective ι) (hmul0.trans (map_zero ι).symm)
  exact mul_ne_zero hn_ne_zero hc hzp

/-- **Exact Per-Shift Same-Sheet Curve Intersection Bound (`j0_sameSheet_shift_diff_card_le`):**
Directly wires `j0_sameSheet_crossShiftPoly_not_isZeroOnCurve` into
`DualLimbBridgeFloor.j0_cross_shift_pair_card_le`: for ANY prime-order `j = 0` curve (`n ≠ p`),
ANY shift `1 ≤ s < n`, ANY nonzero constant `c ≠ 0` in `ZMod p`, and ANY rational function
`P₀ / Q₀`, at most **`12 * max P₀.totalDegree Q₀.totalDegree + 2`** points `m ∈ [1, n - 1]`
can satisfy `(P₀ / Q₀)((m + s) • G) - (P₀ / Q₀)(m • G) = c`! -/
theorem j0_sameSheet_shift_diff_card_le {p n : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_zero : (n : ZMod p) ≠ 0)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < n)
    (P₀ Q₀ : MvPolynomial (Fin 2) (ZMod p))
    {c : ZMod p} (hc : c ≠ 0)
    (A : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 (n - 1))
    (hA_shift : ∀ m ∈ A, m + s < n)
    (hA_rel : ∀ m ∈ A,
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₀ ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₀ ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] P₀ /
        MvPolynomial.eval ![j0PtX G (m + s), j0PtY G (m + s)] Q₀ -
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] P₀ /
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] Q₀ = c) :
    A.card ≤ 12 * max P₀.totalDegree Q₀.totalDegree + 2 := by
  by_cases hA_empty : A = ∅
  · subst hA_empty; simp
  · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA_empty
    have hm₀_i := Finset.mem_Icc.mp (hA_sub hm₀)
    obtain ⟨_, _, hcurve₀⟩ := j0Pt_spec_pooled hord hm₀_i.1 (by omega)
    have hQ₀_ne : ¬ IsZeroOnCurve b Q₀ := fun h0 =>
      (hA_rel m₀ hm₀).1 (eval_eq_zero_of_isZeroOnCurve h0 hcurve₀)
    set D := max P₀.totalDegree Q₀.totalDegree
    have hnondeg := j0_sameSheet_crossShiftPoly_not_isZeroOnCurve hp5 hb hord hn_ne_zero
      hs1 hsn P₀ Q₀ (le_max_left _ _) (le_max_right _ _) hQ₀_ne hc
    exact j0_cross_shift_pair_card_le hp5 hn_prime hn3 hord hs1 hsn
      P₀ Q₀ P₀ Q₀ (le_max_left _ _) (le_max_right _ _) (le_max_left _ _) (le_max_right _ _)
      c hnondeg A hA_sub hA_shift hA_rel

/-! ### 2B. `PooledOffsetStripCircuit`, `PooledOffsetStripExprCircuit`, & `PooledAffineStripCircuit` -/

/-- **Pooled `K`-Formula + `B`-Offset Routed Strip Circuit (`PooledOffsetStripCircuit p K B`):**
Allows a **completely unrestricted** router `router : ZMod p × ZMod p → Fin B` (depending on ALL
512 bits of `(x, y)`, arbitrary Boolean depth, `B = 2^{160}`, `2^{200}`, `2^{240}`, etc.!), a
formula-class assignment `cls : Fin B → Fin K`, `K` shared bivariate rational formulas
`(num k, den k)`, and **`B` completely arbitrary per-strip additive offsets `offset : Fin B → ZMod p`**! -/
structure PooledOffsetStripCircuit (p K B : ℕ) where
  router : ZMod p × ZMod p → Fin B
  cls : Fin B → Fin K
  num : Fin K → MvPolynomial (Fin 2) (ZMod p)
  den : Fin K → MvPolynomial (Fin 2) (ZMod p)
  offset : Fin B → ZMod p

namespace PooledOffsetStripCircuit

/-- Maximum bivariate polynomial degree across all `K` shared rational formulas `(num k, den k)`. -/
noncomputable def maxDeg {p K B : ℕ} (C : PooledOffsetStripCircuit p K B) : ℕ :=
  Finset.univ.sup fun k : Fin K => max (C.num k).totalDegree (C.den k).totalDegree

theorem class_maxDeg_le {p K B : ℕ} (C : PooledOffsetStripCircuit p K B) (k : Fin K) :
    max (C.num k).totalDegree (C.den k).totalDegree ≤ C.maxDeg :=
  Finset.le_sup (f := fun k' : Fin K => max (C.num k').totalDegree (C.den k').totalDegree)
    (Finset.mem_univ k)

/-- Exact evaluation on `(x, y) ∈ 𝔽_p × 𝔽_p`: evaluates `num (cls j) / den (cls j) + offset j`
where `j = router (x, y)`, returning `none` if `den (cls j)` vanishes at `(x, y)`. -/
noncomputable def evalOpt {p K B : ℕ} [Fact p.Prime]
    (C : PooledOffsetStripCircuit p K B) (x y : ZMod p) : Option (ZMod p) :=
  let j := C.router (x, y)
  let k := C.cls j
  let q := MvPolynomial.eval ![x, y] (C.den k)
  if q = 0 then none else some (MvPolynomial.eval ![x, y] (C.num k) / q + C.offset j)

theorem evalOpt_eq_some_iff {p K B : ℕ} [Fact p.Prime]
    (C : PooledOffsetStripCircuit p K B) (x y val : ZMod p) :
    C.evalOpt x y = some val ↔
      let j := C.router (x, y)
      let k := C.cls j
      MvPolynomial.eval ![x, y] (C.den k) ≠ 0 ∧
      MvPolynomial.eval ![x, y] (C.num k) / MvPolynomial.eval ![x, y] (C.den k) + C.offset j = val := by
  unfold evalOpt
  dsimp only
  split_ifs with hq <;> simp [hq]

/-- Exact ECDLP correctness predicate on a `j = 0` curve `⟨G⟩` of order `n`. -/
def SolvesJ0Exact {p K B : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (n : ℕ) (C : PooledOffsetStripCircuit p K B) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)

end PooledOffsetStripCircuit

/-- **Expression-Depth-Tracked Pooled Offset Strip Circuit (`PooledOffsetStripExprCircuit p K B`):**
Uses explicit fan-in-2 `RatExpr p` arithmetic expressions (`+`, `-`, `*`, `/`) for the `K` shared
formulas alongside an unrestricted `B`-strip router and `B` arbitrary per-strip offsets. -/
structure PooledOffsetStripExprCircuit (p K B : ℕ) where
  router : ZMod p × ZMod p → Fin B
  cls : Fin B → Fin K
  shared : Fin K → RatExpr p
  offset : Fin B → ZMod p

namespace PooledOffsetStripExprCircuit

/-- Maximum fan-in-2 arithmetic depth across all `K` shared rational expressions. -/
noncomputable def maxDepth {p K B : ℕ} (E : PooledOffsetStripExprCircuit p K B) : ℕ :=
  Finset.univ.sup fun k : Fin K => (E.shared k).depth

/-- Exact evaluation on `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
def evalOpt {p K B : ℕ} [Fact p.Prime]
    (E : PooledOffsetStripExprCircuit p K B) (x y : ZMod p) : Option (ZMod p) :=
  let j := E.router (x, y)
  (E.shared (E.cls j)).evalOpt x y |>.map (· + E.offset j)

/-- Strassen division elimination compiling `PooledOffsetStripExprCircuit` into
`PooledOffsetStripCircuit` with `maxDeg ≤ 2 ^ maxDepth`. -/
noncomputable def toPolyCircuit {p K B : ℕ} (E : PooledOffsetStripExprCircuit p K B) :
    PooledOffsetStripCircuit p K B where
  router := E.router
  cls := E.cls
  num := fun k => (E.shared k).toRat.1
  den := fun k => (E.shared k).toRat.2
  offset := E.offset

theorem toPolyCircuit_maxDeg_le {p K B : ℕ} (E : PooledOffsetStripExprCircuit p K B) :
    E.toPolyCircuit.maxDeg ≤ 2 ^ E.maxDepth := by
  unfold PooledOffsetStripCircuit.maxDeg toPolyCircuit maxDepth
  rw [Finset.sup_le_iff]
  intro k _
  exact le_trans (E.shared k).maxDegree_le_two_pow_depth
    (Nat.pow_le_pow_right (by decide)
      (Finset.le_sup (f := fun k' : Fin K => (E.shared k').depth) (Finset.mem_univ k)))

theorem evalOpt_eq_some_toPoly {p K B : ℕ} [Fact p.Prime]
    (E : PooledOffsetStripExprCircuit p K B) {x y val : ZMod p}
    (h : E.evalOpt x y = some val) :
    E.toPolyCircuit.evalOpt x y = some val := by
  unfold evalOpt at h
  dsimp only at h
  cases hsh : (E.shared (E.cls (E.router (x, y)))).evalOpt x y with
  | none => simp [hsh] at h
  | some v =>
    simp only [hsh, Option.map_some, Option.some.injEq] at h
    rw [PooledOffsetStripCircuit.evalOpt_eq_some_iff]
    dsimp only [toPolyCircuit]
    obtain ⟨hq, hdiv⟩ := (E.shared (E.cls (E.router (x, y)))).evalOpt_eq_div x y v hsh
    exact ⟨hq, by rw [hdiv, h]⟩

/-- Exact ECDLP correctness predicate on a `j = 0` curve `⟨G⟩` of order `n`. -/
def SolvesJ0Exact {p K B : ℕ} [Fact p.Prime] {b : ZMod p}
    (G : (j0AffCurve p b).Point) (n : ℕ) (E : PooledOffsetStripExprCircuit p K B) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < n → E.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)

theorem solvesJ0Exact_toPoly {p K B : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} {n : ℕ} {E : PooledOffsetStripExprCircuit p K B}
    (hE : E.SolvesJ0Exact G n) :
    E.toPolyCircuit.SolvesJ0Exact G n :=
  fun m hm1 hmn => E.evalOpt_eq_some_toPoly (hE m hm1 hmn)

end PooledOffsetStripExprCircuit

/-! ### 2C. Master General `j = 0` Pooled Strip Degree & Depth Floors -/

private theorem zmod_natCast_ne_zero_of_lt_two_mul {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmlt : m < 2 * p) (hmne : m ≠ p) : (m : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    by_cases hq0 : q = 0
    · subst hq0; omega
    · by_cases hq2 : 2 ≤ q
      · have := Nat.mul_le_mul_left p hq2; omega
      · omega
  subst hq1; omega

/-- **Core Index-Routed General `j = 0` Pooled Offset Floor (`j0_pooled_offset_indexRouted_deg_floor`):**
Works even when the router `router : ℕ → Fin B` is an arbitrary (possibly uncomputable!) function of
the scalar `m` itself: for ANY non-anomalous (`n ≠ p`, `n < 2 * p`) prime-order `j = 0` curve, ANY
`K ≥ 1`, ANY `B ≥ 1`, `K` shared rational functions `(num k, den k)` of max degree `≤ D`, and `B`
arbitrary per-strip offsets `offset : Fin B → ZMod p`:
1. Always (`n < 2 * p`, covering `roasbeefLeanCert384k1`):
   **`(n - 1) * (n - 1 - 3 * B) ≤ 2 * K * B * (n - 2) * (12 * D + 2)`** and
   **`n - 1 - 3 * B ≤ 2 * K * B * (12 * D + 2)`**;
2. When `n < p` (covering `secp256k1` and all four `n < p` `secp384k1` candidates):
   **`(n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * (12 * D + 2)`** and
   **`n - 1 - B ≤ 2 * K * B * (12 * D + 2)`**! -/
theorem j0_pooled_offset_indexRouted_deg_floor {p n K B D : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p) (hK : 1 ≤ K)
    (router : ℕ → Fin B) (cls : Fin B → Fin K)
    (num den : Fin K → MvPolynomial (Fin 2) (ZMod p))
    (offset : Fin B → ZMod p)
    (hdeg : ∀ k : Fin K, max (num k).totalDegree (den k).totalDegree ≤ D)
    (hmatch : ∀ m : ℕ, 1 ≤ m → m < n →
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den (cls (router m))) ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] (num (cls (router m))) /
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den (cls (router m))) +
        offset (router m) = (m : ZMod p)) :
    ((n - 1) * (n - 1 - 3 * B) ≤ 2 * K * B * (n - 2) * (12 * D + 2) ∧
      n - 1 - 3 * B ≤ 2 * K * B * (12 * D + 2)) ∧
    (n < p →
      (n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * (12 * D + 2) ∧
      n - 1 - B ≤ 2 * K * B * (12 * D + 2)) := by
  have hn_ne_zero : (n : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt_two_mul (by omega) hn_lt_2p hn_ne_p
  obtain ⟨k₀, δ₀, hδ₀_icc, hδ₀_ne_p, h3_main, h3_lin, hlt_p_part⟩ :=
    exists_class_goodShift_with_many_pooled_pairs (p := p) (n := n) (K := K) (B := B)
      hp5 hn3 hK router cls
  have hδ₀_i := Finset.mem_Icc.mp hδ₀_icc
  have hδ₀_ne_zero : (δ₀ : ZMod p) ≠ 0 :=
    zmod_natCast_ne_zero_of_lt_two_mul hδ₀_i.1 (by omega) hδ₀_ne_p
  set W := pooledWitnessSet n router cls k₀ δ₀
  have hW_sub : W ⊆ Finset.Icc 1 (n - 1) := Finset.filter_subset _ _
  have hW_shift : ∀ m ∈ W, m + δ₀ < n := fun m hm => (Finset.mem_filter.mp hm).2.1
  have hW_rel : ∀ m ∈ W,
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den k₀) ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + δ₀), j0PtY G (m + δ₀)] (den k₀) ≠ 0 ∧
      MvPolynomial.eval ![j0PtX G (m + δ₀), j0PtY G (m + δ₀)] (num k₀) /
        MvPolynomial.eval ![j0PtX G (m + δ₀), j0PtY G (m + δ₀)] (den k₀) -
      MvPolynomial.eval ![j0PtX G m, j0PtY G m] (num k₀) /
        MvPolynomial.eval ![j0PtX G m, j0PtY G m] (den k₀) = (δ₀ : ZMod p) := by
    intro m hm
    have hmf := Finset.mem_filter.mp hm
    have hm_i := Finset.mem_Icc.mp hmf.1
    rcases hmf.2 with ⟨hmd, hreq, hcls⟩
    have hm1 := hmatch m hm_i.1 (by omega)
    have hm2 := hmatch (m + δ₀) (by omega) hmd
    have hcls2 : cls (router (m + δ₀)) = k₀ := by rw [← hreq, hcls]
    rw [hcls] at hm1
    rw [hcls2, ← hreq] at hm2
    refine ⟨hm1.1, hm2.1, ?_⟩
    -- Subtracting cancels `offset (router m)` IDENTICALLY with ZERO mod-n wrap-around!
    have hcast : ((m + δ₀ : ℕ) : ZMod p) = (m : ZMod p) + (δ₀ : ZMod p) := Nat.cast_add m δ₀
    rw [hcast] at hm2
    linear_combination hm2.2 - hm1.2
  have hW_le : W.card ≤ 12 * D + 2 := by
    have hcard := j0_sameSheet_shift_diff_card_le hp5 hb hn_prime hn3 hord hn_ne_zero
      hδ₀_i.1 (by omega) (num k₀) (den k₀) hδ₀_ne_zero W hW_sub hW_shift hW_rel
    have hdk := hdeg k₀
    omega
  refine ⟨⟨le_trans h3_main (Nat.mul_le_mul_left _ hW_le),
      le_trans h3_lin (Nat.mul_le_mul_left _ hW_le)⟩, fun hlt => ?_⟩
  rcases hlt_p_part hlt with ⟨hm_lt, hl_lt⟩
  exact ⟨le_trans hm_lt (Nat.mul_le_mul_left _ hW_le),
    le_trans hl_lt (Nat.mul_le_mul_left _ hW_le)⟩

/-- **Headline General `j = 0` Pooled Offset Strip Degree Floor (`j0_pooled_offset_strip_deg_floor`):**
For ANY non-anomalous (`n ≠ p`, `n < 2 * p`) prime-order `j = 0` curve `y² = x³ + b` (`p ≥ 5`,
`b ≠ 0`, `n` prime `> 3`), ANY `1 ≤ K`, ANY `B`, and ANY `C : PooledOffsetStripCircuit p K B`
solving exact ECDLP on `⟨G⟩`:
1. Always (`n < 2 * p`): **`n - 1 - 3 * B ≤ 2 * K * B * (12 * C.maxDeg + 2)`**;
2. When `n < p`: **`n - 1 - B ≤ 2 * K * B * (12 * C.maxDeg + 2)`**! -/
theorem j0_pooled_offset_strip_deg_floor {p n K B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p) (hK : 1 ≤ K)
    (C : PooledOffsetStripCircuit p K B) (hC : C.SolvesJ0Exact G n) :
    ((n - 1) * (n - 1 - 3 * B) ≤ 2 * K * B * (n - 2) * (12 * C.maxDeg + 2) ∧
      n - 1 - 3 * B ≤ 2 * K * B * (12 * C.maxDeg + 2)) ∧
    (n < p →
      (n - 1) * (n - 1 - B) ≤ 2 * K * B * (n - 2) * (12 * C.maxDeg + 2) ∧
      n - 1 - B ≤ 2 * K * B * (12 * C.maxDeg + 2)) :=
  j0_pooled_offset_indexRouted_deg_floor hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p hK
    (fun m => C.router (j0PtX G m, j0PtY G m)) C.cls C.num C.den C.offset
    (fun k => C.class_maxDeg_le k)
    (fun m hm1 hmn => (C.evalOpt_eq_some_iff _ _ _).mp (hC m hm1 hmn))

/-- **General `j = 0` Pooled Offset Expression-Depth Floor (`j0_pooled_offset_expr_depth_floor`):** -/
theorem j0_pooled_offset_expr_depth_floor {p n K B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p) (hK : 1 ≤ K)
    (E : PooledOffsetStripExprCircuit p K B) (hE : E.SolvesJ0Exact G n) :
    n - 1 - 3 * B ≤ 2 * K * B * (12 * 2 ^ E.maxDepth + 2) ∧
    (n < p → n - 1 - B ≤ 2 * K * B * (12 * 2 ^ E.maxDepth + 2)) := by
  have hbnd := j0_pooled_offset_strip_deg_floor hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p hK
    E.toPolyCircuit (E.solvesJ0Exact_toPoly hE)
  have hdeg := E.toPolyCircuit_maxDeg_le
  have hmono : 2 * K * B * (12 * E.toPolyCircuit.maxDeg + 2) ≤
      2 * K * B * (12 * 2 ^ E.maxDepth + 2) := by gcongr
  exact ⟨le_trans hbnd.1.2 hmono, fun hlt => le_trans (hbnd.2 hlt).2 hmono⟩

/-! ### 2D. Class-Scaled Affine Generalization (`PooledAffineStripCircuit`) & Arbitrary-Scale Triple Cancellation -/

/-- **Class-Scaled Affine Pooled Strip Circuit (`PooledAffineStripCircuit p K B`):**
Generalizes `PooledOffsetStripCircuit` with BOTH `K` shared multiplicative scales `scale : Fin K → ZMod p`
AND `B` completely arbitrary per-strip additive offsets `offset : Fin B → ZMod p`:
`f_j(x, y) = scale (cls j) * (num (cls j)(x, y) / den (cls j)(x, y)) + offset j`. -/
structure PooledAffineStripCircuit (p K B : ℕ) where
  router : ZMod p × ZMod p → Fin B
  cls : Fin B → Fin K
  num : Fin K → MvPolynomial (Fin 2) (ZMod p)
  den : Fin K → MvPolynomial (Fin 2) (ZMod p)
  scale : Fin K → ZMod p
  offset : Fin B → ZMod p

namespace PooledAffineStripCircuit

noncomputable def maxDeg {p K B : ℕ} (C : PooledAffineStripCircuit p K B) : ℕ :=
  Finset.univ.sup fun k : Fin K => max (C.num k).totalDegree (C.den k).totalDegree

noncomputable def evalOpt {p K B : ℕ} [Fact p.Prime]
    (C : PooledAffineStripCircuit p K B) (x y : ZMod p) : Option (ZMod p) :=
  let j := C.router (x, y)
  let k := C.cls j
  let q := MvPolynomial.eval ![x, y] (C.den k)
  if q = 0 then none
  else some (C.scale k * (MvPolynomial.eval ![x, y] (C.num k) / q) + C.offset j)

/-- Absorb `C.scale k` directly into `C.num k` with **ZERO degree inflation**! -/
noncomputable def toOffsetCircuit {p K B : ℕ} (C : PooledAffineStripCircuit p K B) :
    PooledOffsetStripCircuit p K B where
  router := C.router
  cls := C.cls
  num := fun k => MvPolynomial.C (C.scale k) * C.num k
  den := C.den
  offset := C.offset

theorem toOffsetCircuit_maxDeg_le {p K B : ℕ} (C : PooledAffineStripCircuit p K B) :
    C.toOffsetCircuit.maxDeg ≤ C.maxDeg := by
  unfold PooledOffsetStripCircuit.maxDeg toOffsetCircuit maxDeg
  rw [Finset.sup_le_iff]
  intro k _
  have hmul : (MvPolynomial.C (C.scale k) * C.num k).totalDegree ≤ (C.num k).totalDegree :=
    le_trans (MvPolynomial.totalDegree_mul _ _) (by rw [MvPolynomial.totalDegree_C, zero_add])
  exact le_trans (max_le (le_trans hmul (le_max_left _ _)) (le_max_right _ _))
    (Finset.le_sup (f := fun k' : Fin K => max (C.num k').totalDegree (C.den k').totalDegree)
      (Finset.mem_univ k))

theorem toOffsetCircuit_evalOpt {p K B : ℕ} [Fact p.Prime]
    (C : PooledAffineStripCircuit p K B) (x y : ZMod p) :
    C.toOffsetCircuit.evalOpt x y = C.evalOpt x y := by
  unfold PooledOffsetStripCircuit.evalOpt toOffsetCircuit evalOpt
  dsimp only
  split_ifs with hq
  · rfl
  · simp only [map_mul, MvPolynomial.eval_C, mul_div_assoc]

end PooledAffineStripCircuit

/-- **Class-Scaled Affine Pooled Strip Degree Floor (`j0_pooled_affine_strip_deg_floor`):**
Absorbing `K` shared scales into `num k` yields the EXACT same master floor with zero degree loss! -/
theorem j0_pooled_affine_strip_deg_floor {p n K B : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    {b : ZMod p} (hb : b ≠ 0) {G : (j0AffCurve p b).Point}
    (hn_prime : Nat.Prime n) (hn3 : 3 < n) (hord : addOrderOf G = n)
    (hn_ne_p : n ≠ p) (hn_lt_2p : n < 2 * p) (hK : 1 ≤ K)
    (C : PooledAffineStripCircuit p K B)
    (hC : ∀ m : ℕ, 1 ≤ m → m < n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) :
    n - 1 - 3 * B ≤ 2 * K * B * (12 * C.maxDeg + 2) ∧
    (n < p → n - 1 - B ≤ 2 * K * B * (12 * C.maxDeg + 2)) := by
  have hC' : C.toOffsetCircuit.SolvesJ0Exact G n := fun m hm1 hmn => by
    rw [C.toOffsetCircuit_evalOpt]; exact hC m hm1 hmn
  have hbnd := j0_pooled_offset_strip_deg_floor hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p hK
    C.toOffsetCircuit hC'
  have hdeg := C.toOffsetCircuit_maxDeg_le
  have hmono : 2 * K * B * (12 * C.toOffsetCircuit.maxDeg + 2) ≤
      2 * K * B * (12 * C.maxDeg + 2) := by gcongr
  exact ⟨le_trans hbnd.1.2 hmono, fun hlt => le_trans (hbnd.2 hlt).2 hmono⟩

/-- **Exact Per-Strip Affine Ratio Cancellation on Same-Strip Triples (`same_strip_triple_ratio_cancels_affine`):**
Even when EVERY strip `j : Fin B` has BOTH an arbitrary nonzero multiplicative scale `a_j ≠ 0` AND
an arbitrary additive offset `c_j`, any 3 points `m₁ < m₂ < m₃` landing in the same strip `j`
cancel BOTH `a_j` and `c_j` identically! (As noted in Sketch 17 §2.5, pooling 3-tuples across `B`
strips yields `∑ C(M_j, 3) / n² ≈ n / B²`, re-hitting `B = √n`, whereas offset-only circuits
pool pairs `∑ C(M_j, 2) / n ≈ n / B` and break all the way to `B · K ≤ 2^{251}`!) -/
theorem same_strip_triple_ratio_cancels_affine {p : ℕ} [Fact p.Prime]
    {a c w₁ w₂ w₃ : ZMod p} (ha : a ≠ 0) {m₁ m₂ m₃ : ℕ}
    (h12 : m₁ ≤ m₂) (h13 : m₁ ≤ m₃)
    (heq1 : a * w₁ + c = (m₁ : ZMod p))
    (heq2 : a * w₂ + c = (m₂ : ZMod p))
    (heq3 : a * w₃ + c = (m₃ : ZMod p)) :
    (w₃ - w₁) * ((m₂ - m₁ : ℕ) : ZMod p) = (w₂ - w₁) * ((m₃ - m₁ : ℕ) : ZMod p) := by
  have hd2 : a * (w₂ - w₁) = ((m₂ - m₁ : ℕ) : ZMod p) := by
    rw [Nat.cast_sub h12]; linear_combination heq2 - heq1
  have hd3 : a * (w₃ - w₁) = ((m₃ - m₁ : ℕ) : ZMod p) := by
    rw [Nat.cast_sub h13]; linear_combination heq3 - heq1
  apply mul_left_cancel₀ ha
  calc a * ((w₃ - w₁) * ((m₂ - m₁ : ℕ) : ZMod p))
      = (a * (w₃ - w₁)) * ((m₂ - m₁ : ℕ) : ZMod p) := by ring
    _ = ((m₃ - m₁ : ℕ) : ZMod p) * (a * (w₂ - w₁)) := by rw [hd3, hd2]
    _ = a * ((w₂ - w₁) * ((m₃ - m₁ : ℕ) : ZMod p)) := by ring

end Section2J0PooledBridge

/-! ## Section 3: Concrete Bitcoin `secp256k1` & All-Five `secp384k1` Milestones (`2^{32}×` Past `k = 128`!) -/

section Section3ConcreteMilestones

/-! ### 3A. Bitcoin `secp256k1` General Regime & Concrete Milestones -/

/-- Exact pooled-offset master inequality directly on Bitcoin's `secp256k1`
(`AlgebraicFloor.ptX m`, `AlgebraicFloor.ptY m`). -/
theorem secp256k1_pooled_offset_strip_bound {K B : ℕ} (hK : 1 ≤ K)
    (C : PooledOffsetStripCircuit Secp256k1.p K B)
    (hC : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    Secp256k1.n - 1 - B ≤ 2 * K * B * (12 * C.maxDeg + 2) := by
  have hC' : C.SolvesJ0Exact (b := 7) Secp256k1.G Secp256k1.n := by
    intro m hm1 hmn
    rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
    rw [hx, hy]
    exact hC m hm1 hmn
  exact ((j0_pooled_offset_strip_deg_floor (p := Secp256k1.p) (n := Secp256k1.n) (b := 7)
    (G := Secp256k1.G) (by decide) secp256k1_b7_ne_zero Secp256k1.n_prime (by decide)
    secp256k1_addOrderOf_G Secp256k1.n_ne_p (by decide) hK C hC').2 (by decide)).2

/-- **Bitcoin `secp256k1` General Pooled-Strip Regime Theorem (`secp256k1_pooled_offset_strip_regime`):**
For EVERY `1 ≤ K, 1 ≤ B` with `B ≤ 2 ^ 254` and `K * B ≤ 2 ^ 251` (covering ALL `B · K < 2^{251}`!),
every `PooledOffsetStripCircuit Secp256k1.p K B` solving exact `secp256k1` ECDLP satisfies:
1. **`2 ^ 255 < 24 * K * B * C.maxDeg`**,
2. **`2 ^ 255 / (24 * K * B) ≤ C.maxDeg`** and **`1 ≤ C.maxDeg`**, AND
3. For EVERY `logB logK : ℕ` with `B ≤ 2 ^ logB`, `K ≤ 2 ^ logK`, `logB + logK ≤ 250`:
   **`2 ^ (250 - logB - logK) < C.maxDeg`**! -/
theorem secp256k1_pooled_offset_strip_regime {K B : ℕ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hB_le : B ≤ 2 ^ 254) (hKB : K * B ≤ 2 ^ 251)
    (C : PooledOffsetStripCircuit Secp256k1.p K B)
    (hC : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ 255 < 24 * K * B * C.maxDeg ∧
    2 ^ 255 / (24 * K * B) ≤ C.maxDeg ∧
    1 ≤ C.maxDeg ∧
    ∀ logB logK : ℕ, B ≤ 2 ^ logB → K ≤ 2 ^ logK → logB + logK ≤ 250 →
      2 ^ (250 - logB - logK) < C.maxDeg := by
  have hbnd := secp256k1_pooled_offset_strip_bound hK C hC
  have h255 : 2 ^ 255 < 24 * K * B * C.maxDeg := by
    have h4 : 4 * (K * B) ≤ 4 * 2 ^ 251 := Nat.mul_le_mul_left 4 hKB
    have hexp : 2 * K * B * (12 * C.maxDeg + 2) = 24 * K * B * C.maxDeg + 4 * (K * B) := by ring
    have hnum : 2 ^ 255 + 4 * 2 ^ 251 + 2 ^ 254 < Secp256k1.n - 1 := by decide
    omega
  have hdiv : 2 ^ 255 / (24 * K * B) ≤ C.maxDeg := by
    have hpos : 0 < 24 * K * B := by positivity
    have hq : 24 * K * B * (2 ^ 255 / (24 * K * B)) ≤ 2 ^ 255 := Nat.mul_div_le _ _
    have hlt : 24 * K * B * (2 ^ 255 / (24 * K * B)) < 24 * K * B * C.maxDeg :=
      lt_of_le_of_lt hq h255
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  have hge1 : 1 ≤ C.maxDeg := by
    by_contra h0
    have hd0 : C.maxDeg = 0 := by omega
    rw [hd0, mul_zero] at h255
    omega
  refine ⟨h255, hdiv, hge1, fun logB logK hBl hKl hsum => ?_⟩
  by_contra hle
  push Not at hle
  have hprod : 24 * K * B * C.maxDeg ≤ 3 * 2 ^ 253 := by
    have hKB_pow : K * B ≤ 2 ^ (logK + logB) := by
      calc K * B ≤ 2 ^ logK * 2 ^ logB := Nat.mul_le_mul hKl hBl
        _ = 2 ^ (logK + logB) := (pow_add 2 logK logB).symm
    calc 24 * K * B * C.maxDeg
        = 3 * (2 ^ 3 * ((K * B) * C.maxDeg)) := by ring
      _ ≤ 3 * (2 ^ 3 * (2 ^ (logK + logB) * 2 ^ (250 - logB - logK))) := by
          gcongr
      _ = 3 * 2 ^ 253 := by
          rw [← pow_add, ← pow_add]
          congr 2; omega
  have hcmp : 3 * 2 ^ 253 < 2 ^ 255 := by decide
  omega

/-- **Bitcoin `secp256k1` General Expression-Depth Regime (`secp256k1_pooled_offset_expr_regime`):** -/
theorem secp256k1_pooled_offset_expr_regime {K B logB logK : ℕ}
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hBl : B ≤ 2 ^ logB) (hKl : K ≤ 2 ^ logK) (hsum : logB + logK ≤ 250)
    (E : PooledOffsetStripExprCircuit Secp256k1.p K B)
    (hE : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) :
    2 ^ (250 - logB - logK) < E.toPolyCircuit.maxDeg ∧ 251 - logB - logK ≤ E.maxDepth := by
  have hB254 : B ≤ 2 ^ 254 := le_trans hBl (Nat.pow_le_pow_right (by decide) (by omega))
  have hKB251 : K * B ≤ 2 ^ 251 := by
    calc K * B ≤ 2 ^ logK * 2 ^ logB := Nat.mul_le_mul hKl hBl
      _ = 2 ^ (logK + logB) := (pow_add 2 logK logB).symm
      _ ≤ 2 ^ 251 := Nat.pow_le_pow_right (by decide) (by omega)
  have hC : ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
      E.toPolyCircuit.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) =
        some (m : ZMod Secp256k1.p) := fun m hm1 hmn => E.evalOpt_eq_some_toPoly (hE m hm1 hmn)
  have hdeg := (secp256k1_pooled_offset_strip_regime hK hB hB254 hKB251 E.toPolyCircuit hC).2.2.2
    logB logK hBl hKl hsum
  have hdep : 251 - logB - logK ≤ E.maxDepth := by
    by_contra hlt
    push Not at hlt
    have hpow : 2 ^ E.maxDepth ≤ 2 ^ (250 - logB - logK) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hle := E.toPolyCircuit_maxDeg_le
    omega
  exact ⟨hdeg, hdep⟩

/-- **Bitcoin `secp256k1` Concrete Milestones Shattering the `k = 128` Single-Strip Wall
(`secp256k1_pooled_offset_strip_milestones`):**
1. **`B = 2^{128}, K = 1` (RIGHT AT THE OLD `k = 128` WALL where single-strip LW dies!):**
   `2 ^ 122 < D` AND `123 ≤ depth`!
2. **`B = 2^{160}, K = 1` (`2^{32}×` PAST `k = 128`!):**
   `2 ^ 90 < D` AND `91 ≤ depth`!
3. **`B = 2^{160}, K = 2^{16}` (`65,536` shared formulas × `2^{160}` strips!):**
   `2 ^ 74 < D` AND `75 ≤ depth`!
4. **`B = 2^{200}, K = 2^{16}` (`2^{72}×` PAST `k = 128`!):**
   `2 ^ 34 < D` AND `35 ≤ depth`!
5. **`B = 2^{240}, K = 1` (`2^{112}×` PAST `k = 128`!):**
   `2 ^ 10 < D` AND `11 ≤ depth`!
6. **All the way to `B · K ≤ 2^{251}` (`B ≤ 2^{254}`):**
   `2 ^ 255 < 24 * K * B * D`, `2 ^ 255 / (24 * K * B) ≤ D`, and `1 ≤ D`! -/
theorem secp256k1_pooled_offset_strip_milestones :
    (∀ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (2 ^ 128),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 122 < E.toPolyCircuit.maxDeg ∧ 123 ≤ E.maxDepth) ∧
    (∀ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (2 ^ 160),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 90 < E.toPolyCircuit.maxDeg ∧ 91 ≤ E.maxDepth) ∧
    (∀ E : PooledOffsetStripExprCircuit Secp256k1.p (2 ^ 16) (2 ^ 160),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 74 < E.toPolyCircuit.maxDeg ∧ 75 ≤ E.maxDepth) ∧
    (∀ E : PooledOffsetStripExprCircuit Secp256k1.p (2 ^ 16) (2 ^ 200),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 34 < E.toPolyCircuit.maxDeg ∧ 35 ≤ E.maxDepth) ∧
    (∀ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (2 ^ 240),
      (∀ m, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
      2 ^ 10 < E.toPolyCircuit.maxDeg ∧ 11 ≤ E.maxDepth) ∧
    (∀ {K B : ℕ}, 1 ≤ K → 1 ≤ B → B ≤ 2 ^ 254 → K * B ≤ 2 ^ 251 →
      ∀ C : PooledOffsetStripCircuit Secp256k1.p K B,
        (∀ m, 1 ≤ m → m < Secp256k1.n →
          C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
        2 ^ 255 < 24 * K * B * C.maxDeg ∧ 2 ^ 255 / (24 * K * B) ≤ C.maxDeg ∧ 1 ≤ C.maxDeg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    exact secp256k1_pooled_offset_expr_regime (logB := 128) (logK := 0)
      le_rfl Nat.one_le_two_pow le_rfl (by decide) (by decide) E hE
  · intro E hE
    exact secp256k1_pooled_offset_expr_regime (logB := 160) (logK := 0)
      le_rfl Nat.one_le_two_pow le_rfl (by decide) (by decide) E hE
  · intro E hE
    exact secp256k1_pooled_offset_expr_regime (logB := 160) (logK := 16)
      Nat.one_le_two_pow Nat.one_le_two_pow le_rfl le_rfl (by decide) E hE
  · intro E hE
    exact secp256k1_pooled_offset_expr_regime (logB := 200) (logK := 16)
      Nat.one_le_two_pow Nat.one_le_two_pow le_rfl le_rfl (by decide) E hE
  · intro E hE
    exact secp256k1_pooled_offset_expr_regime (logB := 240) (logK := 0)
      le_rfl Nat.one_le_two_pow le_rfl (by decide) (by decide) E hE
  · intro K B hK hB hB254 hKB251 C hC
    have hreg := secp256k1_pooled_offset_strip_regime hK hB hB254 hKB251 C hC
    exact ⟨hreg.1, hreg.2.1, hreg.2.2.1⟩

/-! ### 3B. All Five 384-Bit `secp384k1` Candidates (`B = 2^{192}` & `B = 2^{256}`!) -/

/-- **General 384-Bit `secp384k1` Pooled-Strip Regime Across ALL FIVE Candidates
(`secp384k1_pooled_offset_strip_regime`):**
Covers ALL FIVE candidates in `Secp384k1CurveFloor.allSecp384k1Candidates` (including the negative-trace
`n > p` curve `roasbeefLeanCert384k1`!): for EVERY `1 ≤ K, 1 ≤ B` with `B ≤ 2 ^ 380` and
`K * B ≤ 2 ^ 379`, `2 ^ 383 < 24 * K * B * C.maxDeg`, `2 ^ 383 / (24 * K * B) ≤ C.maxDeg`,
`1 ≤ C.maxDeg`, and for `B ≤ 2 ^ logB, K ≤ 2 ^ logK, logB + logK ≤ 378`,
`2 ^ (378 - logB - logK) < C.maxDeg`! -/
theorem secp384k1_pooled_offset_strip_regime
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0)
    {K B : ℕ} (hK : 1 ≤ K) (hB : 1 ≤ B) (hB_le : B ≤ 2 ^ 380) (hKB : K * B ≤ 2 ^ 379)
    (C : PooledOffsetStripCircuit c.p K B)
    (hC : C.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n) :
    2 ^ 383 < 24 * K * B * C.maxDeg ∧
    2 ^ 383 / (24 * K * B) ≤ C.maxDeg ∧
    1 ≤ C.maxDeg ∧
    ∀ logB logK : ℕ, B ≤ 2 ^ logB → K ≤ 2 ^ logK → logB + logK ≤ 378 →
      2 ^ (378 - logB - logK) < C.maxDeg := by
  have hord : addOrderOf G = c.n := by
    have hdvd : addOrderOf G ∣ c.n := addOrderOf_dvd_of_nsmul_eq_zero hG_ord
    rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | heq
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h1) hG_ne
    · exact heq
  have hpar := secp384k1_candidate_core_params c hc
  have hb_ne : (c.b : ZMod c.p) ≠ 0 := fun h0 =>
    hpar.2.1 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff c.b c.p).mp h0))
  have hbnd := (j0_pooled_offset_strip_deg_floor (p := c.p) (n := c.n) (b := (c.b : ZMod c.p))
    (G := G) hpar.1 hb_ne hn hpar.2.2.1 hord hpar.2.2.2.1 hpar.2.2.2.2 hK C hC).1.2
  have hnum : 2 ^ 383 + 4 * 2 ^ 379 + 3 * 2 ^ 380 < c.n - 1 := by
    simp only [Secp384k1CurveFloor.allSecp384k1Candidates, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  have h383 : 2 ^ 383 < 24 * K * B * C.maxDeg := by
    have h4 : 4 * (K * B) ≤ 4 * 2 ^ 379 := Nat.mul_le_mul_left 4 hKB
    have h3 : 3 * B ≤ 3 * 2 ^ 380 := Nat.mul_le_mul_left 3 hB_le
    have hexp : 2 * K * B * (12 * C.maxDeg + 2) = 24 * K * B * C.maxDeg + 4 * (K * B) := by ring
    omega
  have hdiv : 2 ^ 383 / (24 * K * B) ≤ C.maxDeg := by
    have hpos : 0 < 24 * K * B := by positivity
    have hq : 24 * K * B * (2 ^ 383 / (24 * K * B)) ≤ 2 ^ 383 := Nat.mul_div_le _ _
    have hlt : 24 * K * B * (2 ^ 383 / (24 * K * B)) < 24 * K * B * C.maxDeg :=
      lt_of_le_of_lt hq h383
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
  have hge1 : 1 ≤ C.maxDeg := by
    by_contra h0
    have hd0 : C.maxDeg = 0 := by omega
    rw [hd0, mul_zero] at h383
    omega
  refine ⟨h383, hdiv, hge1, fun logB logK hBl hKl hsum => ?_⟩
  by_contra hle
  push Not at hle
  have hprod : 24 * K * B * C.maxDeg ≤ 3 * 2 ^ 381 := by
    have hKB_pow : K * B ≤ 2 ^ (logK + logB) := by
      calc K * B ≤ 2 ^ logK * 2 ^ logB := Nat.mul_le_mul hKl hBl
        _ = 2 ^ (logK + logB) := (pow_add 2 logK logB).symm
    calc 24 * K * B * C.maxDeg
        = 3 * (2 ^ 3 * ((K * B) * C.maxDeg)) := by ring
      _ ≤ 3 * (2 ^ 3 * (2 ^ (logK + logB) * 2 ^ (378 - logB - logK))) := by
          gcongr
      _ = 3 * 2 ^ 381 := by
          rw [← pow_add, ← pow_add]
          congr 2; omega
  have hcmp : 3 * 2 ^ 381 < 2 ^ 383 := by decide
  omega

/-- **Concrete 384-Bit `secp384k1` Milestones Across ALL FIVE Candidates
(`secp384k1_pooled_offset_strip_milestones`):**
1. **`B = 2^{192}, K = 1` (right at 384-bit's old `k = 192` wall!):**
   `2 ^ 186 < D` AND `187 ≤ maxDepth`;
2. **`B = 2^{256}, K = 2^{16}` (`2^{64}×` PAST `k = 192`!):**
   `2 ^ 106 < D` AND `107 ≤ maxDepth`;
3. **`B = 2^{320}, K = 2^{16}` (`2^{128}×` PAST `k = 192`!):**
   `2 ^ 42 < D` AND `43 ≤ maxDepth`! -/
theorem secp384k1_pooled_offset_strip_milestones
    (c : Secp384k1CurveFloor.J0CurveParams)
    (hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
    [hp : Fact c.p.Prime] (hn : Nat.Prime c.n)
    (G : c.curve.toAffine.Point) (hG_ne : G ≠ 0) (hG_ord : c.n • G = 0) :
    (∀ E : PooledOffsetStripExprCircuit c.p 1 (2 ^ 192),
      E.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n →
      2 ^ 186 < E.toPolyCircuit.maxDeg ∧ 187 ≤ E.maxDepth) ∧
    (∀ E : PooledOffsetStripExprCircuit c.p (2 ^ 16) (2 ^ 256),
      E.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n →
      2 ^ 106 < E.toPolyCircuit.maxDeg ∧ 107 ≤ E.maxDepth) ∧
    (∀ E : PooledOffsetStripExprCircuit c.p (2 ^ 16) (2 ^ 320),
      E.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n →
      2 ^ 42 < E.toPolyCircuit.maxDeg ∧ 43 ≤ E.maxDepth) := by
  have helper : ∀ {K B logB logK : ℕ},
      1 ≤ K → 1 ≤ B → B ≤ 2 ^ logB → K ≤ 2 ^ logK → logB + logK ≤ 378 →
      ∀ E : PooledOffsetStripExprCircuit c.p K B,
        E.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n →
        2 ^ (378 - logB - logK) < E.toPolyCircuit.maxDeg ∧ 379 - logB - logK ≤ E.maxDepth := by
    intro K B logB logK hK hB hBl hKl hsum E hE
    have hB380 : B ≤ 2 ^ 380 := le_trans hBl (Nat.pow_le_pow_right (by decide) (by omega))
    have hKB379 : K * B ≤ 2 ^ 379 := by
      calc K * B ≤ 2 ^ logK * 2 ^ logB := Nat.mul_le_mul hKl hBl
        _ = 2 ^ (logK + logB) := (pow_add 2 logK logB).symm
        _ ≤ 2 ^ 379 := Nat.pow_le_pow_right (by decide) (by omega)
    have hdeg := (secp384k1_pooled_offset_strip_regime c hc hn G hG_ne hG_ord
      hK hB hB380 hKB379 E.toPolyCircuit (E.solvesJ0Exact_toPoly hE)).2.2.2 logB logK hBl hKl hsum
    have hdep : 379 - logB - logK ≤ E.maxDepth := by
      by_contra hlt
      push Not at hlt
      have hpow : 2 ^ E.maxDepth ≤ 2 ^ (378 - logB - logK) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hle := E.toPolyCircuit_maxDeg_le
      omega
    exact ⟨hdeg, hdep⟩
  refine ⟨?_, ?_, ?_⟩
  · exact helper (logB := 192) (logK := 0) le_rfl Nat.one_le_two_pow le_rfl (by decide) (by decide)
  · exact helper (logB := 256) (logK := 16) Nat.one_le_two_pow Nat.one_le_two_pow le_rfl le_rfl (by decide)
  · exact helper (logB := 320) (logK := 16) Nat.one_le_two_pow Nat.one_le_two_pow le_rfl le_rfl (by decide)

end Section3ConcreteMilestones

/-! ## Section 4: Sharp `B = n - 1` Boundary, Paul's `n = p` & Smooth `#E = 6` Loophole Tests, & Honest Linear-Combiner Contrast -/

section Section4SharpnessLoopholeAndCapstone

/-! ### 4A. Sharp Upper Bound at `B = n - 1` (`K = 1, maxDeg = 0, maxDepth = 0`) -/

private theorem j0Pt_pair_injective {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n)
    {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h1n : m₁ < n) (h2 : 1 ≤ m₂) (h2n : m₂ < n)
    (hxy : (j0PtX G m₁, j0PtY G m₁) = (j0PtX G m₂, j0PtY G m₂)) :
    m₁ = m₂ := by
  obtain ⟨hns₁, hP₁, _⟩ := j0Pt_spec_pooled hord h1 h1n
  obtain ⟨hns₂, hP₂, _⟩ := j0Pt_spec_pooled hord h2 h2n
  rcases Prod.mk.inj hxy with ⟨hx, hy⟩
  have hpt : m₁ • G = m₂ • G := by
    rw [hP₁, hP₂]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx, hy⟩
  rcases le_total m₁ m₂ with hle | hle
  · have hsub : (m₂ - m₁) • G = 0 := by
      have hadd : (m₂ - m₁) • G + m₁ • G = m₂ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle]
      rw [hpt] at hadd
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hdvd : n ∣ m₂ - m₁ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
    rcases Nat.eq_zero_or_pos (m₂ - m₁) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd; omega
  · have hsub : (m₁ - m₂) • G = 0 := by
      have hadd : (m₁ - m₂) • G + m₂ • G = m₁ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle]
      rw [← hpt] at hadd
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    have hdvd : n ∣ m₁ - m₂ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
    rcases Nat.eq_zero_or_pos (m₁ - m₂) with h0 | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd; omega

/-- **100% Sharp Upper Bound at `B = n - 1` (`pooled_offset_strip_trivial_at_n_sub_1`):**
On ANY `j = 0` curve with generator `G` of order `n ≥ 2`, at `B = n - 1` and `K = 1`, the trivial
constant formula `shared 0 = .const 0` (`P_0 = 0, Q_0 = 1`, **`maxDeg = 0`, `maxDepth = 0`**) with
`offset j = (j + 1 : ZMod p)` solves exact ECDLP identically! Proving our `B < n - 1` boundary
is 100% sharp! -/
theorem pooled_offset_strip_trivial_at_n_sub_1 {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hn2 : 2 ≤ n) (hord : addOrderOf G = n) :
    ∃ E : PooledOffsetStripExprCircuit p 1 (n - 1),
      E.toPolyCircuit.maxDeg = 0 ∧
      E.maxDepth = 0 ∧
      E.SolvesJ0Exact G n := by
  classical
  let routeFn : ZMod p × ZMod p → Fin (n - 1) := fun xy =>
    if h : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ (j0PtX G m, j0PtY G m) = xy then
      ⟨Classical.choose h - 1, by
        have hs := Classical.choose_spec h
        omega⟩
    else ⟨0, by omega⟩
  let E : PooledOffsetStripExprCircuit p 1 (n - 1) :=
    { router := routeFn
      cls := fun _ => ⟨0, by decide⟩
      shared := fun _ => .const 0
      offset := fun j => ((j.val + 1 : ℕ) : ZMod p) }
  refine ⟨E, ?_, ?_, ?_⟩
  · apply Nat.le_zero.mp
    unfold PooledOffsetStripCircuit.maxDeg PooledOffsetStripExprCircuit.toPolyCircuit
    rw [Finset.sup_le_iff]
    intro k _
    simp [E, RatExpr.toRat]
  · apply Nat.le_zero.mp
    unfold PooledOffsetStripExprCircuit.maxDepth
    rw [Finset.sup_le_iff]
    intro k _
    simp [E, RatExpr.depth]
  · intro m hm1 hmn
    unfold PooledOffsetStripExprCircuit.evalOpt
    dsimp only [E]
    have hex : ∃ m' : ℕ, 1 ≤ m' ∧ m' < n ∧
        (j0PtX G m', j0PtY G m') = (j0PtX G m, j0PtY G m) := ⟨m, hm1, hmn, rfl⟩
    have hroute : (routeFn (j0PtX G m, j0PtY G m)).val = m - 1 := by
      dsimp only [routeFn]
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have heq := j0Pt_pair_injective hord hspec.1 hspec.2.1 hm1 hmn hspec.2.2
      simp only [heq]
    simp only [RatExpr.evalOpt, Option.map_some, Option.some.injEq, hroute]
    rw [Nat.sub_add_cancel hm1, zero_add]

/-- Concrete Bitcoin `secp256k1` sharp boundary witness at `B = Secp256k1.n - 1, K = 1`:
`maxDeg = 0, maxDepth = 0` solves exact `secp256k1` ECDLP identically! -/
theorem secp256k1_pooled_offset_strip_trivial_at_n_sub_1 :
    ∃ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (Secp256k1.n - 1),
      E.toPolyCircuit.maxDeg = 0 ∧
      E.maxDepth = 0 ∧
      ∀ m : ℕ, 1 ≤ m → m < Secp256k1.n →
        E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p) := by
  obtain ⟨E, hdeg, hdep, hsol⟩ :=
    pooled_offset_strip_trivial_at_n_sub_1 (b := 7) (G := Secp256k1.G) (by decide)
      secp256k1_addOrderOf_G
  refine ⟨E, hdeg, hdep, fun m hm1 hmn => ?_⟩
  rcases secp256k1_j0Pt_eq_pt hm1 hmn with ⟨hx, hy⟩
  rw [← hx, ← hy]
  exact hsol m hm1 hmn

/-! ### 4B. Paul's Anomalous `n = p` Loophole Test (`K = 1, B = 1, maxDeg = 1, maxDepth = 1`) -/

/-- Explicit `K = 1, B = 1, maxDeg = 1, maxDepth = 1` pooled circuit computing `X / g + 0` for
anomalous `n = p` curves (post-isomorphism additive coordinate `φ (x • G)`). -/
def anomalousPooledCircuit (p : ℕ) (g : ZMod p) : PooledOffsetStripExprCircuit p 1 1 where
  router := fun _ => ⟨0, by decide⟩
  cls := fun _ => ⟨0, by decide⟩
  shared := fun _ => .div .varX (.const g)
  offset := fun _ => 0

theorem anomalousPooledCircuit_maxDepth (p : ℕ) (g : ZMod p) :
    (anomalousPooledCircuit p g).maxDepth = 1 := by
  unfold PooledOffsetStripExprCircuit.maxDepth
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousPooledCircuit, RatExpr.depth]
  · exact Finset.le_sup
      (f := fun k : Fin 1 => ((anomalousPooledCircuit p g).shared k).depth)
      (Finset.mem_univ ⟨0, by decide⟩)

theorem anomalousPooledCircuit_maxDeg {p : ℕ} [Fact p.Prime] (g : ZMod p) :
    (anomalousPooledCircuit p g).toPolyCircuit.maxDeg = 1 := by
  unfold PooledOffsetStripCircuit.maxDeg PooledOffsetStripExprCircuit.toPolyCircuit
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [anomalousPooledCircuit, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun k : Fin 1 =>
        max ((anomalousPooledCircuit p g).shared k).toRat.1.totalDegree
          ((anomalousPooledCircuit p g).shared k).toRat.2.totalDegree)
      (Finset.mem_univ ⟨0, by decide⟩))
    simp [anomalousPooledCircuit, RatExpr.toRat]

theorem anomalousPooledCircuit_evalOpt {p : ℕ} [Fact p.Prime] (g : ZMod p) (hg : g ≠ 0)
    (x y : ZMod p) :
    (anomalousPooledCircuit p g).evalOpt x y = some (x * g⁻¹) := by
  simp [PooledOffsetStripExprCircuit.evalOpt, anomalousPooledCircuit, RatExpr.evalOpt, hg,
    div_eq_mul_inv]

/-- Explicit `K = 1, B = 1, maxDeg = 1, maxDepth = 1` two-input pooled circuit computing `X / Y + 0`
for Smart's non-split `ℤ/p²ℤ` one-clock anomalous lift. -/
def smartPooledCircuit (p : ℕ) : PooledOffsetStripExprCircuit p 1 1 where
  router := fun _ => ⟨0, by decide⟩
  cls := fun _ => ⟨0, by decide⟩
  shared := fun _ => .div .varX .varY
  offset := fun _ => 0

theorem smartPooledCircuit_maxDepth (p : ℕ) :
    (smartPooledCircuit p).maxDepth = 1 := by
  unfold PooledOffsetStripExprCircuit.maxDepth
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [smartPooledCircuit, RatExpr.depth]
  · exact Finset.le_sup
      (f := fun k : Fin 1 => ((smartPooledCircuit p).shared k).depth)
      (Finset.mem_univ ⟨0, by decide⟩)

theorem smartPooledCircuit_maxDeg {p : ℕ} [Fact p.Prime] :
    (smartPooledCircuit p).toPolyCircuit.maxDeg = 1 := by
  unfold PooledOffsetStripCircuit.maxDeg PooledOffsetStripExprCircuit.toPolyCircuit
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro _ _; simp [smartPooledCircuit, RatExpr.toRat]
  · refine le_trans ?_ (Finset.le_sup
      (f := fun k : Fin 1 =>
        max ((smartPooledCircuit p).shared k).toRat.1.totalDegree
          ((smartPooledCircuit p).shared k).toRat.2.totalDegree)
      (Finset.mem_univ ⟨0, by decide⟩))
    simp [smartPooledCircuit, RatExpr.toRat]

theorem smartPooledCircuit_evalOpt {p : ℕ} [Fact p.Prime] (x y : ZMod p) (hy : y ≠ 0) :
    (smartPooledCircuit p).evalOpt x y = some (x * y⁻¹) := by
  simp [PooledOffsetStripExprCircuit.evalOpt, smartPooledCircuit, RatExpr.evalOpt, hy,
    div_eq_mul_inv]

/-- **Paul's Anomalous `n = p` Loophole Test (`pooled_offset_strip_anomalous_n_eq_p_collapse`):**
Proves that our pooled-strip floor genuinely relies on `n ≠ p` (via `j0_sameSheet_crossShiftPoly_not_isZeroOnCurve`)
and cleanly collapses to **`K = 1, B = 1, maxDeg = 1, maxDepth = 1`** when `n = p`:
1. Universal additive group `(ZMod p, +)` (`g ≠ 0`);
2. Any anomalous group isomorphism `φ : A ≃+ ZMod p`;
3. Smart's universal non-split `ℤ/p²ℤ` lift `PadicTwoClockFloor.oneClockNonSplitExt`;
4. Concrete anomalous elliptic curve `WeakCurveEdge.anomCurve5` (`#E(𝔽_5) = 5 = p`, acting on the
   post-isomorphism additive coordinate `anomCurve5Iso (x • anomG5)`). -/
theorem pooled_offset_strip_anomalous_n_eq_p_collapse :
    (∀ {p : ℕ} [Fact p.Prime] (g : ZMod p), g ≠ 0 →
      (anomalousPooledCircuit p g).toPolyCircuit.maxDeg = 1 ∧
      (anomalousPooledCircuit p g).maxDepth = 1 ∧
      ∀ (x : ℕ) (y : ZMod p),
        (anomalousPooledCircuit p g).evalOpt (x • g) y = some (x : ZMod p)) ∧
    (∀ {p : ℕ} [Fact p.Prime] {A : Type} [AddCommGroup A] (φ : A ≃+ ZMod p) (G : A), G ≠ 0 →
      ∀ (x : ℕ) (y : ZMod p),
        (anomalousPooledCircuit p (φ G)).evalOpt (φ (x • G)) y = some (x : ZMod p)) ∧
    (∀ {p : ℕ} [hp : Fact p.Prime],
      let ext := PadicTwoClockFloor.oneClockNonSplitExt hp.out
      ¬ ext.Splits ∧
      (smartPooledCircuit p).toPolyCircuit.maxDeg = 1 ∧
      (smartPooledCircuit p).maxDepth = 1 ∧
      ∀ (gLift : ZMod (p ^ 2)), ext.π gLift ≠ 0 →
        ∀ (m : ZMod p) (pLift : ZMod (p ^ 2)),
          ext.π pLift = m • ext.π gLift →
            (smartPooledCircuit p).evalOpt
              (PadicTwoClockFloor.smartExtract ext pLift)
              (PadicTwoClockFloor.smartExtract ext gLift) = some m) ∧
    (let g5 := WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5;
      WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
      Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
      addOrderOf WeakCurveEdge.anomG5 = 5 ∧
      (anomalousPooledCircuit 5 g5).toPolyCircuit.maxDeg = 1 ∧
      (anomalousPooledCircuit 5 g5).maxDepth = 1 ∧
      ∀ (x : ℕ) (y : ZMod 5),
        (anomalousPooledCircuit 5 g5).evalOpt
          (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ g hg
    refine ⟨anomalousPooledCircuit_maxDeg g, anomalousPooledCircuit_maxDepth p g, fun x y => ?_⟩
    rw [anomalousPooledCircuit_evalOpt g hg, WeakCurveEdge.additive_dlog_linear_formula g hg x (x • g) rfl]
  · intro p _ A _ φ G hG x y
    have hlin := WeakCurveEdge.anomalous_group_dlog_via_iso φ G hG x (x • G) rfl
    rw [anomalousPooledCircuit_evalOpt (φ G) hlin.1, hlin.2]
  · intro p hp
    have hdich := (PadicTwoClockFloor.padic_two_clock_dichotomy.{0} hp.out).1
    refine ⟨hdich.1, smartPooledCircuit_maxDeg, smartPooledCircuit_maxDepth p, ?_⟩
    intro gLift hG m pLift hP
    have hne : PadicTwoClockFloor.smartExtract
        (PadicTwoClockFloor.oneClockNonSplitExt hp.out) gLift ≠ 0 := by
      rw [PadicTwoClockFloor.smartExtract_oneClockNonSplitExt hp.out gLift]; exact hG
    rw [smartPooledCircuit_evalOpt _ _ hne, hdich.2 gLift hG m pLift hP]
  · have hw := WeakCurveEdge.weak_anomalous_curve_witness
    have hφG : WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5 ≠ 0 :=
      (WeakCurveEdge.anomalous_group_dlog_via_iso WeakCurveEdge.anomCurve5Iso
        WeakCurveEdge.anomG5 WeakCurveEdge.anomG5_ne_zero 0 0 (by simp)).1
    refine ⟨hw.1, hw.2.1, hw.2.2.1, anomalousPooledCircuit_maxDeg _,
      anomalousPooledCircuit_maxDepth _ _, fun x y => ?_⟩
    rw [anomalousPooledCircuit_evalOpt _ hφG, hw.2.2.2 x]

/-! ### 4C. Smooth `#E = 6` Loophole Test (`K = 1, B = 5, maxDeg = 0, maxDepth = 0`) -/

/-- Explicit **`K = 1, B = 5, maxDeg = 0, maxDepth = 0`** pooled offset circuit solving exact ECDLP
on smooth `#E = 6 = 2 * 3` (`WeakCurveEdge.smoothCurve5`) directly on **raw affine `(x, y)`**! -/
def smoothCurve5PooledCircuit : PooledOffsetStripExprCircuit 5 1 5 where
  router := fun xy => ⟨xy.2.val, xy.2.val_lt⟩
  cls := fun _ => ⟨0, by decide⟩
  shared := fun _ => .const 0
  offset := fun j =>
    match j.val with
    | 0 => 3
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | _ => 5

theorem smoothCurve5PooledCircuit_maxDepth : smoothCurve5PooledCircuit.maxDepth = 0 := by
  apply Nat.le_zero.mp
  unfold PooledOffsetStripExprCircuit.maxDepth
  rw [Finset.sup_le_iff]
  intro k _
  simp [smoothCurve5PooledCircuit, RatExpr.depth]

theorem smoothCurve5PooledCircuit_maxDeg :
    smoothCurve5PooledCircuit.toPolyCircuit.maxDeg = 0 := by
  apply Nat.le_zero.mp
  unfold PooledOffsetStripCircuit.maxDeg PooledOffsetStripExprCircuit.toPolyCircuit
  rw [Finset.sup_le_iff]
  intro k _
  simp [smoothCurve5PooledCircuit, RatExpr.toRat]

/-- **Smooth `#E = 6` Loophole Test (`pooled_offset_strip_smooth_collapse`):**
On `WeakCurveEdge.smoothCurve5` (`y² = x³ + 7` over `𝔽_5`, `#E(𝔽_5) = 6 = 2 * 3`),
`smoothCurve5PooledCircuit` uses **`K = 1` trivial formula (`0`), `B = 5` offsets, `maxDeg = 0`,
`maxDepth = 0`** to solve exact ECDLP directly on raw affine `(x, y)`! -/
theorem pooled_offset_strip_smooth_collapse :
    WeakCurveEdge.smoothCurve5.Δ ≠ 0 ∧
    Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
    ¬ Nat.Prime (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point) ∧
    smoothCurve5PooledCircuit.toPolyCircuit.maxDeg = 0 ∧
    smoothCurve5PooledCircuit.maxDepth = 0 ∧
    ∀ m : ℕ, 1 ≤ m → m < 6 →
      ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
        m • WeakCurveEdge.smoothG5 = .some x y hns ∧
        smoothCurve5PooledCircuit.evalOpt x y = some (m : ZMod 5) := by
  rcases lsb_strip_bridge_paul_loophole_test.2 with ⟨_, _, _, _, _, hseval⟩
  have hw := WeakCurveEdge.weak_smooth_curve_witness
  refine ⟨hw.1, hw.2.1, hw.2.2.1, smoothCurve5PooledCircuit_maxDeg,
    smoothCurve5PooledCircuit_maxDepth, ?_⟩
  intro m hm1 hm6
  obtain ⟨x, y, hns, hpt, hfb, _, _⟩ := hseval m hm1 hm6
  refine ⟨x, y, hns, hpt, ?_⟩
  have hcurve : y ^ 2 = x ^ 3 + 7 := (WeakCurveEdge.smoothCurve5_equation_iff x y).mp hns.1
  have hall : ∀ (x' y' : ZMod 5), y' ^ 2 = x' ^ 3 + 7 →
      (x' = 4 ∧ y' = 1) ∨ (x' = 3 ∧ y' = 3) ∨ (x' = 2 ∧ y' = 0) ∨
      (x' = 3 ∧ y' = 2) ∨ (x' = 4 ∧ y' = 4) := by decide
  have hcheck : ∀ (x₀ y₀ : ZMod 5) (m₀ : ℕ),
      x = x₀ → y = y₀ → smoothCurve5FullBitCircuit.evalOpt x₀ y₀ = some (m : ZMod 5) →
      smoothCurve5FullBitCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
      smoothCurve5PooledCircuit.evalOpt x₀ y₀ = some (m₀ : ZMod 5) →
      smoothCurve5PooledCircuit.evalOpt x y = some (m : ZMod 5) := by
    intro x₀ y₀ m₀ hx hy hm_eq hm₀_eq hp_eq
    subst hx; subst hy
    have hcast : (m₀ : ZMod 5) = (m : ZMod 5) := Option.some.inj (hm₀_eq.symm.trans hm_eq)
    rwa [← hcast]
  rcases hall x y hcurve with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcheck 4 1 1 rfl rfl hfb (by decide) (by decide)
  · exact hcheck 3 3 2 rfl rfl hfb (by decide) (by decide)
  · exact hcheck 2 0 3 rfl rfl hfb (by decide) (by decide)
  · exact hcheck 3 2 4 rfl rfl hfb (by decide) (by decide)
  · exact hcheck 4 4 5 rfl rfl hfb (by decide) (by decide)

/-! ### 4D. Honest Scope Contrast With Arbitrary Per-Strip Linear Combiners (Sketch 17 §2.3 Diagnostic) -/

/-- **Per-Strip Linear Combiner Over `S` Shared Wires (`PerStripLinearCombinerCircuit p S B`):**
Models the Sketch 17 §2.3 attacker who shares `S` low-degree wires `w_0, ..., w_{S-1}` across
`B` strips, but allows EVERY strip `j : Fin B` to pick **`S + 1` arbitrary coefficients**
`(c_{j, 0}, c_{j, 1}, ..., c_{j, S})` outputting `bias j + ∑ r : Fin S, coef j r * w_r(x, y)`. -/
structure PerStripLinearCombinerCircuit (p S B : ℕ) where
  router : ZMod p × ZMod p → Fin B
  wires : Fin S → MvPolynomial (Fin 2) (ZMod p)
  bias : Fin B → ZMod p
  coef : Fin B → Fin S → ZMod p

namespace PerStripLinearCombinerCircuit

noncomputable def maxWireDeg {p S B : ℕ} (C : PerStripLinearCombinerCircuit p S B) : ℕ :=
  Finset.univ.sup fun r : Fin S => (C.wires r).totalDegree

noncomputable def eval {p S B : ℕ} (C : PerStripLinearCombinerCircuit p S B)
    (x y : ZMod p) : ZMod p :=
  let j := C.router (x, y)
  C.bias j + ∑ r : Fin S, C.coef j r * MvPolynomial.eval ![x, y] (C.wires r)

end PerStripLinearCombinerCircuit

private theorem poly_natDegree_sum_le_local {p : ℕ} {α : Type*} (s : Finset α)
    (f : α → (ZMod p)[X]) (B : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ B) :
    (∑ i ∈ s, f i).natDegree ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (Polynomial.natDegree_add_le _ _)
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private theorem finite_field_lagrange_interp {p : ℕ} [Fact p.Prime]
    (T : Finset ℕ) (x v : ℕ → ZMod p)
    (hinj : ∀ a ∈ T, ∀ b ∈ T, x a = x b → a = b) (S : ℕ) (hcard : T.card ≤ S + 1) :
    ∃ (c₀ : ZMod p) (c : Fin S → ZMod p),
      ∀ t ∈ T, c₀ + ∑ r : Fin S, c r * (x t) ^ (r.val + 1) = v t := by
  classical
  let L : (ZMod p)[X] :=
    ∑ t ∈ T, Polynomial.C (v t) *
      ∏ u ∈ T.erase t, (Polynomial.C ((x t - x u)⁻¹) * (Polynomial.X - Polynomial.C (x u)))
  have hdeg : L.natDegree ≤ S := by
    apply poly_natDegree_sum_le_local
    intro t ht
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    rw [Polynomial.natDegree_C, zero_add]
    have hprod_deg :
        (∏ u ∈ T.erase t, (Polynomial.C ((x t - x u)⁻¹) * (Polynomial.X - Polynomial.C (x u)))).natDegree ≤
          (T.erase t).card := by
      have h1 := Polynomial.natDegree_prod_le (T.erase t)
        (fun u => Polynomial.C ((x t - x u)⁻¹) * (Polynomial.X - Polynomial.C (x u)))
      have hsum1 : ∑ u ∈ T.erase t,
          (Polynomial.C ((x t - x u)⁻¹) * (Polynomial.X - Polynomial.C (x u))).natDegree ≤
          ∑ _u ∈ T.erase t, 1 := by
        apply Finset.sum_le_sum
        intro u _
        refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le Polynomial.natDegree_X_le (by simp))
      have hsum2 : ∑ _u ∈ T.erase t, (1 : ℕ) = (T.erase t).card := by simp
      omega
    have herase : (T.erase t).card = T.card - 1 := Finset.card_erase_of_mem ht
    omega
  refine ⟨L.coeff 0, fun r => L.coeff (r.val + 1), fun t₀ ht₀ => ?_⟩
  have heval_sum : L.eval (x t₀) =
      L.coeff 0 + ∑ r : Fin S, L.coeff (r.val + 1) * (x t₀) ^ (r.val + 1) := by
    rw [Polynomial.eval_eq_sum_range' (n := S + 1) (by omega), Finset.sum_range_succ']
    rw [pow_zero, mul_one, add_comm, ← Fin.sum_univ_eq_sum_range]
  rw [← heval_sum]
  dsimp only [L]
  rw [Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single t₀]
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hones : ∏ u ∈ T.erase t₀,
        (Polynomial.C ((x t₀ - x u)⁻¹) * (Polynomial.X - Polynomial.C (x u))).eval (x t₀) = 1 := by
      refine Finset.prod_eq_one fun u hu => ?_
      have hne_u : u ≠ t₀ := (Finset.mem_erase.mp hu).1
      have huT : u ∈ T := (Finset.mem_erase.mp hu).2
      have hsub_ne : x t₀ - x u ≠ 0 := sub_ne_zero.mpr fun heq => hne_u (hinj t₀ ht₀ u huT heq).symm
      simp [inv_mul_cancel₀ hsub_ne]
    rw [hones, mul_one]
  · intro t ht hne
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hmem : t₀ ∈ T.erase t := Finset.mem_erase.mpr ⟨hne.symm, ht₀⟩
    have hprod0 : ∏ u ∈ T.erase t,
        (Polynomial.C ((x t - x u)⁻¹) * (Polynomial.X - Polynomial.C (x u))).eval (x t₀) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [hprod0, mul_zero]
  · intro hnot; exact absurd ht₀ hnot

private theorem j0PtX_eq_or_sub {p n : ℕ} [Fact p.Prime] {b : ZMod p}
    {G : (j0AffCurve p b).Point} (hord : addOrderOf G = n)
    {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (h1n : m₁ < n) (h2 : 1 ≤ m₂) (h2n : m₂ < n)
    (hX : j0PtX G m₁ = j0PtX G m₂) :
    m₁ = m₂ ∨ m₁ = n - m₂ := by
  obtain ⟨hns₁, hP₁, _⟩ := j0Pt_spec_pooled hord h1 h1n
  obtain ⟨hns₂, hP₂, _⟩ := j0Pt_spec_pooled hord h2 h2n
  have hiff := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hns₁) (h₂ := hns₂)).mp hX
  rw [← hP₁, ← hP₂] at hiff
  rcases hiff with heq | hneg
  · left
    rcases le_total m₁ m₂ with hle | hle
    · have hsub : (m₂ - m₁) • G = 0 := by
        have hadd : (m₂ - m₁) • G + m₁ • G = m₂ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ m₂ - m₁ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (m₂ - m₁) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hsub : (m₁ - m₂) • G = 0 := by
        have hadd : (m₁ - m₂) • G + m₂ • G = m₁ • G := by rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [← heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      have hdvd : n ∣ m₁ - m₂ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsub
      rcases Nat.eq_zero_or_pos (m₁ - m₂) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  · right
    have hsum : (m₁ + m₂) • G = 0 := by rw [add_nsmul, hneg, neg_add_cancel]
    have hdvd : n ∣ m₁ + m₂ := by rw [← hord]; exact addOrderOf_dvd_of_nsmul_eq_zero hsum
    rcases hdvd with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq0 : q = 0
      · subst hq0; omega
      · by_cases hq2 : 2 ≤ q
        · have := Nat.mul_le_mul_left n hq2; omega
        · omega
    subst hq1; omega

/-- **Honest Sketch 17 Contrast — Exact Interpolation Upper Bound for Per-Strip Linear Combiners
(`arbitrary_linear_combiner_interpolation_upper_bound`):**
Contrasts our exponential `K`-formula + `B`-offset lower bound against **arbitrary per-strip linear
combiners** over `S` shared wires (`PerStripLinearCombinerCircuit p S B`):
using ONLY the `S` shared monomial wires `X^1, X^2, ..., X^S` (`maxWireDeg ≤ S`), exact ECDLP on
ANY odd-order `j = 0` curve (`n = 2 * h + 1 ≥ 3`) is solved identically with
**`B = 2 * ((h + S) / (S + 1))`** strips (`≈ ⌈(n - 1) / (S + 1)⌉`, matching Sketch 17 §2.3)!
(Notice why `PooledOffsetStripCircuit` prevents this collapse all the way to `B · K ≤ 2^{251}`:
fixing `K` shared formulas with only `B` additive offsets leaves `0` per-strip linear slope degrees
of freedom!) -/
theorem arbitrary_linear_combiner_interpolation_upper_bound {p n S : ℕ} [Fact p.Prime]
    {b : ZMod p} {G : (j0AffCurve p b).Point}
    (hn_odd : n % 2 = 1) (hn3 : 3 ≤ n) (hord : addOrderOf G = n) :
    let h := (n - 1) / 2
    let q := (h + S) / (S + 1)
    ∃ C : PerStripLinearCombinerCircuit p S (2 * q),
      C.maxWireDeg ≤ S ∧
      ∀ m : ℕ, 1 ≤ m → m < n → C.eval (j0PtX G m) (j0PtY G m) = (m : ZMod p) := by
  classical
  intro h q
  have hS_pos : 0 < S + 1 := by omega
  have h2h : 2 * h = n - 1 := by omega
  have hq_pos : 1 ≤ q := by
    have hh1 : 1 ≤ h := by omega
    have : S + 1 ≤ h + S := by omega
    exact Nat.div_pos this hS_pos
  have hhq : h ≤ q * (S + 1) := by
    have hdiv : (S + 1) * q + (h + S) % (S + 1) = h + S := Nat.div_add_mod (h + S) (S + 1)
    have hmod : (h + S) % (S + 1) < S + 1 := Nat.mod_lt (h + S) hS_pos
    have hmul : q * (S + 1) = (S + 1) * q := mul_comm _ _
    omega
  have hdiv_lt_q : ∀ t : ℕ, t < h → t / (S + 1) < q := fun t ht =>
    (Nat.div_lt_iff_lt_mul hS_pos).mpr (by omega)
  -- Partition `[1, h]` into `q` blocks `0..q-1` and `[h+1, 2h]` into `q` blocks `q..2q-1`, each of size `≤ S + 1`!
  let idxOf : ℕ → Fin (2 * q) := fun m =>
    if hm : 1 ≤ m ∧ m < n then
      if hmh : m ≤ h then
        ⟨(m - 1) / (S + 1), by have := hdiv_lt_q (m - 1) (by omega); omega⟩
      else
        ⟨q + (m - h - 1) / (S + 1), by have := hdiv_lt_q (m - h - 1) (by omega); omega⟩
    else ⟨0, by omega⟩
  have hidx_lo : ∀ m : ℕ, 1 ≤ m → m ≤ h → (idxOf m).val = (m - 1) / (S + 1) := by
    intro m hm1 hmh
    dsimp only [idxOf]
    split_ifs <;> first | rfl | omega
  have hidx_hi : ∀ m : ℕ, h < m → m < n → (idxOf m).val = q + (m - h - 1) / (S + 1) := by
    intro m hmh hmn
    dsimp only [idxOf]
    split_ifs <;> first | rfl | omega
  have hidx_hi_ge : ∀ m : ℕ, h < m → m < n → q ≤ (idxOf m).val := fun m hmh hmn => by
    rw [hidx_hi m hmh hmn]; exact Nat.le_add_right q _
  let block : Fin (2 * q) → Finset ℕ := fun j =>
    (Finset.Icc 1 (n - 1)).filter fun m => idxOf m = j
  have hblock_card : ∀ j : Fin (2 * q), (block j).card ≤ S + 1 := by
    intro j
    by_cases hj : j.val < q
    · have hsub : block j ⊆ Finset.Icc (j.val * (S + 1) + 1) (j.val * (S + 1) + (S + 1)) := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hm_i := Finset.mem_Icc.mp hmf.1
        have hval := congrArg Fin.val hmf.2
        by_cases hmh : m ≤ h
        · rw [hidx_lo m hm_i.1 hmh] at hval
          have hdiv : (S + 1) * ((m - 1) / (S + 1)) + (m - 1) % (S + 1) = m - 1 :=
            Nat.div_add_mod (m - 1) (S + 1)
          have hmod : (m - 1) % (S + 1) < S + 1 := Nat.mod_lt (m - 1) hS_pos
          rw [hval] at hdiv
          have hmul : (S + 1) * j.val = j.val * (S + 1) := mul_comm _ _
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hge := hidx_hi_ge m (by omega) (by omega)
          omega
      calc (block j).card
          ≤ (Finset.Icc (j.val * (S + 1) + 1) (j.val * (S + 1) + (S + 1))).card :=
            Finset.card_le_card hsub
        _ = S + 1 := by rw [Nat.card_Icc]; omega
    · have hsub : block j ⊆
          Finset.Icc (h + (j.val - q) * (S + 1) + 1) (h + (j.val - q) * (S + 1) + (S + 1)) := by
        intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hm_i := Finset.mem_Icc.mp hmf.1
        have hval := congrArg Fin.val hmf.2
        by_cases hmh : m ≤ h
        · rw [hidx_lo m hm_i.1 hmh] at hval
          have hlt := hdiv_lt_q (m - 1) (by omega)
          omega
        · rw [hidx_hi m (by omega) (by omega)] at hval
          have hqeq : (m - h - 1) / (S + 1) = j.val - q := by omega
          have hdiv : (S + 1) * ((m - h - 1) / (S + 1)) + (m - h - 1) % (S + 1) = m - h - 1 :=
            Nat.div_add_mod (m - h - 1) (S + 1)
          have hmod : (m - h - 1) % (S + 1) < S + 1 := Nat.mod_lt (m - h - 1) hS_pos
          rw [hqeq] at hdiv
          have hmul : (S + 1) * (j.val - q) = (j.val - q) * (S + 1) := mul_comm _ _
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc (block j).card
          ≤ (Finset.Icc (h + (j.val - q) * (S + 1) + 1)
              (h + (j.val - q) * (S + 1) + (S + 1))).card :=
            Finset.card_le_card hsub
        _ = S + 1 := by rw [Nat.card_Icc]; omega
  have hblock_inj : ∀ j : Fin (2 * q),
      ∀ a ∈ block j, ∀ b' ∈ block j, j0PtX G a = j0PtX G b' → a = b' := by
    intro j a ha b' hb' hX
    have haf := Finset.mem_filter.mp ha
    have hbf := Finset.mem_filter.mp hb'
    have ha_i := Finset.mem_Icc.mp haf.1
    have hb_i := Finset.mem_Icc.mp hbf.1
    rcases j0PtX_eq_or_sub hord ha_i.1 (by omega) hb_i.1 (by omega) hX with heq | hsub
    · exact heq
    · -- Both `a` and `b'` lie in the SAME half (`≤ h` or `> h`), so `a + b' ≠ n`!
      have hidx_eq : (idxOf a).val = (idxOf b').val :=
        congrArg Fin.val (haf.2.trans hbf.2.symm)
      by_cases hah : a ≤ h <;> by_cases hbh : b' ≤ h
      · omega
      · have hlt : (idxOf a).val < q := by
          rw [hidx_lo a ha_i.1 hah]; exact hdiv_lt_q (a - 1) (by omega)
        have hge : q ≤ (idxOf b').val := hidx_hi_ge b' (by omega) (by omega)
        omega
      · have hge : q ≤ (idxOf a).val := hidx_hi_ge a (by omega) (by omega)
        have hlt : (idxOf b').val < q := by
          rw [hidx_lo b' hb_i.1 hbh]; exact hdiv_lt_q (b' - 1) (by omega)
        omega
      · omega
  have hinterp : ∀ j : Fin (2 * q),
      ∃ (c₀ : ZMod p) (c : Fin S → ZMod p),
        ∀ m ∈ block j, c₀ + ∑ r : Fin S, c r * (j0PtX G m) ^ (r.val + 1) = (m : ZMod p) :=
    fun j => finite_field_lagrange_interp (block j) (j0PtX G) (fun m => (m : ZMod p))
      (hblock_inj j) S (hblock_card j)
  choose biasFn coefFn hfit using hinterp
  let routeFn : ZMod p × ZMod p → Fin (2 * q) := fun xy =>
    if hex : ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ (j0PtX G m, j0PtY G m) = xy then
      idxOf (Classical.choose hex)
    else ⟨0, by omega⟩
  let C : PerStripLinearCombinerCircuit p S (2 * q) :=
    { router := routeFn
      wires := fun r => MvPolynomial.X 0 ^ (r.val + 1)
      bias := biasFn
      coef := coefFn }
  refine ⟨C, ?_, ?_⟩
  · unfold PerStripLinearCombinerCircuit.maxWireDeg
    rw [Finset.sup_le_iff]
    intro r _
    dsimp only [C]
    have hpow : ∀ e : ℕ, ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ e).totalDegree ≤ e := by
      intro e
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 := by
          unfold MvPolynomial.X
          exact le_trans (MvPolynomial.totalDegree_monomial_le _ 1) (by simp)
        omega
    exact le_trans (hpow (r.val + 1)) (by omega)
  · intro m hm1 hmn
    unfold PerStripLinearCombinerCircuit.eval
    dsimp only [C]
    have hex : ∃ m' : ℕ, 1 ≤ m' ∧ m' < n ∧
        (j0PtX G m', j0PtY G m') = (j0PtX G m, j0PtY G m) := ⟨m, hm1, hmn, rfl⟩
    have hroute : routeFn (j0PtX G m, j0PtY G m) = idxOf m := by
      dsimp only [routeFn]
      simp only [hex, ↓reduceDIte]
      have hs := Classical.choose_spec hex
      rw [j0Pt_pair_injective hord hs.1 hs.2.1 hm1 hmn hs.2.2]
    rw [hroute]
    have hm_block : m ∈ block (idxOf m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, by omega⟩, rfl⟩
    have heval_w : ∀ r : Fin S,
        MvPolynomial.eval ![j0PtX G m, j0PtY G m]
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod p)) ^ (r.val + 1)) =
          (j0PtX G m) ^ (r.val + 1) := fun r => by
      simp [map_pow]
    simp_rw [heval_w]
    exact hfit (idxOf m) m hm_block

/-! ### 4E. Wave 25C Unified Capstone (`wave25c_pooled_strip_bridge_master`) -/

/-- **Wave 25C Unified Capstone — Pooled Same-Strip Difference Cancellation Shatters Smuggler #1's
`k = 128` Single-Strip Wall to `B = 2^{160}` (and `B · K ≤ 2^{251}`)
(`wave25c_pooled_strip_bridge_master`):**
Unites ALL FOUR sections into a single kernel-verified theorem:
1. **Section 1 (Cauchy–Schwarz Pooling & `(K, δ)` Shift Pigeonhole):**
   * Exact integer Cauchy–Schwarz same-strip pair floor `S.card * (S.card - B) ≤ 2 * B * |sameStripPairs|`;
   * Two-level pooled pigeonhole `n - 1 - B ≤ 2 * K * B * |W_{k₀, δ₀}|` with zero `mod n` wrap-around.
2. **Section 2 (General Prime-Order `j = 0` Pooled Offset & Class-Scaled Affine Floors):**
   * On EVERY non-anomalous (`n ≠ p`, `n < 2 * p`) prime-order `j = 0` curve:
     `n - 1 - 3 * B ≤ 2 * K * B * (12 * D + 2)` (and `n - 1 - B ≤ 2 * K * B * (12 * D + 2)` when `n < p`).
3. **Section 3 (Bitcoin `secp256k1` & All-Five `secp384k1` Concrete Milestones):**
   * `secp256k1`: `B = 2^{128}, K = 1 → D > 2^{122}, depth ≥ 123`;
     `B = 2^{160}, K = 1 → D > 2^{90}, depth ≥ 91`;
     `B = 2^{160}, K = 2^{16} → D > 2^{74}, depth ≥ 75`;
     `B = 2^{200}, K = 2^{16} → D > 2^{34}, depth ≥ 35`;
     `B = 2^{240}, K = 1 → D > 2^{10}, depth ≥ 11`;
     AND general regime `B ≤ 2^{254}, K * B ≤ 2^{251} → 2^{255} < 24 * K * B * D ∧ 1 ≤ D`!
   * ALL FIVE `secp384k1` candidates: `B = 2^{192}, K = 1 → D > 2^{186}, depth ≥ 187`;
     `B = 2^{256}, K = 2^{16} → D > 2^{106}, depth ≥ 107`!
4. **Section 4 (Sharpness, Paul's Loophole Tests & Honest Linear-Combiner Contrast):**
   * Sharp `B = n - 1` `K = 1, deg = 0, depth = 0` upper bound on Bitcoin's `secp256k1`;
   * Paul's `n = p` collapse (`K = 1, B = 1, deg = 1, depth = 1`) on Smart's `oneClockNonSplitExt`
     and `WeakCurveEdge.anomCurve5`;
   * Smooth `#E = 6` collapse (`K = 1, B = 5, deg = 0, depth = 0`) on `WeakCurveEdge.smoothCurve5`;
   * Honest per-strip linear-combiner interpolation upper bound (`S` shared monomial wires at
     `B = 2 * (((n - 1) / 2 + S) / (S + 1))`). -/
theorem wave25c_pooled_strip_bridge_master :
    -- Section 1: Exact Cauchy–Schwarz pooled same-strip pair floor & (K, δ) pigeonhole
    ((∀ {B : ℕ} (S : Finset ℕ) (router : ℕ → Fin B),
        S.card * (S.card - B) ≤ 2 * B * (pooledSameStripPairs S router).card) ∧
      (∀ {n K B : ℕ}, 3 ≤ n → 1 ≤ K → ∀ (router : ℕ → Fin B) (cls : Fin B → Fin K),
        ∃ (k₀ : Fin K) (δ₀ : ℕ), δ₀ ∈ Finset.Icc 1 (n - 2) ∧
          n - 1 - B ≤ 2 * K * B * (pooledWitnessSet n router cls k₀ δ₀).card)) ∧
    -- Section 2: General non-anomalous prime-order j = 0 pooled offset & affine floors
    (∀ {p n K B : ℕ} [Fact p.Prime], 5 ≤ p → ∀ {b : ZMod p}, b ≠ 0 →
        ∀ {G : (j0AffCurve p b).Point}, Nat.Prime n → 3 < n → addOrderOf G = n →
        n ≠ p → n < 2 * p → 1 ≤ K →
        (∀ C : PooledOffsetStripCircuit p K B, C.SolvesJ0Exact G n →
          n - 1 - 3 * B ≤ 2 * K * B * (12 * C.maxDeg + 2) ∧
          (n < p → n - 1 - B ≤ 2 * K * B * (12 * C.maxDeg + 2))) ∧
        (∀ C : PooledAffineStripCircuit p K B,
          (∀ m, 1 ≤ m → m < n → C.evalOpt (j0PtX G m) (j0PtY G m) = some (m : ZMod p)) →
          n - 1 - 3 * B ≤ 2 * K * B * (12 * C.maxDeg + 2) ∧
          (n < p → n - 1 - B ≤ 2 * K * B * (12 * C.maxDeg + 2)))) ∧
    -- Section 3: Concrete Bitcoin secp256k1 & all-five 384-bit secp384k1 milestones
    (((∀ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (2 ^ 128),
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          2 ^ 122 < E.toPolyCircuit.maxDeg ∧ 123 ≤ E.maxDepth) ∧
        (∀ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (2 ^ 160),
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          2 ^ 90 < E.toPolyCircuit.maxDeg ∧ 91 ≤ E.maxDepth) ∧
        (∀ E : PooledOffsetStripExprCircuit Secp256k1.p (2 ^ 16) (2 ^ 160),
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          2 ^ 74 < E.toPolyCircuit.maxDeg ∧ 75 ≤ E.maxDepth) ∧
        (∀ E : PooledOffsetStripExprCircuit Secp256k1.p (2 ^ 16) (2 ^ 200),
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          2 ^ 34 < E.toPolyCircuit.maxDeg ∧ 35 ≤ E.maxDepth) ∧
        (∀ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (2 ^ 240),
          (∀ m, 1 ≤ m → m < Secp256k1.n →
            E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
          2 ^ 10 < E.toPolyCircuit.maxDeg ∧ 11 ≤ E.maxDepth) ∧
        (∀ {K B : ℕ}, 1 ≤ K → 1 ≤ B → B ≤ 2 ^ 254 → K * B ≤ 2 ^ 251 →
          ∀ C : PooledOffsetStripCircuit Secp256k1.p K B,
            (∀ m, 1 ≤ m → m < Secp256k1.n →
              C.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) →
            2 ^ 255 < 24 * K * B * C.maxDeg ∧ 1 ≤ C.maxDeg)) ∧
      (∀ (c : Secp384k1CurveFloor.J0CurveParams)
          (_hc : c ∈ Secp384k1CurveFloor.allSecp384k1Candidates)
          [Fact c.p.Prime] (_hn : Nat.Prime c.n)
          (G : c.curve.toAffine.Point) (_hG_ne : G ≠ 0) (_hG_ord : c.n • G = 0),
          (∀ E : PooledOffsetStripExprCircuit c.p 1 (2 ^ 192),
            E.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n →
            2 ^ 186 < E.toPolyCircuit.maxDeg ∧ 187 ≤ E.maxDepth) ∧
          (∀ E : PooledOffsetStripExprCircuit c.p (2 ^ 16) (2 ^ 256),
            E.SolvesJ0Exact (b := (c.b : ZMod c.p)) G c.n →
            2 ^ 106 < E.toPolyCircuit.maxDeg ∧ 107 ≤ E.maxDepth))) ∧
    -- Section 4: Sharp B = n - 1 collapse + Paul's n = p & smooth #E = 6 tests + linear-combiner contrast
    ((∃ E : PooledOffsetStripExprCircuit Secp256k1.p 1 (Secp256k1.n - 1),
        E.toPolyCircuit.maxDeg = 0 ∧ E.maxDepth = 0 ∧
        ∀ m, 1 ≤ m → m < Secp256k1.n →
          E.evalOpt (AlgebraicFloor.ptX m) (AlgebraicFloor.ptY m) = some (m : ZMod Secp256k1.p)) ∧
      (let g5 := WeakCurveEdge.anomCurve5Iso WeakCurveEdge.anomG5;
        WeakCurveEdge.anomCurve5.Δ ≠ 0 ∧
        Fintype.card WeakCurveEdge.anomCurve5.toAffine.Point = 5 ∧
        (anomalousPooledCircuit 5 g5).toPolyCircuit.maxDeg = 1 ∧
        (anomalousPooledCircuit 5 g5).maxDepth = 1 ∧
        ∀ (x : ℕ) (y : ZMod 5),
          (anomalousPooledCircuit 5 g5).evalOpt
            (WeakCurveEdge.anomCurve5Iso (x • WeakCurveEdge.anomG5)) y = some (x : ZMod 5)) ∧
      (Fintype.card WeakCurveEdge.smoothCurve5.toAffine.Point = 2 * 3 ∧
        smoothCurve5PooledCircuit.toPolyCircuit.maxDeg = 0 ∧
        smoothCurve5PooledCircuit.maxDepth = 0 ∧
        ∀ m : ℕ, 1 ≤ m → m < 6 →
          ∃ (x y : ZMod 5) (hns : WeakCurveEdge.smoothCurve5.toAffine.Nonsingular x y),
            m • WeakCurveEdge.smoothG5 = .some x y hns ∧
            smoothCurve5PooledCircuit.evalOpt x y = some (m : ZMod 5)) ∧
      (∀ {p n S : ℕ} [Fact p.Prime] {b : ZMod p} {G : (j0AffCurve p b).Point},
        n % 2 = 1 → 3 ≤ n → addOrderOf G = n →
        ∃ C : PerStripLinearCombinerCircuit p S (2 * (((n - 1) / 2 + S) / (S + 1))),
          C.maxWireDeg ≤ S ∧
          ∀ m, 1 ≤ m → m < n → C.eval (j0PtX G m) (j0PtY G m) = (m : ZMod p))) := by
  refine ⟨⟨fun S router => pooled_sameStrip_pairs_ge S router, ?_⟩, ?_, ⟨?_, ?_⟩,
    ⟨secp256k1_pooled_offset_strip_trivial_at_n_sub_1, ?_, ?_, ?_⟩⟩
  · intro n K B hn3 hK router cls
    obtain ⟨k₀, δ₀, hδ, _, hlin⟩ := exists_class_shift_with_many_pooled_pairs hn3 hK router cls
    exact ⟨k₀, δ₀, hδ, hlin⟩
  · intro p n K B _ hp5 b hb G hn_prime hn3 hord hn_ne_p hn_lt_2p hK
    refine ⟨fun C hC => ?_, fun C hC =>
      j0_pooled_affine_strip_deg_floor hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p hK C hC⟩
    have hbnd := j0_pooled_offset_strip_deg_floor hp5 hb hn_prime hn3 hord hn_ne_p hn_lt_2p hK C hC
    exact ⟨hbnd.1.2, fun hlt => (hbnd.2 hlt).2⟩
  · rcases secp256k1_pooled_offset_strip_milestones with ⟨h128, h160, h160k, h200k, h240, hreg⟩
    exact ⟨h128, h160, h160k, h200k, h240, fun hK hB hB254 hKB C hC =>
      ⟨(hreg hK hB hB254 hKB C hC).1, (hreg hK hB hB254 hKB C hC).2.2⟩⟩
  · intro c hc _ hn G hG_ne hG_ord
    have hm := secp384k1_pooled_offset_strip_milestones c hc hn G hG_ne hG_ord
    exact ⟨hm.1, hm.2.1⟩
  · rcases pooled_offset_strip_anomalous_n_eq_p_collapse.2.2.2 with
      ⟨hΔ, hcard, _, hdeg, hdep, heval⟩
    exact ⟨hΔ, hcard, hdeg, hdep, heval⟩
  · rcases pooled_offset_strip_smooth_collapse with ⟨_, hcard, _, hdeg, hdep, heval⟩
    exact ⟨hcard, hdeg, hdep, heval⟩
  · intro p n S _ b G hodd hn3 hord
    exact arbitrary_linear_combiner_interpolation_upper_bound hodd hn3 hord

end Section4SharpnessLoopholeAndCapstone

end RhoFloor.PooledStripBridgeFloor
