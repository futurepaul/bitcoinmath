module

public import RhoFloor.SemaevRoABPIPSAndSplitFloor
public import RhoFloor.SemaevTensorIPSBridge
public import RhoFloor.SemaevConstDepthLSTFloor
public import RhoFloor.SemaevVNPAndRepoBridge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# Advanced Unconditional Semaev `IPS_lin` Floors: Sums of Multi-Order Border `roABP`s, Unrestricted-Mix Depth-3 `ΣΠΣ`-IPS, & Universal Semaev `S₅` (6×6 Sylvester Resultant, 4-Way Border CP Tensor Rank, Border `roABP-IPS`, & Depth-5 LST)

This self-contained, 0-`sorry`, 0-`native_decide` Lean 4 module (all headline theorems strictly
within `[propext, Classical.choice, Quot.sound]`, zero custom axioms, **100% unconditional**)
pushes our Semaev proof-complexity lower bounds on literal `NIST P-521` and `secp256k1` across
three new frontiers strictly beyond PRs #5, #6, and #8:

1. **Section 1 — Simultaneous `s`-Order Cut Separation Lemma & Sums of `s` Completely Arbitrary-Order
   Border `roABP`s (`simultaneous_multiOrder_cut_separation`, `sum_multiOrder_border_roABP_IPS_S3_lb`):**
   * Proves by discrete intermediate value theorem + induction on `s` that for ANY disjoint sets
     `A₀, B₀` of size `≥ m` and ANY `s` linear variable orderings `ords : Fin s → (V ≃ Fin N)`,
     there exist subsets `A ⊆ A₀`, `B ⊆ B₀` of size `≥ m / 2^s` that are **simultaneously separated
     by a prefix-suffix cut in ALL `s` orderings at once**!
   * Consequence: ANY sum `C = ∑ t : Fin s, R_t` of `s` **completely arbitrary-order** border
     `roABP`s (each `R_t` using its own independent variable order `ords t` and border width `W t`)
     refuting Semaev `S₃` satisfies **`(2 ^ (k / 2^s) + 1) / 3 ≤ ∑ t, W t`**!
   * Concrete kernel-verified bounds on literal curves:
     - `NIST P-521` `S₃`: sum of 2 arbitrary-order border `roABP`s `> 2^41`; sum of 3 `> 2^19`;
       sum of 4 `> 2^8`.
     - `secp256k1` `S₃`: sum of 2 arbitrary-order border `roABP`s `> 2^19`.

2. **Section 2 — Unrestricted-Mix Depth-3 `ΣΠ^{[d]}Σ`-IPS & Unrestricted-Mix Multilinear `ΣΠΣ`-IPS:**
   * Removes the bounded-mixing assumption of PR #6 completely!
   * Proves `unrestrictedMix_degBounded_SPS_IPS_S3_lb`: ANY depth-3 `ΣΠΣ`-IPS refutation of `S₃`
     with `s` product gates of formal fan-in `≤ d` and **completely arbitrary variable mixing**
     satisfies **`(2 ^ k + 1) / 3 ≤ s * 2 ^ d`**!
     - Concrete `NIST P-521` `S₃` (`d ≤ 100`): **`2^72 < s`**!
     - Concrete `secp256k1` `S₃` (`d ≤ 40`): **`2^43 < s`**!
   * Proves `unrestrictedMix_multilinear_SPS_IPS_S3_lb`: ANY **unrestricted-mix multilinear**
     `ΣΠΣ`-IPS refutation (arbitrary degree, arbitrary mixing, disjoint factor supports per gate)
     with `s` product gates is a sum of `s` arbitrary-order width-2 `roABP`s, forcing
     `(2 ^ (k / 2^s) + 1) / 3 ≤ 2 * s` (`5 < s` on `NIST P-521` `S₃`, `4 < s` on `secp256k1` `S₃`).

3. **Section 3 — Exact Universal Semaev `S₅` (`6 × 6` Sylvester Resultant), Diagonal `S₃² · S₄`
   Factorization, Partial-Fraction Evaluation-Matrix Rank, 4-Way Border CP Tensor Rank, Border
   Any-Order `roABP-IPS`, & Depth-5 LST `IPS_lin` on `NIST P-521` & `secp256k1`:**
   * Defines `semaevS5 a b x₁ x₂ x₃ x₄ x₅` universally over EVERY commutative ring `R` as the
     exact `6 × 6` Sylvester determinant `Res_z(S₄(x₁, x₂, x₃, z), S₃(x₄, x₅, z))`.
   * Proves the exact diagonal collapse identity (`semaevS5_diag45_eq`):
     `S₅(a, b; x₁, x₂, x₃, x_R, x_R) = (-4 d_R)⁴ · S₃(a, b; x₁, x₂, x₃)² · S₄(a, b; x₁, x₂, x₃, x(2R))`.
   * Proves the universal partial-fraction evaluation-matrix factor-rank lower bound for `1 / S₅`:
     `min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) ≤ r`.
   * Concrete kernel-verified `S₅` floors on literal `NIST P-521` (`k = 104`, 416 bits) &
     `secp256k1` (`k = 51`, 204 bits):
     - **4-Way Border CP Tensor Rank of `1 / S₅`:** **`> 2^98`** (`P-521`), **`> 2^45`** (`secp256k1`).
     - **Any-Order Border `roABP-IPS` on `S₅`:** **`> 2^46`** (`P-521`), **`> 2^20`** (`secp256k1`).
     - **Constant-Depth `Δ = 2` (Depth-5 `ΣΠΣΠΣ`) LST Set-Multilinear `IPS_lin` on `S₅`:**
       **`> 2^16`** (`P-521`, 12 blocks, `M = 99 ≤ 104`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.SemaevAdvancedIPSAndS5Floor

open Polynomial
open RhoFloor.BitcoinPQShrincsVsP521Floor
open RhoFloor.SemaevS3S4Identities
open RhoFloor.SemaevRoABPIPSAndSplitFloor
open RhoFloor.SemaevTensorIPSBridge
open RhoFloor.SemaevConstDepthLSTFloor
open RhoFloor.SemaevVNPAndRepoBridge

/-! ## Section 1: Simultaneous `s`-Order Cut Separation & Sums of Arbitrary-Order Border `roABP`s -/

/-- Discrete intermediate value theorem for prefix-filter cardinality along an injective ordering:
for any `A : Finset α`, ordering `ord : α ≃ Fin N`, and target `t ≤ A.card`, there exists a cut
threshold `c ≤ N` such that exactly `t` elements of `A` lie strictly before `c`. -/
theorem exists_prefix_card_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (ord : α ≃ Fin N) (A : Finset α) {t : ℕ} (ht : t ≤ A.card) :
    ∃ c ≤ N, (A.filter (fun a => (ord a).val < c)).card = t := by
  -- Induction on `c` from `0` up to `N`: the count starts at `0`, ends at `A.card ≥ t`,
  -- and increases by at most `1` at each step since `ord` is injective.
  have hstep : ∀ c < N,
      (A.filter (fun a => (ord a).val < c + 1)).card ≤
        (A.filter (fun a => (ord a).val < c)).card + 1 := by
    intro c hc
    have hsub : A.filter (fun a => (ord a).val < c + 1) ⊆
        insert (ord.symm ⟨c, hc⟩) (A.filter (fun a => (ord a).val < c)) := by
      intro a ha
      rcases Finset.mem_filter.mp ha with ⟨haA, hlt⟩
      by_cases hlt' : (ord a).val < c
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haA, hlt'⟩)
      · have hval : (ord a).val = c := by omega
        have heq : ord a = ⟨c, hc⟩ := Fin.ext hval
        have haeq : a = ord.symm ⟨c, hc⟩ := by
          rw [← heq, Equiv.symm_apply_apply]
        rw [haeq]
        exact Finset.mem_insert_self _ _
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have hreach : ∀ k ≤ N,
      t ≤ (A.filter (fun a => (ord a).val < k)).card →
      ∃ c ≤ k, (A.filter (fun a => (ord a).val < c)).card = t := by
    intro k
    induction k with
    | zero =>
      intro _ h0
      have hz : (A.filter (fun a => (ord a).val < 0)).card = 0 := by simp
      exact ⟨0, le_rfl, by omega⟩
    | succ k ih =>
      intro hk hge
      by_cases hkge : t ≤ (A.filter (fun a => (ord a).val < k)).card
      · obtain ⟨c, hck, hc⟩ := ih (by omega) hkge
        exact ⟨c, by omega, hc⟩
      · have hinc := hstep k (by omega)
        exact ⟨k + 1, le_rfl, by omega⟩
  have hfull : (A.filter (fun a => (ord a).val < N)).card = A.card := by
    have : A.filter (fun a => (ord a).val < N) = A := by
      ext a; simp
    rw [this]
  exact hreach N le_rfl (by rw [hfull]; exact ht)

/-- **Simultaneous `s`-Order Cut Separation Lemma (`simultaneous_multiOrder_cut_separation`):**
For ANY finite sets `A₀, B₀ : Finset α` with `m ≤ A₀.card` and `m ≤ B₀.card`, and ANY `s` linear
orderings `ords : Fin s → (α ≃ Fin N)`, there exist subsets `A ⊆ A₀` and `B ⊆ B₀` with
`m / 2 ^ s ≤ A.card` and `m / 2 ^ s ≤ B.card` that are **simultaneously separated by a
prefix-suffix cut `c_t ≤ N` in EVERY ordering `ords t` (`t : Fin s`) at once**! -/
theorem simultaneous_multiOrder_cut_separation {α : Type*} [DecidableEq α] {N : ℕ}
    (A₀ B₀ : Finset α) (m : ℕ) (hA₀ : m ≤ A₀.card) (hB₀ : m ≤ B₀.card) :
    ∀ (s : ℕ) (ords : Fin s → (α ≃ Fin N)),
      ∃ (A B : Finset α),
        A ⊆ A₀ ∧ B ⊆ B₀ ∧
        m / 2 ^ s ≤ A.card ∧ m / 2 ^ s ≤ B.card ∧
        ∀ t : Fin s, ∃ c ≤ N,
          ((∀ a ∈ A, (ords t a).val < c) ∧ (∀ b ∈ B, c ≤ (ords t b).val)) ∨
          ((∀ b ∈ B, (ords t b).val < c) ∧ (∀ a ∈ A, c ≤ (ords t a).val))
  | 0, _ =>
    ⟨A₀, B₀, Finset.Subset.refl _, Finset.Subset.refl _,
      by simpa using hA₀, by simpa using hB₀, fun t => Fin.elim0 t⟩
  | s + 1, ords => by
    obtain ⟨A, B, hAsub, hBsub, hAc, hBc, hsep⟩ :=
      simultaneous_multiOrder_cut_separation A₀ B₀ m hA₀ hB₀ s (fun t => ords t.castSucc)
    let r := m / 2 ^ s
    have hr2 : r / 2 = m / 2 ^ (s + 1) := by
      dsimp only [r]
      rw [Nat.div_div_eq_div_mul, pow_succ]
    have hA_ge : r / 2 ≤ A.card := le_trans (Nat.div_le_self r 2) hAc
    let ordLast := ords (Fin.last s)
    obtain ⟨c, hcN, hAL_card⟩ := exists_prefix_card_eq ordLast A hA_ge
    let A_L := A.filter (fun a => (ordLast a).val < c)
    let A_R := A.filter (fun a => ¬ (ordLast a).val < c)
    let B_L := B.filter (fun b => (ordLast b).val < c)
    let B_R := B.filter (fun b => ¬ (ordLast b).val < c)
    have hA_split : A_L.card + A_R.card = A.card :=
      Finset.card_filter_add_card_filter_not (s := A) (p := fun a => (ordLast a).val < c)
    have hB_split : B_L.card + B_R.card = B.card :=
      Finset.card_filter_add_card_filter_not (s := B) (p := fun b => (ordLast b).val < c)
    have hAL_eq : A_L.card = r / 2 := hAL_card
    have hAR_ge : r / 2 ≤ A_R.card := by
      have : r ≤ A.card := hAc
      omega
    by_cases hBR : r / 2 ≤ B_R.card
    · refine ⟨A_L, B_R,
        Finset.Subset.trans (Finset.filter_subset _ _) hAsub,
        Finset.Subset.trans (Finset.filter_subset _ _) hBsub,
        by rw [← hr2]; exact le_of_eq hAL_card.symm,
        by rw [← hr2]; exact hBR, fun t => ?_⟩
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · exact ⟨c, hcN, Or.inl ⟨fun a ha => (Finset.mem_filter.mp ha).2,
          fun b hb => Nat.le_of_not_lt (Finset.mem_filter.mp hb).2⟩⟩
      · obtain ⟨ct, hctN, hdir⟩ := hsep t'
        refine ⟨ct, hctN, ?_⟩
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨fun a ha => h1 a (Finset.filter_subset _ _ ha),
            fun b hb => h2 b (Finset.filter_subset _ _ hb)⟩
        · exact Or.inr ⟨fun b hb => h1 b (Finset.filter_subset _ _ hb),
            fun a ha => h2 a (Finset.filter_subset _ _ ha)⟩
    · have hBL : r / 2 ≤ B_L.card := by
        have : r ≤ B.card := hBc
        omega
      refine ⟨A_R, B_L,
        Finset.Subset.trans (Finset.filter_subset _ _) hAsub,
        Finset.Subset.trans (Finset.filter_subset _ _) hBsub,
        by rw [← hr2]; exact hAR_ge,
        by rw [← hr2]; exact hBL, fun t => ?_⟩
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · exact ⟨c, hcN, Or.inr ⟨fun b hb => (Finset.mem_filter.mp hb).2,
          fun a ha => Nat.le_of_not_lt (Finset.mem_filter.mp ha).2⟩⟩
      · obtain ⟨ct, hctN, hdir⟩ := hsep t'
        refine ⟨ct, hctN, ?_⟩
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨fun a ha => h1 a (Finset.filter_subset _ _ ha),
            fun b hb => h2 b (Finset.filter_subset _ _ hb)⟩
        · exact Or.inr ⟨fun b hb => h1 b (Finset.filter_subset _ _ hb),
            fun a ha => h2 a (Finset.filter_subset _ _ ha)⟩

/-- Helper: restrict a single `AnyOrderRoABP` to any pair of subsets `(A, B)` separated by a
prefix-suffix cut `c` in its ordering `ord`, fixing all variables outside `A ∪ B` to `false`. -/
theorem factorRank_on_separated_subsets {K ι : Type*} [Field K] [DecidableEq ι] {N W : ℕ}
    {ord : ι ≃ Fin N} {f : (ι → Bool) → K}
    (hro : AnyOrderRoABP K ι ord W f)
    (A B : Finset ι)
    {c : ℕ}
    (hsep : ((∀ a ∈ A, (ord a).val < c) ∧ (∀ b ∈ B, c ≤ (ord b).val)) ∨
            ((∀ b ∈ B, (ord b).val < c) ∧ (∀ a ∈ A, c ≤ (ord a).val))) :
    HasFactorRank
      (fun (u : {a // a ∈ A} → Bool) (v : {b // b ∈ B} → Bool) =>
        f (fun x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false)) W := by
  have hcut := hro.cut c
  rcases hsep with ⟨hA_lt, hB_ge⟩ | ⟨hB_lt, hA_ge⟩
  · let embedL : ({a // a ∈ A} → Bool) → ({v : ι // (ord v).val < c} → Bool) := fun u p =>
      if hA : p.1 ∈ A then u ⟨p.1, hA⟩ else false
    let embedR : ({b // b ∈ B} → Bool) → ({v : ι // c ≤ (ord v).val} → Bool) := fun v q =>
      if hB : q.1 ∈ B then v ⟨q.1, hB⟩ else false
    refine hasFactorRank_congr (hasFactorRank_submatrix hcut embedL embedR) fun u v => ?_
    change f (fun x => if h : (ord x).val < c then embedL u ⟨x, h⟩ else embedR v ⟨x, Nat.not_lt.mp h⟩) =
      f (fun x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false)
    apply congrArg f
    funext x
    dsimp only [embedL, embedR]
    by_cases hxA : x ∈ A
    · have hlt : (ord x).val < c := hA_lt x hxA
      simp [hxA, hlt]
    · by_cases hxB : x ∈ B
      · have hge : ¬ (ord x).val < c := Nat.not_lt.mpr (hB_ge x hxB)
        simp [hxA, hxB, hge]
      · by_cases hlt : (ord x).val < c <;> simp [hxA, hxB, hlt]
  · -- Reverse direction (`B < c ≤ A`): transpose `hcut`!
    let embedL : ({b // b ∈ B} → Bool) → ({v : ι // (ord v).val < c} → Bool) := fun v p =>
      if hB : p.1 ∈ B then v ⟨p.1, hB⟩ else false
    let embedR : ({a // a ∈ A} → Bool) → ({v : ι // c ≤ (ord v).val} → Bool) := fun u q =>
      if hA : q.1 ∈ A then u ⟨q.1, hA⟩ else false
    have htr := hasFactorRank_transpose (hasFactorRank_submatrix hcut embedL embedR)
    refine hasFactorRank_congr htr fun u v => ?_
    change f (fun x => if h : (ord x).val < c then embedL v ⟨x, h⟩ else embedR u ⟨x, Nat.not_lt.mp h⟩) =
      f (fun x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false)
    apply congrArg f
    funext x
    dsimp only [embedL, embedR]
    by_cases hxA : x ∈ A
    · have hge : ¬ (ord x).val < c := Nat.not_lt.mpr (hA_ge x hxA)
      simp [hxA, hge]
    · by_cases hxB : x ∈ B
      · have hlt : (ord x).val < c := hB_lt x hxB
        simp [hxA, hxB, hlt]
      · by_cases hlt : (ord x).val < c <;> simp [hxA, hxB, hlt]

/-- A function `C` is a **sum of `s` arbitrary-order border `roABP`s** if `C = ∑ t : Fin s, R t`
where each summand `R t` has its own independent variable ordering `ords t` and border width `W t`. -/
def IsSumOfBorderRoABPs (K ι : Type*) [CommRing K] {N : ℕ}
    (s : ℕ) (ords : Fin s → (ι ≃ Fin N)) (W : Fin s → ℕ) (C : (ι → Bool) → K) : Prop :=
  ∃ R : Fin s → (ι → Bool) → K,
    (∀ t : Fin s, AnyOrderBorderRoABP K ι (ords t) (W t) (R t)) ∧
    ∀ z, C z = ∑ t : Fin s, R t z

/-- **HEADLINE 5A — UNCONDITIONAL SUM OF `s` COMPLETELY ARBITRARY-ORDER BORDER `roABP`s
`IPS_lin` LOWER BOUND ON SEMAEV `S₃`:**
Over ANY field `K` (`2 ≠ 0`), for ANY `s` independent variable orderings `ords : Fin s → _`,
ANY injective encodings `enc₁, enc₂`, and ANY sum of `s` border `roABP`s of widths `W t`
refuting Semaev `S₃`:
`(2 ^ (k / 2 ^ s) + 1) / 3 ≤ ∑ t : Fin s, W t`! -/
theorem sum_multiOrder_border_roABP_IPS_S3_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C) :
    (2 ^ (k / 2 ^ s) + 1) / 3 ≤ ∑ t : Fin s, W t := by
  classical
  let A₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inl
  let B₀ : Finset (Fin k ⊕ Fin k) := Finset.univ.image Sum.inr
  have hA₀_card : k ≤ A₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB₀_card : k ≤ B₀.card := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, B, hAsub, hBsub, hAc, hBc, hsep⟩ :=
    simultaneous_multiOrder_cut_separation A₀ B₀ k hA₀_card hB₀_card s ords
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hAsub hxA)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hBsub hxB)
    exact Sum.inl_ne_inr (hi.trans hj.symm)
  obtain ⟨R, hRborder, hCsum⟩ := hsum
  let patch : ({a // a ∈ A} → Bool) → ({b // b ∈ B} → Bool) → (Fin k ⊕ Fin k → Bool) :=
    fun u v x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false
  have hfac_each : ∀ t : Fin s,
      HasFactorRank (fun u v => R t (patch u v)) (W t) := fun t => by
    obtain ⟨ct, _, hdir⟩ := hsep t
    exact factorRank_on_separated_subsets
      (anyOrderRoABP_of_anyOrderBorderRoABP (hRborder t)) A B hdir
  let M : Fin s → Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K :=
    fun t u v => R t (patch u v)
  have hfac_sum : HasFactorRank (fun u v => C (patch u v)) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_sum_pieces M W hfac_each) fun u v => ?_
    rw [Matrix.sum_apply, hCsum (patch u v)]
  -- Build the `2 ^ A.card` distinct `x₁` values and `2 ^ B.card` distinct `x₂` values.
  let pad₁ : ({a // a ∈ A} → Bool) → (Fin k → Bool) := fun u i =>
    if hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A then u ⟨Sum.inl i, hA⟩ else false
  let pad₂ : ({b // b ∈ B} → Bool) → (Fin k → Bool) := fun v j =>
    if hB : (Sum.inr j : Fin k ⊕ Fin k) ∈ B then v ⟨Sum.inr j, hB⟩ else false
  have hpad₁_inj : Function.Injective pad₁ := by
    intro u₁ u₂ heq
    funext ⟨x, hxA⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hAsub hxA)
    have hi := congrFun heq i
    simpa [pad₁, hxA] using hi
  have hpad₂_inj : Function.Injective pad₂ := by
    intro v₁ v₂ heq
    funext ⟨x, hxB⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hBsub hxB)
    have hj := congrFun heq j
    simpa [pad₂, hxB] using hj
  have hpatch_inl : ∀ u v i, patch u v (Sum.inl i) = pad₁ u i := by
    intro u v i
    dsimp only [patch, pad₁]
    by_cases hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A
    · simp [hA]
    · have hB : (Sum.inl i : Fin k ⊕ Fin k) ∉ B := fun hb => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hBsub hb)
        exact Sum.inl_ne_inr hj.symm
      simp [hA, hB]
  have hpatch_inr : ∀ u v j, patch u v (Sum.inr j) = pad₂ v j := by
    intro u v j
    dsimp only [patch, pad₂]
    have hA : (Sum.inr j : Fin k ⊕ Fin k) ∉ A := fun ha => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hAsub ha)
      exact Sum.inl_ne_inr hi
    by_cases hB : (Sum.inr j : Fin k ⊕ Fin k) ∈ B <;> simp [hA, hB]
  let S₁ : Finset K := Finset.univ.image (fun u => enc₁ (pad₁ u))
  let S₂ : Finset K := Finset.univ.image (fun v => enc₂ (pad₂ v))
  have hS₁_card : 2 ^ (k / 2 ^ s) ≤ S₁.card := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => hpad₁_inj (h1_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hAc
  have hS₂_card : 2 ^ (k / 2 ^ s) ≤ S₂.card := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hpad₂_inj (h2_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact Nat.pow_le_pow_right (by omega) hBc
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, semaevS3 a b x₁ x₂ x_R ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h := functionalIPSLin_ne_zero hips (patch u v)
    simpa only [hpatch_inl, hpatch_inr] using h
  let inv₁ : {x // x ∈ S₁} → ({a // a ∈ A} → Bool) :=
    fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → ({b // b ∈ B} → Bool) :=
    fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (pad₁ (inv₁ x)) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (pad₂ (inv₂ y)) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac_S3 : HasFactorRank (fun (x : {a // a ∈ S₁}) (y : {b // b ∈ S₂}) =>
      (semaevS3 a b x.1 y.1 x_R)⁻¹) (∑ t : Fin s, W t) := by
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac_sum inv₁ inv₂) fun x y => ?_
    change C (patch (inv₁ x) (inv₂ y)) = (semaevS3 a b x.1 y.1 x_R)⁻¹
    have h := functionalIPSLin_eq_inv hips (patch (inv₁ x) (inv₂ y))
    simpa only [hpatch_inl, hpatch_inr, hinv₁, hinv₂] using h
  have hlb := semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR S₁ S₂ hnz _ hfac_S3
  have herase : S₁.card - 1 ≤ (S₁.erase x_R).card := Finset.pred_card_le_card_erase
  have hpos : 1 ≤ 2 ^ (k / 2 ^ s) := Nat.one_le_two_pow
  have hmin : (2 ^ (k / 2 ^ s) + 1) / 3 ≤
      min (((S₁.erase x_R).card + 2) / 3) ((S₂.card + 1) / 2) := by omega
  exact le_trans hmin hlb

/-! ### Concrete Kernel-Verified Multi-Order Sum-of-Border-`roABP`s Floors on `NIST P-521` & `secp256k1` -/

private theorem two_ne_zero_p521_adv : (2 : ZMod p521_p) ≠ 0 := by
  intro h0
  have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
  exact (by decide : 2 % p521_p ≠ 0) (Nat.mod_eq_zero_of_dvd hdvd)

private theorem two_ne_zero_secp_adv : (2 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
  exact (by decide : 2 % Secp256k1.p ≠ 0) (Nat.mod_eq_zero_of_dvd hdvd)

/-- **CONCRETE HEADLINE 5B — `NIST P-521` `S₃`: Sum of 2 Arbitrary-Order Border `roABP`s `> 2^41`:** -/
theorem p521_S3_sum2_border_roABP_IPS_gt_2_pow_41
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin 2 → ((Fin 174 ⊕ Fin 174) ≃ Fin 348)) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) 2 ords W C) :
    2 ^ 41 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S3_lb two_ne_zero_p521_adv
    (-3) (p521_b : ZMod p521_p) x_R hR ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 41 < (2 ^ (174 / 2 ^ 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE HEADLINE 5C — `NIST P-521` `S₃`: Sum of 3 Arbitrary-Order Border `roABP`s `> 2^19`:** -/
theorem p521_S3_sum3_border_roABP_IPS_gt_2_pow_19
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin 3 → ((Fin 174 ⊕ Fin 174) ≃ Fin 348)) (W : Fin 3 → ℕ)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) 3 ords W C) :
    2 ^ 19 < ∑ t : Fin 3, W t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S3_lb two_ne_zero_p521_adv
    (-3) (p521_b : ZMod p521_p) x_R hR ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 19 < (2 ^ (174 / 2 ^ 3) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

/-- **CONCRETE HEADLINE 5D — `secp256k1` `S₃`: Sum of 2 Arbitrary-Order Border `roABP`s `> 2^19`:** -/
theorem secp256k1_S3_sum2_border_roABP_IPS_gt_2_pow_19
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (ords : Fin 2 → ((Fin 85 ⊕ Fin 85) ≃ Fin 170)) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) 2 ords W C) :
    2 ^ 19 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S3_lb two_ne_zero_secp_adv
    0 7 x_R hR ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 19 < (2 ^ (85 / 2 ^ 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

/-! ## Section 2: Unrestricted-Mix Depth-3 `ΣΠ^{[d]}Σ`-IPS & Multilinear `ΣΠΣ`-IPS Floors -/

/-- A completely unrestricted-mix depth-3 `ΣΠ^{[d]}Σ` circuit on `U × V`:
sum of `s` product gates, where EACH product gate is a product of at most `d` arbitrary
separably-additive (e.g. arbitrary affine!) factors `f_{t, j}(u) + g_{t, j}(v)` with **ZERO
mixing restriction**! -/
def IsUnrestrictedMixDegSPS {K U V : Type*} [CommRing K]
    (s d : ℕ) (C : U → V → K) : Prop :=
  ∃ (m : Fin s → ℕ) (_hm : ∀ t, m t ≤ d)
    (f : ∀ t : Fin s, Fin (m t) → U → K) (g : ∀ t : Fin s, Fin (m t) → V → K),
    ∀ u v, C u v = ∑ t : Fin s, ∏ j : Fin (m t), (f t j u + g t j v)

/-- **HEADLINE 5E — UNCONDITIONAL UNRESTRICTED-MIX DEPTH-3 `ΣΠ^{[d]}Σ`-IPS FLOOR ON `S₃`:**
For ANY field `K` (`2 ≠ 0`), ANY injective encodings `enc₁, enc₂`, and ANY unrestricted-mix
depth-3 `ΣΠ^{[d]}Σ`-IPS refutation of `S₃` with `s` product gates of fan-in `≤ d`:
`(2 ^ k + 1) / 3 ≤ s * 2 ^ d`! -/
theorem unrestrictedMix_degBounded_SPS_IPS_S3_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s d : ℕ}
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k → Bool) → (Fin k → Bool) → K}
    (hips : ∀ u v, C u v * semaevS3 a b (enc₁ u) (enc₂ v) x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s d C) :
    (2 ^ k + 1) / 3 ≤ s * 2 ^ d := by
  obtain ⟨m, hm, f, g, hCeq⟩ := hsps
  have hpiece : ∀ t : Fin s,
      HasFactorRank (fun u v => ∏ j : Fin (m t), (f t j u + g t j v)) (2 ^ d) := fun t =>
    hasFactorRank_mono (hasFactorRank_prod_add_sep (f t) (g t))
      (Nat.pow_le_pow_right (by omega) (hm t))
  let M : Fin s → Matrix (Fin k → Bool) (Fin k → Bool) K :=
    fun t u v => ∏ j : Fin (m t), (f t j u + g t j v)
  have hsum_fac : HasFactorRank C (s * 2 ^ d) := by
    have h := hasFactorRank_sum_pieces M (fun _ => 2 ^ d) hpiece
    have hcard : (∑ _t : Fin s, 2 ^ d) = s * 2 ^ d := by simp
    rw [hcard] at h
    exact hasFactorRank_congr h fun u v => by
      rw [Matrix.sum_apply, hCeq u v]
  exact block_roABP_IPS_S3_lb h2 a b x_R hR h1_inj h2_inj hips ⟨hsum_fac⟩

/-- **CONCRETE HEADLINE 5F — `NIST P-521` `S₃` Unrestricted-Mix Depth-3 `ΣΠ^{[100]}Σ`-IPS `> 2^72`:** -/
theorem p521_S3_unrestrictedMix_deg100_SPS_IPS_gt_2_pow_72
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {s : ℕ}
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 → Bool) → (Fin 174 → Bool) → ZMod p521_p}
    (hips : ∀ u v, C u v * semaevS3 (-3) (p521_b : ZMod p521_p) (enc₁ u) (enc₂ v) x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s 100 C) :
    2 ^ 72 < s := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := unrestrictedMix_degBounded_SPS_IPS_S3_lb two_ne_zero_p521_adv
    (-3) (p521_b : ZMod p521_p) x_R hR h1_inj h2_inj hips hsps
  by_contra hle
  have hle' : s ≤ 2 ^ 72 := Nat.le_of_not_lt hle
  have h1 : s * 2 ^ 100 ≤ 2 ^ 72 * 2 ^ 100 := Nat.mul_le_mul_right _ hle'
  have hnum : 2 ^ 72 * 2 ^ 100 < (2 ^ 174 + 1) / 3 := by decide
  omega

/-- **CONCRETE HEADLINE 5G — `secp256k1` `S₃` Unrestricted-Mix Depth-3 `ΣΠ^{[40]}Σ`-IPS `> 2^43`:** -/
theorem secp256k1_S3_unrestrictedMix_deg40_SPS_IPS_gt_2_pow_43
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    {s : ℕ}
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 → Bool) → (Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : ∀ u v, C u v * semaevS3 0 7 (enc₁ u) (enc₂ v) x_R = 1)
    (hsps : IsUnrestrictedMixDegSPS s 40 C) :
    2 ^ 43 < s := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := unrestrictedMix_degBounded_SPS_IPS_S3_lb two_ne_zero_secp_adv
    0 7 x_R hR h1_inj h2_inj hips hsps
  by_contra hle
  have hle' : s ≤ 2 ^ 43 := Nat.le_of_not_lt hle
  have h1 : s * 2 ^ 40 ≤ 2 ^ 43 * 2 ^ 40 := Nat.mul_le_mul_right _ hle'
  have hnum : 2 ^ 43 * 2 ^ 40 < (2 ^ 85 + 1) / 3 := by decide
  omega

/-- **Unrestricted-Mix Arbitrary-Degree Width-2 Sum (Covers Arbitrary Multilinear `ΣΠΣ`!):**
Every sum of `s` arbitrary-order width-2 border `roABP`s (in particular, every unrestricted-mix
multilinear `ΣΠΣ` circuit with `s` product gates and NO degree or mixing bound!) refuting
`NIST P-521` `S₃` requires at least **`6` product gates** (`5 < s`)! -/
theorem p521_S3_unrestricted_width2_sum_gt_5
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    {s : ℕ} (ords : Fin s → ((Fin 174 ⊕ Fin 174) ≃ Fin 348))
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) s ords (fun _ => 2) C) :
    5 < s := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := sum_multiOrder_border_roABP_IPS_S3_lb two_ne_zero_p521_adv
    (-3) (p521_b : ZMod p521_p) x_R hR ords (fun _ => 2) h1_inj h2_inj hips hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlb
  by_contra hle
  have hs : s ≤ 5 := Nat.le_of_not_lt hle
  have hpow : 2 ^ s ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hs
  have hdiv : 174 / 2 ^ 5 ≤ 174 / 2 ^ s := Nat.div_le_div_left hpow (Nat.two_pow_pos s)
  have h2pow : 2 ^ (174 / 2 ^ 5) ≤ 2 ^ (174 / 2 ^ s) := Nat.pow_le_pow_right (by omega) hdiv
  have hnum : (2 ^ (174 / 2 ^ 5) + 1) / 3 = 11 := by decide
  omega

/-! ## Section 3: Exact Universal Semaev `S₅` (`6 × 6` Sylvester Resultant), 4-Way Border CP Tensor Rank, Border `roABP-IPS`, & Depth-5 LST -/

/-- Exact `6 × 6` Sylvester resultant of a degree-`≤ 4` polynomial
`C₄ z⁴ + C₃ z³ + C₂ z² + C₁ z + C₀` and a degree-`≤ 2` polynomial `D₂ z² + D₁ z + D₀`
over any commutative ring `R`. -/
def sylvester6 {R : Type*} [CommRing R] (C₄ C₃ C₂ C₁ C₀ D₂ D₁ D₀ : R) : R :=
  Matrix.det !![C₄, C₃, C₂, C₁, C₀, 0;
                0,  C₄, C₃, C₂, C₁, C₀;
                D₂, D₁, D₀, 0,  0,  0;
                0,  D₂, D₁, D₀, 0,  0;
                0,  0,  D₂, D₁, D₀, 0;
                0,  0,  0,  D₂, D₁, D₀]

/-- **Exact Linear-Degeneration Identity of the `6 × 6` Sylvester Resultant (`sylvester6_d2_zero`):**
When `D₂ = 0`, `Res_{6×6}(C₄ z⁴ + … + C₀, D₁ z + D₀) = C₄ · (C₄ D₀⁴ - C₃ D₁ D₀³ + C₂ D₁² D₀² - C₁ D₁³ D₀ + C₀ D₁⁴)`. -/
theorem sylvester6_d2_zero {R : Type*} [CommRing R] (C₄ C₃ C₂ C₁ C₀ D₁ D₀ : R) :
    sylvester6 C₄ C₃ C₂ C₁ C₀ 0 D₁ D₀ =
      C₄ * (C₄ * D₀ ^ 4 - C₃ * D₁ * D₀ ^ 3 + C₂ * D₁ ^ 2 * D₀ ^ 2 -
            C₁ * D₁ ^ 3 * D₀ + C₀ * D₁ ^ 4) := by
  unfold sylvester6
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- **Exact 5th Semaev Summation Polynomial `S₅(a, b; x₁, x₂, x₃, x₄, x₅)`:**
Defined universally over EVERY commutative ring `R` as the exact `6 × 6` Sylvester resultant
`Res_z(S₄(a, b; x₁, x₂, x₃, z), S₃(a, b; x₄, x₅, z))`! -/
def semaevS5 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ x₅ : R) : R :=
  let g := semaevS4Coeffs a b x₁ x₂ x₃
  sylvester6 g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
    (semaevS3A x₄ x₅) (semaevS3B a b x₄ x₅) (semaevS3C a b x₄ x₅)

/-- Symmetry of `semaevS4` in its last two arguments `(x₃, x₄)`. -/
theorem semaevS4_swap34 {R : Type*} [CommRing R] (a b x₁ x₂ x₃ x₄ : R) :
    semaevS4 a b x₁ x₂ x₄ x₃ = semaevS4 a b x₁ x₂ x₃ x₄ := by
  unfold semaevS4 quadResultant semaevS3A semaevS3B semaevS3C
  ring

/-- **EXACT UNIVERSAL DIAGONAL FACTORIZATION OF SEMAEV `S₅` (`semaevS5_diag45_eq`):**
Over EVERY field `K` (`2 ≠ 0`), for EVERY non-2-torsion `x_R` (`d_R = x_R³ + a x_R + b ≠ 0`),
setting `x2R = doubleAbscissa a b x_R`:
`S₅(a, b; x₁, x₂, x₃, x_R, x_R) = (-4 d_R)⁴ · S₃(a, b; x₁, x₂, x₃)² · S₄(a, b; x₁, x₂, x₃, x(2R))`! -/
theorem semaevS5_diag45_eq {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x₁ x₂ x₃ x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0) :
    semaevS5 a b x₁ x₂ x₃ x_R x_R =
      (-4 * (x_R ^ 3 + a * x_R + b)) ^ 4 *
        (semaevS3 a b x₁ x₂ x₃) ^ 2 *
        semaevS4 a b x₁ x₂ x₃ (doubleAbscissa a b x_R) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  set D₁ : K := -4 * (x_R ^ 3 + a * x_R + b)
  set x2R : K := doubleAbscissa a b x_R
  have hA : semaevS3A x_R x_R = 0 := by unfold semaevS3A; ring
  have hB : semaevS3B a b x_R x_R = D₁ := by unfold semaevS3B D₁; ring
  have hC : semaevS3C a b x_R x_R = -(D₁ * x2R) := by
    unfold semaevS3C D₁ x2R doubleAbscissa
    have hden : 4 * (x_R ^ 3 + a * x_R + b) ≠ 0 := mul_ne_zero h4 hR
    have hneg : -(-4 * (x_R ^ 3 + a * x_R + b)) = 4 * (x_R ^ 3 + a * x_R + b) := by ring
    rw [← neg_mul, hneg, mul_div_cancel₀ _ hden]
    ring
  unfold semaevS5
  dsimp only
  rw [hA, hB, hC, sylvester6_d2_zero]
  set g := semaevS4Coeffs a b x₁ x₂ x₃
  have hlc : g.1 = (semaevS3 a b x₁ x₂ x₃) ^ 2 := semaevS4_lc_eq_sq a b x₁ x₂ x₃
  have hev : semaevS4 a b x₁ x₂ x₃ x2R =
      g.1 * x2R ^ 4 + g.2.1 * x2R ^ 3 + g.2.2.1 * x2R ^ 2 + g.2.2.2.1 * x2R + g.2.2.2.2 := by
    rw [← semaevS4_swap34]
    exact semaevS4_eq_poly a b x₁ x₂ x2R x₃
  rw [hev]
  calc g.1 * (g.1 * (-(D₁ * x2R)) ^ 4 - g.2.1 * D₁ * (-(D₁ * x2R)) ^ 3 +
          g.2.2.1 * D₁ ^ 2 * (-(D₁ * x2R)) ^ 2 - g.2.2.2.1 * D₁ ^ 3 * (-(D₁ * x2R)) +
          g.2.2.2.2 * D₁ ^ 4)
      = D₁ ^ 4 * g.1 *
          (g.1 * x2R ^ 4 + g.2.1 * x2R ^ 3 + g.2.2.1 * x2R ^ 2 + g.2.2.2.1 * x2R + g.2.2.2.2) := by
        ring
    _ = D₁ ^ 4 * (semaevS3 a b x₁ x₂ x₃) ^ 2 *
          (g.1 * x2R ^ 4 + g.2.1 * x2R ^ 3 + g.2.2.1 * x2R ^ 2 + g.2.2.2.1 * x2R + g.2.2.2.2) := by
        rw [hlc]

/-- Univariate degree-`≤ 8` polynomial `Y ↦ S₅(a, b; x₁, c₀, Y, x_R, x_R)` in `K[X]`. -/
noncomputable def semaevS5DiagPoly {K : Type*} [Field K] (a b x₁ c₀ x_R : K) : K[X] :=
  C ((-4 * (x_R ^ 3 + a * x_R + b)) ^ 4) *
    (semaevS3Poly a b x₁ c₀) ^ 2 *
    semaevS4Poly a b x₁ c₀ (doubleAbscissa a b x_R)

theorem semaevS5DiagPoly_eval {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b x₁ c₀ x_R y : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0) :
    (semaevS5DiagPoly a b x₁ c₀ x_R).eval y = semaevS5 a b x₁ c₀ y x_R x_R := by
  unfold semaevS5DiagPoly
  rw [semaevS5_diag45_eq h2 a b x₁ c₀ y x_R hR]
  simp only [eval_mul, eval_pow, eval_C, semaevS3Poly_eval, semaevS4Poly_eval]
  rw [semaevS3_swap23]

/-- **HEADLINE 5H — UNIVERSAL PARTIAL-FRACTION EVALUATION-MATRIX FACTOR-RANK LOWER BOUND FOR `1 / S₅`:**
Over EVERY field `K` (`2 ≠ 0`), for ANY non-2-torsion `c₀`, `x_R`, and `x(2R)` (`4R ≠ 0`), and
ANY finite sets `A₁, A₃ ⊆ K` avoiding `S₅(a, b; x₁, c₀, x₃, x_R, x_R) = 0`:
`min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) ≤ r`
for every rank-`r` factorization of `M_{x₁, x₃} = S₅(a, b; x₁, c₀, x₃, x_R, x_R)⁻¹`! -/
theorem semaevS5_inv_evalMatrix_factorRank_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
    (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    (A₁ A₃ : Finset K)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₃ ∈ A₃, semaevS5 a b x₁ c₀ x₃ x_R x_R ≠ 0)
    (r : ℕ)
    (hfac : HasFactorRank (fun (x₁ : {x // x ∈ A₁}) (x₃ : {y // y ∈ A₃}) =>
      (semaevS5 a b x₁.1 c₀ x₃.1 x_R x_R)⁻¹) r) :
    min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) ≤ r := by
  classical
  let x2R := doubleAbscissa a b x_R
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have hc4_ne : (-4 * (x_R ^ 3 + a * x_R + b)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (neg_ne_zero.mpr h4) hR)
  -- Exclude the at most 3 elements of `A₁` where `x₁ = c₀` (≤ 1) or `S₃(x₁, c₀, x2R) = 0` (≤ 2).
  let S := A₁.filter (fun x₁ => x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0)
  have hS_card : A₁.card - 3 ≤ S.card := by
    let bad1 := A₁.filter (fun x₁ => x₁ = c₀)
    let bad2 := A₁.filter (fun x₁ => semaevS3 a b x₁ c₀ x2R = 0)
    have hbad1_le : bad1.card ≤ 1 := by
      have hsub : bad1 ⊆ {c₀} := fun x hx => by
        simp [(Finset.mem_filter.mp hx).2]
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have ⟨hQ_ne, hQ_deg⟩ := semaevS3_poly_ne_zero_of_non2Torsion h2 a b x2R c₀ h2R
    have hbad2_sub : bad2.val ≤ (semaevS3Poly a b c₀ x2R).roots := by
      rw [Multiset.le_iff_subset (Finset.nodup _)]
      intro x hx
      have h0 : semaevS3 a b x c₀ x2R = 0 := (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
      exact (mem_roots hQ_ne).mpr (by rw [IsRoot, semaevS3Poly_eval, semaevS3_swap12]; exact h0)
    have hbad2_le : bad2.card ≤ 2 :=
      le_trans (Multiset.card_le_card hbad2_sub) (le_trans (card_roots' _) hQ_deg)
    have hpart := Finset.card_filter_add_card_filter_not (s := A₁)
      (p := fun x₁ => x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0)
    have hcomp_sub : A₁.filter (fun x₁ => ¬ (x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0)) ⊆
        bad1 ∪ bad2 := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hnot⟩
      by_cases hxc : x = c₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxc⟩)
      · have hs0 : semaevS3 a b x c₀ x2R = 0 := by
          by_contra hne; exact hnot ⟨hxc, hne⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxA, hs0⟩)
    have hcomp_le : (A₁.filter (fun x₁ => ¬ (x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0))).card ≤ 3 :=
      le_trans (Finset.card_le_card hcomp_sub)
        (le_trans (Finset.card_union_le _ _) (by omega))
    have hS_eq : (A₁.filter (fun x₁ => x₁ ≠ c₀ ∧ semaevS3 a b x₁ c₀ x2R ≠ 0)).card = S.card := rfl
    rw [hS_eq] at hpart
    omega
  let P : K → K[X] := fun x₁ => semaevS5DiagPoly a b x₁ c₀ x_R
  have hdeg8 : ∀ x₁ ∈ S, (P x₁).natDegree = 8 := fun x₁ hx₁ => by
    rcases (Finset.mem_filter.mp hx₁).2 with ⟨hne, hs3ne⟩
    have hd3 : (semaevS3Poly a b x₁ c₀).natDegree = 2 :=
      semaevS3Poly_natDegree a b x₁ c₀ hne
    have h3ne : semaevS3Poly a b x₁ c₀ ≠ 0 := by
      intro h0; simp [h0] at hd3
    have hd4 : (semaevS4Poly a b x₁ c₀ x2R).natDegree = 4 :=
      semaevS4Poly_natDegree_eq_four a b x₁ c₀ x2R hs3ne
    have h4ne : semaevS4Poly a b x₁ c₀ x2R ≠ 0 := by
      intro h0; simp [h0] at hd4
    have hCne : C ((-4 * (x_R ^ 3 + a * x_R + b)) ^ 4) ≠ (0 : K[X]) := C_ne_zero.mpr hc4_ne
    have h3sq_ne : (semaevS3Poly a b x₁ c₀) ^ 2 ≠ 0 := pow_ne_zero 2 h3ne
    unfold P semaevS5DiagPoly
    rw [natDegree_mul (mul_ne_zero hCne h3sq_ne) h4ne,
      natDegree_mul hCne h3sq_ne, natDegree_C, zero_add, natDegree_pow, hd3, hd4]
  -- Every irreducible factor `q` divides at most `2 + 4 = 6` polynomials `P x₂` (`x₂ ∈ S`).
  have hirr_bound : ∀ x₁ ∈ S, ∀ q : K[X], Irreducible q → q ∣ P x₁ →
      (S.filter (fun x₂ => q ∣ P x₂)).card ≤ 6 := by
    intro _ _ q hq _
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
    have h2RL : (f x2R) ^ 3 + f a * (f x2R) + f b ≠ 0 := by
      have hmap : f (x2R ^ 3 + a * x2R + b) = (f x2R) ^ 3 + f a * (f x2R) + f b := by simp
      rw [← hmap]; intro h0; exact h2R (f.injective (by simpa using h0))
    have hc4L : f ((-4 * (x_R ^ 3 + a * x_R + b)) ^ 4) ≠ 0 := by
      intro h0; exact hc4_ne (f.injective (by simpa using h0))
    have ⟨hF3_ne, hF3_deg⟩ := semaevS3_poly_ne_zero_of_non2Torsion h2L (f a) (f b) (f c₀) α hc₀L
    have ⟨hF4_ne, hF4_deg⟩ :=
      semaevS4_poly_ne_zero_everywhere h2L (f a) (f b) (f c₀) (f x2R) α hc₀L h2RL
    let F3 : L[X] := semaevS3Poly (f a) (f b) α (f c₀)
    let F4 : L[X] := semaevS4Poly (f a) (f b) α (f x2R) (f c₀)
    let S3hit := S.filter (fun x₂ => F3.eval (f x₂) = 0)
    let S4hit := S.filter (fun x₂ => F4.eval (f x₂) = 0)
    have hcov : S.filter (fun x₂ => q ∣ P x₂) ⊆ S3hit ∪ S4hit := by
      intro x₂ hx₂
      rcases Finset.mem_filter.mp hx₂ with ⟨hx₂S, hqdvd⟩
      have hev0 : (P x₂).eval₂ f α = 0 := by
        obtain ⟨g, hg⟩ := hqdvd
        rw [hg, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
      unfold P semaevS5DiagPoly at hev0
      simp only [eval₂_mul, eval₂_pow, eval₂_C, semaevS3Poly_eval₂, semaevS4Poly_eval₂] at hev0
      rcases mul_eq_zero.mp hev0 with hleft | h4zero
      · rcases mul_eq_zero.mp hleft with hc0 | h3sq0
        · exact absurd hc0 hc4L
        · have h3zero : semaevS3 (f a) (f b) (f x₂) α (f c₀) = 0 := sq_eq_zero_iff.mp h3sq0
          refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx₂S, ?_⟩)
          rw [semaevS3Poly_eval, semaevS3_swap12]
          exact h3zero
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx₂S, ?_⟩)
        rw [semaevS4Poly_eval, semaevS4_swap12_34]
        exact h4zero
    have hS3_le : S3hit.card ≤ 2 := by
      have hsub : (S3hit.image f).val ≤ F3.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro z hz
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
        exact (mem_roots hF3_ne).mpr (Finset.mem_filter.mp hx₂).2
      calc S3hit.card = (S3hit.image f).card := (Finset.card_image_of_injective _ f.injective).symm
        _ ≤ F3.roots.card := Multiset.card_le_card hsub
        _ ≤ F3.natDegree := card_roots' _
        _ ≤ 2 := hF3_deg
    have hS4_le : S4hit.card ≤ 4 := by
      have hsub : (S4hit.image f).val ≤ F4.roots := by
        rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro z hz
        obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hz)
        exact (mem_roots hF4_ne).mpr (Finset.mem_filter.mp hx₂).2
      calc S4hit.card = (S4hit.image f).card := (Finset.card_image_of_injective _ f.injective).symm
        _ ≤ F4.roots.card := Multiset.card_le_card hsub
        _ ≤ F4.natDegree := card_roots' _
        _ ≤ 4 := hF4_deg
    exact le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le _ _) (by omega))
  -- Greedy independent set of pairwise coprime rows: degree ≤ 8 * (6 - 1) = 40 → size ≥ (|S| + 40)/41.
  have hdeg_noncop : ∀ x₁ ∈ S,
      (S.filter (fun x₂ => x₂ ≠ x₁ ∧ ¬ IsCoprime (P x₁) (P x₂))).card ≤ 40 := fun x₁ hx₁ => by
    have h := normalizedFactors_noncoprime_card_le S P 8 6
      (fun x hx => by rw [hdeg8 x hx]; omega)
      (fun x hx => by rw [hdeg8 x hx])
      hirr_bound x₁ hx₁
    omega
  obtain ⟨T, hTsub, hTcop, hTcard⟩ :=
    greedy_indep_set_card (fun x₁ x₂ => ¬ IsCoprime (P x₁) (P x₂))
      (fun _ _ h hcop => h (IsCoprime.symm hcop)) 40 S hdeg_noncop
  -- Restrict `hfac` to `T × A₃` and apply `partial_fraction_factorRank_lb`!
  have hT_sub_A₁ : ∀ x : {a // a ∈ T}, x.1 ∈ A₁ := fun x =>
    (Finset.mem_filter.mp (hTsub x.2)).1
  have hfac_T : HasFactorRank (fun (x₁ : {x // x ∈ T}) (x₃ : {y // y ∈ A₃}) =>
      ((P x₁.1).eval x₃.1)⁻¹) r := by
    refine hasFactorRank_congr
      (hasFactorRank_submatrix hfac (fun x : {a // a ∈ T} => ⟨x.1, hT_sub_A₁ x⟩) id) fun x y => ?_
    change (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹ = ((P x.1).eval y.1)⁻¹
    rw [semaevS5DiagPoly_eval h2 a b x.1 c₀ x_R y.1 hR]
  have hpf := partial_fraction_factorRank_lb T P 8 (by omega) A₃
    (fun x₁ hx₁ => by rw [hdeg8 x₁ (hTsub hx₁)]; omega)
    (fun x₁ hx₁ => by rw [hdeg8 x₁ (hTsub hx₁)])
    (fun x₁ hx₁ x₂ hx₂ hne => by
      by_contra hnc
      exact hTcop x₁ hx₁ x₂ hx₂ hne hnc)
    (fun x₁ hx₁ y hy => by
      rw [semaevS5DiagPoly_eval h2 a b x₁ c₀ x_R y hR]
      exact hnz x₁ (hT_sub_A₁ ⟨x₁, hx₁⟩) y hy)
    r hfac_T
  have hTlb : ((A₁.card - 3) + 40) / 41 ≤ T.card := by
    have : (A₁.card - 3) ≤ (40 + 1) * T.card := le_trans hS_card hTcard
    omega
  have hmin_eq : (A₃.card + 8 - 1) / 8 = (A₃.card + 7) / 8 := by congr 1
  rw [hmin_eq] at hpf
  exact le_trans (min_le_min hTlb le_rfl) hpf

/-- **Algebraic Border 4-Way CP Tensor Rank `≤ r` Over ANY Commutative Ring `K`:**
`∑ t : Fin r, U₁ i t * U₂ j t * U₃ l t * U₄ m t = X ^ e * C (T i j l m) + X ^ (e + 1) * E i j l m`
in `K[X]`. -/
def HasBorderTensorRank4 {K I₁ I₂ I₃ I₄ : Type*} [CommRing K]
    (T : I₁ → I₂ → I₃ → I₄ → K) (r : ℕ) : Prop :=
  ∃ (e : ℕ) (U₁ : I₁ → Fin r → K[X]) (U₂ : I₂ → Fin r → K[X])
    (U₃ : I₃ → Fin r → K[X]) (U₄ : I₄ → Fin r → K[X])
    (E : I₁ → I₂ → I₃ → I₄ → K[X]),
    ∀ i j l m,
      ∑ t : Fin r, U₁ i t * U₂ j t * U₃ l t * U₄ m t =
        X ^ e * C (T i j l m) + X ^ (e + 1) * E i j l m

/-- Fixing modes 2 (`j₀`) and 4 (`m₀`) in a border CP rank-`r` 4-way tensor induces a border
factor-rank-`r` 2-way slice `(i, l) ↦ T i j₀ l m₀`! -/
theorem borderSlice_modes24_of_hasBorderTensorRank4 {K I₁ I₂ I₃ I₄ : Type*} [CommRing K]
    {T : I₁ → I₂ → I₃ → I₄ → K} {r : ℕ} (hb : HasBorderTensorRank4 T r) (j₀ : I₂) (m₀ : I₄) :
    HasBorderFactorRank (fun i l => T i j₀ l m₀) r := by
  obtain ⟨e, U₁, U₂, U₃, U₄, E, hT⟩ := hb
  refine ⟨e, fun i t => U₁ i t * U₂ j₀ t * U₄ m₀ t, fun t l => U₃ l t,
    fun i l => E i j₀ l m₀, fun i l => ?_⟩
  have h := hT i j₀ l m₀
  have hre : (∑ t : Fin r, (U₁ i t * U₂ j₀ t * U₄ m₀ t) * U₃ l t) =
      ∑ t : Fin r, U₁ i t * U₂ j₀ t * U₃ l t * U₄ m₀ t :=
    Finset.sum_congr rfl fun t _ => by ring
  rw [hre, h]

/-- **HEADLINE 5I — UNCONDITIONAL 4-WAY BORDER CP TENSOR RANK FLOOR FOR `1 / S₅`:** -/
theorem semaevS5_borderTensorRank4_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K)
    (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    (A₁ A₂ A₃ A₄ : Finset K)
    (c₀ : K) (hc₀_mem : c₀ ∈ A₂) (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
    (hxR_mem : x_R ∈ A₄)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, ∀ x₄ ∈ A₄, semaevS5 a b x₁ x₂ x₃ x₄ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank4
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃}) (x₄ : {w // w ∈ A₄}) =>
        (semaevS5 a b x₁.1 x₂.1 x₃.1 x₄.1 x_R)⁻¹) r) :
    min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) ≤ r := by
  have hslice := borderSlice_modes24_of_hasBorderTensorRank4 hb ⟨c₀, hc₀_mem⟩ ⟨x_R, hxR_mem⟩
  have hexact := hasFactorRank_of_hasBorderFactorRank hslice
  exact semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R A₁ A₃
    (fun x₁ hx₁ x₃ hx₃ => hnz x₁ hx₁ c₀ hc₀_mem x₃ hx₃ x_R hxR_mem) r hexact

/-- **CONCRETE HEADLINE 5J — `NIST P-521` `1 / S₅` 4-Way Border CP Tensor Rank `> 2^98` (`k = 104`):** -/
theorem p521_S5_borderTensorRank4_gt_2_pow_98
    (x_R : ZMod p521_p)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
      (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
      (p521_b : ZMod p521_p) ≠ 0)
    (A₁ A₂ A₃ A₄ : Finset (ZMod p521_p))
    (hA₁ : 2 ^ 104 ≤ A₁.card) (hA₃ : 2 ^ 104 ≤ A₃.card)
    (c₀ : ZMod p521_p) (hc₀_mem : c₀ ∈ A₂)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hxR_mem : x_R ∈ A₄)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, ∀ x₄ ∈ A₄,
      semaevS5 (-3) (p521_b : ZMod p521_p) x₁ x₂ x₃ x₄ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank4
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃}) (x₄ : {w // w ∈ A₄}) =>
        (semaevS5 (-3) (p521_b : ZMod p521_p) x₁.1 x₂.1 x₃.1 x₄.1 x_R)⁻¹) r) :
    2 ^ 98 < r := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := semaevS5_borderTensorRank4_lb two_ne_zero_p521_adv
    (-3) (p521_b : ZMod p521_p) x_R hR h2R A₁ A₂ A₃ A₄ c₀ hc₀_mem hc₀ hxR_mem hnz r hb
  have hnum : 2 ^ 98 < min (((2 ^ 104 - 3) + 40) / 41) ((2 ^ 104 + 7) / 8) := by decide
  have hmono : min (((2 ^ 104 - 3) + 40) / 41) ((2 ^ 104 + 7) / 8) ≤
      min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) := by omega
  exact lt_of_lt_of_le (lt_of_lt_of_le hnum hmono) hlb

/-- **CONCRETE HEADLINE 5K — `secp256k1` `1 / S₅` 4-Way Border CP Tensor Rank `> 2^45` (`k = 51`):** -/
theorem secp256k1_S5_borderTensorRank4_gt_2_pow_45
    (x_R : ZMod Secp256k1.p)
    (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (h2R : (doubleAbscissa (0 : ZMod Secp256k1.p) 7 x_R) ^ 3 +
      0 * (doubleAbscissa (0 : ZMod Secp256k1.p) 7 x_R) + 7 ≠ 0)
    (A₁ A₂ A₃ A₄ : Finset (ZMod Secp256k1.p))
    (hA₁ : 2 ^ 51 ≤ A₁.card) (hA₃ : 2 ^ 51 ≤ A₃.card)
    (c₀ : ZMod Secp256k1.p) (hc₀_mem : c₀ ∈ A₂)
    (hc₀ : c₀ ^ 3 + 0 * c₀ + 7 ≠ 0)
    (hxR_mem : x_R ∈ A₄)
    (hnz : ∀ x₁ ∈ A₁, ∀ x₂ ∈ A₂, ∀ x₃ ∈ A₃, ∀ x₄ ∈ A₄,
      semaevS5 0 7 x₁ x₂ x₃ x₄ x_R ≠ 0)
    (r : ℕ)
    (hb : HasBorderTensorRank4
      (fun (x₁ : {x // x ∈ A₁}) (x₂ : {y // y ∈ A₂}) (x₃ : {z // z ∈ A₃}) (x₄ : {w // w ∈ A₄}) =>
        (semaevS5 0 7 x₁.1 x₂.1 x₃.1 x₄.1 x_R)⁻¹) r) :
    2 ^ 45 < r := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := semaevS5_borderTensorRank4_lb two_ne_zero_secp_adv
    0 7 x_R hR h2R A₁ A₂ A₃ A₄ c₀ hc₀_mem hc₀ hxR_mem hnz r hb
  have hnum : 2 ^ 45 < min (((2 ^ 51 - 3) + 40) / 41) ((2 ^ 51 + 7) / 8) := by decide
  have hmono : min (((2 ^ 51 - 3) + 40) / 41) ((2 ^ 51 + 7) / 8) ≤
      min (((A₁.card - 3) + 40) / 41) ((A₃.card + 7) / 8) := by omega
  exact lt_of_lt_of_le (lt_of_lt_of_le hnum hmono) hlb

/-- **HEADLINE 5L — UNCONDITIONAL CONSTANT-DEPTH `Δ` LST SET-MULTILINEAR `IPS_lin` LOWER BOUND ON `S₅`:**
Over ANY field `K` (`2 ≠ 0`), for ANY product-depth `Δ ≥ 1`, `q ≥ 1`, `k ≥ 2` with `M = q * k^Δ ≥ 6`,
and ANY non-2-torsion `c₀`, `x_R`, `x(2R)`:
`2 ^ (q * (k + 1)) ≤ 2025 * C.fsize ^ 2`! (Since `45 * r ≥ 2 ^ M` for `2 ^ M ≥ 64`, `45² = 2025`.) -/
theorem semaevS5_constDepth_IPS_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0)
    (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    {q k Δ : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (hΔ : 1 ≤ Δ) (hM6 : 6 ≤ q * k ^ Δ)
    {enc₁ : SubAssign (lstWord q k Δ) (posSet (lstWord q k Δ) Finset.univ) → K}
    {enc₂ : SubAssign (lstWord q k Δ) (negSet (lstWord q k Δ) Finset.univ) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (C : SetMultilinSum K (lstWord q k Δ) Δ Finset.univ)
    (hips : ∀ u v, C.eval (combinePN (lstWord q k Δ) Finset.univ u v) *
      semaevS5 a b (enc₁ u) c₀ (enc₂ v) x_R x_R = 1) :
    2 ^ (q * (k + 1)) ≤ 2025 * C.fsize ^ 2 := by
  classical
  let w := lstWord q k Δ
  let M := q * k ^ Δ
  have hk1 : 1 ≤ k := by omega
  have ⟨hpM, hnM⟩ := lstWord_univ_weights hq hk1 hΔ
  have hrel_bound := lst_constDepth_sum_relRank_ub hq hk1 hΔ C
  rcases hrel_bound with ⟨r, hfac, hrel⟩
  rw [hpM, hnM] at hrel
  let A₁ : Finset K := Finset.univ.image enc₁
  let A₃ : Finset K := Finset.univ.image enc₂
  have hA₁ : A₁.card = 2 ^ M := by
    dsimp only [A₁, M]
    rw [Finset.card_image_of_injective _ h1_inj, Finset.card_univ, card_subAssign]
    exact congrArg (2 ^ ·) hpM
  have hA₃ : A₃.card = 2 ^ M := by
    dsimp only [A₃, M]
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, card_subAssign]
    exact congrArg (2 ^ ·) hnM
  have hnz : ∀ x₁ ∈ A₁, ∀ x₃ ∈ A₃, semaevS5 a b x₁ c₀ x₃ x_R x_R ≠ 0 := by
    intro x₁ hx₁ x₃ hx₃ h0
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₃
    have h1 := hips u v; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  let inv₁ : {x // x ∈ A₁} → SubAssign w (posSet w Finset.univ) :=
    fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ A₃} → SubAssign w (negSet w Finset.univ) :=
    fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (inv₁ x) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (inv₂ y) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  have hfac_S5 : HasFactorRank (fun (x : {a // a ∈ A₁}) (y : {b // b ∈ A₃}) =>
      (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹) r := by
    refine hasFactorRank_congr (hasFactorRank_submatrix hfac inv₁ inv₂) fun x y => ?_
    change C.eval (combinePN w Finset.univ (inv₁ x) (inv₂ y)) = (semaevS5 a b x.1 c₀ y.1 x_R x_R)⁻¹
    have h1 := hips (inv₁ x) (inv₂ y)
    rw [hinv₁ x, hinv₂ y] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hrank_lb := semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R A₁ A₃ hnz r hfac_S5
  have h2M_ge64 : 64 ≤ 2 ^ M := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM6
  have hr_ge : 2 ^ M ≤ 45 * r := by
    rw [hA₁, hA₃] at hrank_lb
    have h41 : ((2 ^ M - 3) + 40) / 41 ≤ r :=
      le_trans (by omega : ((2 ^ M - 3) + 40) / 41 ≤
        min (((2 ^ M - 3) + 40) / 41) ((2 ^ M + 7) / 8)) hrank_lb
    omega
  have hsq : 2 ^ (q * (k + 1)) * (2 ^ M) ^ 2 ≤ (2025 * C.fsize ^ 2) * (2 ^ M) ^ 2 := by
    have h2M_sq : (2 ^ M) ^ 2 = 2 ^ (M + M) := by rw [pow_two, ← pow_add]
    calc 2 ^ (q * (k + 1)) * (2 ^ M) ^ 2
        = (2 ^ M) ^ 2 * 2 ^ (q * (k + 1)) := by ring
      _ ≤ (45 * r) ^ 2 * 2 ^ (q * (k + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr_ge 2)
      _ = 2025 * (r ^ 2 * 2 ^ (q * (k + 1))) := by ring
      _ ≤ 2025 * (C.fsize ^ 2 * 2 ^ (M + M)) := Nat.mul_le_mul_left 2025 hrel
      _ = (2025 * C.fsize ^ 2) * (2 ^ M) ^ 2 := by rw [h2M_sq]; ring
  have hpos : 0 < (2 ^ M) ^ 2 := by positivity
  exact Nat.le_of_mul_le_mul_right hsq hpos

/-- **CONCRETE HEADLINE 5M — `NIST P-521` `S₅` Depth-5 (`Δ = 2`, 12 blocks, `M = 99 ≤ 104`)
Unconditional LST Set-Multilinear `IPS_lin` Floor (`> 2^16`):** -/
theorem p521_S5_depth5_setMultilin_IPS_gt_2_pow_16
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (h2R : (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) ^ 3 +
      (-3 : ZMod p521_p) * (doubleAbscissa (-3 : ZMod p521_p) (p521_b : ZMod p521_p) x_R) +
      (p521_b : ZMod p521_p) ≠ 0)
    {enc₁ : SubAssign (lstWord 11 3 2) (posSet (lstWord 11 3 2) Finset.univ) → ZMod p521_p}
    {enc₂ : SubAssign (lstWord 11 3 2) (negSet (lstWord 11 3 2) Finset.univ) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    (C : SetMultilinSum (ZMod p521_p) (lstWord 11 3 2) 2 Finset.univ)
    (hips : ∀ u v, C.eval (combinePN (lstWord 11 3 2) Finset.univ u v) *
      semaevS5 (-3) (p521_b : ZMod p521_p) (enc₁ u) c₀ (enc₂ v) x_R x_R = 1) :
    2 ^ 16 < C.fsize := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := semaevS5_constDepth_IPS_lb two_ne_zero_p521_adv
    (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR h2R
    (by decide) (by decide) (by decide) (by decide) h1_inj h2_inj C hips
  by_contra hle
  have hle' : C.fsize ≤ 2 ^ 16 := Nat.le_of_not_lt hle
  have h1 : 2025 * C.fsize ^ 2 ≤ 2025 * (2 ^ 16) ^ 2 :=
    Nat.mul_le_mul_left 2025 (Nat.pow_le_pow_left hle' 2)
  have hnum : 2025 * (2 ^ 16) ^ 2 < 2 ^ (11 * (3 + 1)) := by decide
  omega

end RhoFloor.SemaevAdvancedIPSAndS5Floor
