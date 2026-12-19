module

public import RhoFloor.P521FableFrontierBreakthrough
public import RhoFloor.P521SemaevS8AndExtFieldRigidity

/-!
# Shield 54 — Seam 37F Reset-Rank Core for Sums of Arbitrary-Order `roABP`s on Semaev
`S₃`/`S₄`/`S₅`, and the Honest Amortization Ceilings of the Single-Output `U₂`/`B₂` Records

This shield has two parts, each stated with its exact model and its exact ceiling.

## Part B — Seam 37F's deterministic reset-rank core (new, any field, zero axioms)

Seam 37F (`rhofloor/sketches/blueprints/seam_37f_*`) improves the FLSY26 exponent `1/5` to `1/3`
for sums of independently ordered `roABP`s / interval programs.  Its proof has two halves:

* **Lemma 2 (rank).** A single coloring of the variables, cut at `r` "reset" vertices, bounds the
  evaluation rank of a width-`w` program by `w^r · 2^{(m - rk)/2}`: between consecutive cuts the
  program is a product of functions on disjoint variable segments, and the rank of each segment
  is at most `2^{min(#plus, #minus)}` (Kronecker bound).
* **Lemma 1 (walk).** A *random* balanced coloring makes `Ω(m^{1/3})` resets of size `m^{1/3}`
  in every one of `t` orders simultaneously, with failure probability `2(m+1)²·exp(-b/2^{18})`.

**What is formalized here (Section 2):** Lemma 2 in full generality for the repository's
`AnyOrderRoABP` model (cut rank `≤ W` at every prefix cut of one fixed order), over ANY field:

`anyOrderRoABP_blockMatrix_segProd`: for every list of cuts `c₁, …, c_r` and every pair of
disjoint variable sets `A, B` (all other variables frozen to `false`), the `A × B` evaluation matrix
has factor rank `≤ W^r · ∏_j 2^{min(|A ∩ Q_j|, |B ∩ Q_j|)}` where `Q_j` are the `r + 1` segments.

The proof is a tensor-train decomposition from the cut ranks (`hasFactorRank_row_span`: a rank-`W`
factorization can be taken through `≤ W` *actual rows*, so freezing a prefix keeps the `roABP`
structure as a submatrix — `anyOrderRoABP_freeze`), followed by the Hadamard/Kronecker bound.
With one cut and a cut-separated pair this is exactly Shield 5A's common-cut argument
(`sum_roABP_segment_S3_recovers_cutSep` re-derives `(2^{k/2^s} + 1)/3 ≤ ∑ W_t` verbatim), so the
new theorem is a strict generalization of every existing multi-order Semaev `roABP` floor.

Instantiated (Section 3) on Semaev `S₃`, `S₄`, `S₅` over any field with any injective encodings,
and on literal `NIST P-521` (`ZMod p521_p`) and `secp256k1` (`ZMod Secp256k1.p`).

**What is NOT formalized, stated as an explicit hypothesis (`ResetWitness`):** Lemma 1.
`sum_roABP_segment_S3_reset_lb` derives Seam 37F's inequality (10) with `D = 1`
(`2^{⌈(r+1)k'/2⌉} ≤ 3·∑_t W_t^r + 1`) from a reset witness of imbalance `k'` on every segment.

**Honest ceilings (Part B).**
1. Seam 37F Theorem B needs full evaluation rank at *every* balanced partition.  For Semaev
   `S₃` with the binary encodings this is FALSE: across the cut (low bits of `x₁`, low bits of
   `x₂`) | (high bits), `1/S₃` has rank `≤ 2^{|P|/2 + 1}`, not `2^{|P|}`, because the prefix sums
   collide.  Only block-respecting partitions (`A ⊆ x₁`-bits, `B ⊆ x₂`-bits) carry the Cauchy rank,
   which is why every theorem below quantifies over such `A, B`.
2. Lemma 1's constants (`ε = 2^{-26}`, blocks of `128k²`) make its bound vacuous for `m ≲ 2^{30}`;
   at the literal sizes here (`m = 348` for `P-521` `S₃`, `m = 170` for `secp256k1`) no numeric
   record can come from the `1/3`-exponent machinery.  The deterministic common-cut lemma
   (`k/2^s`) remains the best concrete tool, and its `2^{-s}` loss is tight for random orders.
3. The model is ordinary prefix-ordered `roABP`s, not Seam 37F's interval programs.

## Part A — amortized single-output `U₂`/`B₂` records: ceilings, not new records

Shield 50 holds `1,120 ≤ binaryGateCount` / `1,129 ≤ size` (`U₂`) and `760 ≤ size` (`B₂`) on
`isValidP521XBool521`.  Every hypothesis available about the function is of *mixedness* type
(`HasAllQ23DownTo40 282`, `IsKMixed521 241`, `shift_ne` at dimension `280`).

* **Full `B₂`.** Amano–Tarui (2011) exhibit `(n - o(n))`-mixed functions with `B₂` complexity
  `2n + o(n)`.  No gate-elimination argument that uses only mixedness can exceed `2n + o(n)`;
  `760 = 2·521 - 282` is the Schnorr-rate value of that ceiling at the available dimension.
  The only route past it is `k < 280` in the Burgess–Weil Section 1, i.e. new analytic number
  theory, not amortization.  **Recorded here:** the linear-gate tradeoff corollary of Shield 50's
  `(3,2;6)` weighted bound — `1998 ≤ 2·size + #XOR`, hence `761 ≤ size` whenever `#XOR ≤ 477`
  (a corollary, not a new record; it is labeled as such).
* **`U₂`.** The engine's rate is `3.5` gates/step because its worst case is the `7`-for-`2`
  fallback (`b2_case3D_two_var_ge_seven_46`, ~740 lines).  Mixedness permits up to `5n - o(n)`
  (Iwama–Morizumi), but reaching even `4.0` gates/step is a Zwick-type case analysis of several
  thousand lines; no cheap potential function over the existing lemma library yields `> 3.5`.
* **NOT gates.** `9 ≤ notGateCount` is Markov-sharp: `10` would need decrease `≥ 512 > 521/2`.

Every public declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

namespace RhoFloor.P521AmortizedU2AndSeam37FSemaev

open RhoFloor.SemaevRoABPIPSAndSplitFloor
open RhoFloor.SemaevTensorIPSBridge
open RhoFloor.SemaevAdvancedIPSAndS5Floor
open RhoFloor.SemaevS3S4Identities
open RhoFloor.SemaevVNPAndRepoBridge
open RhoFloor.BitcoinPQShrincsVsP521Floor

/-! ============================================================================
## Section 1: Factor-Rank Core — Rows Factoring Through a Finite Type & Row-Span Factorizations
============================================================================ -/

section Section1RankCore

/-- If the rows of `M` factor through a finite type `m'` (`π i = π i' → rows equal`), then
`HasFactorRank M (card m')`. -/
theorem hasFactorRank_of_rows_factor {K m n m' : Type*} [CommSemiring K] [Fintype m']
    [DecidableEq m'] (M : Matrix m n K) (π : m → m')
    (hdep : ∀ i i' j, π i = π i' → M i j = M i' j) :
    HasFactorRank M (Fintype.card m') := by
  classical
  let e : m' ≃ Fin (Fintype.card m') := Fintype.equivFin m'
  refine ⟨fun i t => if e (π i) = t then 1 else 0,
    fun t j => if h : ∃ i, e (π i) = t then M (Classical.choose h) j else 0, fun i j => ?_⟩
  rw [Finset.sum_eq_single (e (π i))]
  · have hex : ∃ i', e (π i') = e (π i) := ⟨i, rfl⟩
    simp only [↓reduceIte, hex, ↓reduceDIte, one_mul]
    exact hdep i _ j (e.injective (Classical.choose_spec hex)).symm
  · intro t _ ht
    have hne : (e (π i) = t) = False := eq_false (fun h => ht h.symm)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Column version of `hasFactorRank_of_rows_factor`. -/
theorem hasFactorRank_of_cols_factor {K m n n' : Type*} [CommSemiring K] [Fintype n']
    [DecidableEq n'] (M : Matrix m n K) (π : n → n')
    (hdep : ∀ i j j', π j = π j' → M i j = M i j') :
    HasFactorRank M (Fintype.card n') := by
  have h := hasFactorRank_of_rows_factor (K := K) M.transpose π
    (fun j j' i hjj' => hdep i j j' hjj')
  exact hasFactorRank_congr (hasFactorRank_transpose h) (fun i j => by simp)

/-- **Row-span factorization.** Over a field, every rank-`W` factorization of a finite matrix can be
re-expressed through `d ≤ W` *actual rows* `M (ρ t)`, with coefficients `Lv` depending only on the
row vector `M i` (so equal rows receive equal coefficients). -/
theorem hasFactorRank_row_span {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    {M : m → n → K} {W : ℕ} (h : HasFactorRank M W) :
    ∃ (d : ℕ) (ρ : Fin d → m) (Lv : (n → K) → Fin d → K),
      d ≤ W ∧ ∀ i j, M i j = ∑ t, Lv (M i) t * M (ρ t) j := by
  classical
  obtain ⟨L, R, hLR⟩ := h
  let rows : Set (n → K) := Set.range M
  have hrows_le : Submodule.span K rows ≤ Submodule.span K (Set.range R) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : M i = ∑ t, L i t • R t := by
      funext j
      rw [hLR i j, Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _ => by simp [smul_eq_mul]
    show M i ∈ (Submodule.span K (Set.range R) : Set (n → K))
    rw [hrow]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K rows
  have hb_fin : b.Finite := (Set.finite_range _).subset hb_sub
  have : Fintype b := hb_fin.fintype
  have hcard : Fintype.card b ≤ W := by
    have h1 : Module.finrank K (Submodule.span K (Set.range ((↑) : b → (n → K)))) =
        Fintype.card b := finrank_span_eq_card hb_li
    rw [Subtype.range_coe, hb_span] at h1
    have : Module.Finite K (Submodule.span K (Set.range R)) :=
      Module.Finite.span_of_finite K (Set.finite_range R)
    have h2 := Submodule.finrank_mono hrows_le
    have h3 : Module.finrank K (Submodule.span K (Set.range R)) ≤ Fintype.card (Fin W) :=
      finrank_range_le_card R
    rw [Fintype.card_fin] at h3
    omega
  let e : b ≃ Fin (Fintype.card b) := Fintype.equivFin b
  have hmem_rows : ∀ t : Fin (Fintype.card b), ∃ i, M i = (e.symm t : n → K) :=
    fun t => hb_sub (e.symm t).2
  have hspan_mem : ∀ v : n → K, v ∈ rows → ∃ c : b → K, ∑ x, c x • (x : n → K) = v := by
    intro v hv
    have hv' : v ∈ Submodule.span K (Set.range ((↑) : b → (n → K))) := by
      rw [Subtype.range_coe, hb_span]; exact Submodule.subset_span hv
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hv'
  refine ⟨Fintype.card b, fun t => Classical.choose (hmem_rows t),
    fun v => if hv : v ∈ rows then fun t => Classical.choose (hspan_mem v hv) (e.symm t)
      else fun _ => 0, hcard, fun i j => ?_⟩
  have hi : M i ∈ rows := ⟨i, rfl⟩
  simp only [hi, ↓reduceDIte]
  have hc := Classical.choose_spec (hspan_mem (M i) hi)
  have hj : M i j = ∑ x : b, Classical.choose (hspan_mem (M i) hi) x * (x : n → K) j := by
    conv_lhs => rw [← hc]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun x _ => by simp [smul_eq_mul]
  rw [hj]
  refine (Fintype.sum_equiv e.symm _ _ fun t => ?_).symm
  rw [Classical.choose_spec (hmem_rows t)]

end Section1RankCore

/-! ============================================================================
## Section 2: The Deterministic Seam 37F Reset-Rank Theorem for `AnyOrderRoABP`
============================================================================ -/

section Section2SegmentRank

variable {K : Type*} {ι : Type*} {N : ℕ}

/-- Assemble a full assignment from `u : A → Bool`, `v : B → Bool`, all other variables `false`. -/
def blockPatch [DecidableEq ι] (A B : Finset ι) (u : {a // a ∈ A} → Bool)
    (v : {b // b ∈ B} → Bool) : ι → Bool :=
  fun x => if hA : x ∈ A then u ⟨x, hA⟩ else if hB : x ∈ B then v ⟨x, hB⟩ else false

/-- The `A × B` evaluation matrix of `f` (variables outside `A ∪ B` frozen to `false`). -/
def blockMatrix [DecidableEq ι] (f : (ι → Bool) → K) (A B : Finset ι) :
    Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K :=
  fun u v => f (blockPatch A B u v)

/-- The prefix/suffix merge used by `AnyOrderRoABP.cut`. -/
def cutMerge (ord : ι ≃ Fin N) (c : ℕ) (u : {v : ι // (ord v).val < c} → Bool)
    (w : {v : ι // c ≤ (ord v).val} → Bool) : ι → Bool :=
  fun v => if h : (ord v).val < c then u ⟨v, h⟩ else w ⟨v, Nat.not_lt.mp h⟩

/-- The prefix-`c` cut matrix of `f` in order `ord`. -/
def cutMatrix (ord : ι ≃ Fin N) (f : (ι → Bool) → K) (c : ℕ) :
    Matrix ({v : ι // (ord v).val < c} → Bool) ({v : ι // c ≤ (ord v).val} → Bool) K :=
  fun u w => f (cutMerge ord c u w)

def cutPrefix (ord : ι ≃ Fin N) (c : ℕ) (x : ι → Bool) : {v : ι // (ord v).val < c} → Bool :=
  fun v => x v.1

def cutSuffix (ord : ι ≃ Fin N) (c : ℕ) (x : ι → Bool) : {v : ι // c ≤ (ord v).val} → Bool :=
  fun v => x v.1

theorem cutMerge_prefix_suffix (ord : ι ≃ Fin N) (c : ℕ) (x : ι → Bool) :
    cutMerge ord c (cutPrefix ord c x) (cutSuffix ord c x) = x := by
  funext v
  unfold cutMerge cutPrefix cutSuffix
  split <;> rfl

/-- Freeze all variables of order-position `< c` to the assignment `σ`. -/
def freezeBelow (ord : ι ≃ Fin N) (c : ℕ) (σ : {v : ι // (ord v).val < c} → Bool)
    (x : ι → Bool) : ι → Bool :=
  cutMerge ord c σ (cutSuffix ord c x)

/-- `f` depends only on variables of order-position `≥ c`. -/
def IgnoresBelow (ord : ι ≃ Fin N) (c : ℕ) (f : (ι → Bool) → K) : Prop :=
  ∀ x y : ι → Bool, (∀ v, c ≤ (ord v).val → x v = y v) → f x = f y

theorem ignoresBelow_zero (ord : ι ≃ Fin N) (f : (ι → Bool) → K) : IgnoresBelow ord 0 f :=
  fun _ _ hxy => congrArg f (funext fun v => hxy v (Nat.zero_le _))

theorem ignoresBelow_freeze (ord : ι ≃ Fin N) (c : ℕ) (σ : {v : ι // (ord v).val < c} → Bool)
    (f : (ι → Bool) → K) : IgnoresBelow ord c (fun x => f (freezeBelow ord c σ x)) := by
  intro x y hxy
  show f _ = f _
  congr 1
  funext v
  dsimp only [freezeBelow, cutMerge, cutSuffix]
  split_ifs with h1
  · rfl
  · exact hxy v (Nat.not_lt.mp h1)

/-- **Freezing a prefix preserves the `roABP` structure (same order, same width).** Every cut matrix
of the frozen function is a submatrix of a cut matrix of `f`. -/
theorem anyOrderRoABP_freeze [Field K] {ord : ι ≃ Fin N} {W : ℕ} {f : (ι → Bool) → K}
    (h : AnyOrderRoABP K ι ord W f) (c₁ : ℕ) (σ : {v : ι // (ord v).val < c₁} → Bool) :
    AnyOrderRoABP K ι ord W (fun x => f (freezeBelow ord c₁ σ x)) := by
  refine ⟨fun c => ?_⟩
  by_cases hc : c ≤ c₁
  · obtain ⟨L, R, hLR⟩ := h.cut c₁
    refine ⟨fun _ t => L σ t,
      fun t (w : {v : ι // c ≤ (ord v).val} → Bool) =>
        R t (fun (v : {v : ι // c₁ ≤ (ord v).val}) => w ⟨v.1, le_trans hc v.2⟩),
      fun u w => ?_⟩
    rw [← hLR]
    show f _ = f _
    congr 1
    funext v
    dsimp only [freezeBelow, cutMerge, cutSuffix]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hc' : c₁ < c := Nat.lt_of_not_le hc
    obtain ⟨L, R, hLR⟩ := h.cut c
    refine ⟨fun (u : {v : ι // (ord v).val < c} → Bool) t =>
        L (fun (v : {v : ι // (ord v).val < c}) =>
          if h1 : (ord v.1).val < c₁ then σ ⟨v.1, h1⟩ else u v) t,
      fun t w => R t w, fun u w => ?_⟩
    rw [← hLR]
    show f _ = f _
    congr 1
    funext v
    dsimp only [freezeBelow, cutMerge, cutSuffix]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **Cut decomposition.** An `AnyOrderRoABP` of width `W` splits at any cut `c₁` into `d ≤ W`
terms, each a (prefix-only) coefficient times `f` with the prefix frozen to an actual row `σ t`. -/
theorem anyOrderRoABP_cut_decomp [Field K] [Fintype ι] [DecidableEq ι] {ord : ι ≃ Fin N} {W : ℕ}
    {f : (ι → Bool) → K}
    (h : AnyOrderRoABP K ι ord W f) (c₁ : ℕ) :
    ∃ (d : ℕ) (σ : Fin d → ({v : ι // (ord v).val < c₁} → Bool))
      (Lv : (({v : ι // c₁ ≤ (ord v).val} → Bool) → K) → Fin d → K),
      d ≤ W ∧ ∀ x : ι → Bool,
        f x = ∑ t, Lv (cutMatrix ord f c₁ (cutPrefix ord c₁ x)) t *
          f (freezeBelow ord c₁ (σ t) x) := by
  obtain ⟨d, ρ, Lv, hd, hM⟩ := hasFactorRank_row_span (M := cutMatrix ord f c₁) (h.cut c₁)
  refine ⟨d, ρ, Lv, hd, fun x => ?_⟩
  have hx := hM (cutPrefix ord c₁ x) (cutSuffix ord c₁ x)
  rw [show cutMatrix ord f c₁ (cutPrefix ord c₁ x) (cutSuffix ord c₁ x) = f x from
    congrArg f (cutMerge_prefix_suffix ord c₁ x)] at hx
  exact hx

/-- Number of elements of `A` with order-position in the window `[lo, hi)`. -/
def segCard (ord : ι ≃ Fin N) (A : Finset ι) (lo hi : ℕ) : ℕ :=
  (A.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi).card

/-- Kronecker weight of a segment: `2^{min(|A ∩ Q|, |B ∩ Q|)}`. -/
def segWeight (ord : ι ≃ Fin N) (A B : Finset ι) (lo hi : ℕ) : ℕ :=
  2 ^ min (segCard ord A lo hi) (segCard ord B lo hi)

/-- Product of segment weights along the chain `c₀ < c₁ < ⋯ < c_r < N`. -/
def segProd (ord : ι ≃ Fin N) (A B : Finset ι) : ℕ → List ℕ → ℕ
  | c₀, [] => segWeight ord A B c₀ N
  | c₀, c₁ :: rest => segWeight ord A B c₀ c₁ * segProd ord A B c₁ rest

/-- **Window bound.** If `f` depends only on variables in the window `[lo, hi)`, then its `A × B`
block matrix has factor rank `≤ 2^{min(|A ∩ [lo,hi)|, |B ∩ [lo,hi)|)}`. -/
theorem blockMatrix_hasFactorRank_of_window [Field K] [DecidableEq ι] (ord : ι ≃ Fin N)
    (f : (ι → Bool) → K) (A B : Finset ι) (lo hi : ℕ)
    (hf : ∀ x y : ι → Bool, (∀ v, lo ≤ (ord v).val → (ord v).val < hi → x v = y v) → f x = f y) :
    HasFactorRank (blockMatrix f A B) (segWeight ord A B lo hi) := by
  have hrows : HasFactorRank (blockMatrix f A B)
      (2 ^ (A.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi).card) := by
    have h := hasFactorRank_of_rows_factor (blockMatrix f A B)
      (fun (u : {a // a ∈ A} → Bool)
        (a : {a // a ∈ A.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi}) =>
        u ⟨a.1, (Finset.mem_filter.mp a.2).1⟩) ?_
    · rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
    · intro u u' v huu'
      apply hf
      intro x hlo hhi
      unfold blockPatch
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceDIte]
        exact congrFun huu' ⟨x, Finset.mem_filter.mpr ⟨hxA, hlo, hhi⟩⟩
      · simp only [hxA, ↓reduceDIte]
  have hcols : HasFactorRank (blockMatrix f A B)
      (2 ^ (B.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi).card) := by
    have h := hasFactorRank_of_cols_factor (blockMatrix f A B)
      (fun (v : {b // b ∈ B} → Bool)
        (b : {b // b ∈ B.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi}) =>
        v ⟨b.1, (Finset.mem_filter.mp b.2).1⟩) ?_
    · rwa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h
    · intro u v v' hvv'
      apply hf
      intro x hlo hhi
      unfold blockPatch
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceDIte]
      · by_cases hxB : x ∈ B
        · simp only [hxA, hxB, ↓reduceDIte]
          exact congrFun hvv' ⟨x, Finset.mem_filter.mpr ⟨hxB, hlo, hhi⟩⟩
        · simp only [hxA, hxB, ↓reduceDIte]
  unfold segWeight segCard
  rcases le_total (A.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi).card
      (B.filter fun v => lo ≤ (ord v).val ∧ (ord v).val < hi).card with hle | hle
  · rw [min_eq_left hle]; exact hrows
  · rw [min_eq_right hle]; exact hcols

/-- **Seam 37F Lemma 2, deterministic core (any field).** For an `AnyOrderRoABP` of width `W` in
order `ord` depending only on variables of position `≥ c₀`, and ANY cut list `cuts = [c₁, …, c_r]`,
the `A × B` evaluation matrix has factor rank
`≤ W^r · ∏_{segments Q_j} 2^{min(|A ∩ Q_j|, |B ∩ Q_j|)}`. -/
theorem anyOrderRoABP_blockMatrix_segProd [Field K] [Fintype ι] [DecidableEq ι]
    (ord : ι ≃ Fin N) {W : ℕ} :
    ∀ (cuts : List ℕ) (c₀ : ℕ) (f : (ι → Bool) → K),
      AnyOrderRoABP K ι ord W f → IgnoresBelow ord c₀ f →
      ∀ A B : Finset ι,
        HasFactorRank (blockMatrix f A B) (W ^ cuts.length * segProd ord A B c₀ cuts)
  | [], c₀, f, _, hig, A, B => by
      simp only [List.length_nil, pow_zero, one_mul, segProd]
      exact blockMatrix_hasFactorRank_of_window ord f A B c₀ N
        (fun x y hxy => hig x y (fun v hv => hxy v hv (ord v).isLt))
  | c₁ :: rest, c₀, f, hf, hig, A, B => by
      obtain ⟨d, σ, Lv, hd, hdecomp⟩ := anyOrderRoABP_cut_decomp hf c₁
      let Lmat : Fin d → Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K :=
        fun t u v => Lv (cutMatrix ord f c₁ (cutPrefix ord c₁ (blockPatch A B u v))) t
      let Rmat : Fin d → Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K :=
        fun t => blockMatrix (fun x => f (freezeBelow ord c₁ (σ t) x)) A B
      have hL : ∀ t, HasFactorRank (Lmat t) (segWeight ord A B c₀ c₁) := fun t =>
        blockMatrix_hasFactorRank_of_window ord
          (fun x => Lv (cutMatrix ord f c₁ (cutPrefix ord c₁ x)) t) A B c₀ c₁
          (fun x y hxy => by
            show Lv (cutMatrix ord f c₁ (cutPrefix ord c₁ x)) t =
              Lv (cutMatrix ord f c₁ (cutPrefix ord c₁ y)) t
            have hrow : cutMatrix ord f c₁ (cutPrefix ord c₁ x) =
                cutMatrix ord f c₁ (cutPrefix ord c₁ y) := by
              funext w
              show f (cutMerge ord c₁ (cutPrefix ord c₁ x) w) =
                f (cutMerge ord c₁ (cutPrefix ord c₁ y) w)
              apply hig
              intro v hv
              dsimp only [cutMerge, cutPrefix]
              split_ifs with h1
              · exact hxy v hv h1
              · rfl
            rw [hrow])
      have hR : ∀ t, HasFactorRank (Rmat t) (W ^ rest.length * segProd ord A B c₁ rest) :=
        fun t => anyOrderRoABP_blockMatrix_segProd ord rest c₁ _
          (anyOrderRoABP_freeze hf c₁ (σ t)) (ignoresBelow_freeze ord c₁ (σ t) f) A B
      have hsum := hasFactorRank_sum_pieces
        (fun t => (fun u v => Lmat t u v * Rmat t u v :
          Matrix ({a // a ∈ A} → Bool) ({b // b ∈ B} → Bool) K))
        (fun _ => segWeight ord A B c₀ c₁ * (W ^ rest.length * segProd ord A B c₁ rest))
        (fun t => hasFactorRank_hadamard (hL t) (hR t))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      refine hasFactorRank_mono (hasFactorRank_congr hsum fun u v =>
        (Matrix.sum_apply u v Finset.univ _).trans (hdecomp (blockPatch A B u v)).symm) ?_
      simp only [List.length_cons, segProd, pow_succ]
      calc d * (segWeight ord A B c₀ c₁ * (W ^ rest.length * segProd ord A B c₁ rest))
          ≤ W * (segWeight ord A B c₀ c₁ * (W ^ rest.length * segProd ord A B c₁ rest)) :=
            Nat.mul_le_mul_right _ hd
        _ = W ^ rest.length * W * (segWeight ord A B c₀ c₁ * segProd ord A B c₁ rest) := by
            ring

/-! ### 2.1 Segment bookkeeping: separated single cuts, sorted chains, reset witnesses -/

theorem segCard_eq_zero_of_forall {ord : ι ≃ Fin N} {A : Finset ι} {lo hi : ℕ}
    (h : ∀ a ∈ A, ¬ (lo ≤ (ord a).val ∧ (ord a).val < hi)) : segCard ord A lo hi = 0 := by
  unfold segCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h

theorem segWeight_eq_one_left {ord : ι ≃ Fin N} {A B : Finset ι} {lo hi : ℕ}
    (h : segCard ord A lo hi = 0) : segWeight ord A B lo hi = 1 := by
  unfold segWeight; rw [h, Nat.zero_min, pow_zero]

theorem segWeight_eq_one_right {ord : ι ≃ Fin N} {A B : Finset ι} {lo hi : ℕ}
    (h : segCard ord B lo hi = 0) : segWeight ord A B lo hi = 1 := by
  unfold segWeight; rw [h, Nat.min_zero, pow_zero]

/-- A single cut separating `A` from `B` (either way) has segment product `1`: this is exactly the
common-cut situation of the existing multi-order floors. -/
theorem segProd_single_sep {ord : ι ≃ Fin N} {A B : Finset ι} {c : ℕ}
    (hsep : ((∀ a ∈ A, (ord a).val < c) ∧ (∀ b ∈ B, c ≤ (ord b).val)) ∨
            ((∀ b ∈ B, (ord b).val < c) ∧ (∀ a ∈ A, c ≤ (ord a).val))) :
    segProd ord A B 0 [c] = 1 := by
  simp only [segProd]
  rcases hsep with ⟨hA, hB⟩ | ⟨hB, hA⟩
  · rw [segWeight_eq_one_right (segCard_eq_zero_of_forall fun b hb h => by
          have := hB b hb; omega),
        segWeight_eq_one_left (segCard_eq_zero_of_forall fun a ha h => by
          have := hA a ha; omega)]
  · rw [segWeight_eq_one_left (segCard_eq_zero_of_forall fun a ha h => by
          have := hA a ha; omega),
        segWeight_eq_one_right (segCard_eq_zero_of_forall fun b hb h => by
          have := hB b hb; omega)]

/-- Sortedness of a cut chain `c₀ ≤ c₁ ≤ ⋯`. -/
def CutsSorted : ℕ → List ℕ → Prop
  | _, [] => True
  | c₀, c₁ :: rest => c₀ ≤ c₁ ∧ CutsSorted c₁ rest

/-- Total `min`-exponent of a chain. -/
def segMinSum (ord : ι ≃ Fin N) (A B : Finset ι) : ℕ → List ℕ → ℕ
  | c₀, [] => min (segCard ord A c₀ N) (segCard ord B c₀ N)
  | c₀, c₁ :: rest => min (segCard ord A c₀ c₁) (segCard ord B c₀ c₁) + segMinSum ord A B c₁ rest

/-- Total segment cardinality of `A` along a chain. -/
def segCardSum (ord : ι ≃ Fin N) (A : Finset ι) : ℕ → List ℕ → ℕ
  | c₀, [] => segCard ord A c₀ N
  | c₀, c₁ :: rest => segCard ord A c₀ c₁ + segCardSum ord A c₁ rest

theorem segProd_eq_two_pow (ord : ι ≃ Fin N) (A B : Finset ι) :
    ∀ (c₀ : ℕ) (cuts : List ℕ), segProd ord A B c₀ cuts = 2 ^ segMinSum ord A B c₀ cuts
  | _, [] => rfl
  | c₀, c₁ :: rest => by
      simp only [segProd, segMinSum, segWeight, pow_add]
      rw [segProd_eq_two_pow ord A B c₁ rest]

/-- Along a sorted chain the segments are disjoint, so the segment cardinalities sum to at most
`|A ∩ {position ≥ c₀}| ≤ |A|`. -/
theorem segCardSum_le [DecidableEq ι] (ord : ι ≃ Fin N) (A : Finset ι) :
    ∀ (c₀ : ℕ) (cuts : List ℕ), CutsSorted c₀ cuts →
      segCardSum ord A c₀ cuts ≤ (A.filter fun v => c₀ ≤ (ord v).val).card
  | c₀, [], _ => by
      simp only [segCardSum, segCard]
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
  | c₀, c₁ :: rest, hsorted => by
      obtain ⟨h01, hrest⟩ := hsorted
      have ih := segCardSum_le ord A c₁ rest hrest
      simp only [segCardSum, segCard]
      have hdisj : Disjoint (A.filter fun v => c₀ ≤ (ord v).val ∧ (ord v).val < c₁)
          (A.filter fun v => c₁ ≤ (ord v).val) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_filter] at hx1 hx2
        omega
      have hsub : (A.filter fun v => c₀ ≤ (ord v).val ∧ (ord v).val < c₁) ∪
          (A.filter fun v => c₁ ≤ (ord v).val) ⊆ A.filter fun v => c₀ ≤ (ord v).val := by
        intro x hx
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx
        rw [Finset.mem_filter]
        rcases hx with ⟨hA, h1, _⟩ | ⟨hA, h1⟩
        · exact ⟨hA, h1⟩
        · exact ⟨hA, le_trans h01 h1⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hcard
      omega

theorem segCardSum_le_card [DecidableEq ι] (ord : ι ≃ Fin N) (A : Finset ι) (c₀ : ℕ)
    (cuts : List ℕ)
    (hs : CutsSorted c₀ cuts) : segCardSum ord A c₀ cuts ≤ A.card :=
  le_trans (segCardSum_le ord A c₀ cuts hs) (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Seam 37F reset witness (explicit hypothesis, NOT derived here):** every segment of the chain
has `A`/`B` imbalance at least `k'`. Seam 37F's Lemma 1 asserts that a random balanced coloring
has such a chain with `k' ≈ m^{1/3}` in every one of `t` orders simultaneously; that probabilistic
lemma is not formalized in this file. -/
def ResetWitness (ord : ι ≃ Fin N) (A B : Finset ι) (k' : ℕ) : ℕ → List ℕ → Prop
  | c₀, [] => k' + segCard ord B c₀ N ≤ segCard ord A c₀ N ∨
      k' + segCard ord A c₀ N ≤ segCard ord B c₀ N
  | c₀, c₁ :: rest => (k' + segCard ord B c₀ c₁ ≤ segCard ord A c₀ c₁ ∨
      k' + segCard ord A c₀ c₁ ≤ segCard ord B c₀ c₁) ∧ ResetWitness ord A B k' c₁ rest

/-- Under a reset witness, `2·Σ min + (r + 1)·k' ≤ Σ|A ∩ Q_j| + Σ|B ∩ Q_j|`. -/
theorem two_segMinSum_add_le (ord : ι ≃ Fin N) (A B : Finset ι) (k' : ℕ) :
    ∀ (c₀ : ℕ) (cuts : List ℕ), ResetWitness ord A B k' c₀ cuts →
      2 * segMinSum ord A B c₀ cuts + (cuts.length + 1) * k' ≤
        segCardSum ord A c₀ cuts + segCardSum ord B c₀ cuts
  | c₀, [], hw => by
      simp only [segMinSum, segCardSum, List.length_nil, zero_add, one_mul]
      rcases hw with h | h <;> omega
  | c₀, c₁ :: rest, hw => by
      obtain ⟨h1, hrest⟩ := hw
      have ih := two_segMinSum_add_le ord A B k' c₁ rest hrest
      simp only [segMinSum, segCardSum, List.length_cons]
      have hmin : 2 * min (segCard ord A c₀ c₁) (segCard ord B c₀ c₁) + k' ≤
          segCard ord A c₀ c₁ + segCard ord B c₀ c₁ := by
        rcases h1 with h | h <;> omega
      nlinarith [hmin, ih]

/-- Arithmetic extraction of Seam 37F's inequality (10) with `D = 1`:
from `(2^h + 1)/3 ≤ 2^{h - e} · S` with `e ≤ h`, conclude `2^e ≤ 3S + 1`. -/
theorem two_pow_le_of_div_three_le {h e S : ℕ} (he : e ≤ h)
    (hle : (2 ^ h + 1) / 3 ≤ 2 ^ (h - e) * S) : 2 ^ e ≤ 3 * S + 1 := by
  by_contra hcon
  have hcon' : 3 * S + 2 ≤ 2 ^ e := by omega
  have hsplit : 2 ^ h = 2 ^ e * 2 ^ (h - e) := by
    rw [← pow_add]; congr 1; omega
  have hlt : 2 ^ h + 1 < (2 ^ (h - e) * S + 1) * 3 :=
    (Nat.div_lt_iff_lt_mul (by norm_num)).mp (Nat.lt_succ_of_le hle)
  have hP : 1 ≤ 2 ^ (h - e) := Nat.one_le_two_pow
  have hmul : (3 * S + 2) * 2 ^ (h - e) ≤ 2 ^ e * 2 ^ (h - e) :=
    Nat.mul_le_mul_right _ hcon'
  rw [← hsplit] at hmul
  nlinarith [hmul, hlt, hP]

end Section2SegmentRank

/-! ============================================================================
## Section 3: Semaev `S₃`/`S₄`/`S₅` Sums of Arbitrary-Order Border `roABP`s — Segment Bounds
============================================================================ -/

section Section3Semaev

/-- **Generic extraction.** For a two-block functional `IPS_lin` certificate `C` of `P(enc₁ x, enc₂ y)`
computed by a sum of `s` border `roABP`s, and ANY `A ⊆ x`-bits, `B ⊆ y`-bits, ANY per-order cut
lists, the `2^{|A|} × 2^{|B|}` reciprocal evaluation matrix of `P` has factor rank at most
`∑_t W_t^{r_t} · segProd_t`. -/
theorem sum_roABP_segment_extract {K : Type*} [Field K] [DecidableEq K] {k s : ℕ}
    (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {P : K → K → K} {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => P (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j)))) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C)
    (A B : Finset (Fin k ⊕ Fin k))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    ∃ S₁ S₂ : Finset K, S₁.card = 2 ^ A.card ∧ S₂.card = 2 ^ B.card ∧
      (∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, P x₁ x₂ ≠ 0) ∧
      HasFactorRank (fun (x : {a // a ∈ S₁}) (y : {b // b ∈ S₂}) => (P x.1 y.1)⁻¹)
        (∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) := by
  classical
  obtain ⟨R, hRborder, hCsum⟩ := hsum
  have hfac_each : ∀ t : Fin s, HasFactorRank (blockMatrix (R t) A B)
      (W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) := fun t =>
    anyOrderRoABP_blockMatrix_segProd (ords t) (cuts t) 0 (R t)
      (anyOrderRoABP_of_anyOrderBorderRoABP (hRborder t)) (ignoresBelow_zero (ords t) (R t)) A B
  have hfac_sum : HasFactorRank (blockMatrix C A B)
      (∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) := by
    refine hasFactorRank_congr
      (hasFactorRank_sum_pieces (fun t => blockMatrix (R t) A B) _ hfac_each) fun u v => ?_
    rw [Matrix.sum_apply]
    exact (hCsum (blockPatch A B u v)).symm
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
  have hpatch_inl : ∀ u v i, blockPatch A B u v (Sum.inl i) = pad₁ u i := by
    intro u v i
    dsimp only [blockPatch, pad₁]
    by_cases hA : (Sum.inl i : Fin k ⊕ Fin k) ∈ A
    · simp only [hA, ↓reduceDIte]
    · have hB : (Sum.inl i : Fin k ⊕ Fin k) ∉ B := fun hb => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hBsub hb)
        exact Sum.inl_ne_inr hj.symm
      simp only [hA, hB, ↓reduceDIte]
  have hpatch_inr : ∀ u v j, blockPatch A B u v (Sum.inr j) = pad₂ v j := by
    intro u v j
    dsimp only [blockPatch, pad₂]
    have hA : (Sum.inr j : Fin k ⊕ Fin k) ∉ A := fun ha => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hAsub ha)
      exact Sum.inl_ne_inr hi
    simp only [hA, ↓reduceDIte]
  let S₁ : Finset K := Finset.univ.image (fun u => enc₁ (pad₁ u))
  let S₂ : Finset K := Finset.univ.image (fun v => enc₂ (pad₂ v))
  have hS₁_card : S₁.card = 2 ^ A.card := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injective _ (fun u₁ u₂ h => hpad₁_inj (h1_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hS₂_card : S₂.card = 2 ^ B.card := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injective _ (fun v₁ v₂ h => hpad₂_inj (h2_inj h)), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hnz : ∀ x₁ ∈ S₁, ∀ x₂ ∈ S₂, P x₁ x₂ ≠ 0 := by
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx₂
    have h := functionalIPSLin_ne_zero hips (blockPatch A B u v)
    simpa only [hpatch_inl, hpatch_inr] using h
  let inv₁ : {x // x ∈ S₁} → ({a // a ∈ A} → Bool) :=
    fun x => Classical.choose (Finset.mem_image.mp x.2)
  let inv₂ : {y // y ∈ S₂} → ({b // b ∈ B} → Bool) :=
    fun y => Classical.choose (Finset.mem_image.mp y.2)
  have hinv₁ : ∀ x, enc₁ (pad₁ (inv₁ x)) = x.1 := fun x =>
    (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  have hinv₂ : ∀ y, enc₂ (pad₂ (inv₂ y)) = y.1 := fun y =>
    (Classical.choose_spec (Finset.mem_image.mp y.2)).2
  refine ⟨S₁, S₂, hS₁_card, hS₂_card, hnz, ?_⟩
  refine hasFactorRank_congr (hasFactorRank_submatrix hfac_sum inv₁ inv₂) fun x y => ?_
  change C (blockPatch A B (inv₁ x) (inv₂ y)) = (P x.1 y.1)⁻¹
  have h := functionalIPSLin_eq_inv hips (blockPatch A B (inv₁ x) (inv₂ y))
  simpa only [hpatch_inl, hpatch_inr, hinv₁, hinv₂] using h

/-- **HEADLINE 54B-1 — Segment bound for sums of arbitrary-order border `roABP`s on Semaev `S₃`
(any field).** For ANY block-respecting `A, B` and ANY per-order cut lists:
`min ((2^{|A|} - 1 + 2)/3) ((2^{|B|} + 1)/2) ≤ ∑_t W_t^{r_t} · ∏_j 2^{min(|A ∩ Q_{t,j}|, |B ∩ Q_{t,j}|)}`. -/
theorem sum_roABP_segment_S3_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C)
    (A B : Finset (Fin k ⊕ Fin k))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    min ((2 ^ A.card - 1 + 2) / 3) ((2 ^ B.card + 1) / 2) ≤
      ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hnz, hfac⟩ := sum_roABP_segment_extract ords W h1_inj h2_inj
    (P := fun x₁ x₂ => semaevS3 a b x₁ x₂ x_R) hips hsum A B hAsub hBsub cuts
  have hlb := semaevS3_inv_evalMatrix_factorRank_lb h2 a b x_R hR S₁ S₂ hnz _ hfac
  have herase : S₁.card - 1 ≤ (S₁.erase x_R).card := Finset.pred_card_le_card_erase
  refine le_trans (min_le_min ?_ ?_) hlb
  · exact Nat.div_le_div_right (by omega)
  · exact Nat.div_le_div_right (by omega)

/-- **HEADLINE 54B-2 — Segment bound on Semaev `S₄` (any field).** -/
theorem sum_roABP_segment_S4_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 a b (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C)
    (A B : Finset (Fin k ⊕ Fin k))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    min ((2 ^ A.card - 2 + 12) / 13) ((2 ^ B.card + 3) / 4) ≤
      ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hnz, hfac⟩ := sum_roABP_segment_extract ords W h1_inj h2_inj
    (P := fun x₁ x₂ => semaevS4 a b x₁ c₀ x₂ x_R) hips hsum A B hAsub hBsub cuts
  have hlb := semaevS4_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR S₁ S₂ hnz _ hfac
  rw [hS₁, hS₂] at hlb
  exact hlb

/-- **HEADLINE 54B-3 — Segment bound on Semaev `S₅` (any field).** -/
theorem sum_roABP_segment_S5_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b c₀ x_R : K)
    (hc₀ : c₀ ^ 3 + a * c₀ + b ≠ 0) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    (h2R : (doubleAbscissa a b x_R) ^ 3 + a * (doubleAbscissa a b x_R) + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS5 a b (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j)))
        x_R x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C)
    (A B : Finset (Fin k ⊕ Fin k))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    min ((2 ^ A.card - 3 + 40) / 41) ((2 ^ B.card + 7) / 8) ≤
      ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hnz, hfac⟩ := sum_roABP_segment_extract ords W h1_inj h2_inj
    (P := fun x₁ x₂ => semaevS5 a b x₁ c₀ x₂ x_R x_R) hips hsum A B hAsub hBsub cuts
  have hlb := semaevS5_inv_evalMatrix_factorRank_lb h2 a b c₀ x_R hc₀ hR h2R S₁ S₂ hnz _ hfac
  rw [hS₁, hS₂] at hlb
  exact hlb

/-- **Consistency: the segment theorem strictly generalizes Shield 5A.** Feeding the common-cut
lemma into `sum_roABP_segment_S3_lb` with one cut per order re-derives
`(2^{k/2^s} + 1)/3 ≤ ∑_t W_t` verbatim. -/
theorem sum_roABP_segment_S3_recovers_cutSep {K : Type*} [Field K] [DecidableEq K]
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
  have hA₀ : k ≤ (Finset.univ.image (Sum.inl : Fin k → Fin k ⊕ Fin k)).card := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hB₀ : k ≤ (Finset.univ.image (Sum.inr : Fin k → Fin k ⊕ Fin k)).card := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨A, B, hAsub, hBsub, hAc, hBc, hsep⟩ :=
    simultaneous_multiOrder_cut_separation _ _ k hA₀ hB₀ s ords
  choose c hcN hdir using hsep
  have h := sum_roABP_segment_S3_lb h2 a b x_R hR ords W h1_inj h2_inj hips hsum A B hAsub hBsub
    (fun t => [c t])
  have hprod : ∀ t, segProd (ords t) A B 0 [c t] = 1 := fun t => segProd_single_sep (hdir t)
  simp only [List.length_singleton, pow_one, hprod, mul_one] at h
  refine le_trans ?_ h
  have h1 : 2 ^ (k / 2 ^ s) ≤ 2 ^ A.card := Nat.pow_le_pow_right (by omega) hAc
  have h2' : 2 ^ (k / 2 ^ s) ≤ 2 ^ B.card := Nat.pow_le_pow_right (by omega) hBc
  have hpos : 1 ≤ 2 ^ (k / 2 ^ s) := Nat.one_le_two_pow
  omega

/-- **Seam 37F inequality (10) at `D = 1` on Semaev `S₃`, conditional on a reset witness.**
If `|A| = |B| = h`, every order `t` has a sorted chain of `r` cuts whose `r + 1` segments all have
imbalance `≥ k'`, then `2^{⌈(r+1)k'/2⌉} ≤ 3·∑_t W_t^r + 1`. (Lemma 1 of Seam 37F — existence of
such a common witness with `k' ≈ m^{1/3}` — is the explicit hypothesis here.) -/
theorem sum_roABP_segment_S3_reset_lb {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a b x_R : K) (hR : x_R ^ 3 + a * x_R + b ≠ 0)
    {k s : ℕ} (ords : Fin s → ((Fin k ⊕ Fin k) ≃ Fin (2 * k))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin k → Bool) → K}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin k ⊕ Fin k → Bool) → K}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 a b (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs K (Fin k ⊕ Fin k) s ords W C)
    (A B : Finset (Fin k ⊕ Fin k))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (hs : 0 < s)
    {h r k' : ℕ} (hA : A.card = h) (hB : B.card = h)
    (cuts : Fin s → List ℕ) (hlen : ∀ t, (cuts t).length = r)
    (hsorted : ∀ t, CutsSorted 0 (cuts t))
    (hwit : ∀ t, ResetWitness (ords t) A B k' 0 (cuts t)) :
    2 ^ (((r + 1) * k' + 1) / 2) ≤ 3 * (∑ t : Fin s, W t ^ r) + 1 := by
  have hmain := sum_roABP_segment_S3_lb h2 a b x_R hR ords W h1_inj h2_inj hips hsum A B
    hAsub hBsub cuts
  -- Every segment exponent is at most `h - e`.
  set e := ((r + 1) * k' + 1) / 2 with he_def
  have hexp : ∀ t, segMinSum (ords t) A B 0 (cuts t) + e ≤ h := by
    intro t
    have h1 := two_segMinSum_add_le (ords t) A B k' 0 (cuts t) (hwit t)
    have h2 := segCardSum_le_card (ords t) A 0 (cuts t) (hsorted t)
    have h3 := segCardSum_le_card (ords t) B 0 (cuts t) (hsorted t)
    rw [hlen t] at h1
    omega
  have he_le : e ≤ h := by have := hexp ⟨0, hs⟩; omega
  have hsum_le : (∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) ≤
      2 ^ (h - e) * ∑ t : Fin s, W t ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [hlen t, segProd_eq_two_pow, Nat.mul_comm (W t ^ r)]
    exact Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (by have := hexp t; omega))
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hmin : (2 ^ h + 1) / 3 ≤ min ((2 ^ h - 1 + 2) / 3) ((2 ^ h + 1) / 2) := by omega
  rw [hA, hB] at hmain
  exact two_pow_le_of_div_three_le he_le (le_trans hmin (le_trans hmain hsum_le))

end Section3Semaev

/-! ============================================================================
## Section 4: Literal `NIST P-521` and `secp256k1` Instantiations
============================================================================ -/

section Section4Concrete

theorem p521_two_ne_zero_54 : (2 : ZMod p521_p) ≠ 0 := by
  intro h0
  have hdvd : p521_p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p521_p).mp h0
  exact (by decide : 2 % p521_p ≠ 0) (Nat.mod_eq_zero_of_dvd hdvd)

theorem secp256k1_two_ne_zero_54 : (2 : ZMod Secp256k1.p) ≠ 0 := by
  intro h0
  have hdvd : Secp256k1.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Secp256k1.p).mp h0
  have hle : Secp256k1.p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  unfold Secp256k1.p at hle
  omega

theorem card_image_inl_174 :
    (Finset.univ.image (Sum.inl : Fin 174 → Fin 174 ⊕ Fin 174)).card = 174 := by
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

theorem card_image_inr_174 :
    (Finset.univ.image (Sum.inr : Fin 174 → Fin 174 ⊕ Fin 174)).card = 174 := by
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

theorem card_image_inl_85 :
    (Finset.univ.image (Sum.inl : Fin 85 → Fin 85 ⊕ Fin 85)).card = 85 := by
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

theorem card_image_inr_85 :
    (Finset.univ.image (Sum.inr : Fin 85 → Fin 85 ⊕ Fin 85)).card = 85 := by
  rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]

/-- **HEADLINE 54B-4 — `NIST P-521` `S₃` (`k = 174`, `m = 348`): segment bound for sums of
ANY number `s` of arbitrary-order border `roABP`s, ANY block-respecting `A, B`, ANY cuts.** -/
theorem p521_S3_segment_lb {s : ℕ}
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin s → ((Fin 174 ⊕ Fin 174) ≃ Fin (2 * 174))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) s ords W C)
    (A B : Finset (Fin 174 ⊕ Fin 174))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    min ((2 ^ A.card - 1 + 2) / 3) ((2 ^ B.card + 1) / 2) ≤
      ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t) := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  exact sum_roABP_segment_S3_lb p521_two_ne_zero_54 (-3) (p521_b : ZMod p521_p) x_R hR ords W
    h1_inj h2_inj hips hsum A B hAsub hBsub cuts

/-- **Consistency on `P-521`: the segment theorem re-derives Shield 5A's `2^41 < W₁ + W₂`.** -/
theorem p521_S3_segment_recovers_2_pow_41
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin 2 → ((Fin 174 ⊕ Fin 174) ≃ Fin (2 * 174))) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) 2 ords W C) :
    2 ^ 41 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have hlb := sum_roABP_segment_S3_recovers_cutSep p521_two_ne_zero_54 (-3)
    (p521_b : ZMod p521_p) x_R hR ords W h1_inj h2_inj hips hsum
  have hnum : 2 ^ 41 < (2 ^ (174 / 2 ^ 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

/-- **HEADLINE 54B-5 — `NIST P-521` `S₃`, Seam 37F inequality (10) with two resets.** If every
order admits a sorted pair of cuts whose three segments each have `x₁`-bit / `x₂`-bit imbalance
`≥ 58` (a reset witness of size `58 = ⌊m/6⌋`), then `2^87 ≤ 3·∑_t W_t² + 1`: the squared widths
must reach `2^{85}`, far beyond the `2^{41}` common-cut floor. The witness is Lemma 1's output and
is an explicit hypothesis here. -/
theorem p521_S3_reset_two_cuts_ge_2_pow_87 {s : ℕ} (hs : 0 < s)
    (x_R : ZMod p521_p) (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin s → ((Fin 174 ⊕ Fin 174) ≃ Fin (2 * 174))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) s ords W C)
    (cuts : Fin s → List ℕ) (hlen : ∀ t, (cuts t).length = 2)
    (hsorted : ∀ t, CutsSorted 0 (cuts t))
    (hwit : ∀ t, ResetWitness (ords t) (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr)
      58 0 (cuts t)) :
    2 ^ 87 ≤ 3 * (∑ t : Fin s, W t ^ 2) + 1 := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  have h := sum_roABP_segment_S3_reset_lb p521_two_ne_zero_54 (-3) (p521_b : ZMod p521_p) x_R hR
    ords W h1_inj h2_inj hips hsum _ _ (Finset.Subset.refl _) (Finset.Subset.refl _) hs
    card_image_inl_174 card_image_inr_174 cuts hlen hsorted hwit
  have he : ((2 + 1) * 58 + 1) / 2 = 87 := by norm_num
  rw [he] at h
  exact h

/-- **HEADLINE 54B-6 — `secp256k1` `S₃` (`k = 85`, `m = 170`): segment bound.** -/
theorem secp256k1_S3_segment_lb {s : ℕ}
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (ords : Fin s → ((Fin 85 ⊕ Fin 85) ≃ Fin (2 * 85))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7 (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) s ords W C)
    (A B : Finset (Fin 85 ⊕ Fin 85))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    min ((2 ^ A.card - 1 + 2) / 3) ((2 ^ B.card + 1) / 2) ≤
      ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t) := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  exact sum_roABP_segment_S3_lb secp256k1_two_ne_zero_54 0 7 x_R hR ords W
    h1_inj h2_inj hips hsum A B hAsub hBsub cuts

/-- **Consistency on `secp256k1`: re-derives Shield 5A's `2^19 < W₁ + W₂`.** -/
theorem secp256k1_S3_segment_recovers_2_pow_19
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (ords : Fin 2 → ((Fin 85 ⊕ Fin 85) ≃ Fin (2 * 85))) (W : Fin 2 → ℕ)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7 (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) 2 ords W C) :
    2 ^ 19 < ∑ t : Fin 2, W t := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have hlb := sum_roABP_segment_S3_recovers_cutSep secp256k1_two_ne_zero_54 0 7 x_R hR ords W
    h1_inj h2_inj hips hsum
  have hnum : 2 ^ 19 < (2 ^ (85 / 2 ^ 2) + 1) / 3 := by decide
  exact lt_of_lt_of_le hnum hlb

/-- **HEADLINE 54B-7 — `secp256k1` `S₃`, inequality (10) with two resets of size `28`:**
`2^42 ≤ 3·∑_t W_t² + 1`. -/
theorem secp256k1_S3_reset_two_cuts_ge_2_pow_42 {s : ℕ} (hs : 0 < s)
    (x_R : ZMod Secp256k1.p) (hR : x_R ^ 3 + 0 * x_R + 7 ≠ 0)
    (ords : Fin s → ((Fin 85 ⊕ Fin 85) ≃ Fin (2 * 85))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS3 0 7 (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) s ords W C)
    (cuts : Fin s → List ℕ) (hlen : ∀ t, (cuts t).length = 2)
    (hsorted : ∀ t, CutsSorted 0 (cuts t))
    (hwit : ∀ t, ResetWitness (ords t) (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr)
      28 0 (cuts t)) :
    2 ^ 42 ≤ 3 * (∑ t : Fin s, W t ^ 2) + 1 := by
  have : Fact (Nat.Prime Secp256k1.p) := ⟨Secp256k1.p_prime⟩
  have h := sum_roABP_segment_S3_reset_lb secp256k1_two_ne_zero_54 0 7 x_R hR
    ords W h1_inj h2_inj hips hsum _ _ (Finset.Subset.refl _) (Finset.Subset.refl _) hs
    card_image_inl_85 card_image_inr_85 cuts hlen hsorted hwit
  have he : ((2 + 1) * 28 + 1) / 2 = 42 := by norm_num
  rw [he] at h
  exact h

/-- **HEADLINE 54B-8 — `NIST P-521` `S₄` (`k = 130`): segment bound** (hypotheses exactly as in
the repository's `S₄` floor: a non-root `c₀` and a non-root `x_R`). -/
theorem p521_S4_segment_lb {s : ℕ}
    (c₀ x_R : ZMod p521_p)
    (hc₀ : c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0)
    (hR : x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0)
    (ords : Fin s → ((Fin 130 ⊕ Fin 130) ≃ Fin (2 * 130))) (W : Fin s → ℕ)
    {enc₁ enc₂ : (Fin 130 → Bool) → ZMod p521_p}
    (h1_inj : Function.Injective enc₁) (h2_inj : Function.Injective enc₂)
    {C : (Fin 130 ⊕ Fin 130 → Bool) → ZMod p521_p}
    (hips : IsFunctionalIPSLin
      (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
        (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R) C)
    (hsum : IsSumOfBorderRoABPs (ZMod p521_p) (Fin 130 ⊕ Fin 130) s ords W C)
    (A B : Finset (Fin 130 ⊕ Fin 130))
    (hAsub : A ⊆ Finset.univ.image Sum.inl) (hBsub : B ⊆ Finset.univ.image Sum.inr)
    (cuts : Fin s → List ℕ) :
    min ((2 ^ A.card - 2 + 12) / 13) ((2 ^ B.card + 3) / 4) ≤
      ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t) := by
  have : Fact (Nat.Prime p521_p) := ⟨p521_p_prime⟩
  exact sum_roABP_segment_S4_lb p521_two_ne_zero_54 (-3) (p521_b : ZMod p521_p) c₀ x_R hc₀ hR
    ords W h1_inj h2_inj hips hsum A B hAsub hBsub cuts

end Section4Concrete

/-! ============================================================================
## Section 5: Part A — Linear-Gate Tradeoff Corollaries of Shield 50 (NOT new records)
============================================================================ -/

section Section5PartA

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521FableFrontierBreakthrough

/-- **Corollary (not a new record).** Shield 50's `(3,2;6)` weighted bound
`1998 ≤ 3·#XOR + 2·#AND` together with `#XOR + #AND ≤ size` gives `1998 ≤ 2·size + #XOR`:
any `B₂` circuit for `isValidP521XBool521` of size `760 + d` must contain at least `478 - 2d`
linear gates. -/
theorem p521_b2_two_size_add_linear_ge_1998 (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) :
    1998 ≤ 2 * C.size + C.linearGateCount := by
  have h := (p521_isValidP521X_b2_size_ge_760 b C hcomp).2.1
  have hle := C.linear_add_nonlinear_le_size
  unfold b2CircuitWeighted32_40 b2ProgWeighted32_40 at h
  unfold B2Circuit.linearGateCount B2Circuit.nonlinearGateCount at hle
  show 1998 ≤ 2 * C.size + C.program.linearGateCount
  omega

/-- **Corollary (not a new record).** With at most `477` linear gates the full-`B₂` floor is
`761`; the unconditional record remains Shield 50's `760`. -/
theorem p521_b2_size_ge_761_of_linear_le_477 (b : Bool) (C : B2Circuit 521 1)
    (hcomp : ∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb))
    (hlin : C.linearGateCount ≤ 477) :
    761 ≤ C.size := by
  have h := p521_b2_two_size_add_linear_ge_1998 b C hcomp
  omega

end Section5PartA

/-! ============================================================================
## Section 6: Master Shield 54 Suite
============================================================================ -/

section Section6MasterSuite

open Cslib.Circuits
open RhoFloor.CircuitDefs
open RhoFloor.GateElimSharp
open RhoFloor.FullBasisGateElimFloor
open RhoFloor.P521ConcreteBoolCircuitFloors
open RhoFloor.P521GateElimBeyond782Floor
open RhoFloor.P521FableFrontierBreakthrough

/-- **Shield 54 Master Suite.** Exact content, in order:
1. **(B)** `NIST P-521` `S₃` (`k = 174`): segment bound for ANY `s`, ANY block-respecting `A, B`,
   ANY per-order cut lists (`p521_S3_segment_lb`).
2. **(B)** `NIST P-521` `S₃`: Shield 5A's `2^41 < W₁ + W₂` re-derived from 1.
3. **(B)** `NIST P-521` `S₃`: Seam 37F inequality (10) at two resets of size `58`:
   `2^87 ≤ 3·∑ W_t² + 1`, conditional on the explicit `ResetWitness` hypothesis (Lemma 1).
4. **(B)** `secp256k1` `S₃` (`k = 85`): segment bound, Shield 5A's `2^19`, and inequality (10)
   at two resets of size `28`: `2^42 ≤ 3·∑ W_t² + 1`.
5. **(B)** `NIST P-521` `S₄` (`k = 130`): segment bound.
6. **(A, carried from Shield 50 — no new record)** `760 ≤ size` (full `B₂`),
   `1120 ≤ binaryGateCount` and `1129 ≤ size` (raw `Cslib` `U₂`).
7. **(A, corollary — not a new record)** `1998 ≤ 2·size + #XOR`, and `761 ≤ size` when
   `#XOR ≤ 477`. -/
def P521Shield54Suite : Prop :=
  -- 1. P-521 S₃ segment bound
  (∀ (s : ℕ) (x_R : ZMod p521_p),
    x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
    ∀ (ords : Fin s → ((Fin 174 ⊕ Fin 174) ≃ Fin (2 * 174))) (W : Fin s → ℕ)
      (enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p,
        IsFunctionalIPSLin (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) s ords W C →
        ∀ (A B : Finset (Fin 174 ⊕ Fin 174)),
          A ⊆ Finset.univ.image Sum.inl → B ⊆ Finset.univ.image Sum.inr →
          ∀ cuts : Fin s → List ℕ,
            min ((2 ^ A.card - 1 + 2) / 3) ((2 ^ B.card + 1) / 2) ≤
              ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) ∧
  -- 2. P-521 S₃: Shield 5A's 2^41 recovered
  (∀ (x_R : ZMod p521_p),
    x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
    ∀ (ords : Fin 2 → ((Fin 174 ⊕ Fin 174) ≃ Fin (2 * 174))) (W : Fin 2 → ℕ)
      (enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p,
        IsFunctionalIPSLin (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) 2 ords W C →
        2 ^ 41 < ∑ t : Fin 2, W t) ∧
  -- 3. P-521 S₃: inequality (10) with two resets of size 58
  (∀ (s : ℕ), 0 < s → ∀ (x_R : ZMod p521_p),
    x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
    ∀ (ords : Fin s → ((Fin 174 ⊕ Fin 174) ≃ Fin (2 * 174))) (W : Fin s → ℕ)
      (enc₁ enc₂ : (Fin 174 → Bool) → ZMod p521_p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 174 ⊕ Fin 174 → Bool) → ZMod p521_p,
        IsFunctionalIPSLin (fun z => semaevS3 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod p521_p) (Fin 174 ⊕ Fin 174) s ords W C →
        ∀ cuts : Fin s → List ℕ, (∀ t, (cuts t).length = 2) → (∀ t, CutsSorted 0 (cuts t)) →
          (∀ t, ResetWitness (ords t) (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr)
            58 0 (cuts t)) →
          2 ^ 87 ≤ 3 * (∑ t : Fin s, W t ^ 2) + 1) ∧
  -- 4. secp256k1 S₃: segment bound, 2^19, and inequality (10) with two resets of size 28
  ((∀ (s : ℕ) (x_R : ZMod Secp256k1.p), x_R ^ 3 + 0 * x_R + 7 ≠ 0 →
    ∀ (ords : Fin s → ((Fin 85 ⊕ Fin 85) ≃ Fin (2 * 85))) (W : Fin s → ℕ)
      (enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p,
        IsFunctionalIPSLin (fun z => semaevS3 0 7
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) s ords W C →
        ∀ (A B : Finset (Fin 85 ⊕ Fin 85)),
          A ⊆ Finset.univ.image Sum.inl → B ⊆ Finset.univ.image Sum.inr →
          ∀ cuts : Fin s → List ℕ,
            min ((2 ^ A.card - 1 + 2) / 3) ((2 ^ B.card + 1) / 2) ≤
              ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) ∧
   (∀ (x_R : ZMod Secp256k1.p), x_R ^ 3 + 0 * x_R + 7 ≠ 0 →
    ∀ (ords : Fin 2 → ((Fin 85 ⊕ Fin 85) ≃ Fin (2 * 85))) (W : Fin 2 → ℕ)
      (enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p,
        IsFunctionalIPSLin (fun z => semaevS3 0 7
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) 2 ords W C →
        2 ^ 19 < ∑ t : Fin 2, W t) ∧
   (∀ (s : ℕ), 0 < s → ∀ (x_R : ZMod Secp256k1.p), x_R ^ 3 + 0 * x_R + 7 ≠ 0 →
    ∀ (ords : Fin s → ((Fin 85 ⊕ Fin 85) ≃ Fin (2 * 85))) (W : Fin s → ℕ)
      (enc₁ enc₂ : (Fin 85 → Bool) → ZMod Secp256k1.p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 85 ⊕ Fin 85 → Bool) → ZMod Secp256k1.p,
        IsFunctionalIPSLin (fun z => semaevS3 0 7
          (enc₁ (fun i => z (Sum.inl i))) (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod Secp256k1.p) (Fin 85 ⊕ Fin 85) s ords W C →
        ∀ cuts : Fin s → List ℕ, (∀ t, (cuts t).length = 2) → (∀ t, CutsSorted 0 (cuts t)) →
          (∀ t, ResetWitness (ords t) (Finset.univ.image Sum.inl) (Finset.univ.image Sum.inr)
            28 0 (cuts t)) →
          2 ^ 42 ≤ 3 * (∑ t : Fin s, W t ^ 2) + 1)) ∧
  -- 5. P-521 S₄ segment bound
  (∀ (s : ℕ) (c₀ x_R : ZMod p521_p),
    c₀ ^ 3 + (-3 : ZMod p521_p) * c₀ + (p521_b : ZMod p521_p) ≠ 0 →
    x_R ^ 3 + (-3 : ZMod p521_p) * x_R + (p521_b : ZMod p521_p) ≠ 0 →
    ∀ (ords : Fin s → ((Fin 130 ⊕ Fin 130) ≃ Fin (2 * 130))) (W : Fin s → ℕ)
      (enc₁ enc₂ : (Fin 130 → Bool) → ZMod p521_p),
      Function.Injective enc₁ → Function.Injective enc₂ →
      ∀ C : (Fin 130 ⊕ Fin 130 → Bool) → ZMod p521_p,
        IsFunctionalIPSLin (fun z => semaevS4 (-3) (p521_b : ZMod p521_p)
          (enc₁ (fun i => z (Sum.inl i))) c₀ (enc₂ (fun j => z (Sum.inr j))) x_R) C →
        IsSumOfBorderRoABPs (ZMod p521_p) (Fin 130 ⊕ Fin 130) s ords W C →
        ∀ (A B : Finset (Fin 130 ⊕ Fin 130)),
          A ⊆ Finset.univ.image Sum.inl → B ⊆ Finset.univ.image Sum.inr →
          ∀ cuts : Fin s → List ℕ,
            min ((2 ^ A.card - 2 + 12) / 13) ((2 ^ B.card + 3) / 4) ≤
              ∑ t : Fin s, W t ^ (cuts t).length * segProd (ords t) A B 0 (cuts t)) ∧
  -- 6. Carried single-output records (Shield 50; no new record in this shield)
  ((∀ (b : Bool) (C : B2Circuit 521 1),
    (∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) → 760 ≤ C.size) ∧
   (∀ C : BoolCircuit 521 1,
    (∀ x : Fin 521 → Bool, evalBool C x 0 = isValidP521XBool521 x) →
    1120 ≤ binaryGateCount C ∧ 1129 ≤ C.size)) ∧
  -- 7. Linear-gate tradeoff corollaries (not new records)
  (∀ (b : Bool) (C : B2Circuit 521 1),
    (∀ xb : Fin 521 → Bool, C.eval xb 0 = xor b (isValidP521XBool521 xb)) →
    1998 ≤ 2 * C.size + C.linearGateCount ∧ (C.linearGateCount ≤ 477 → 761 ≤ C.size))

/-- **Master Theorem (`p521_shield54_suite`):** unconditional proof of `P521Shield54Suite`. -/
theorem p521_shield54_suite : P521Shield54Suite :=
  ⟨fun _ x_R hR ords W _ _ h1 h2 _ hips hsum A B hA hB cuts =>
      p521_S3_segment_lb x_R hR ords W h1 h2 hips hsum A B hA hB cuts,
   fun x_R hR ords W _ _ h1 h2 _ hips hsum =>
      p521_S3_segment_recovers_2_pow_41 x_R hR ords W h1 h2 hips hsum,
   fun _ hs x_R hR ords W _ _ h1 h2 _ hips hsum cuts hlen hsorted hwit =>
      p521_S3_reset_two_cuts_ge_2_pow_87 hs x_R hR ords W h1 h2 hips hsum cuts hlen hsorted hwit,
   ⟨fun _ x_R hR ords W _ _ h1 h2 _ hips hsum A B hA hB cuts =>
      secp256k1_S3_segment_lb x_R hR ords W h1 h2 hips hsum A B hA hB cuts,
    fun x_R hR ords W _ _ h1 h2 _ hips hsum =>
      secp256k1_S3_segment_recovers_2_pow_19 x_R hR ords W h1 h2 hips hsum,
    fun _ hs x_R hR ords W _ _ h1 h2 _ hips hsum cuts hlen hsorted hwit =>
      secp256k1_S3_reset_two_cuts_ge_2_pow_42 hs x_R hR ords W h1 h2 hips hsum cuts hlen
        hsorted hwit⟩,
   fun _ c₀ x_R hc₀ hR ords W _ _ h1 h2 _ hips hsum A B hA hB cuts =>
      p521_S4_segment_lb c₀ x_R hc₀ hR ords W h1 h2 hips hsum A B hA hB cuts,
   ⟨fun b C hcomp => (p521_isValidP521X_b2_size_ge_760 b C hcomp).1,
    fun C hC => ⟨p521_isValidP521X_u2_binaryGateCount_ge_1120 C hC,
                 p521_isValidP521X_u2_size_ge_1129 C hC⟩⟩,
   fun b C hcomp => ⟨p521_b2_two_size_add_linear_ge_1998 b C hcomp,
                     fun hlin => p521_b2_size_ge_761_of_linear_le_477 b C hcomp hlin⟩⟩

end Section6MasterSuite

end RhoFloor.P521AmortizedU2AndSeam37FSemaev
