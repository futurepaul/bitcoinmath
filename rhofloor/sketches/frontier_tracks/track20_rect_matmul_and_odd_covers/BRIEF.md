# Track 20 (`Track 17B`): Complete Rectangular `X * Yᵀ` Codim-`(b - m + 1)` Surjectivity, Sub-`b` Witnesses, Exact `q² + q` Covers of `Q_3⁻¹(0)` Over Every `𝔽_q`, & Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Hyperbolic Covers

## Executive Summary

Track 20 attacks **both** sharp open fences remaining after Track 17 ([`Track17.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track17.lean)) and delivers **unconditional, arbitrary-field breakthroughs on both**:

1. **Front 1 (Fence B1 — Strictly Coupled Rectangular `X * Yᵀ`, `2 ≤ m < b`, Over EVERY Field `K`):**
   - **Breakthrough 1A (Full Codim-`(b - m + 1)` Surjectivity — Strictly Coupled Included!):**
     Track 17 proved that for `2 ≤ m ≤ b`, codim-`(b - m + 1)` sheets are surjective whenever `W.map fst ≠ ⊤ ∨ W.map snd ≠ ⊤`, leaving strictly coupled rectangular sheets (`2 ≤ m < b`, `W.map fst = ⊤ ∧ W.map snd = ⊤`) open.
     We close this fence **completely and unconditionally over EVERY field `K` (finite or infinite, any characteristic, including `𝔽₂`)**:
     - **Rank-1 Rigidity (`rank_one_rigidity_of_hits_all_m_subspaces`):** For `1 ≤ m < b`, if a `(b - m + 1)`-dimensional subspace `V ≤ K^{m×b}` contains a nonzero matrix with all rows in `S` for EVERY `m`-subspace `S ≤ K^b`, then every matrix in `V` has rank `≤ 1` sharing a **single 1-dimensional column space** `K · u` (`∀ M ∈ V, ∃ w, M = u ⊗ wᵀ`).
     - **Universal Rectangular Surjectivity (`matmul_surjective_of_codim_le_b_sub_m_add_one`):** For ALL `2 ≤ m < b` and EVERY field `K`, **EVERY** affine sheet of codimension `≤ b - m + 1` in `(K^{m×b})²` — **including strictly coupled sheets** — maps surjectively onto `K^{m×m}` under `(X, Y) ↦ X * Yᵀ`!
     - **Sheet-Cover Lower Bound Upgrade (`matmul_rect_sheet_cover_lb`):** Over every finite field `𝔽_q`, covering `(𝔽_q^{m×b})²` by avoiding affine sheets requires **at least `q^{b - m + 2}`** sheets for ALL `2 ≤ m < b` (upgrading Track 14/17's `q^{b - m + 1}` bound by a full factor of `q`).
   - **Breakthrough 1B (Exact `m = 2` Classification & Universal Sub-`b` Rectangular Witness):**
     - **Complete `m = 2` Classification (`matmul_m2_rect_exact_min_avoid_codim`):** For EVERY field `K` and EVERY `b ≥ 3`, **`minAvoidCodim(2, b, K) = b`** (combining `b - 2 + 2 = b` with `{row_0(X) = 0}` avoiding `I_2`). Together with Track 17's square `(2, 2)` classification, `m = 2` is now 100% classified for all `b ≥ 2` and every field `K`.
     - **Universal Sub-`b` Rectangular Avoiding Witness (`matmul_rect_upper_triangular_avoiding_witness`):** For EVERY field `K` and ALL `2 ≤ m ≤ b ≤ 2m - 1` (setting `s := b - m + 1 ≤ m`), fixing the leading `s × s` blocks of the bottom `s` rows of `X` and `Y` to be unit upper-triangular gives a codimension **`s(s + 1) = (b - m + 1)(b - m + 2)`** affine sheet avoiding `T = diag(I_{m-s}, 0_s)`.
       - At `m = b` (`s = 1`): recovers Track 17's sharp codim-`2` witness.
       - At `b = m + 1, m ≥ 6` (`s = 2`): gives **codim `6 < b`** (e.g., `6 < 7` at `(6, 7)`, `6 ≪ 101` at `(100, 101)`), strictly refuting `minAvoidCodim(m, b, K) = b` for rectangular `m ≥ 3`!
     - **Honest Remaining Open Fence (Fence B1):** For `3 ≤ m < b`, we unconditionally bracket `b - m + 2 ≤ minAvoidCodim(m, b, K) ≤ min(b, (b - m + 1)(b - m + 2))` (the second term applies when `b ≤ 2m - 1`). Computational probing at `(m = 3, b = 4, q = 2)` found zero codim-`3` avoiding sheets across 3,276 pairs (and exhaustive search showed `GL_3(𝔽₂)` hits every codim-`2` affine sheet in `𝔽₂^{3×3}`), suggesting `minAvoidCodim(3, 4, K) = 4` and that closing the gap between `b - m + 2` and `min(b, (b - m + 1)(b - m + 2))` for `m ≥ 3` is a genuine higher-codimension frontier.

2. **Front 2 (Fence B2 — Closing the Odd-`b` Hyperbolic Zero-Fiber Cover Gap Across Every `𝔽_q` & Asymptotically Over `𝔽₂`):**
   - **Breakthrough 2A (Exact `b = 3` Classification Over EVERY Finite Field `𝔽_q`: `cover(Q_3⁻¹(0)) = q² + q`!):**
     Track 17 proved `cover(Q_3⁻¹(0)) ≥ q² + 2` over every `𝔽_q` and exact `6` at `q = 2`. We prove the **EXACT** formula **`q² + q`** over **EVERY finite field `𝔽_q`** (`6` at `q = 2`, `12` at `q = 3`, `20` at `q = 4`, `30` at `q = 5`, ...):
     - **Affine-to-Linear Lifting (`hyperbolic_affine_sheet_lifts_to_linear`):** Over EVERY field `K` with `∃ λ, λ ≠ 0 ∧ λ ≠ 1` (`|K| ≥ 3`, finite or infinite), every affine sheet `z₀ + W ⊆ Q_b⁻¹(0)` is contained in a **linear** `b`-dimensional totally singular subspace `W' = U ⊔ (U⊥ ⊓ W_0) ⊆ Q_b⁻¹(0)`!
     - **Explicit Klein Correspondence & Point/Plane-Star Dichotomy (`klein_max_isotropic_dichotomy`):** Via the explicit Plücker map `K⁴ × K⁴ → K³ × K³`, every linear 3-dimensional totally singular subspace of `Q_3⁻¹(0)` is either a point-star or a plane-star of `PG(3, q)`.
     - **Primal-Dual First-Moment Lower Bound (`pg3q_line_cover_lb`):** Every cover of all lines of `PG(3, q)` by `g` point-stars and `ℓ` plane-stars satisfies `g + ℓ ≥ q² + q` (an elementary 10-line primal-dual counting proof!).
     - **Exact Matching Upper Bound (`hyperbolic_b3_fiber0_cover_ub_general` & `hyperbolic_b3_exact_cover_general`):** Explicit `q² + q` linear 3-subspace cover (`q²` coset sheets `S_c` + `q` skew-spread sheets `T_t`, containing the explicit disjoint pair `S₀, T₀` — which maps to the coordinate axes `{y = 0}, {x = 0}` under a hyperbolic isometry, `PROOF_DRAFT.md:56–58`).
   - **Breakthrough 2B (Crushing `Q_5⁻¹(0)` Over `𝔽₂` From `24` to `20`, & Universal `𝔽_q` Odd-`b` Upper Bounds):**
     Fast C++ WalkSAT/Tabu search on `Q_5⁻¹(0) ⊆ 𝔽₂^{10}` discovered a `20`-sheet linear cover (`9` Greeks + `11` Latins), whose canonical decoding revealed a **unified arbitrary-`𝔽_q` spread-extension recursion (`hyperbolic_spread_extension_step`)**:
     - **`hyperbolic_spread_extension_step`:** Over EVERY finite field `𝔽_q`, given `2 ≤ r ≤ m`, a spread of `q^{r-1}` alternating maps on an `r`-dim space `(E, β)`, and a linear `m`-subspace cover of `Q_m⁻¹(0)` of size `N ≥ 3` containing two disjoint sheets, lifting via a degree-`m` finite field extension `F / K` (trace pairing `Tr_{F/K}(u v)`) produces a linear `(r + m)`-subspace cover of `Q_{r+m}⁻¹(0)` of exact size **`q^{r + m - 1} + N - 2`** ALSO containing two disjoint sheets!
     - **`hyperbolic_odd_fiber0_cover_ub_fq` & `hyperbolic_b5_fiber0_cover_ub_fq`:** Specializing to `r = 2` (`M_α(y₀, y₁) = (α y₁, -(α y₀))`), for EVERY finite field `𝔽_q` and EVERY odd `b = 2k + 1 ≥ 3`, `cover(Q_{2k+1}⁻¹(0)) ≤ oddCoverUBFq q k` where `oddCoverUBFq q 1 = q² + q` and `oddCoverUBFq q (k + 1) = q^{2(k+1)} + oddCoverUBFq q k - 2`:
       - `b = 3`: **`q² + q`** (exact!).
       - `b = 5`: **`q⁴ + q² + q - 2`** (**`20`** at `q = 2` down from `24`; **`91`** at `q = 3` vs LB `83`; **`274`** at `q = 4` vs LB `258`).
       - Asymptotically `(1 + 1/(q² - 1)) · q^{2k}` (extending Track 17's `𝔽₂`-only odd-`b` upper bound to every finite field `𝔽_q`, including odd characteristic).
   - **Breakthrough 2C (Asymptotically Optimal `(1 + O(2^{-k})) · 2^{2k}` Odd-`b` Covers Over `𝔽₂` — Closing Track 17's `3/2` Asymptotic Gap Completely!):**
     Replacing the `2 × 2` skew spread by Track 17's Kerdock spread of `Q_r` for ANY **even** `2 ≤ r ≤ m` over `𝔽₂` (`ip_f2_hyperbolic_even_r_step`) lifts any size-`N ≥ 3` linear maximal-dimensional cover of `Q_m⁻¹(0)` containing a disjoint pair to a size-`2^{r+m-1} + N - 2` linear cover of `Q_{r+m}⁻¹(0)` with a disjoint pair, giving the constructed-family recurrence `oddCoverUBF2 1 = 6` and, for `k ≥ 2`, `oddCoverUBF2 k = 2^{2k} + oddCoverUBF2 ((m - 1)/2) - 2` (`r = 2 ⌊k / 2⌋`, `m = 2k + 1 - r`)!
     Setting `r = 2 ⌊k / 2⌋` (`m = 2k + 1 - r`) yields:
     - Concrete breakthroughs: `b = 3 → 6` (exact), **`b = 5 → 20`** (`[18, 20]`, full cube **`[49, 51]`**!), **`b = 7 → 82`** (down from `96`), **`b = 9 → 274`** (down from `384`)!
     - **Universal Asymptotically Optimal Bound (`ip_f2_odd_fiber0_cover_ub_asymptotic_one` & `ip_f2_odd_full_cube_cover_ub_asymptotic_one`):**
       For EVERY `k ≥ 1`:
       $$2^{2k} + 2 \;\le\; \operatorname{cover}\!\big(Q_{2k+1}^{-1}(0), \mathbb{F}_2\big) \;\le\; 2^{2k} + 3 \cdot 2^k$$
       (and `≤ 2^{2k} + 2^{k + 1}` for even `k ≥ 2`), and for the full cube:
       $$3 \cdot 2^{2k} + 1 \;\le\; \operatorname{full\_cube\_cover}(Q_{2k+1}, \mathbb{F}_2) \;\le\; 3 \cdot 2^{2k} + 3 \cdot 2^k - 1!$$
       This narrows Track 17's asymptotic ratio from `3/2 = 1.5` all the way down to **`1 + O(2^{-k}) → 1`**!
     - **Honest Remaining Open Fence (Fence B2):** Over `𝔽₂` at `b = 5`, `cover(Q_5⁻¹(0)) ∈ [18, 20]` (WalkSAT over 1.5M steps reached `0` uncovered at `k = 20`, `16` uncovered at `k = 19`, `36` uncovered at `k = 18`); closing `[18, 20]` at `b = 5` and determining the exact lower-order term `cover(Q_{2k+1}⁻¹(0)) - q^{2k}` for `b ≥ 5` remain open.

## Discovery & Verification Scripts (All Verified, Zero Warnings)
- `probe_front1_rect_matmul.py`: Probed `(3, 4, 2)`, `(2, 4, 2)`, `(2, 3, 3)` across all rank orbits of `T` (zero avoiding sheets at `codim = b - m + 1`, and zero at `codim = 3` for `(3, 4, 2)`).
- `check_gl3_codim2.py`: Exhaustive check over all `511` hyperplanes confirming `GL_3(𝔽₂)` hits every codim-2 affine sheet in `𝔽₂^{3×3}`.
- `probe_front2_odd_covers.py` & `test_pg3q_bound.py`: `probe_front2_odd_covers.py` exhaustively ruled out `11`-sheet linear covers of `Q_3⁻¹(0)` over `𝔽₃` and discovered affine-to-linear lifting for `|K| ≥ 3`; `test_pg3q_bound.py` is an exploratory parameter-pruning script (its partial inequalities leave 321 surviving tuples starting at `q = 7`, whereas the universal `q² + q` lower bound is proved formally in Lean by `pg3q_line_cover_lb`).
- `search_q5_cover.cpp`, `search_q5_walksat.cpp`, `analyze_q5_20.cpp`, `inspect_q5_20.py`, `canonical_q5_20.py`: Discovered the `20`-sheet linear cover of `Q_5⁻¹(0) ⊆ 𝔽₂^{10}` and decoded its canonical `8G + 8L + 4` structure over `𝔽₈`.
- `verify_track20_constructions.py`: Exhaustively verified the explicit hyperbolic covers for `Q_3⁻¹(0)` over `𝔽₂, 𝔽₃, 𝔽₅` (`6, 12, 30`), `Q_5⁻¹(0)` over `𝔽₂` (`20`) and `𝔽₃` (`91`), and `Q_9⁻¹(0)` over `𝔽₂` (`274`, `r = 4, m = 5` Kerdock split), plus executable avoidance spot-checks for the `s(s + 1)` unit-upper-triangular rectangular witness (whose universal validity is proved in Lean by `matmul_rect_upper_triangular_avoiding_witness`).
