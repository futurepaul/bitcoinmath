# Track 19: Exact Pointwise-Sharp Polarized `MM_n` Extraction (`c*(n, h, K) = n - ⌊√h⌋`) Over Every Field `K`

## Executive Summary

Track 19 **completely closes** the polarized matrix-multiplication compression gap left open by Track 12 (`h < n²/2`, `c = n - ⌈√(2h)⌉`, `liminf t/n² ≥ 1/4`) and Track 17 (`h < (12 - 8√2) n² ≈ 0.6863 n²`, `liminf t/n² ≥ 6 - 4√2 ≈ 0.3431`), and establishes the **exact pointwise-sharp extremal formula** over **every field `K` (finite or infinite, any characteristic)**:

$$c^*(n, h, K) \;=\; n - \lfloor\sqrt{h}\rfloor \qquad \text{for every } n \ge 0,\; 0 \le h \le n^2,\; \text{and every field } K!$$

Specifically, with **zero `ε`-loss, zero `n ≥ N₀` threshold, and zero Strassen cubing**:

1. **Exact Pointwise Square Extraction (`polarized_sharp_square_extraction`):** For **every** field `K`, every `n, h : ℕ`, and every subspace `V ≤ Mat_n(K) × Mat_n(K)` of codimension `≤ h`, there exist linear maps `ΦA, ΦB : Mat_c(K) →ₗ Mat_n(K)`, `Λ : Mat_n(K) →ₗ Mat_n(K)`, and projection matrices `P : Mat_{c×n}(K)`, `Q : Mat_{n×c}(K)` for **`c = n - ⌊√h⌋`** such that `(ΦA X + Λ(ΦB Y), ΦB Y) ∈ V` and `P * (ΦA X * ΦB Y) * Q = X * Y` identically for all `X, Y ∈ Mat_c(K)`.
   - **Exact quantifiers (pointwise vs linear-scale):**
     - Pointwise for **every** `0 ≤ h ≤ n²`, `c = n - ⌊√h⌋` is exact: at `h = n² - 1` it gives `c = 1` (witnessed tightly by `V = span(E_{11}) × Mat_n`, which has `codim = n² - 1` and `c = 1`), and at `h = n²` it gives `c = 0`.
     - Linear-scale extraction `c = Ω_ε(n)` holds for every **fixed** fractional gap `ε = (den - num) / den > 0` (`h ≤ (1 - ε) n²`), where unconditionally for all `n : ℕ` we have `c = n - ⌊√h⌋ ≥ (1 - √(1 - ε)) n ≥ ⌊((den - num) * n) / (2 * den)⌋` (`sub_sqrt_ge_half_gap`, `track19_subspace_deg2_sharp_linear_scale`).
2. **Exact Matching `D × D` Block Obstruction (`polarized_sharp_square_obstruction`):** For **every** field `K`, every `D ≤ n`, and every `c > n - D`, the codimension-`D²` subspace `V_D = {(A, B) ∈ Mat_n(K)² | ∀ i < D, ∀ j < D, A i j = 0}` admits **NO** polarized `MM_{c, c, c}` extraction — matching `c = n - ⌊√h⌋` on the nose at every `h = D²` (and generalizing the `h = n²` annihilation wall `polarized_annihilation_threshold_exact_any_field` at `D = n`)!
3. **Direct Square Tensor-Rank & `𝔽₂` Circuit Bounds (No Cubing!):**
   - Over **every** field `K` (`polarized_sharp_square_tensor_rank_lb_any_field`): any rank-`R` bilinear decomposition of `p₁.1 * p₂.2 + p₂.1 * p₁.2` on `V × V` (`codim V ≤ h`) directly forces `mmTensorRank K (n - Nat.sqrt h) ≤ R`.
   - Over `𝔽₂` (`track19_subspace_deg2_sharp_square_tensor_rank_le`): any `f2MM n` circuit `C` whose wires drop to `IsDegLe 2` on a subspace `V ≤ 𝔽₂^{2n²}` of codimension `≤ h` directly satisfies:
     $$\mathbf{\mathrm{f2MMTensorRank}\bigl(n - \lfloor\sqrt{h}\rfloor\bigr) \;\le\; 2 \cdot C.\mathrm{mcSize}}$$
     for **every** `n, h : ℕ` — strictly upgrading Track 12's `n - ⌈√(2h)⌉` by the exact factor `√2` inside the square root!

---

## Core Architecture: Two-Stage Cascaded Row-Filtration + Sharp 1-D Line-Projection Telescoping

Tracks 12 and 17 bottlenecked on applying oblivious two-sided rank-drop correction to at least one side `H_Bᵀ`: in Track 17, `stepB_single_side_rank_drop` used `(a₁ + a₂)(b + 1)` at finite `n`, while the balanced-split asymptotic parameter wall `hybrid_balanced_parameter_wall` (`Track17.lean:3312–3322`) showed that the parameter system `a₁ + b ≤ n, n(a₂ + b) + h/2 ≤ n², h/2 ≤ (a₁ + a₂) b` cannot pass `h ≤ (12 - 8√2) n²`.

Track 19 removes two-sided correction, rank-drop, `matPerp` duals, and left/right case splits completely, then refines each stage via **1-D line-projection telescoping** (suggested during Review #1):

1. **Dual-Free Rank-Nullity Split (`polarized_rank_nullity_split`):** Splits any `V ≤ Mat_n(K)²` via `π₂|_V` into `V_A = {A | (A, 0) ∈ V}`, `V_B = {B | ∃ A, (A, B) ∈ V}`, and global linear section `Λ : Mat_n(K) →ₗ Mat_n(K)` with `h_A + h_B = codim V ≤ h`.
2. **Sharp Single-Stage Rectangular Lemma Over Every Field `K` (`rect_row_filtration_sharp`):** For every field `K`, `1 ≤ k ≤ d`, `p ≤ n`, and `W ≤ Mat_{n × d}(K)` with `codim W < (n - p + 1)(d - k + 1)`, constructs `(P, T, Φ)` into `W` with `P * Φ(X) * T = X` identically:
   - Row-filtration pivot spaces `S_i ≤ K^d` satisfy `∑ dim S_i = dim W`.
   - Inductively project ambient dimension `m + 1 → m` down to `k` via a 1-D line `K · v` preserving average excess weight `w_k(s) = max(0, s + 1 - k)` (finite `K`: averaging over nonzero `v ∈ E \ {0}` using `(m - k + 2)(Q^s - 1) ≤ (s + 1 - k)(Q^{m+1} - 1)` for all `Q ≥ 2`, `k ≤ m`, `k ≤ s ≤ m + 1`; infinite `K`: picking `v ≠ 0` outside all proper `S_i ≠ ⊤`).
   - Telescoping yields `π : K^d →ₗ K^k` with `(d - k + 1) · |good| ≥ dim W - n(k - 1) > (p - 1)(d - k + 1)`, hence `|good| ≥ p`, and linear back-substitution (`row_filtration_backsub_of_good_T`) builds `(P, Φ)` over every characteristic.
3. **Sharp Square Cascade (`polarized_sharp_square_extraction`):** For `D := ⌊√h⌋ + 1` (`h < D²`), split `a := ⌊h_A / D⌋`, `w := n - a`:
   - Stage 1 on `V_A` with `(p, k) = (c, w)` satisfies `h_A < D(a + 1) = (n - c + 1)(n - w + 1)`, producing `(P, T, Φ_A)` with `mulT : C ↦ T * C` **automatically injective** (`c ≥ 1`).
   - Stage 2 on `W_Cᵀ = (V_B.comap mulT)ᵀ ≤ Mat_{n × w}(K)` with `(p, k) = (c, c)` satisfies `codim W_Cᵀ ≤ h_B < D(D - a) = (n - c + 1)(w - c + 1)`, producing `(Qᵀ, M_leftᵀ, Ψ_Cᵀ)`.
   - Stage 3 sets `ΦA'(X) := Φ_A(X * M_left)` and `ΦB'(Y) := T * Ψ_C(Y)`, giving exact square `P * (ΦA'(X) * ΦB'(Y)) * Q = X * Y`.

---

## Literature Positioning & Honest Scope

- **Relation to Strassen's compression theorem & Alman–Li (CCC 2026):**
  - Classical Strassen compression (see [Wigderson–Zuiddam 2025, Theorem 11.12](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=111); cf. also [Alman–Li, CCC 2026, §5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)) achieves the rectangular threshold `codim W < (n - p + 1)(d - k + 1)` over **sufficiently large fields** via duality / Zariski-open projections.
  - Track 19's contribution is: (i) removing the large-field restriction completely — proving `rect_row_filtration_sharp` over **every** field `K` (finite or infinite, including `𝔽₂`!) via 1-D line-projection telescoping; (ii) establishing the exact pointwise extremal formula `c*(n, h, K) = n - ⌊√h⌋` for polarized `MM_n` with the matching `D × D` block obstruction across all fields; and (iii) bridging directly to semantic degree-`≤ 2` Boolean `𝔽₂` circuits (`f2MMTensorRank (n - Nat.sqrt h) ≤ 2 * C.mcSize`, no cubing), all formally verified in standalone Mathlib4-only Lean 4. We make no unverified global priority claims beyond this scope.
- **Conditional asymptotic circuit consequence (`liminf t / n² ≥ 1/2`):**
  - Mathematically combining `track19_subspace_deg2_sharp_square_tensor_rank_le` / `track19_subspace_deg2_sharp_linear_scale` with Track 12's `stepA_deg3_program_erasure` (`h = 2 * cubicSpanDim`, plus Track 12's complete affine-stepped argument at `Track12.lean:6035–6154`; note `Track12.lean` and `Track19.lean` define separate mathematically equivalent circuit types—e.g. `IsDegLe` uses function equality in `Track12.lean:437` and pointwise equality in `Track19.lean:2735`, equivalent by function extensionality—not yet linked inside Lean) and the external pointwise lower bound `R_{𝔽₂}(MM_N) ≥ N^{9/4}` (Nov 2026 preprint; also implied for every `N ≥ 2` by `ω_{𝔽₂} = 9/4` via tensor powering `R(N^r) ≤ R(N)^r`) yields: for any family of degree-3 or affine-stepped `MM_n` circuits with `m = o(n^{9/4})` AND gates, **`liminf_{n → ∞} t / n² ≥ 1/2`**.
  - Importantly, the `1/2` constant is sharp **for this codimension-only erasure strategy** (`h = 2 t` paired with the `h = n²` polarized annihilation wall), not a tightness claim for the `MM_n` circuit lower bound itself.

## Progression Across Frontier Tracks

| Track | Method | Field(s) | Extracted Size `c` | Codim Ceiling | Conditional `liminf t / n²` (`m = o(n^{9/4})`, ext. `R_{𝔽₂}(MM_N) ≥ N^{9/4}`) |
|---|---|---|---|---|---|
| Track 8 | Affine-stepped one-sided cut | `𝔽₂` | `n - 2⌈√(2t)⌉` | `h < n² / 4` | `1/8 = 0.125` |
| Track 12 | Oblivious two-sided rank-drop | `𝔽₂` | `n - ⌈√(2h)⌉` | `h < n² / 2` | `1/4 = 0.250` |
| Track 17 | Hybrid single-sided rank-drop + row-filtration | `𝔽₂` | `p, k, q = Ω_ε(n)` (cubed) | `h < (12 - 8√2) n²` | `6 - 4√2 ≈ 0.3431` |
| **Track 19** | **1-D line-projection sharp cascade** | **Every field `K`** | **`n - ⌊√h⌋` (EXACT square, no cube!)** | **`h < n²` (EXACT!)** | **`1/2 = 0.500`** |

## Artifacts & Verification

- **Python constructive & exhaustive verifier:** [`verify_track19.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track19_polarized_to_nsq/verify_track19.py) (verified with `python3 -W error -B`, exit `0`):
  - Exhaustive pure-`ℕ` verification over all `30,680` `(n, h, h_A)` triples for `1 ≤ n ≤ 12` and all `1,650` `(num, den, n)` tuples for `sub_sqrt_ge_half_gap`, plus sampled split checks for the legacy rectangular cascade up to `99/100`.
  - Constructive sharp 1-D line-projection cascade over `𝔽₂` and `𝔽₃` (up to `h = 90/100`, `h = n² - 1` boundary `span(E_{11}) × Mat_n`, and `MM_4` / `MM_3`), certified **exhaustively over all `c⁴` matrix-unit pairs** (`256/256` at `c = 4`, `81/81` at `c = 3`, `16/16` at `c = 2`).
  - Constructive + kernel verification of `V_D` block obstruction over `𝔽₂` and `𝔽₃`, plus exhaustive `36/36` `GL_2(𝔽₂)²` verification at `(n = 2, D = 1)`.
- **Proof draft:** [`PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track19_polarized_to_nsq/PROOF_DRAFT.md).
- **Lean 4 formalization:** [`RhoFloor/Frontier/Track19.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track19.lean) (`3,604` lines, `21` public `theorem`s, `62` public `lemma`s, `lake env lean` exit `0`, zero warnings, all `21/21` public theorems audited strictly `[propext, Classical.choice, Quot.sound]`).
- **Lean status ledger:** [`RhoFloor/Frontier/TRACK19_LEAN_STATUS.md`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK19_LEAN_STATUS.md).
