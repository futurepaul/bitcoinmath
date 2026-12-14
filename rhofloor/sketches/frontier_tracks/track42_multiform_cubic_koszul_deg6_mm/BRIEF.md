# Track 42 Brief: Multi-Form Cubic × Cubic Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`), Sharp `N = 9 → 10` Minimal Dimension, Universal `6s` Galois Obstruction, Zero-Cut `(3, 3) → 3` & Hybrid `(3, 3) + (2, 2)` `MM_n` / `f2MatSq` Collapse, and Rim Wall 42A

## Mission & Comparison to Track 39

Track 39 established:
- Front A: Universal pointwise-sharp `(2, k)` symplectic Koszul rigidity (`2ks + 2` vs `2ks`) for all `s ≥ 1, k ≥ 1`.
- Front B: Arbitrary constant-degree-`D` unstructured `(2, d - 2)` circuit collapse for `MM_n` and `f2MatSq n`.
- Front C: Initial single-form (`s = 1`) cubic × cubic (`Λ³ ∧ Λ³ → Λ⁶`) rigidity at uniform contraction rank `≥ 22` (`m ≥ 11`, `N ≥ 33`), paired with the `4 ≤ N ≤ 9` impossibility wall (`dim ker ≥ 2`).

Track 39 explicitly left four open problems:
1. Sharpening the single-form sufficient contraction-rank threshold below `22` (narrowing the `[8, 22]` gap) and certifying the exact `N = 9 → 10` minimal rigid dimension transition.
2. Generalizing `Λ³ ∧ Λ³ → Λ⁶` Koszul rigidity from `s = 1` to arbitrary `s`-tuples `∑_{i=1}^s τ_i ∧ u_i = 0` (`dim ker = s(s + 1)/2`) with a matching all-`s` non-Koszul obstruction family.
3. Escaping the `(2, d - 2)` barrier into genuine nonlinear × nonlinear cubic × cubic `(3, 3)` degree-6 gates inside `MM_n` and `f2MatSq n` circuits (and simultaneously combining `(3, 3)` gates with completely unstructured `(2, 2)` gates).
4. Clarifying whether arbitrary low-contraction-rank cubics admit a universal `O(1)`-cut annihilation guarantee the way low-rank quadratics do in Tracks 35/36/39.

Track 42 resolves all four fronts unconditionally in pure Lean 4.36.0 / Mathlib4 (4 modular files, all `< 4,500` lines, zero heavy shards, zero forbidden tokens, 100% standard axioms `[propext, Classical.choice, Quot.sound]`).

---

## Three Fronts

### Front A — Single-Form `Λ³ ∧ Λ³ → Λ⁶` Sharpening & Exact Minimal Dimension (`Track42SingleForm.lean`)
1. **Double-Contraction Contraction-Rank Sharpening `22 → 14` (`cubic_wedge_cubic_koszul_rigidity_14`):**
   Replaces Track 39's single-contraction low-rank case split (`14 + 8 = 22`) with a direct double contraction `ι_w ι_v (τ ∧ u) = 0` restricted to the codimension-`≤ 2` subspace `H = ker(ι_w ι_v τ) ∩ ker(ι_w ι_v u)`, invoking Track 39's `s = 2, k = 2` rigidity at `14 - 4 = 10 = 2 · 2 · 2 + 2`. This cuts the sufficient threshold from `22` down to **`14`**, extending infinite non-vacuous Galois `det₃` rigidity from `m ≥ 11` (`N ≥ 33`) down to **`m ≥ 7` (`N = 3m ≥ 21`)** (`galois_det3_koszul_rigidity_all_m_ge_7`).
2. **Exact Minimal Rigid Dimension `N = 9 → 10` (`exists_rigid_alt3_f2_10`, `cubic_wedge_cubic_exact_min_dim_10`):**
   Certifies via an explicit 119-step unit upper-triangular elimination certificate (pure kernel proof, zero custom tactics/options) that the explicit 9-term 3-form `τ₁₀ ∈ Λ³(𝔽₂^{10})` achieves `dim ker(τ₁₀ ∧ ·) = 1`. Combined with Track 39's `cubic_wedge_cubic_wall_4_to_9`, this proves **`N = 10` is the exact minimal ambient dimension (`≥ 4`) of a rigid alternating 3-form over `𝔽₂`**.

### Front B — Universal All-`s` Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity & `6s` Galois Obstruction (`Track42MultiForm.lean`)
1. **Zero-Cut Auxiliary Rigidity Engines (`multiform_lin_wedge_cubic_rigidity`, `multiform_quad_wedge_cubic_rigidity`):**
   - `Λ¹ ∧ Λ³ → Λ⁴`: uniform contraction rank `≥ 2s + 2` forces `∑ ℓ_i ∧ τ_i = 0 ⇒ ∀ i, ℓ_i = 0`.
   - `Λ² ∧ Λ³ → Λ⁵`: uniform contraction rank `≥ 6s + 2` forces `∑ ω_i ∧ τ_i = 0 ⇒ ∀ i, (ω_i).bilin = 0` (ZERO rank assumption on `ω_i`!).
2. **Universal All-`s` Multi-Form Cubic × Cubic Koszul Rigidity (`multiform_cubic_wedge_cubic_koszul_rigidity`):**
   For EVERY `s ≥ 1`, on ANY finite-dimensional `𝔽₂`-space `E`, if `τ : Fin s → AltFormOn E 3` is **nonzero (`τ ≠ 0`)** (excluding the 0-dimensional space where the rank condition holds vacuously while `ker = 0`) and every nonzero `𝔽₂`-combination `τ_c = ∑_i c_i τ_i` satisfies `∀ v ≠ 0, sympRank(ι_v τ_c) ≥ 9 s² + 9 s + 2`:
   - Every degree-6 syzygy `∑_{i=1}^s τ_i ∧ u_i = 0` in `Λ⁶(E)` is 100% Koszul-trivial: `∃` symmetric `C_{ij} = C_{ji} ∈ 𝔽₂` with `u_i = ∑_j C_{ij} τ_j`;
   - Exact kernel dimension: `finrank (ker (multiWedgeAlt3 τ)) = s (s + 1) / 2`.
   - **Infinite Non-Vacuity for Every `s ≥ 1` (`galois_det3_multiform_koszul_rigidity`):** For all `m` with `9 s² + 9 s + 2 ≤ 2 m`, taking `s` coordinate components of `det₃` on `(GaloisField 2 m)³ ≅ 𝔽₂^{3m}` yields exact uniform contraction rank `2 m` across all nonzero `(c, v)`, witnessing rigidity with exact kernel dimension `s(s + 1)/2`.
3. **Matching Universal All-`s` Galois `6s` Obstruction Family (`galois_cubic_obstruction_family_all_s`):**
   For EVERY `s ≥ 1`, over `L = GaloisField 2 (3 s)` with subfield `K = {x ∈ L : x^{2^s} = x} ≅ 𝔽_{2^s}` (`[L : K] = 3`) on `V = L³ ≅ 𝔽₂^{9s}`, taking `τ_i = bK.coord i ∘ lamK ∘ det_L` and `u_i = lam0 (bK_i · U_K)` (where `U_K` is the `K`-valued 3-form `det_K` on column 0 of `V`) produces an explicit `s`-tuple with:
   - Exact uniform contraction rank **`6 s`** across EVERY nonzero `c ∈ 𝔽₂^s \ {0}` and EVERY nonzero `v ∈ V \ {0}`;
   - Exact degree-6 syzygy `∑_{i=1}^s τ_i ∧ u_i = 0` in `Λ⁶(𝔽₂^{9s})`;
   - Strict non-Koszulness: `¬ ∃ C : Fin s → Fin s → 𝔽₂, ∀ i, u_i = ∑_j C_{ij} τ_j` (witnessed on `u_0`).
   Combined in `multiform_cubic_koszul_bounds_all_s`, this pins the true all-`s` cubic contraction-rank rigidity threshold `R*(s)` strictly inside `(6 s, 9 s² + 9 s + 2]` (and `(6, 14]` at `s = 1`).
   Computational falsification (`verify_track42.py`) also checks **all 6 coordinate pairs** `(coord_i, coord_j)` of `det₃` over `𝔽_{16}` (`N = 12`, uniform contraction rank `8`): each individual coordinate has `dim ker = 1`, yet EVERY ONE of the 6 pairs has `dim ker = 111` (`108` non-Koszul syzygies!), proving empirically that the multi-form threshold genuinely grows with `s`.

### Front C — Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse + Rim Wall 42A (`Track42Deg6MM.lean`)
1. **Zero-Cut 3-Stage Boolean Cascade (`multiform_cubic_mul_cubic_deg3_zero_cut_collapse`):**
   In characteristic 2 (`c_i² = c_i`, `c_i c_j + c_j c_i = 0`), a symmetric degree-6 cancellation `d_i = ∑_j C_{ij} c_j + q_i` (`deg q_i ≤ 2`) drops `∑ c_i d_i = ∑ C_{ii} c_i + ∑ q_i c_i` straight into `(2, 3)`. Applying Stage 2 (`6s + 2`) drops `q_i` to affine `IsDegLe 1`, and Stage 3 (`2s + 2`) kills ALL linear terms `L_i = 0` automatically on the ENTIRE space `E`. Thus ANY `IsDegLe 3` sum `∑ c_i · d_i` collapses globally to a pure scalar combination `∑ coeff_i · c_i` with **ZERO linear multipliers, ZERO subspace cuts, and support preservation (`d_i = 0 → coeff_i = 0`)**.
2. **Zero-Cut Pure `(3, 3)` `MM_n` & `f2MatSq` Headlines (`track42_deg6_cubic_cubic_mm`, `track42_deg6_cubic_cubic_matsq_quarter_nsq`):**
   Under `IsDeg3OrHighRankCubicCubicProgram C.program` — which requires **existential** earlier-wire `IsDegLe 3` factorizations `c_g · d_g` for every non-good gate (`¬ IsGoodDeg3Gate P g`) whose chosen left cubic operands `{c_g : g ∈ G_hi}` satisfy the sufficient uniform contraction-rank bound `cubicKoszulRankBound |G_hi|` (`14` for `|G_hi| = 1`, `9 s² + 9 s + 2` for `s = |G_hi| ≥ 2`) across **every nonzero linear combination** — `deg6_cubic_cubic_zero_cut_collapse_to_deg3` builds a pure `IsDegLe 3` program `P'` on ALL of `𝔽₂^N` with **0 extra subspace cuts**, `degQuotDim P' 2 ≤ degQuotDim P 2`, and exact re-expression of every globally `IsDegLe 3` affine wire combination (zeroing non-good high-degree gates):
   - `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`,
   - `f2MMTensorRank (n / 2 - Nat.sqrt (degQuotDim C.program 2)) ≤ 3150 * C.mcSize`.
3. **Hybrid `(1, 3) + (2, 2)` Decoupling & Simultaneous `(2, 2) + (3, 3)` Headlines (`track42_hybrid_deg6_deg4_mm`, `track42_hybrid_deg6_deg4_matsq_quarter_nsq`):**
   Under `IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program` — where non-good gates partition into `G₂` (`|G₂| ≤ t₂`, existential earlier-wire `(2, 2)` factorizations with ZERO rank cap on either quadratic operand) and `G₆` (`|G₆| ≤ t₆`, existential earlier-wire `(3, 3)` factorizations whose chosen left cubic operands satisfy uniform contraction rank `≥ hybridCubicRankBound t₂ t₆` across every nonzero linear combination) — `hybrid_deg6_cubic_and_deg4_collapse_to_deg3` collapses to a pure `IsDegLe 3` program `P'` on `W₂` of codimension `≤ 3 t₂² + 2 t₂ t₆ + 2 t₂` (`degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`, re-expressing every globally `IsDegLe 3` affine wire combination on `W₂`, reducing to `0` cuts at `t₂ = 0` and Track 39's `3 t₂² + 2 t₂` at `t₆ = 0`).
4. **Rim Wall 42A (`low_contraction_rank_cubic_unbounded_kill_codim`):**
   For every `m ≥ 1`, `τ = e₀ ∧ e₁ ∧ e₂ ⊕ coord₀(det₃)` on `𝔽₂^{3 + 3m}` has a minimal positive contraction rank `rank(ι_{e₀} τ) = 2` yet never vanishes on ANY subspace of codimension `< m`. While individual low-contraction-rank cubics such as decomposable `e₀ ∧ e₁ ∧ e₂` do vanish on a single hyperplane, Rim Wall 42A disproves any **universal** `O(1)`-codimension annihilation guarantee for cubics possessing a rank-`2` contraction, explaining rigorously why Front C assumes high uniform contraction rank on the left cubic operands.

---

## Honest Scope Boundaries & Remaining Open Questions
1. **Contraction-rank gaps `(6, 14]` (`s = 1`) and `(6s, 9s² + 9s + 2]` (`s ≥ 2`):**
   - At `s = 1`, `m = 3` (`rank = 6`) fails (`dim ker = 28`), `m = 4` (`rank = 8`) is empirically rigid (`dim ker = 1`), and `Track42SingleForm` proves rigidity unconditionally for `rank ≥ 14` (`m ≥ 7`). The sufficient threshold `14` is not proved sharp; whether the exact `s = 1` threshold is `8`, `10`, `12`, or `14` remains open.
   - For `s ≥ 2`, the proved sufficient upper bound is quadratic `9 s² + 9 s + 2` (from the `p`-step peeling budget across `s` extra 2-forms) while the proved Galois lower bound is linear `6 s`. Closing the gap between `Ω(s)` and `O(s²)` is an open target.
2. **High-contraction-rank hypothesis on `(3, 3)` gates in Front C:**
   Unlike Track 39's `(2, d - 2)` gates (which require ZERO rank assumptions because low-rank 2-forms have bounded-codimension isotropic subspaces), Front C's pure and hybrid predicates explicitly assume existential earlier-wire factorizations whose chosen left cubic operands satisfy uniform contraction rank across every nonzero linear combination, and the rebuilt program preserves globally `IsDegLe 3` affine wire combinations via re-expression (zeroing individual non-good high-degree gates, yielding `degQuotDim P' 2 ≤ degQuotDim P 2`). Rim Wall 42A proves that no universal bounded-codimension annihilation lemma holds for low-contraction-rank cubics; extending `MM_n` lower bounds to completely unstructured `(3, 3)` gates will require a qualitatively different structural decomposition.
3. **Characteristic 2 & finite-size positivity:**
   All results are over `ZMod 2` (`c² = c`, `ω ∧ ω = 0`). Finite-size `MM_n` / `f2MatSq` extraction is nontrivial whenever the total cut budget is `< n²` (resp. `< (n/2)²`).
