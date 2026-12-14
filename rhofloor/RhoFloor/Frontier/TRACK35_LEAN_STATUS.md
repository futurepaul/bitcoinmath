# Track 35 Lean 4 Formalization Status (Blueprint B Tier B-II: Pointwise-Sharp General-`s` Exterior 4-Form Koszul Rigidity `min_rank ≥ 4s + 2`, Exact Galois Obstruction Family `𝔽_{2^s}^4`, Unstructured `(2, 2)` Degree-4 `MM_n` Collapse (`deg4GateCount ≤ t₄`), & Exact `4r² + 8r + 2` `polarForm` Wall)

**Formalization file:** [`RhoFloor/Frontier/Track35.lean`](Track35.lean) (`4,645` lines, `99` proved declarations: `36` public `theorem`s, `57` public `lemma`s, `6` private helper `lemma`s, plus `32` public definitions/abbreviations/structures)

**Verification command & result:**
```bash
cd rhofloor && \
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
  taskset -c 4 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track35
# Exit code: 0 (ZERO errors, ZERO warnings under --wfail; ~28s)
```

**Integrity audit:**
- **Imports (zero heavy shards):** Pure Mathlib4 (`Mathlib.Algebra.Field.ZMod`, `Mathlib.FieldTheory.Finite.GaloisField`, `Mathlib.LinearAlgebra.Matrix.ToLin`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Dual.Lemmas`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`) + `RhoFloor.Frontier.Track23` (transitive `RhoFloor` module closure = **1 module**, which itself imports only Mathlib4).
- **Forbidden-token audit (raw file, code + comments + docstrings):** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats`, or `maxRecDepth` (verified via case-insensitive `grep -iEn`).
- **Compiler hygiene:** Strict `set_option autoImplicit false` and `set_option relaxedAutoImplicit false`; strictly `0` warnings under `--wfail`; default `200000` heartbeats throughout.
- **Axiom audit:** All **36/36** public `theorem`s, all **57/57** public `lemma`s, and all **30/30** public `def`/`abbrev`s (`123/123` audited declarations; `125` total public declarations including `2` structures) were independently verified via `#print axioms` through `lake env lean --stdin`; every single declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`0` violations).
- **Companion Python verification:** [`sketches/frontier_tracks/track35_exterior_koszul_deg4/verify_track35.py`](../../sketches/frontier_tracks/track35_exterior_koszul_deg4/verify_track35.py) passed under `taskset -c 4 python3 -W error -B` with exit code `0` and zero warnings (covering Algebraic Bridge, L1, L2 positive & counterexample, L3, full `B2.3` for `s = 1, 2, 3`, Galois family `𝔽_{2^s}^4` for `s = 1, 2, 3, 4`, active low-rank peeling + chronological degree-3 program `P'` reconstruction, 4-bit boundary witness, and `B2.1` exhaustive `r = 1` + sampled `r = 2, 3` polarForm checks + full rank `4r² + 8r + 2` for both `G` and `H`).

---

## 1. Master Index of All 36 Public Theorems

### Section 1 — Exterior Algebra `Λ² ∧ Λ² → Λ⁴` Over `𝔽₂` & Exact Algebraic Bridge

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[INFRA]` | `isFourFormSyzygy_iff_on` | [Track35.lean:L676](Track35.lean#L676) | Coordinate-matrix `IsFourFormSyzygy ω u` (vanishing on ordered 4-tuples `a < b < c < d`) is equivalent to coordinate-free `IsFourFormSyzygyOn` on all `(v₁, v₂, v₃, v₄) ∈ (𝔽₂^N)⁴`. |
| `[BRIDGE]` | `quad_mul_deg4_part_eq_wedge` | [Track35.lean:L842](Track35.lean#L842) | **Exact Algebraic Bridge (Single Product):** For any quadratics `q₁, q₂ : E → 𝔽₂` (`IsDegLe 2`) with alternating `polarForm`s `B₁, B₂`, the 4th iterated discrete derivative `f2DerivIter [v₁, v₂, v₃, v₄] (q₁ * q₂) x` equals `wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄` identically. |
| `[BRIDGE]` | `quad_mul_isDegLe3_iff_wedge_zero` | [Track35.lean:L883](Track35.lean#L883) | `IsDegLe 3 (q₁ * q₂) ↔ ∀ v₁ v₂ v₃ v₄, wedge22EvalBilin B₁ B₂ v₁ v₂ v₃ v₄ = 0`. |
| `[BRIDGE]` | `sum_quad_mul_isDegLe3_iff_syzygy` | [Track35.lean:L923](Track35.lean#L923) | **Exact Algebraic Bridge (Arbitrary `s`-Term Sum):** `IsDegLe 3 (∑ i : Fin s, q i * r i)` holds **if and only if** `∑ i : Fin s, Bq i ∧ Br i = 0` in `Λ⁴(E)`. |

---

### Section 2 — General-`s` Exterior 4-Form Koszul Rigidity (`4s + 2`) & Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4` (`B2.2` & `B2.3`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ENGINE L1]` | `exterior_threeForm_contraction_rigidity` | [Track35.lean:L1316](Track35.lean#L1316) | **Lemma L1 (`Λ¹ ∧ Λ² → Λ³` Rigidity at `2s + 2`):** If every nonzero combination of `Ω₁, …, Ω_s ∈ Λ²(H)` has rank `≥ 2s + 2`, then `∑ α_i ∧ Ω_i = 0` in `Λ³(H)` forces `α₁ = … = α_s = 0`. |
| `[ENGINE L2]` | `local_span_implies_global_span` | [Track35.lean:L1367](Track35.lean#L1367) | **Lemma L2 (Local-to-Global Span Rigidity at `2s + 2`):** If every nonzero combination of `ω₁, …, ω_s ∈ Λ²(E)` has rank `≥ 2s + 2` and `∀ v ∈ E, ι_v u ∈ span{ι_v ω_j}`, then globally `u ∈ span{ω₁, …, ω_s}` (self-contained binary two-preimage union-bound proof; cf. de Seguins Pazzis 2014 Thm 1.4). |
| `[ENGINE L3]` | `exterior_wedge_pair_symmetric_of_sum_zero` | [Track35.lean:L1617](Track35.lean#L1617) | **Lemma L3a (Wedge-Pair Symmetry at `2s + 2`):** If `min_rank(ω₁, …, ω_s) ≥ 2s + 2` and `∑_{i,j} A_{i,j} (ω_i ∧ ω_j) = 0` in `Λ⁴(E)`, then `A` is symmetric (`A_{i,j} = A_{j,i}`). |
| `[ENGINE L3]` | `exterior_wedge_pair_linear_independent` | [Track35.lean:L1752](Track35.lean#L1752) | **Lemma L3b (Wedge Independence at `2s + 2`):** Under `min_rank(ω₁, …, ω_s) ≥ 2s + 2`, the `C(s, 2)` exterior 4-forms `{ω_i ∧ ω_j : i < j}` are linearly independent in `Λ⁴(E)`. |
| `[FLAGSHIP]` | `exterior_4form_koszul_rigidity_on` | [Track35.lean:L1783](Track35.lean#L1783) | **Coordinate-Free General-`s` Koszul Rigidity (`B2.3`):** For EVERY `s : ℕ` and ANY finite-dimensional `𝔽₂`-space `E`, if `min_rank(ω₁, …, ω_s) ≥ 4s + 2`, then every 4-form syzygy `∑ ω_i ∧ u_i = 0` is Koszul-trivial (`∃` symmetric `A`, `u_i = ∑_j A_{i,j} ω_j`). |
| `[FLAGSHIP]` | `exterior_4form_koszul_rigidity_general_s` | [Track35.lean:L1851](Track35.lean#L1851) | **Matrix-Form General-`s` Koszul Rigidity (`B2.3`):** For EVERY `N, s : ℕ` and `ω, u : Fin s → Alt2Form N`, `min_rank(ω) ≥ 4s + 2 ∧ IsFourFormSyzygy ω u → IsKoszulSyzygy ω u`. |
| `[COROLLARY]` | `exterior_4form_koszul_rigidity_s1` | [Track35.lean:L1868](Track35.lean#L1868) | **Sharp `s = 1` Base Case (`min_rank ≥ 6`):** Forward implication: if `rank(ω) ≥ 6` and `IsFourFormSyzygy ![ω] ![u]`, then `u = 0 ∨ u = ω` (the converse follows separately from `isFourFormSyzygyOn_of_isKoszulSyzygyOn`). |
| `[FLAGSHIP]` | `exterior_4form_koszul_rigidity_s2` | [Track35.lean:L1903](Track35.lean#L1903) | **Sharp `s = 2` Rigidity (`B2.2b`, `min_rank ≥ 10`):** Forward implication: if `rank(ω₁), rank(ω₂), rank(ω₁ + ω₂) ≥ 10` and `IsFourFormSyzygy ![ω₁, ω₂] ![u, v]`, then `IsKoszulSyzygy ![ω₁, ω₂] ![u, v]` (the converse follows separately from `isFourFormSyzygyOn_of_isKoszulSyzygyOn`). |
| `[FLAGSHIP]` | `finrank_syzygySubmodule_eq` | [Track35.lean:L2011](Track35.lean#L2011) | **Exact Syzygy Kernel Dimension:** Under `min_rank(ω₁, …, ω_s) ≥ 4s + 2`, `finrank (syzygySubmodule ω) = s * (s + 1) / 2` (in particular `1` at `s = 1`, `3` at `s = 2`, `6` at `s = 3`). |
| `[SHARPNESS]` | `galois_obstruction_family_general_s` | [Track35.lean:L2436](Track35.lean#L2436) | **Universal Sharp Galois Obstruction Family `𝔽_{2^s}^4`:** Constructed via Mathlib's `GaloisField 2 s` for **EVERY `s ≥ 1`** on `N = 4s` variables: explicit `ω, u : Fin s → Alt2Form (4 * s)` with every nonzero `𝔽₂`-combination of `ω` having full rank **`4s`**, yet `IsFourFormSyzygy ω u ∧ ¬ IsKoszulSyzygy ω u` (Lean proves `u₀` is nonzero and singular, hence `rank(u₀) < 4s`, which suffices for non-Koszulness; `verify_track35.py` additionally checks `rank(u₀) = 2s` for `s = 1..4`). |
| `[SHARPNESS]` | `s1_f2_4_counterexample_rank4` | [Track35.lean:L2452](Track35.lean#L2452) | Explicit `s = 1` sharpness witness on `𝔽₂^4`: `rank(ω) = 4`, `ω ∧ u = 0`, `u ≠ 0`, `u ≠ ω`. |
| `[SHARPNESS]` | `s2_f4_4_counterexample_rank8` | [Track35.lean:L2470](Track35.lean#L2470) | **Blueprint `B2.2a` Sharpness Witness (`𝔽₄^4 ≅ 𝔽₂^8`):** `rank(ω₁) = rank(ω₂) = rank(ω₁ + ω₂) = 8`, yet `(u₁, u₂)` is a non-Koszul 4-form syzygy. |
| `[SHARPNESS]` | `s3_f8_4_counterexample_rank12` | [Track35.lean:L2496](Track35.lean#L2496) | Explicit `s = 3` sharpness witness on `𝔽₈^4 ≅ 𝔽₂^{12}`: `min_rank = 12`, non-Koszul 4-form syzygy. |
| `[HEADLINE]` | `exterior_4form_koszul_threshold_exact_dichotomy` | [Track35.lean:L2507](Track35.lean#L2507) | **Pointwise-Sharp Threshold Dichotomy for Every `s ≥ 1`:** Exact transition between `min_rank = 4s` (non-Koszul Galois obstruction exists) and `min_rank ≥ 4s + 2` (every 4-form syzygy is Koszul-trivial). |

---

### Section 3 — Unstructured Arbitrary-Rank `(2, 2)` Degree-4 Gates in `MM_n` Circuits (`B2.4` Gate-Count Variant)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ENGINE]` | `peel_alt2_span_to_min_rank` | [Track35.lean:L2598](Track35.lean#L2598) | Iterative low-rank alternating-span peeling: for any `B : Fin L → Alt2FormOn E` of span dimension `s` and multiplier `mult`, produces `V* ≤ V` of codimension `≤ mult * (s * (s + 1) / 2)` where every nonzero restricted span element has rank `≥ 2 * mult * s* + 2`. |
| `[ENGINE]` | `chronological_basis_subset` | [Track35.lean:L2681](Track35.lean#L2681) | Over any field `K`, greedy chronological subset `J = {k | v_k ∉ span_{j < k} v_j}` is linearly independent, expresses every `v_k` using only `{a ∈ J | a ≤ k}`, and has `|J| = dim(span v)`. |
| `[INFRA]` | `separable_polarForm_outputs_on_subspace_tensor_rank_le` | [Track35.lean:L2862](Track35.lean#L2862) | Output-only bi-polar tensor-rank bridge: if on `W ≤ 𝔽₂^{2n²}` of codim `≤ h`, the two-argument `polarForm` of every `MM_n` output entry `(A * B) i j` lies in an `R`-term separable span, then `f2MMTensorRank (n - Nat.sqrt h) ≤ R`. |
| `[FLAGSHIP]` | `unstructured_deg4_collapse_to_deg3_subspace` | [Track35.lean:L3434](Track35.lean#L3434) | **Core Unstructured Degree-4 Collapse Engine:** Given any `MCProgram N m` satisfying `IsDeg3OrUnstructured22Program P` with `deg4GateCount P ≤ t₄` (**unrestricted symplectic rank!**), constructs `W₁ ≤ 𝔽₂^N` of codimension `≤ 2 t₄² + 3 t₄` and a pure degree-3 program `P' : MCProgram N m` on `W₁` with `degQuotDimOn P' 2 W₁ ≤ degQuotDim P 2` that reproduces every globally `IsDegLe 3` affine wire combination of `P` on `W₁`. |
| `[HEADLINE]` | `track35_unstructured_deg4_mm_peeling_tight` | [Track35.lean:L3846](Track35.lean#L3846) | **Unconditional `B2.4` Improved Upper Bound (Gate-Count Variant):** For every `n, t₄` and every `MCCircuit` `C` computing `f2MM n` satisfying `IsDeg3OrUnstructured22Program C.program` and `deg4GateCount C.program ≤ t₄`: `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 2 * t₄ ^ 2 + 3 * t₄)) ≤ 3150 * C.mcSize`. (Note: despite the `_tight` identifier suffix, `2 t₄² + 3 t₄` is an improved upper bound over `4 t₄² + 2 t₄`, not a proved optimal codimension; e.g. at `t₄ = 1`, `0` cuts suffice vs `5`.) |
| `[HEADLINE]` | `track35_unstructured_deg4_mm_peeling` | [Track35.lean:L3858](Track35.lean#L3858) | **Blueprint B Numerical Formula (Gate-Count Variant):** Immediate corollary (`2 t₄² + 3 t₄ ≤ 4 t₄² + 2 t₄` for all `t₄ : ℕ`): `f2MMTensorRank (n - Nat.sqrt (degQuotDim C.program 2 + 4 * t₄ ^ 2 + 2 * t₄)) ≤ 3150 * C.mcSize`. |
| `[HEADLINE]` | `track35_unstructured_deg4_mm_linear_scale` | [Track35.lean:L3874](Track35.lean#L3874) | **Linear-Scale Extraction:** Whenever `num < den` and `den * (d₂ + 2 t₄² + 3 t₄) ≤ num * n²` (where `d₂ = degQuotDim C.program 2` counts all wires mod `deg ≤ 2`), unconditionally extracts `c ≥ ((den - num) * n) / (2 * den)` with `f2MMTensorRank c ≤ 3150 * C.mcSize`. |

---

### Section 4 — Degree-4 Gate Anatomy, 4-Term Fourier Identity, & Exact `4r² + 8r + 2` `polarForm` Wall (`B2.1`)

| Tag | Lean Theorem Name | Location | What It Proves |
|---|---|---|---|
| `[ANATOMY]` | `fourier_quad_prod_four_term_field` | [Track35.lean:L3904](Track35.lean#L3904) | Exact 4-term Fourier identity over any field `F` of char `≠ 2`: `(-1)^{a b} = (1 + (-1)^a + (-1)^b - (-1)^{a+b}) / 2`. |
| `[ANATOMY]` | `walsh_quad_prod_four_term_sum` | [Track35.lean:L3916](Track35.lean#L3916) | Exact Walsh–Hadamard 4-term convolution identity `2 · walshZ2(q₁ q₂ + h) = walshZ2(h) + walshZ2(q₁ + h) + walshZ2(q₂ + h) - walshZ2(q₁ + q₂ + h)`. |
| `[ANATOMY]` | `sympQuad_wt_exact` | [Track35.lean:L3998](Track35.lean#L3998) | Exact Hamming weight of the Dickson-form symplectic bent quadratic on `2r` variables: `2 * wtZ2 (sympQuad r) = 2^{2r} - 2^r` (i.e. `wt = 2^{2r-1} - 2^{r-1}`). |
| `[ANATOMY]` | `disjointBentQuartic_wt_eq_sq` | [Track35.lean:L4029](Track35.lean#L4029) | Exact product weight `wtZ2 (disjointBentQuartic r) = (wtZ2 (sympQuad r))²` for the product of two disjoint bent quadratics. |
| `[ANATOMY]` | `disjointBentQuartic_wt_exact` | [Track35.lean:L4054](Track35.lean#L4054) | Exact closed form `4 * wtZ2 (disjointBentQuartic r) = (2^{2r} - 2^r)²`. |
| `[WALL]` | `disjointBentQuartic_strict_quarter_weight` | [Track35.lean:L4063](Track35.lean#L4063) | For every `r ≥ 1`, `4 * wtZ2 (disjointBentQuartic r) < 2^{4r}` (strictly below quarter weight, sealing why naive quarter-weight bias fails at degree 4). |
| `[WALL]` | `disjointBentQuartic_bias_exact_int` | [Track35.lean:L4078](Track35.lean#L4078) | Exact integer bias `2 * walshZ2 (disjointBentQuartic r) = 2^{4r} + 2^{3r+1} - 2^{2r}` (i.e. `E[(-1)^{q₁ q₂}] = 1/2 + 2^{-r} - 2^{-(2r+1)} > 1/2`), strictly exceeding `1/2` for all `r ≥ 1`. |
| `[INFRA]` | `separable_rank_ge_of_linearIndependent` | [Track35.lean:L4117](Track35.lean#L4117) | Bilinear rank lower-bound lemma: if `P(x, y) = ∑_{i < R} G_i(x) H_i(y)` with both `{G_i}` and `{H_i}` linearly independent over `𝔽₂`, then any separable decomposition of `P` requires `R' ≥ R`. |
| `[WALL]` | `disjointBentQuartic_polarForm_rank_le` | [Track35.lean:L4598](Track35.lean#L4598) | Explicit 7-block upper bound: `HasSeparableF2RankLe (polarForm (disjointBentQuartic r)) (4 * r² + 8 * r + 2)` for all `r : ℕ`. |
| `[WALL]` | `disjointBentQuartic_polarForm_rank_ge` | [Track35.lean:L4607](Track35.lean#L4607) | Exact lower bound via 7-block sparse-evaluation linear independence of both `G` and `H`: for all `r ≥ 1`, any separable decomposition of `polarForm (disjointBentQuartic r)` has `4 * r² + 8 * r + 2 ≤ R`. |
| `[HEADLINE]` | `deg4_gate_anatomy_and_polarform_rank_exact` | [Track35.lean:L4627](Track35.lean#L4627) | **Combined Blueprint `B2.1` Headline:** Packages the exact 4-term Fourier identity, strict quarter-weight & `> 1/2` bias of the product of two disjoint bent quadratics `disjointBentQuartic r`, and the **exact equality** `min separable rank of polarForm(disjointBentQuartic r) = 4r² + 8r + 2` for every `r ≥ 1`. |

---

## 2. Honest Scope Matrix, Literature Positioning, & Non-Claims

| Topic | Exact Proved Scope in `Track35.lean` | Explicit Boundaries & Non-Claims |
|---|---|---|
| **Koszul Rigidity (`B2.2`, `B2.3`)** | Proved for **ALL `s : ℕ`** at **exact `min_rank ≥ 4s + 2`** (`finrank ker = s(s+1)/2`), matched pointwise at `min_rank = 4s` by `𝔽_{2^s}^4` for every `s ≥ 1`. | Over `𝔽₂` (characteristic 2 alternating 2-forms). Every nonzero `𝔽₂`-combination of `(ω₁, …, ω_s)` must have rank `≥ 4s + 2`. For `s = 1` and `s = 2`, `exterior_4form_koszul_rigidity_s1` and `..._s2` prove the forward implication (`IsFourFormSyzygy → ...`), with converses given separately by `isFourFormSyzygyOn_of_isKoszulSyzygyOn`. In `galois_obstruction_family_general_s`, Lean proves `u₀` is nonzero and singular (`rank(u₀) < 4s`, sufficient for `¬ IsKoszulSyzygy`), while `verify_track35.py` additionally confirms `rank(u₀) = 2s` for `s = 1, 2, 3, 4`. |
| **Circuit Class (`IsDeg3OrUnstructured22Program`)** | Exact two-branch semantic predicate ([Track35.lean:L3025–L3036](Track35.lean#L3025-L3036)): every gate `g < m` admits an equivalent factorization `u * v` through earlier wires `< N + g` that is **EITHER** (a) a degree-`≤ 3` output whose **both** operands `u, v` also have degree `≤ 3`, **OR** (b) a product of two degree-`≤ 2` operands `u, v` with genuinely **unrestricted symplectic rank**. | Quartic wires **may** feed later AND gates whenever such an equivalent factorization exists (e.g., via a cancelling affine combination of degree `≤ 3`), whereas arbitrary nonlinear quartic reuse producing a cubic gate without a degree-`≤ 3` earlier-wire factorization is **excluded** — concrete 4-bit boundary witness: `A = ab`, `B = cd`, `G = AB` (`deg 4`), `H = (G + 1 + A)(c + d + B) = c + d + cd + abc + abd` (`deg 3`, yet left factor has `deg 4` and no `deg ≤ 3` earlier-wire factorization exists in that basis). Also excludes pure `(1, 3)` gates without an equivalent `(2, 2)` factorization (those are covered separately by `Track23.track23_affine_stepped_above3_beyond_half`). |
| **B2.4 Resolution Scope & Exact Bounds** | Proves Blueprint B's B2.4 numerical formula **for the `deg4GateCount C.program ≤ t₄` gate-count variant** under `IsDeg3OrUnstructured22Program`: `f2MMTensorRank (n - Nat.sqrt (d₂ + 2 t₄² + 3 t₄)) ≤ 3150 * C.mcSize` (and `d₂ + 4 t₄² + 2 t₄`). | 1. **Quotient-dimension variant remains open:** `BlueprintB_Degree4AndMM.lean:259–266` asked for `degQuotDim C.program 3 ≤ t₄` (which can be strictly smaller than `deg4GateCount C.program` when a single quartic wire is duplicated across many gates); Track 35 formalizes the `deg4GateCount ≤ t₄` gate-count variant.<br>2. **Improved upper bound, not proved optimal:** `2 t₄² + 3 t₄` improves `4 t₄² + 2 t₄` (for `t₄ ≥ 1`), but is NOT a proved optimal codimension (e.g. at `t₄ = 1`, a single quartic wire cannot cancel into a globally degree-`≤ 3` combination, so `0` cuts suffice vs. the bound's `5`).<br>3. **Exact linear-scale condition & `d₂` definition:** `t₄ = o(n)` alone does **not** guarantee `Ω(n)` extraction (even at `t₄ = 0`, one can have `d₂ ≥ n²`). The exact sufficient condition in `track35_unstructured_deg4_mm_linear_scale` (`L3874–L3886`) is **`d₂ + 2 t₄² + 3 t₄ ≤ (1 - ε) n²`** for fixed `ε > 0` (for example, `d₂ ≤ (1 - ε') n²` and `t₄ = o(n)`, or even `t₄ = Θ(n)` such as `d₂ = 0` and `t₄ = ⌊n/4⌋`). Crucially, `Track23`'s `d₂ = degQuotDim C.program 2` counts **all wires modulo degree-`≤ 2` functions**, which therefore includes quartic classes as well as cubic classes.<br>4. **Track comparison & external asymptotics:** Compared to `Track23.track23_bounded_rank_deg4_beyond_track12` (`IsRankBoundedAbove3 r`), Track 35 changes the circuit predicate to `IsDeg3OrUnstructured22Program` while removing the symplectic-rank cap; `Track30` is a separate coupled-extraction track. All Lean theorems are 100% unconditional; asymptotic `liminf` lower bounds require an external super-linear tensor-rank lower bound on `f2MMTensorRank`. |
| **Degree-4 `polarForm` Wall (`B2.1`)** | Proves **exact equality** `separable F₂-rank(polarForm (disjointBentQuartic r)) = 4r² + 8r + 2` for every `r ≥ 1`, plus exact weight `(2^{2r-1} - 2^{r-1})²` and exact bias `1/2 + 2^{-r} - 2^{-(2r+1)} > 1/2`. | `disjointBentQuartic r` is the **product of two disjoint bent quadratics** (the quartic product itself is not a bent function). This wall rules out naive `O(1)` single-gate two-argument `polarForm` rank for high-rank `(2, 2)` gates, motivating Section 3's algebraic elimination. |

### Scholarly Literature Positioning
- **Algebraic reflexivity of operator spaces (Lemma L2):** Clément de Seguins Pazzis (2014), *On the minimal rank in non-reflexive operator spaces over finite fields*, Theorem 1.4 (`arXiv:1406.3367`), establishes reflexivity of spaces of alternating/linear operators over finite fields under the stronger threshold `min_rank > 2s - 2`. Track 35 gives a self-contained elementary binary two-preimage union-bound proof at `min_rank ≥ 2s + 2`, which directly matches the `2s + 2` rank threshold required by Lemmas L1 and L3 after codimension-`s` contraction from `4s + 2`.
- **Weil-descent degree-4 syzygies in `𝔽_{2^s}^4` (Galois Obstruction Family):** Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), *First Fall Degree and Weil Descent*, Finite Fields and Their Applications 30, Def. 2.1, Thms 3.3 & 5.1, provides the Weil-descent precedent for nontrivial degree-4 relations arising from quadratic forms over extension fields `𝔽_{2^s}`. Track 35 constructs an explicit 4-form syzygy witness over `GaloisField 2 s` for every `s ≥ 1` at exact `min_rank = 4s`, paired directly with our matching positive rigidity theorem at `4s + 2`.
- **Generic exterior-form pencils over `ℂ`:** Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev (2018), *On ideals generated by two generic quadratic forms in the exterior algebra* (`arXiv:1803.08918`), studies related syzygy phenomena in the generic complex skew-symmetric pencil setting, which differs from our universal deterministic minimum-rank theorem over `𝔽₂`. We make no unverified global priority claim for the general-`s` positive theorem over `𝔽₂`.
- **Dickson normal form & quadratic weights:** Exact weights of symplectic bent quadratics `sympQuad r` follow classical Dickson normal form theory (cf. Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*); Track 35 proves `walshZ2_sympQuad` and `sympQuad_wt_exact` self-contained by induction on `r`.

---

## 3. Verbatim `#print axioms` Verification Output

Independently verified against [`RhoFloor/Frontier/Track35.lean`](Track35.lean) via `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean --stdin` (exit code `0`). All **36/36** public `theorem`s (as well as all **57/57** public `lemma`s and all **30/30** public `def`/`abbrev`s, `123/123` total) depend strictly on subsets of `[propext, Classical.choice, Quot.sound]`:

```text
'RhoFloor.Frontier.Track35.isFourFormSyzygy_iff_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.quad_mul_deg4_part_eq_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.quad_mul_isDegLe3_iff_wedge_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.sum_quad_mul_isDegLe3_iff_syzygy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.exterior_threeForm_contraction_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.local_span_implies_global_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.exterior_wedge_pair_symmetric_of_sum_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.exterior_wedge_pair_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.exterior_4form_koszul_rigidity_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.exterior_4form_koszul_rigidity_general_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.exterior_4form_koszul_rigidity_s1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.exterior_4form_koszul_rigidity_s2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.finrank_syzygySubmodule_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.galois_obstruction_family_general_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.s1_f2_4_counterexample_rank4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.s2_f4_4_counterexample_rank8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.s3_f8_4_counterexample_rank12' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.exterior_4form_koszul_threshold_exact_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.peel_alt2_span_to_min_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.chronological_basis_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.separable_polarForm_outputs_on_subspace_tensor_rank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.unstructured_deg4_collapse_to_deg3_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.track35_unstructured_deg4_mm_peeling_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.track35_unstructured_deg4_mm_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.track35_unstructured_deg4_mm_linear_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.fourier_quad_prod_four_term_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.walsh_quad_prod_four_term_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.sympQuad_wt_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.disjointBentQuartic_wt_eq_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.disjointBentQuartic_wt_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track35.disjointBentQuartic_strict_quarter_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.disjointBentQuartic_bias_exact_int' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.separable_rank_ge_of_linearIndependent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.disjointBentQuartic_polarForm_rank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.disjointBentQuartic_polarForm_rank_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track35.deg4_gate_anatomy_and_polarform_rank_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
