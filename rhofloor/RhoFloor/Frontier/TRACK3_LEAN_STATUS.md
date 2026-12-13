# Track 3 Bridge & Rim — Lean 4 Verification Status

- **Source file:** [Track3Bridge.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean) (`4,562` lines, Lean `v4.36.0` + Mathlib4 `v4.36.0`)
- **Verification command:** `cd /home/futurepaul/.t3/projects/rhofloor && lake env lean RhoFloor/Frontier/Track3Bridge.lean`
- **Status:** **PASS — exit code `0`, ZERO errors, ZERO warnings, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`.**
- **Axiom audit:** All 28 headline theorems audited via `#print axioms`; **every single theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.**
- **Model alignment:** `MCAffine`, `MCGate`, `MCProgram`, `MCCircuit`, `affDepth`, `progWireDepth`, `progMultDepth`, `f2MMRect`, `f2MM`, `IsQuad`, and `IsDeg2Program` in [Track3Bridge.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L41-L230) align directly with `/home/futurepaul/dev/math/mul-mc-all-n/MulMCAllN/CircuitModel.lean` (read-only reference).

---

## Theorem Index (`[ADVANCE]` & `[WALL]`)

### Core Algebraic Foundations (Supporting Advance 1 & Wall 1)

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[FOUNDATION]` | `isQuad_iff_poly` | [Track3Bridge.lean:618](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L618) | Vanishing 3rd discrete derivative (`IsQuad f`) is equivalent to an explicit degree-`≤ 2` polynomial `c + ∑ l_i x_i + ∑_{i < j} q_{ij} x_i x_j` over `𝔽₂`. |
| `[FOUNDATION]` | `dickson_normal_form` | [Track3Bridge.lean:972](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L972) | Every `IsQuad f : (Fin N → 𝔽₂) → 𝔽₂` is affine-equivalent (`f (Φ y + s)`) to Dickson canonical form `∑_{k < r} y_{2k} y_{2k+1} + tail` (`tail ∈ {0, 1, y_{2r}}`, `2r ≤ N`). |
| `[FOUNDATION]` | `polarMatrix_dicksonCanonical_rank` | [Track3Bridge.lean:1445](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L1445) | The alternating symplectic polar matrix of `dicksonCanonical N r hr t` has exact rank `2 * r`. |
| `[FOUNDATION]` | `isQuad_weight_spectrum` | [Track3Bridge.lean:1905](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L1905) | Exact Hamming weight spectrum of quadratic Boolean functions over `𝔽₂^N`: `0`, `2^N`, `2^{N-1}`, or `2^{N-1} ± 2^{N-1-r}` (`2r ≤ N`). |

---

### `[ADVANCE 1]` Dickson Annihilator Reduction: `MC_{deg ≤ 2}(F2MM_n) ≥ (1/2) R_{𝔽₂}(⟨n, n, n⟩)`

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[ADVANCE 1]` | `deg2_product_dichotomy` | [Track3Bridge.lean:2789](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L2789) | **Key algebraic lemma (pure algebraic proof, no `native_decide`):** If `u, v, u * v` all satisfy `IsQuad`, then either `polarForm (u * v) ∈ {0, polarForm u, polarForm v, polarForm u + polarForm v}` (i.e. lies in `span {polarForm u, polarForm v}`), OR `∃ L₁ L₂` linear such that `polarForm (u * v) x y = L₁ x * L₂ y + L₂ x * L₁ y`. |
| `[ADVANCE 1]` | `deg2_product_dichotomy_rank` | [Track3Bridge.lean:2998](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L2998) | Matrix-rank form: `polarMatrix (u * v) ∈ span {polarMatrix u, polarMatrix v}` or `Matrix.rank (polarMatrix (u * v)) ≤ 2`. |
| `[ADVANCE 1]` | `deg2_product_dichotomy_cross_rank` | [Track3Bridge.lean:3028](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3028) | `A × B` cross-bilinear form on `Fin (kA + kB) → 𝔽₂`: `crossMatrix kA kB (u * v) ∈ span {crossMatrix kA kB u, crossMatrix kA kB v}` or `Matrix.rank (crossMatrix kA kB (u * v)) ≤ 2`. |
| `[ADVANCE 1]` | `deg2_program_polarForm_span` | [Track3Bridge.lean:3168](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3168) | Every wire of an `m`-`AND` arbitrary-depth `IsDeg2Program` has its polar form in the `𝔽₂`-span of `m` rank-`≤ 2` alternating forms `L₁ k x * L₂ k y + L₂ k x * L₁ k y`. |
| `[ADVANCE 1]` | `deg2_mc_f2mm_yields_bilinear_decomp` | [Track3Bridge.lean:3318](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3318) | **Unconditional explicit reduction (all `n`):** Any `m`-`AND` `IsDeg2Program` computing `f2MM n` produces a formal bilinear tensor decomposition `F2MMBilinearDecomp n (2 * C.mcSize)` of `⟨n, n, n⟩` over `𝔽₂` (verified equivalent to matrix multiplication via `f2MMBilinearDecomp_eval` at [Track3Bridge.lean:3066](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3066)). |
| `[ADVANCE 1]` | `deg2_mc_f2mm_ge_half_tensor_rank` | [Track3Bridge.lean:3454](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3454) | **Unconditional rank floor:** `f2MMTensorRank n ≤ 2 * C.mcSize` for every `IsDeg2Program` computing `f2MM n`. |
| `[ADVANCE 1]` | `deg2_mc_f2mm_of_tensor_rank_lb` | [Track3Bridge.lean:3466](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3466) | **OpenAI `ω_{𝔽₂} = 9/4` bridge corollary:** If `R ≤ f2MMTensorRank n`, then `R ≤ 2 * C.mcSize` for every `IsDeg2Program` computing `f2MM n`. |

---

### `[ADVANCE 2]` Track 3 Four-Gate Sum-Free Label Lemma & 9-Gate Post-Prefix Consequence

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[ADVANCE 2]` | `isSumFree_iff_no_zero_no_triple` | [Track3Bridge.lean:3481](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3481) | Over `𝔽₂^d`, `IsSumFree S` (`∀ a b ∈ S, a + b ∉ S`) holds iff `0 ∉ S` and `S` contains no distinct zero-sum triple `a + b + c = 0`. |
| `[ADVANCE 2]` | `sumFree_zmod2_card_le` | [Track3Bridge.lean:3530](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3530) | General `𝔽₂^d` bound: any sum-free `S ⊆ (Fin d → ZMod 2)` satisfies `2 * S.card ≤ 2 ^ d` (via disjoint translate `S ∩ (a + S) = ∅`). |
| `[ADVANCE 2]` | `sumFree_fin3_card_le_four` | [Track3Bridge.lean:3559](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3559) | **Four-Gate Sum-Free Label Lemma:** Any `S ⊆ (Fin 3 → ZMod 2)` avoiding `0` and distinct zero-sum triples has `S.card ≤ 4`. |
| `[ADVANCE 2]` | `sumFree_fin3_odd_weight_sharp` | [Track3Bridge.lean:3571](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3571) | **Sharpness witness:** `oddWeightFin3 = {100, 010, 001, 111}` is sum-free and has exact cardinality `4`. |
| `[ADVANCE 2]` | `sumFree_max_eq_affine_hyperplane` | [Track3Bridge.lean:3618](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3618) | **Structural rigidity:** Every maximal sum-free set `S ⊆ (Fin d → ZMod 2)` with `2 * S.card = 2 ^ d` is a nonzero coset `a + H` of an index-2 linear hyperplane `H` (in `d = 3`, a 4-element affine plane avoiding `0`). |
| `[ADVANCE 2]` | `postPrefix_nine_gates_at_least_five_nested` | [Track3Bridge.lean:3679](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3679) | **9-Gate Post-Prefix Consequence (`Mul_5`):** In any 9-gate post-prefix circuit whose direct-gate labels lie in `Fin 3 → 𝔽₂` with no `0`, no equal pair, and no zero-sum triple, `direct.card ≤ 4` and at least `5` gates must be nested/consumer gates. |

---

### `[ADVANCE 3]` Track 3 Affine-Square Four-Product Collapse Identity

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[ADVANCE 3A]` | `affine_square_axis_four_product_identity` | [Track3Bridge.lean:3719](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3719) | Over `𝔽₂` for arbitrary functions `X, Y, a, b, c, d`: `(X+a)(Y+b) + (X+a+c)(Y+b) + (X+a)(Y+b+d) + (X+a+c)(Y+b+d) = c * d`. |
| `[ADVANCE 3A']` | `affine_square_axis_radical_collapse` | [Track3Bridge.lean:3732](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3732) | On `{x | c x = 0 ∧ d x = 0}`, all four axis-aligned products coincide identically with `(X + a)(Y + b)`. |
| `[ADVANCE 3B]` | `affine_square_general_four_product_identity` | [Track3Bridge.lean:3742](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3742) | Generalized corners `(0,0), (a,b), (c,d), (a+c,b+d)`: the four products sum identically to `a * d + b * c`. |
| `[ADVANCE 3B']` | `affine_square_general_radical_collapse` | [Track3Bridge.lean:3757](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3757) | On the common zero set `{x | a x = 0 ∧ b x = 0 ∧ c x = 0 ∧ d x = 0}`, all four generalized products collapse identically to `(X + u)(Y + v)`. |
| `[ADVANCE 3C]` | `affine_square_sum_polar_rank_and_radical` | [Track3Bridge.lean:3769](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3769) | For linear forms `a, b, c, d : (Fin N → 𝔽₂) →ₗ 𝔽₂`, `Q(x) = a(x)d(x) + b(x)c(x)` has `Matrix.rank (polarMatrix Q) ≤ 4`, `R = ker a ⊓ ker b ⊓ ker c ⊓ ker d ≤ ker (polarMatrix Q).mulVecLin`, with exact equality whenever `Matrix.rank (polarMatrix Q) = 4` (formalizing `MORNING.md` lines 40–44). |

---

### `[WALL 1]` Single-Output Degree-2 Wall (Dickson's Theorem `MC(f) ≤ n / 2`)

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[WALL 1]` | `dickson_single_output_mc_le_half` | [Track3Bridge.lean:4067](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L4067) | **Single-Output Ceiling:** Every `IsQuad f : (Fin n → 𝔽₂) → 𝔽₂` is computed by a depth-`≤ 1` `IsDeg2Program` `MCCircuit n 1` with `C.mcSize ≤ n / 2` and exact gate count `2 * C.mcSize = Matrix.rank (polarMatrix f)`. Permanently guards the rim: chasing single-output `MC(f) > n` inside `deg ≤ 2` is impossible. |
| `[WALL 1']` | `deg2_single_output_mc_ge_half_polar_rank` | [Track3Bridge.lean:4166](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L4166) | **Matching Lower Bound inside `IsDeg2Program`:** Every `IsDeg2Program` computing a single quadratic `f` satisfies `Matrix.rank (polarMatrix f) ≤ 2 * C.mcSize`, certifying exact tightness of `MC_{deg ≤ 2}(f) = rank(polarMatrix f) / 2`. |

---

### `[WALL 2]` Idempotence & Non-Multilinear Reuse Walls

| Tag | Lean Theorem | Location | Statement |
|---|---|---|---|
| `[WALL 2A]` | `idempotence_deg2_times_deg2_new_quad_witness` | [Track3Bridge.lean:4248](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L4248) | **Idempotence Degree-4 → Degree-2 Collapse:** On `𝔽₂³`, genuinely quadratic `u = x_0 x_1 + x_0 x_2 + x_2` and `v = u + x_0 + 1` multiply via `x_i² = x_i` back to `u * v = x_0 x_1` whose polar matrix lies **outside** `span {polarMatrix u, polarMatrix v}` (rank `2`), witnessing that Advance 1's rank-`≤ 2` branch is strictly needed. |
| `[WALL 2B]` | `cubic_idempotence_breaks_deg2_annihilator_wall` | [Track3Bridge.lean:4320](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L4320) | **Exact Degree-3 Breakdown of Advance 1:** On `𝔽₂⁴`, two degree-3 functions `u = w + (1+x_0)(1+x_1)(1+x_2)` and `v = w + (1+x_0)x_1(1+x_2)` (`¬ IsQuad u`, `¬ IsQuad v`) multiply via idempotence back to the rank-4 quadratic `w = x_0 x_1 + x_2 x_3` (`Matrix.rank (polarMatrix w) = 4 > 2` and `w ∉ span {u, v} + Affine`). Guards against overclaiming Advance 1 for `IsDeg3Program` or unrestricted `MCCircuit` (cf. Obuchi's quadratic-vs-unrestricted `F2MM_n` phenomenon). |
| `[WALL 2C]` | `single_and_cross_rank_two_witness` | [Track3Bridge.lean:4439](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L4439) | **Sharpness of the `1/2` Factor (`A ⊕ B` Free-XOR Mixing):** A single `AND` gate `(x_0 + x_2)(x_1 + x_3)` on `𝔽₂² × 𝔽₂²` is computed by a 1-gate depth-1 `IsDeg2Program` with `Matrix.rank (crossMatrix 2 2 f) = 2 = 2 * C.mcSize`, proving the factor `1/2` in Advance 1 cannot be improved to `1` without forbidding `A ⊕ B` XOR mixing. |
| `[WALL 2D]` | `nonlinear_reuse_idempotence_beyond_deg2_wall` | [Track3Bridge.lean:4512](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L4512) | **Nonlinear Wire Reuse + Idempotence Beyond `IsDeg2Program`:** On `𝔽₂³`, `F(x) = (x_0 x_1, x_1 x_2, x_0 x_1 x_2)` is computed by an explicit 3-`AND` unrestricted `MCCircuit` reusing both quadratic wires via `x_1² = x_1` (`g₂ = g₀ * g₁ = x_0 x_1 x_2`), whereas no `IsDeg2Program` of any size can compute `x_0 x_1 x_2`. |

---

## How Advance 1 Connects Straight to OpenAI's `ω_{𝔽₂} = 9/4`

1. **Formal bilinear rank interface:** `F2MMBilinearDecomp n R` ([Track3Bridge.lean:3057](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3057)) and `f2MMTensorRank n` ([Track3Bridge.lean:3159](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track3Bridge.lean#L3159)) formalize the exact tensor rank `R_{𝔽₂}(⟨n, n, n⟩)` over `ZMod 2`, verified equivalent to bilinear matrix multiplication `(A * B) i j` in `f2MMBilinearDecomp_eval`.
2. **Unconditional circuit-to-tensor reduction:** `deg2_mc_f2mm_ge_half_tensor_rank` proves unconditionally for every `n : ℕ` and every arbitrary-depth semantic `deg ≤ 2` Boolean circuit `C` (`IsDeg2Program C.program`) computing `f2MM n` that
   $$R_{\mathbb{F}_2}(\langle n, n, n \rangle) \;\le\; 2 \cdot C.\mathrm{mcSize}.$$
   Crucially, this requires **no restriction on multiplicative depth**, **no restriction forbidding `A ⊕ B` XOR mixing**, and **no restriction forbidding `x_i² = x_i` quadratic reuse** — the Dickson annihilator dichotomy (`deg2_product_dichotomy`) kills every attempt to build polar-rank `≥ 4` quadratic forms outside the existing wire span at zero extra cost.
3. **One-line plug-in to OpenAI's `ω_{𝔽₂} = 9/4`:** `deg2_mc_f2mm_of_tensor_rank_lb` takes any Lean-verified lower bound `hR : R ≤ f2MMTensorRank n` and immediately returns `R ≤ 2 * C.mcSize`. Plugging in OpenAI's Lean-verified `ω_{𝔽₂} = 9/4` (`ExactExponent.lean` over `𝔽₂`) upgrades `mul-mc-all-n`'s `deg ≤ 2` `F2MM_n` bound (`deg2_mc_f2mm_plotkin_sqrt_log`, `2n² - O(n √log n)`) straight to `Ω(n^{9/4 - o(1)})` (and `≥ ⌈n^{9/4} / 2⌉` from the explicit bound, beating `2n²` for all `n ≥ 257`).
4. **Sharp rim demarcation:** Simultaneously, **Wall 2B** (`cubic_idempotence_breaks_deg2_annihilator_wall`) pins down the exact degree-3 algebraic wall where the Dickson annihilator bridge breaks, **Wall 2C** (`single_and_cross_rank_two_witness`) proves the factor `1/2` is tight under `A ⊕ B` XOR mixing, and **Wall 1** (`dickson_single_output_mc_le_half`) seals off single-output `MC(f) > n` inside `deg ≤ 2`.

---

## Exact `#print axioms` Audit Output

Verified by piping `Track3Bridge.lean` + `#print axioms` through `lake env lean --stdin` (exit code `0`):

```text
'RhoFloor.Frontier.Track3Bridge.isQuad_iff_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.dickson_normal_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.polarMatrix_dicksonCanonical_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.isQuad_weight_spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_product_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_product_dichotomy_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_product_dichotomy_cross_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_program_polarForm_span' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_mc_f2mm_yields_bilinear_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_mc_f2mm_ge_half_tensor_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_mc_f2mm_of_tensor_rank_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.isSumFree_iff_no_zero_no_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.sumFree_zmod2_card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.sumFree_fin3_card_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.sumFree_fin3_odd_weight_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.sumFree_max_eq_affine_hyperplane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.postPrefix_nine_gates_at_least_five_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.affine_square_axis_four_product_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.affine_square_axis_radical_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.affine_square_general_four_product_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.affine_square_general_radical_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.affine_square_sum_polar_rank_and_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.dickson_single_output_mc_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.deg2_single_output_mc_ge_half_polar_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.idempotence_deg2_times_deg2_new_quad_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.cubic_idempotence_breaks_deg2_annihilator_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.single_and_cross_rank_two_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track3Bridge.nonlinear_reuse_idempotence_beyond_deg2_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
```
