# `exact-rect-avoid-and-q2k1-growth`: Exact `minAvoidCodim(3, b, K) = b`, Universal `b - m + 2` Rectangular Surjectivity, `𝔽_q` `W* + ℓ_4` & `𝔽₂` Super-Constant / Karamata–Corrádi Hyperbolic Cover Lower Bounds, and Upgraded `𝔽₄`-Sound `Res(⊕)`

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track37.py`). Across `Solution.lean`, `RectAvoidAndHyperbolicGrowth.lean`, and `RectAvoidAndHyperbolicGrowth/`, there are zero incomplete proofs, zero custom foundations, zero kernel-bypass decision tactics, zero heartbeat/recursion-depth overrides, and zero linter suppressions (`Challenge.lean` carries only the 25 intentional headline theorem stubs audited against `Solution.lean` by `Audit.lean`, with zero incomplete definitions). All 25 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail RectAvoidAndHyperbolicGrowth Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to independent peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package exports **25 headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **35 audited `definition_names`** matching `comparator.json` 1-to-1 and **3 `Prop` projections/instances**), advancing three coupled fronts:

### 1. Front B — Universal Rectangular Matrix-Product Surjectivity (`≤ b - m + 2`) & Exact `minAvoidCodim(3, b, K) = b` (`6` Headline Theorems)
1. **Universal Rectangular Codim-`(b - m + 2)` Surjectivity (`matmul_surjective_of_codim_le_b_sub_m_add_2`):** Over **every** field $K$ (finite or infinite, arbitrary characteristic, including $\mathbb{F}_2$ and $\mathbb{F}_4$) and **all** $3 \le m < b$, every affine sheet $z_0 + W \subseteq (K^{m \times b})^2$ of codimension $\le b - m + 2$ ($\dim_K W \ge 2mb - (b - m + 2)$) maps **surjectively** onto $K^{m \times m}$ under $(X, Y) \mapsto X Y^\top$, lifting the universal rectangular avoiding-codimension lower bound by $+1$ to $\mathrm{minAvoidCodim}(m, b, K) \ge b - m + 3$.
2. **Exact Infinite `m = 3` Classification & Exact `(3, 5)` Closure (`matmul_m3_rect_exact_min_avoid_codim`, `matmul_35_exact_min_avoid_codim`):** Matching the codim-$b$ zero-row avoiding witness closes the entire infinite $m = 3$ rectangular family to an **exact equality** over every field $K$:
   $$\mathrm{minAvoidCodim}(3, b, K) \;=\; b \qquad (\forall\, b \ge 4,\;\text{every field } K), \qquad \mathrm{minAvoidCodim}(3, 5, K) \;=\; 5.$$
3. **Upgraded Finite-Field Avoiding Sheet-Cover Lower Bound & Tightened Higher Brackets (`matmul_rect_sheet_cover_lb_m3`, `matmul_45_min_avoid_codim_bracket_4_5`, `matmul_67_min_avoid_codim_bracket_4_6`):** Every finite-field avoiding affine sheet cover of $(\mathbb{F}_q^{m \times b})^2$ ($3 \le m < b$) has cardinality $\ge q^{b - m + 3}$ (lower bound $\ge q^b$ at $m = 3$); over every field $K$, $\mathrm{minAvoidCodim}(4, 5, K) \in [4, 5]$ (was $[3, 5]$) and $\mathrm{minAvoidCodim}(6, 7, K) \in [4, 6]$ (was $[3, 6]$ against the upper-triangular $s(s + 1) = 6$ witness).

### 2. Front A — Odd-`b` Hyperbolic Zero-Fiber & Full-Cube Affine Cover Lower Bounds Over `𝔽_q` & `𝔽₂` (`14` Headline Theorems)
4. **Universal `𝔽_q` `Q_5` Concentration-Subspace `W* + ℓ_4` Obstruction & Four Strict Finite-Field Jumps (`hyperbolic_b5_fq_wstar_obstruction`, `hyperbolic_b5_f4_cover_ge_268`, `hyperbolic_b5_f5_cover_ge_643`, `hyperbolic_b5_f9_cover_ge_6617`, `hyperbolic_b5_f13_cover_ge_28678`):** On any deduplicated family $S$ of $M = |S|$ maximal ($5$-dim) totally singular linear subspaces covering $Q_5^{-1}(0)$ over $\mathbb{F}_q$ under the concentration trigger, `hyperbolic_b5_fq_wstar_obstruction` exports the coupled numerical $(g', \ell', \ell_4)$ incidence inequalities (internally proved via private concentration-subspace extraction `fq_q5_extract_wstar`), yielding all-affine cover lower bounds:
   - $\mathbb{F}_4$: $|I| \ge 268$ (`[268, 274]`, up from `267`),
   - $\mathbb{F}_5$: $|I| \ge 643$ (`[643, 653]`, up from `642`),
   - $\mathbb{F}_9$: $|I| \ge 6617$ (up from `6616`),
   - $\mathbb{F}_{13}$: $|I| \ge 28678$ (up from `28677`).
5. **Universal `𝔽₂` Affine Maximal Extension, Corrádi Incidence Engine, & Super-Constant Growth `2^{2k} < 10 s³` (`hyperbolic_f2_affine_sheet_extends_to_dim_b`, `corradi_subset_bounds`, `ip_f2_odd_affine_cover_cube_lb`):** Every affine sheet $z + W \subseteq Q_b^{-1}(0)$ over $\mathbb{F}_2$ extends to a $b$-dim affine sheet inside $Q_b^{-1}(0)$. Combining bounded pairwise codegree with Quadratic & Linear Corrádi incidence inequalities over $\mathbb{Z}$ (`corradi_subset_bounds`) and a heavy/light split at $B = \lfloor\sqrt{2 s n}\rfloor$ ($S_H \le 2n$, $2\phi(m) \le (3B + 2)(m - 1)$) proves unconditionally for **all** $k \ge 2$:
   $$2^{2k} \;<\; 10 \cdot \bigl(|I| - 2^{2k}\bigr)^3 \quad\Longrightarrow\quad \mathrm{cover}_{\mathrm{aff}}\bigl(Q_{2k+1}^{-1}(0), \mathbb{F}_2\bigr) \;\ge\; 2^{2k} + \Omega\bigl(2^{(2/3)k}\bigr).$$
6. **Discrete Karamata–Corrádi Upgrades at `Q_7` & `Q_9` (`ip_f2_b7_affine_cover_ge_68`, `ip_f2_b7_full_cube_cover_ge_195`, `ip_f2_b9_affine_cover_ge_261`, `ip_f2_b9_full_cube_cover_ge_772`):** Pure-$\mathbb{Z}$ Abel-summation majorization upgrades all-affine cover lower bounds over $\mathbb{F}_2$ to $Q_7^{-1}(0) \ge 68$ (`[68, 82]`), full 14-bit cube $Q_7 \ge 195$ (`[195, 209]`), $Q_9^{-1}(0) \ge 261$ (`[261, 274]`, eliminating both `259` and `260`), and full 18-bit cube $Q_9 \ge 772$ (`[772, 785]`).
7. **`Q_5` 19-Sheet Multiplicity Window & `Q_3` 6-Sheet Non-Linear Affine Wall (`ip_f2_b5_affine19_mult_window`, `q3_f2_nonlinear_cover_6_wall`):** Any hypothetical 19-sheet affine cover of $Q_5^{-1}(0)$ over $\mathbb{F}_2$ satisfies $\max_p m(p) \le 18$ unconditionally and $\max_p m(p) \ge 6$ whenever every sheet has dimension $5$. Conversely, `q3_f2_nonlinear_cover_6_wall` proves inside the Lean kernel (`decide`) that $Q_3^{-1}(0)$ over $\mathbb{F}_2$ has a 6-sheet genuinely non-linear dim-3 affine cover with pointwise multiplicity $\le 3 < 6$.

### 3. Front C — Upgraded Non-Vacuous `𝔽₄`-Sound `Res(⊕)` Lower Bounds (`5` Headline Theorems)
8. **Upgraded `t`-Block `Q_5` Seam Conservation & Rectangular `Res(⊕)` Lower Bounds (`res_xor_f4_tblock_q5_seam_cover_ge_268`, `res_xor_f4_rect_matmul_m3_upgraded_width_and_count`, `res_xor_f4_matmul_m3_exact_threshold`, `res_xor_f4_matmul_35_exact_lb`, `res_xor_f4_matmul_45_upgraded_lb`):**
   - Non-vacuous `t`-block `Q_5` first-capture seam-step lower bound upgraded to **$\ge 268 \cdot 257^{t - 1}$**, paired directly with the kernel-certified simultaneous satisfiability witness at $n = 20t + 1$.
   - Universal $+1$ codimension upgrade across all $3 \le m < b$: nonempty-sheet input-clause codimension and literal width $\ge b - m + 3$, Boolean input-clause line indices $\ge 2^{b - m + 3}$, and avoiding $\mathbb{F}_4$-domain clause covers $\ge 4^{b - m + 3}$.
   - Specializations: $m = 3, b \ge 4$ (`b / 2^b / 4^b` paired with exact avoiding codimension $= b$), concrete `(3, 5)` lower bounds **`5 / 32 / 1,024`**, and concrete `(4, 5)` lower bounds **`4 / 16 / 256`**.

---

## Literature Positioning & Exact Scope Qualifications

| Prior Work | Contribution Credited | Relationship to `exact-rect-avoid-and-q2k1-growth` |
|---|---|---|
| R. C. Bose & R. C. Burton (1966), *A characterization of flat spaces in a finite geometry and the uniqueness of the Hamming and the MacDonald codes*, *J. Combin. Theory* **1**(1), June 1966, pp. 96–104 ([DOI](https://doi.org/10.1016/S0021-9800(66)80007-8)) | Classical one-family projective flat-space cover theorem | Finite-geometry backdrop for generator covers of hyperbolic quadrics $Q^+(2b - 1, q)$ |
| K. Corrádi (1969), *Problem at the Schweitzer Competition*, *Mat. Lapok* **20**, pp. 159–162 | Bounded-codegree incidence inequality | Formalized over $\mathbb{Z}$ (Quadratic & Linear variants) in `corradi_subset_bounds` and paired with heavy/light splitting and Karamata majorization |
| J. Karamata (1932), *Sur une inégalité relative aux fonctions convexes*, *Publ. Math. Univ. Belgrade* **1**, pp. 145–148 | Convex majorization inequality | Discrete pure-$\mathbb{Z}$ Abel-summation majorization over $\phi(m)$ used in `ip_f2_b7_affine_cover_ge_68` and `ip_f2_b9_affine_cover_ge_261` |
| J. Eisfeld, L. Storme, & P. Sziklai (2001), *Minimal Covers of the Klein Quadric*, *J. Combin. Theory Ser. A* **95**(1), July 2001, pp. 145–157 ([DOI](https://doi.org/10.1006/jcta.2000.3157)) | Exact minimum 2-cover cardinality $q^2 + q$ of $Q^+(5, q)$ | Embedded in `Track20Hyperbolic.lean` as base hyperbolic infrastructure |
| D. Itsykson & D. Sokolov (2020), *Resolution over linear equations modulo two*, *Annals of Pure and Applied Logic* **171**(1), 102722 ([DOI](https://doi.org/10.1016/j.apal.2019.102722)), §6 | `Res(⊕)` proof system & semantic weakening calculus | Embedded in `F4ResXorSeam.lean` and upgraded in Front C |

### Honest Scope & Exact Qualifications

1. **Exactness vs. Lower Bounds:** The word **exact** is reserved strictly for avoiding codimension (`minAvoidCodim(3, b, K) = b` for all `b ≥ 4`, and `minAvoidCodim(3, 5, K) = 5` over every field `K`). All sheet-cover theorems (`≥ |K|^{b - m + 3}`, `≥ q^b` at `m = 3`, `𝔽₄/𝔽₅/𝔽₉/𝔽₁₃`, `Q_7`, `Q_9`, super-constant `2^{2k} < 10 s³`) and all `Res(⊕)` theorems (`≥ 268 · 257^{t - 1}`, `b / 2^b / 4^b`, `(3, 5)` `5 / 32 / 1,024`, `(4, 5)` `4 / 16 / 256`) are **lower bounds**; no matching upper-bound sheet covers or `Res(⊕)` refutations are claimed here.
2. **Scope of `hyperbolic_b5_fq_wstar_obstruction` & Deduplication:** `hyperbolic_b5_fq_wstar_obstruction` exports the **numerical coupled `(g', ℓ', ℓ₄)` incidence inequalities** on a deduplicated family `S` of 5-dimensional totally singular linear subspaces (`M = |S|`), whereas geometric extraction of the concentration subspace `W*` is proved in internal private helper `fq_q5_extract_wstar`. In the finite-field cover lower-bound theorems (`𝔽₄`, `𝔽₅`, `𝔽₉`, `𝔽₁₃`), original affine cover size `|I|` is lifted and deduplicated to `M = |S| ≤ |I|`, so eliminating `M ≤ M₀` yields `|I| ≥ M ≥ M₀ + 1`.
3. **Hypotheses in `ip_f2_b5_affine19_mult_window`:** In any 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂`, the upper ceiling `max_p m(p) ≤ 18` holds **unconditionally** (before sheet extension), whereas the lower ceiling `max_p m(p) ≥ 6` requires the explicit hypothesis that **every sheet has dimension `5`** (`∀ α ∈ I, Module.finrank (ZMod 2) (W α) = 5`, achievable from any affine cover via `hyperbolic_f2_affine_sheet_extends_to_dim_b`).
4. **Scope of `q3_f2_nonlinear_cover_6_wall`:** The exported Lean theorem proves existence of 6 dimension-3 affine sheets contained in `Q_3⁻¹(0)`, covering all of `Q_3⁻¹(0)`, with pointwise multiplicity `≤ 3`. The exact multiplicity histogram `{1: 30, 3: 6}` and tight weight `∑ φ(m(p)) = 60 = 2 · 6 · 5` on those exact 6 sheets are independently verified in [`verify_track37.py`](./verify_track37.py) (not exported as separate Lean conjuncts).
5. **`Res(⊕)` Width, Line-Index, & Avoided-Target Qualifications:** Every input-clause width lower bound applies to clauses with **nonempty falsifier sheet** `(sheet F4 C).Nonempty` (the singleton tautology `[0 = 0]` has empty sheet and width 1); the Boolean refutation counts (`≥ 2^{b - m + 3}`, `32`, `16`) count input-clause **line indices** in `pf.lines` derived purely from avoiding codimension (on `rectMatmulUnsatPoly`, which depends only on zeroth rows `(X Yᵀ)_{0,0}`, monochromatic cube covers yield the stronger `3 · 2^{b - 1}`); and the `𝔽₄`-domain cover bounds (`≥ 4^{b - m + 3}`, `1,024`, `256`) allow each clause `C_α` to avoid its own target matrix `T_α`.
6. **Remaining Open Rims:** Determining exact `minAvoidCodim(4, 5, K) ∈ [4, 5]` and locating the first break `minAvoidCodim(m, m + 1, K) < m + 1` (`m ∈ {4, 5, 6}`), settling whether a genuinely non-linear 19-sheet affine cover of `Q_5⁻¹(0)` over `𝔽₂` exists (`[19, 20]`, full cube `[50, 51]`), and closing `𝔽₃ Q_5 ∈ [88, 91]`, `𝔽₄ Q_5 ∈ [268, 274]`, `𝔽₅ Q_5 ∈ [643, 653]`, `Q_7 ∈ [68, 82]`, and `Q_9 ∈ [261, 274]` remain open.

For the complete mathematical proofs and 25-theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout & Complete `set_option` Inventory

Every `.lean` file in this package is strictly `< 3,500` lines (`18,802` total Lean lines across 14 files). The umbrella [`RectAvoidAndHyperbolicGrowth.lean`](./RectAvoidAndHyperbolicGrowth.lean) contains **zero** `set_option` directives; every other `.lean` file contains **strictly** `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (**zero** heartbeat/recursion-depth overrides and **zero** linter suppressions anywhere in the package).

| File | Lines | `set_option` Directives | Role |
|---|---:|---|---|
| [`Challenge.lean`](./Challenge.lean) | 628 | `autoImplicit false`, `relaxedAutoImplicit false` | Standalone pure-Mathlib4 statement interface (35 audited `definition_names` + 3 `Prop` projections/instances, zero incomplete definitions, 25 headline theorem stubs, neutral statement-only docstrings) |
| [`Solution.lean`](./Solution.lean) | 338 | `autoImplicit false`, `relaxedAutoImplicit false` | Comparator solution root exporting complete kernel-checked proofs of all 25 headline theorems |
| [`Audit.lean`](./Audit.lean) | 167 | `autoImplicit false`, `relaxedAutoImplicit false` | Programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, projection, and foundation audit matching `comparator.json` 1-to-1 |
| [`RectAvoidAndHyperbolicGrowth.lean`](./RectAvoidAndHyperbolicGrowth.lean) | 12 | *(none)* | Pure library umbrella re-exporting all 10 submodules |
| [`RectAvoidAndHyperbolicGrowth/Defs.lean`](./RectAvoidAndHyperbolicGrowth/Defs.lean) | 303 | `autoImplicit false`, `relaxedAutoImplicit false` | All 35 shared definitions/structures/non-`Prop` projections + 3 `Prop` projections/instances matching `Challenge.lean` identically |
| [`RectAvoidAndHyperbolicGrowth/Track20Rect.lean`](./RectAvoidAndHyperbolicGrowth/Track20Rect.lean) | 2,439 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded pure-Mathlib4 rectangular `X * Yᵀ` codim-`(b - m + 1)` surjectivity and zero-row / upper-triangular avoiding witnesses |
| [`RectAvoidAndHyperbolicGrowth/Track20Hyperbolic.lean`](./RectAvoidAndHyperbolicGrowth/Track20Hyperbolic.lean) | 2,431 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded pure-Mathlib4 hyperbolic polar form, orthocomplement, zero-fiber cardinality, and `q ≥ 3` affine-to-linear lifting |
| [`RectAvoidAndHyperbolicGrowth/Track20OddCovers.lean`](./RectAvoidAndHyperbolicGrowth/Track20OddCovers.lean) | 1,437 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded pure-Mathlib4 spread-extension recursion and odd-`b` cover upper-bound witnesses |
| [`RectAvoidAndHyperbolicGrowth/F4ResXorSeam.lean`](./RectAvoidAndHyperbolicGrowth/F4ResXorSeam.lean) | 1,939 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded pure-Mathlib4 `F4` lemmas, `K`-sound `Res(⊕)` seam conservation, `t`-block decoupling, and kernel non-vacuity witnesses |
| [`RectAvoidAndHyperbolicGrowth/OddHyperbolicCovers.lean`](./RectAvoidAndHyperbolicGrowth/OddHyperbolicCovers.lean) | 2,439 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded pure-Mathlib4 arbitrary-field two-family parity, universal `𝔽_q` odd-`b` quadratic inequality, `cover_linear(Q_5⁻¹(0), 𝔽₂) = 20`, and all-affine `≥ 2^{2k} + 3` |
| [`RectAvoidAndHyperbolicGrowth/ExactRectAvoid.lean`](./RectAvoidAndHyperbolicGrowth/ExactRectAvoid.lean) | 3,250 | `autoImplicit false`, `relaxedAutoImplicit false` | Front B (`6` theorems): general-`m ≥ 3` `GL_m` codim-1 surjectivity, universal codim-`(b - m + 2)` surjectivity, exact `minAvoidCodim(3, b, K) = b` & `(3, 5) = 5`, `≥ |K|^{b - m + 3}` sheet covers, `(4, 5) ∈ [4, 5]`, `(6, 7) ∈ [4, 6]` |
| [`RectAvoidAndHyperbolicGrowth/FqQ5WStar.lean`](./RectAvoidAndHyperbolicGrowth/FqQ5WStar.lean) | 1,084 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A (`𝔽_q`, `5` theorems): `Q_5` `W* + ℓ_4` obstruction and `𝔽₄ ≥ 268`, `𝔽₅ ≥ 643`, `𝔽₉ ≥ 6617`, `𝔽₁₃ ≥ 28678` lower-bound jumps |
| [`RectAvoidAndHyperbolicGrowth/F2OddGrowthAndKaramata.lean`](./RectAvoidAndHyperbolicGrowth/F2OddGrowthAndKaramata.lean) | 2,074 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A (`𝔽₂`, `9` theorems): affine extension to dim `b`, Corrádi incidence inequalities, super-constant `2^{2k} < 10 s³`, Karamata–Corrádi upgrades at `Q_7` (`≥ 68 / 195`) & `Q_9` (`≥ 261 / 772`), `Q_5` 19-sheet window, and `Q_3` 6-sheet non-linear wall |
| [`RectAvoidAndHyperbolicGrowth/F4ResXorUpgrades.lean`](./RectAvoidAndHyperbolicGrowth/F4ResXorUpgrades.lean) | 261 | `autoImplicit false`, `relaxedAutoImplicit false` | Front C (`5` theorems): non-vacuous `t`-block `Q_5` seam conservation (`≥ 268 · 257^{t - 1}`), universal `3 ≤ m < b` and `m = 3` rectangular `Res(⊕)` bounds, `(3, 5)` `5 / 32 / 1,024`, and `(4, 5)` `4 / 16 / 256` |

Additional files: [`verify_track37.py`](./verify_track37.py) (independent mathematical verification + D.1 package hygiene suite), [`comparator.json`](./comparator.json) (`enable_nanoda: true`, 35 `definition_names`, 25 `theorem_names`), [`formalization.yaml`](./formalization.yaml) (Palomar v0.4 metadata), [`PROOF.md`](./PROOF.md), [`lakefile.toml`](./lakefile.toml), [`lean-toolchain`](./lean-toolchain), [`lake-manifest.json`](./lake-manifest.json), and [`LICENSE`](./LICENSE).

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (only the 25 intentional headline theorem stubs; 0 in definitions)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build RectAvoidAndHyperbolicGrowth, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail RectAvoidAndHyperbolicGrowth Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors (prints Audit OK)
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification & package hygiene suite (zero warnings)
python3 -W error -B verify_track37.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
