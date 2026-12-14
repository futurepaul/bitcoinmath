# `quotient-dim-hybrid-deg5-koszul`: Quotient-Dimension Degree-4 `MM_n`, Exact Zero-Cut Single Gate, Hybrid `(2, 2) + (1, 3)+` / `f2MatSq` / `d_mix` Unification, & Pointwise-Sharp General-`s` Degree-5 Exterior Koszul Rigidity (`6s + 2` vs `6s`)

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track36.py`). In `Solution.lean` and `QuotientDimDeg5Koszul/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides, zero `maxRecDepth` overrides, and zero `linter.*` overrides (`Challenge.lean` contains only the 46 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 46 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail QuotientDimDeg5Koszul Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package exports **46 headline theorems** across three fronts in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **87 audited definitions/structures/non-`Prop` projections** and **6 `Prop` structure projections**):

### 1. Front A — Exact `deg4GateCount ≤ 1` Zero-Cut Collapse, `4s + 6` Factorization Rigidity, Weaker Quotient-Dimension `degQuotDim 3 ≤ t₄` Variant, & Rim Wall 36A
1. **Exact Zero-Cut Single High Gate (`single_high_deg_gate_zero_cut_collapse`, `track36_single_deg4_zero_cut_dmix_mm`, `track36_single_deg4_zero_cut_mm`):** Under `IsDeg3ClosedOnGoodGates` and `deg4GateCount ≤ 1` (so the lone `> deg 3` gate has degree **at most 6**; under `IsDeg3OrUnstructured22Program` it has degree **4**), **zero** extra subspace cuts are needed:
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_{\mathrm{mix}}(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}, \qquad R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
2. **Exterior Factorization Rigidity at `min_rank ≥ 4s + 6` & Sharpness Witness (`wedge22_mem_span_implies_factors_mem_span`, `peel_alt2_span_to_min_rank_add`, `sum_lin_mul_quad_isDegLe2_iff_wedge12`, `factorization_rigidity_s2_rank6_counterexample`):** Whenever $\min_{c \ne 0} \operatorname{rank}(\sum c_i \omega_i) \ge 4s + 6$ and $\alpha \wedge \beta \in \operatorname{span}\{\omega_i \wedge \omega_j : i < j\}$ is nonzero (with $\alpha, \beta \in \Lambda^2(E)$ of unrestricted rank), both $\alpha$ and $\beta$ lie in $\operatorname{span}\{\omega_1, \dots, \omega_s\}$. Matched by an explicit $6 \times 6$ counterexample at $s = 2, \min\text{-}\operatorname{rank} = 6$ where $\alpha \wedge \beta = \omega_1 \wedge \omega_2 \ne 0$ yet $\alpha \notin \operatorname{span}\{\omega_1, \omega_2\}$.
3. **Weaker Quotient-Dimension `degQuotDim 3 ≤ t₄` Variant (`quotient_dim_deg4_collapse_to_deg3_subspace`, `track36_quotient_dim_deg4_mm`, `track36_quotient_dim_deg4_quad_shifted_mm`, `track36_quotient_dim_deg4_linear_scale`):** Under the additional semantic gate predicate `IsDeg3OrUnstructured22Program`, for **arbitrarily many** `(2, 2)` degree-4 gates spanning $\le t_4$ dimensions modulo $\mathrm{RM}(3)$,
   $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{2\,d_2(C) + 4 t_4^2 + 8 t_4}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize},$$
   sharpening to $d_2(C) + 4 t_4^2 + 8 t_4$ (and $d_{\mathrm{mix}}(C) + 4 t_4^2 + 8 t_4$ in Front B) under `IsQuadShiftedQuarticQuotientOn C.program ⊤`, with explicit linear-scale extraction under a fixed fractional budget gap.
4. **Rim Wall 36A (`cubicDiffWall_wt_exact`, `wall36A_quotient_dim_2cut_cubic_diff`):** For the quartic difference $(q_1 + \ell_1)(q_2 + \ell_2) + q_1 q_2 = q_1 \ell_2 + q_2 \ell_1 + \ell_1 \ell_2$ (weight $328$ at $r = 2$), its pure cubic part `cubicDiffWall r` $= q_1 \ell_2 + q_2 \ell_1$ satisfies $2\,\operatorname{wt} + 2^{3r+1} + 2^{2r} = 3 \cdot 2^{4r}$ (weight $312 > 256$ at $r = 2$, strictly above quarter weight for all $r \ge 2$) and resists every individual hyperplane cut $\ker L$ from dropping to `IsDegLe 2`.

### 2. Front B — `f2MatSq` (`5/4 n²` & `7/6 n²`), `d_mix` Upgrades, `Pure_B`/`Pure_A` + `(1, 3)+`, & Hybrid `(2, 2) + (1, 3)+` Unification
5. **Matrix Squaring `f2MatSq n` with Unstructured Deg-4 Gates (`separable_polarForm_matsq_outputs_tensor_rank_le`, `track36_unstructured_deg4_matsq_quarter_nsq`, `track36_unstructured_deg4_matsq_direct_7_6`, `track36_quotient_dim_deg4_matsq_quarter_nsq`, `track36_single_deg4_matsq_zero_cut`):** Setting $m = \lfloor n / 2 \rfloor$, exports the `5/4 n²` off-diagonal extraction $R_{\mathbb{F}_2}(\mathrm{MM}_{m - \lfloor\sqrt{h}\rfloor}) \le 3150 \cdot C.\mathrm{mcSize}$ across all three regimes (gate-count, quotient-dimension, and zero-cut degree-4 `f2MatSq n`), and additionally exports the explicit `7/6 n²` direct-compression theorem $R_{\mathbb{F}_2}(\mathrm{MM}_{m - \lfloor\sqrt{3h/2}\rfloor}) \le 3150 \cdot C.\mathrm{mcSize}$ in the gate-count regime (`track36_unstructured_deg4_matsq_direct_7_6`; analogous `7/6 n²` bounds for the other regimes follow as immediate corollaries of the same bridge).
6. **`d_mix` Upgrades & `Pure_B`/`Pure_A` + `(1, 3)+` Unification (`unstructured_deg4_collapse_to_deg3_subspace_on`, `track36_unstructured_deg4_dmix_mm`, `track36_quotient_dim_deg4_quad_shifted_dmix_mm`, `lin_mul_in_deg2PureB_cross_polar_rank_le_two`, `lin_mul_in_deg2PureA_cross_polar_rank_le_two`, `deg3_pureB_affine_stepped_peeling`, `deg3_pureA_affine_stepped_peeling`, `track36_pureB_prep_and_affine_stepped_mm`, `track36_pureA_prep_and_affine_stepped_mm`, `track36_deg3_or_affine_stepped_dmix_mm`):** Upgrades $d_2$ to $d_{\mathrm{mix}}$ across gate-count degree-4, quad-shifted quotient-dim, and `IsDeg3ClosedOnGoodGates` + `IsAffineSteppedAbove 3` circuits, and proves via a rank-$\le 2$ cross-polar lemma that arbitrary-degree one-sided preprocessing (`Pure_B`/`Pure_A`) coexists with unbounded-degree `(1, 3)+` affine-stepped gates.
7. **Full Hybrid `(2, 2) + (1, 3)+` Unification (`peel_affine_stepped_to_22_program`, `track36_hybrid_22_and_affine_stepped_mm`, `track36_hybrid_22_and_affine_stepped_quotient_dim_mm`, `track36_hybrid_22_and_affine_stepped_matsq_quarter_nsq`, `track36_hybrid_22_and_affine_stepped_quotient_dim_matsq`):** Subject to `IsHybrid22AndAffineSteppedProgram`'s per-gate semantic restrictions, pre-peels affine-stepped gates into equivalent `(1, 1)` gates and unifies arbitrary-rank `(2, 2)` and unbounded `(1, 3)+` gates for both `f2MM n` and `f2MatSq n`.

### 3. Front C — Pointwise-Sharp General-`s` Degree-5 Exterior Koszul Rigidity (`Λ² ∧ Λ³ → Λ⁵`, `6s + 2` vs `6s`)
8. **Exact `(2, 3)` Degree-5 Algebraic Bridge (`isFiveFormSyzygyOn_of_koszul`, `f2Deriv_five_quad_mul_cubic`, `sum_quad_mul_cubic_isDegLe4_iff_syzygy`):** $\sum_{i=1}^s q_i c_i \in \mathrm{RM}(4) \iff \sum_{i=1}^s \omega_i \wedge \tau_i = 0$ in $\Lambda^5(E)$.
9. **General-`s` Degree-5 Koszul Rigidity & Exact Syzygy Dimension (`local_vanish_3form_eq_zero`, `exterior_5form_koszul_rigidity_on`, `exterior_5form_koszul_rigidity_s1`, `exterior_5form_koszul_rigidity_s2`, `finrank_fiveFormSyzygySubmodule_eq`):** For every $s \in \mathbb{N}$ and every finite-dimensional $\mathbb{F}_2$-vector space $E$, whenever $\min_{c \ne 0} \operatorname{rank}(\sum c_i \omega_i) \ge 6s + 2$, every 5-form syzygy $\sum_{i=1}^s \omega_i \wedge \tau_i = 0$ is Koszul-trivial ($\tau_i = \sum_j A_{ij} \wedge \omega_j$ with $A_{ij} = A_{ji} \in E^*$), with exact syzygy dimension $\dim(E) \cdot \frac{s(s+1)}{2}$. Specializes to sharp `s = 1` Hard Lefschetz over $\mathbb{F}_2$ ($\operatorname{rank} \ge 8$) and `s = 2` ($\min\text{-}\operatorname{rank} \ge 14$).
10. **Universal Sharp Galois Obstruction Family $\mathbb{F}_{2^s}^6$ & Exact Threshold Dichotomy (`galois_deg5_obstruction_family_general_s`, `deg5_s1_f2_6_counterexample_rank6`, `deg5_s2_f4_6_counterexample_rank12`, `deg5_s3_f8_6_counterexample_rank18`, `exterior_5form_koszul_threshold_exact_dichotomy`):** Constructed via Mathlib's `GaloisField 2 s` for **every** $s \ge 1$ on $\mathbb{F}_{2^s}^6 \cong \mathbb{F}_2^{6s}$, exhibiting a full-rank (`min_rank = 6s`) non-Koszul 5-form syzygy and establishing the exact pointwise-sharp transition between $6s$ and $6s + 2$.

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `quotient-dim-hybrid-deg5-koszul` |
|---|---|---|
| Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), *First Fall Degree and Weil Descent*, *Finite Fields and Their Applications* 30, Def. 2.1, Thms 3.3 & 5.1 | Weil-descent mechanism producing nontrivial syzygies over extension fields $\mathbb{F}_{2^s}$ | Lifted in `galois_deg5_obstruction_family_general_s` to $\mathbb{F}_{2^s}^6$ (`GaloisField 2 s`) using a dual-basis coordinate functional $\varphi_0 = b_0^*$ at exact `min_rank = 6s` for every $s \ge 1$ |
| Clément de Seguins Pazzis (2014), *On the minimal rank in non-reflexive operator spaces over finite fields*, [`arXiv:1406.3367`](https://arxiv.org/abs/1406.3367), Theorem 1.4 | Algebraic reflexivity of operator spaces over finite fields ($\min\text{-}\operatorname{rank} > 2s - 2$) | Background for embedded Lemma L2 (`min_rank ≥ 2s + 2`); paired in Front C with our four-step disjoint-span splitting proof of `local_vanish_3form_eq_zero` at `min_rank ≥ 3s + 1` |
| Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev (2018), *On ideals generated by two generic quadratic forms in the exterior algebra*, [`arXiv:1803.08918`](https://arxiv.org/abs/1803.08918) | Syzygies of generic skew-symmetric pencils over $\mathbb{C}$ | Distinct from our deterministic minimum-rank theorems over $\mathbb{F}_2$; no unverified global priority claim is made |
| Claude Carlet, *Boolean Functions for Cryptography and Coding Theory* (Cambridge University Press) | Dickson normal form & quadratic Boolean weights | Underlies `sympQuad_wt_exact` and `cubicDiffWall_wt_exact` |
| Yuki Obuchi (`ObuchiYuki/quadratic-mc-gap`) & Yu Yoshimuta (`my-name-is-yu/math`) | `RM(3)` four-fiber quarter-weight flattening and degree-quotient invariant | Embedded in `RM3Core.lean` as the degree-3 backend |
| Avi Wigderson & Jeroen Zuiddam (2025 survey, [Theorem 11.12, p. 110](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=110)); Josh Alman & Baitian Li (CCC 2026, [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)); Volker Strassen (1987); Claus-Peter Schnorr (1989) | Matrix compression, bilinear tensor rank, and multiplicative-complexity circuit model | Embedded in `MMBase.lean` and `CoupledDiagonalBase.lean` |

### Honest Scope & Explicit Boundaries

1. **Weaker Quotient-Dimension Variant vs. Original Blueprint B2.4:** `track36_quotient_dim_deg4_mm` proves $2 d_2 + 4 t_4^2 + 8 t_4$ under the extra semantic gate predicate `IsDeg3OrUnstructured22Program` (sharpening to $d_2 + 4 t_4^2 + 8 t_4$ and $d_{\mathrm{mix}} + 4 t_4^2 + 8 t_4$ under `IsQuadShiftedQuarticQuotientOn`). Compared to the original Blueprint B2.4 conjecture ($d_2 + 4 t_4^2 + 2 t_4$ without the extra semantic gate predicate), both `2 d₂` (halving the linear-extraction $d_2$ budget from $< n^2$ to $< n^2 / 2$ unless quad-shifted) and `8 t₄` affect the linear-extraction regime.
2. **Degree Cap on Zero-Cut Single High Gate:** Under `IsDeg3ClosedOnGoodGates` and `deg4GateCount ≤ 1`, all preceding wires have degree $\le 3$, so the lone `> deg 3` gate has degree **at most 6** (not arbitrary degree). Moreover, `track36_single_deg4_matsq_zero_cut` assumes `IsDeg3OrUnstructured22Program`, scoping the lone high gate to degree **4**.
3. **Wall 36A Scope:** `wall36A_quotient_dim_2cut_cubic_diff` proves **individual hyperplane resistance** for `cubicDiffWall r` $= q_1 \ell_2 + q_2 \ell_1$ (exact weight $312$ at $r = 2$, vs. $328$ for the full quartic difference $q_1 \ell_2 + q_2 \ell_1 + \ell_1 \ell_2$); it does not prove general zero-cut impossibility for arbitrary `degQuotDim 3 = 1` circuits or a universal additive lower bound of $2 d_{\mathrm{diff}}$ cuts.
4. **Strict Separation from Bare `IsAffineSteppedAbove 3` & Hybrid Restrictions:** `track36_deg3_or_affine_stepped_dmix_mm` requires the **genuinely stronger hypothesis `IsDeg3ClosedOnGoodGates`** in addition to `IsAffineSteppedAbove 3` (separated by the 4-input circuit $x = ab, y = xc, z = yd, H = (x + d + z)(1 + c + y) = ab + d + cd$ verified exhaustively in `verify_track36.py` Check B.3). Hybrid interleaving is subject to `IsHybrid22AndAffineSteppedProgram`'s per-gate semantic restrictions and uses $d_2$ (not $d_{\mathrm{mix}}$).
5. **Finite-Size `f2MatSq` & Linear-Scale Extraction Qualifications:** With $m = \lfloor n / 2 \rfloor$, strict positivity of `m - Nat.sqrt h` (`5/4 n²`) requires $h < m^2$, and strict positivity of `m - Nat.sqrt (3 * h / 2)` (`7/6 n²`) requires $3h < 2m^2$ (for example, $n = 3, h = 1$ gives $m = 1$ and extraction $0$). Linear-scale extraction $\Omega(n)$ requires a **fixed fractional budget gap** (e.g., `den * (2 d₂ + 4 t₄² + 8 t₄) ≤ num * n²` with `num < den`, or $h \le (1 - \varepsilon) m^2$).
6. **Degree-5 Circuit Collapse & Degree-6 Frontier Not Claimed:** Front C resolves the pure algebraic degree-5 exterior Koszul rigidity dichotomy (`6s + 2` vs `6s`) and its Boolean-derivative bridge, not a degree-5 circuit-collapse theorem for `MM_n`. Degree-6 ($\Lambda^2 \wedge \Lambda^4 \to \Lambda^6$) is verified empirically only in `verify_track36.py` Check C.4 (rank 8 vs 10) and is not formalized in Lean 4.
7. **Unconditional Lean Theorems:** All 46 headline theorems in `Solution.lean` are 100% unconditional; asymptotic `liminf` lower bounds follow externally by substituting a super-linear tensor-rank lower bound on `f2MMTensorRank`.

For the complete mathematical exposition and 46-theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout & Complete `set_option` Inventory

Every `.lean` file in this package is strictly `< 2,800` lines (`19,685` total Lean lines across 15 files). The umbrella [`QuotientDimDeg5Koszul.lean`](./QuotientDimDeg5Koszul.lean) contains **zero** `set_option` directives; every other `.lean` file contains **strictly** `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (**zero** `maxRecDepth`, **zero** `maxHeartbeats`, **zero** `linter.*` anywhere in the package).

| File | Lines | `set_option` Directives | Role |
|---|---:|---|---|
| [`Challenge.lean`](./Challenge.lean) | 1,302 | `autoImplicit false`, `relaxedAutoImplicit false` | Standalone pure-Mathlib4 statement interface (87 audited definitions + 6 `Prop` projections, zero `sorry` in definitions, 46 `sorry`-stubbed headline theorems, zero proof-witness leaks) |
| [`Solution.lean`](./Solution.lean) | 643 | `autoImplicit false`, `relaxedAutoImplicit false` | Comparator solution root exporting complete kernel-checked proofs of all 46 headline theorems with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | 264 | `autoImplicit false`, `relaxedAutoImplicit false` | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, constructor, projection, and foundation audit matching `comparator.json` 1-to-1 |
| [`QuotientDimDeg5Koszul.lean`](./QuotientDimDeg5Koszul.lean) | 13 | *(none)* | Pure library umbrella re-exporting all 11 submodules |
| [`QuotientDimDeg5Koszul/Defs.lean`](./QuotientDimDeg5Koszul/Defs.lean) | 679 | `autoImplicit false`, `relaxedAutoImplicit false` | All 87 shared definitions/structures/projections matching `Challenge.lean` identically |
| [`QuotientDimDeg5Koszul/MMBase.lean`](./QuotientDimDeg5Koszul/MMBase.lean) | 1,648 | `autoImplicit false`, `relaxedAutoImplicit false` | Linear-algebra, Boolean-circuit, and pointwise-sharp polarized `MM_n` extraction foundation |
| [`QuotientDimDeg5Koszul/RM3Core.lean`](./QuotientDimDeg5Koszul/RM3Core.lean) | 2,720 | `autoImplicit false`, `relaxedAutoImplicit false` | Self-contained `RM(3, N)` quarter-weight dichotomy, non-erasure 1-cut peeling, and isotropic subspace existence |
| [`QuotientDimDeg5Koszul/CosetDicksonBase.lean`](./QuotientDimDeg5Koszul/CosetDicksonBase.lean) | 2,318 | `autoImplicit false`, `relaxedAutoImplicit false` | Coset-Dickson cross-polar rank theorem and one-sided `Pure_B`/`Pure_A` + `d_mix` peeling foundation |
| [`QuotientDimDeg5Koszul/CoupledDiagonalBase.lean`](./QuotientDimDeg5Koszul/CoupledDiagonalBase.lean) | 1,002 | `autoImplicit false`, `relaxedAutoImplicit false` | Off-diagonal (`5/4 n²`) and direct block-orthogonal (`7/6 n²`) diagonal compression and `f2MatSq` foundation |
| [`QuotientDimDeg5Koszul/Deg4KoszulBase.lean`](./QuotientDimDeg5Koszul/Deg4KoszulBase.lean) | 1,777 | `autoImplicit false`, `relaxedAutoImplicit false` | `Λ² ∧ Λ² → Λ⁴` bridge, Lemmas L1/L2/L3 (`2s + 2`), and general-`s` degree-4 Koszul rigidity (`4s + 2`) |
| [`QuotientDimDeg5Koszul/UnstructuredDeg4Base.lean`](./QuotientDimDeg5Koszul/UnstructuredDeg4Base.lean) | 1,491 | `autoImplicit false`, `relaxedAutoImplicit false` | Alternating-span peeling, chronological basis, unstructured `(2, 2)` deg-4 gate-count collapse, and `sympQuad` helpers |
| [`QuotientDimDeg5Koszul/ZeroCutAndFactorization.lean`](./QuotientDimDeg5Koszul/ZeroCutAndFactorization.lean) | 700 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A §§1.1–1.2: exact `deg4GateCount ≤ 1` zero-cut collapse, `4s + 6` exterior factorization rigidity, general peeling, cubic bridge, and `s = 2, min_rank = 6` witness |
| [`QuotientDimDeg5Koszul/QuotientDimCollapse.lean`](./QuotientDimDeg5Koszul/QuotientDimCollapse.lean) | 2,316 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A §§1.3–1.4: quotient-dim `degQuotDim 3 ≤ t₄` collapse with `d_diff` cancellation, `MM_n` bounds, and Rim Wall 36A |
| [`QuotientDimDeg5Koszul/HybridAndMatSq.lean`](./QuotientDimDeg5Koszul/HybridAndMatSq.lean) | 1,869 | `autoImplicit false`, `relaxedAutoImplicit false` | Front B §§2.1–2.4: `f2MatSq` `5/4 n²`/`7/6 n²`, relativized gate-count collapse & `d_mix`, `Pure_B`/`Pure_A` + `(1, 3)+`, and full hybrid `(2, 2) + (1, 3)+` unification |
| [`QuotientDimDeg5Koszul/Deg5Koszul.lean`](./QuotientDimDeg5Koszul/Deg5Koszul.lean) | 943 | `autoImplicit false`, `relaxedAutoImplicit false` | Front C §§3.1–3.3: `(2, 3)` degree-5 bridge, `local_vanish_3form_eq_zero`, general-`s` `6s + 2` Koszul rigidity & dimension, universal Galois `𝔽_{2^s}^6` family (`6s`), and exact dichotomy |

Additional files: [`verify_track36.py`](./verify_track36.py) (independent 13-group mathematical verification + package hygiene check), [`comparator.json`](./comparator.json) (`enable_nanoda: true`, 87 `definition_names`, 46 `theorem_names`), [`formalization.yaml`](./formalization.yaml) (Palomar v0.4 metadata), [`PROOF.md`](./PROOF.md), [`lakefile.toml`](./lakefile.toml), [`lean-toolchain`](./lean-toolchain), [`lake-manifest.json`](./lake-manifest.json), and [`LICENSE`](./LICENSE).

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (only the 46 intentional sorry stubs on the headline theorems)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build QuotientDimDeg5Koszul, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail QuotientDimDeg5Koszul Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors (prints Audit OK)
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification & package hygiene suite
python3 -W error -B verify_track36.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
