# `multiform-cubic-koszul-deg6-mm`: Multi-Form Cubic × Cubic Koszul Rigidity (`Λ³ ∧ Λ³ → Λ⁶`), Exact `N = 9 → 10` Minimal Dimension, All-`s` `6s` Galois Obstruction, Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse, & Rim Wall 42A

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track42.py`). In `Solution.lean` and `MultiformCubicKoszul/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides, zero `maxRecDepth` overrides, and zero `linter.*` overrides (`Challenge.lean` contains only the 26 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 26 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail MultiformCubicKoszul Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package exports **26 headline theorems** across three fronts plus a zero-hypothesis master capstone in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **52 audited definitions/structures/non-`Prop` projections** and **2 `Prop` structure projections**):

### 1. Front A — Sharpened Single-Form `Λ³ ∧ Λ³ → Λ⁶` Rigidity (`14`) & Exact Minimal Dimension `N = 10`
1. **Sharpened Sufficient Contraction-Rank Threshold `14` (`cubic_wedge_cubic_koszul_rigidity_14`, `cubic_mul_cubic_deg5_koszul_rigidity_14`):** Replaces the earlier `22` threshold via a double contraction $\iota_w \iota_v(\tau \wedge u) = 0$ on the codimension-$\le 2$ subspace $H_{v, w} = \ker((\iota_v \tau)(w)) \cap \ker((\iota_v u)(w))$, proving that for any finite-dimensional $\mathbb{F}_2$-space $E$ and nonzero $\tau \in \Lambda^3(E)$ with $\operatorname{rank}(\iota_v \tau) \ge 14$ for all $v \ne 0$, every $u \in \Lambda^3(E)$ with $\tau \wedge u = 0$ satisfies $u \in \{0, \tau\}$ ($\dim \ker(\tau \wedge \cdot) = 1$), and yielding the Boolean degree-6 corollary: for any $c_1, c_2 \in \mathrm{IsDegLe}\; 3$ whose $\tau_1 := \mathrm{topFormOn}\; 3\; c_1$ is nonzero with $\operatorname{rank}(\iota_v \tau_1) \ge 14$ for all $v \ne 0$, $\mathrm{IsDegLe}\; 5\;(c_1 c_2) \implies \mathrm{IsDegLe}\; 2\; c_2 \lor \mathrm{IsDegLe}\; 2\;(c_1 + c_2)$.
2. **Infinite Single-Form Galois `det₃` Family for All `m ≥ 7` (`galois_det3_koszul_rigidity_all_m_ge_7`):** Extends unconditional non-vacuous Galois `det₃` rigidity from $m \ge 11$ ($N \ge 33$) down to every $m \ge 7$ ($N = 3m \ge 21$, uniform contraction rank $2m \ge 14$).
3. **Exact Minimal Ambient Dimension `N = 10` (`exists_rigid_alt3_f2_10`, `cubic_wedge_cubic_exact_min_dim_10`):** Kernel-certifies via an explicit 119-step unit upper-triangular elimination table that the 9-term 3-form $\tau_{10} \in \Lambda^3(\mathbb{F}_2^{10})$ achieves $\dim \ker(\tau_{10} \wedge \cdot) = 1$. Combined with the universal $4 \le N \le 9$ impossibility wall ($\dim \ker \ge 2$ for every nonzero 3-form), this establishes $N = 10$ as the exact minimal rigid ambient dimension among $N \ge 4$.

### 2. Front B — Multi-Form `Λ¹ ∧ Λ³`, `Λ² ∧ Λ³`, `Λ³ ∧ Λ³` Koszul Rigidity & Universal All-`s` `6s` Galois Obstruction
4. **Zero-Cut Auxiliary Rigidity (`multiform_lin_wedge_cubic_rigidity`, `multiform_quad_wedge_cubic_rigidity`):**
   - `Λ¹ ∧ Λ³ → Λ⁴`: uniform contraction rank $\ge 2s + 2$ forces $\sum_{i=0}^{s-1} \ell_i \wedge \tau_i = 0 \implies \forall i,\; \ell_i = 0$.
   - `Λ² ∧ Λ³ → Λ⁵`: uniform contraction rank $\ge 6s + 2$ forces $\sum_{i=0}^{s-1} \omega_i \wedge \tau_i = 0 \implies \forall i,\; (\omega_i).\mathrm{bilin} = 0$, with **zero rank cap** on $\omega_i$ (proved via pigeonhole injectivity on `BadNe`).
5. **Multi-Form `Λ³ ∧ Λ³ → Λ⁶` Koszul Rigidity at `9 s² + 9 s + 2` (`multiform_cubic_wedge_cubic_koszul_rigidity`):** For every $s \ge 1$, any finite-dimensional $\mathbb{F}_2$-space $E$, and any **nonzero** $\tau : \mathrm{Fin}\; s \to \Lambda^3(E)$ ($\tau \ne 0$, excluding the 0-dimensional space where the rank bound holds vacuously while $\ker = 0$) whose every nonzero $\mathbb{F}_2$-combination has uniform contraction rank $\ge 9 s^2 + 9 s + 2$, every syzygy $\sum_{i=0}^{s-1} \tau_i \wedge u_i = 0$ in $\Lambda^6(E)$ is symmetric Koszul-trivial ($u_i = \sum_j C_{ij}\tau_j$ with $C_{ij} = C_{ji}$) and $\dim_{\mathbb{F}_2}\ker(\mathrm{multiWedgeAlt3}\; \tau) = s(s + 1)/2$.
6. **Infinite Multi-Form Witnesses & Universal All-`s` `6s` Galois Obstruction (`galois_det3_multiform_contraction_rank_exact`, `galois_det3_multiform_koszul_rigidity`, `galois_cubic_obstruction_family_all_s`, `multiform_cubic_koszul_bounds_all_s`):**
   - For all $1 \le s \le m$, `s` coordinate components of $\det_{\mathbb{F}_{2^m}}$ on $(\mathbb{F}_{2^m})^3 \cong \mathbb{F}_2^{3m}$ attain exact uniform contraction rank $2m$, witnessing non-vacuous multi-form rigidity whenever $2m \ge 9s^2 + 9s + 2$.
   - Conversely, for **every** $s \ge 1$, over $L = \mathrm{GaloisField}\; 2\; (3s)$ with subfield $K = \{x \in L : x^{2^s} = x\} \cong \mathbb{F}_{2^s}$ on $L^3 \cong \mathbb{F}_2^{9s}$, constructs an explicit $s$-tuple $(\tau, u)$ with exact uniform contraction rank $6s$ across all nonzero $(c, v)$ and a strictly non-Koszul degree-6 syzygy $\sum_i \tau_i \wedge u_i = 0$. Together these bracket the true all-$s$ threshold in $(6, 14]$ at $s = 1$ and $(6s, 9s^2 + 9s + 2]$ for $s \ge 2$.

### 3. Front C — Zero-Cut `(3, 3) → 3` & Hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` Collapse + Rim Wall 42A & Master Capstone
7. **Zero-Cut 3-Stage Boolean Cascade (`multiform_cubic_mul_cubic_deg5_collapse`, `multiform_quad_mul_cubic_deg4_collapse`, `multiform_lin_mul_cubic_deg3_collapse`, `multiform_cubic_mul_cubic_deg3_zero_cut_collapse`):** Under uniform contraction rank $\ge \mathrm{cubicKoszulRankBound}\; s$ (`14` for $s \le 1$, `9 s² + 9 s + 2` for $s \ge 2$), any `IsDegLe 3` sum $\sum_{i=0}^{s-1} c_i d_i$ of cubics collapses identically on **all of $E$** (zero subspace cuts!) to a support-preserving pure scalar combination $\sum_{i=0}^{s-1} \mathrm{coeff}_i \cdot c_i$ ($d_i = 0 \implies \mathrm{coeff}_i = 0$).
8. **Zero-Cut Pure `(3, 3)` `MM_n` & `f2MatSq` Headlines (`deg6_cubic_cubic_zero_cut_collapse_to_deg3`, `track42_deg6_cubic_cubic_mm`, `track42_deg6_cubic_cubic_matsq_quarter_nsq`):** Every `IsDeg3OrHighRankCubicCubicProgram` collapses on all of $\mathbb{F}_2^N$ with **0 extra subspace cuts** to a pure `IsDegLe 3` program $P'$ (`degQuotDim P' 2 ≤ degQuotDim P 2`) re-expressing every globally `IsDegLe 3` affine wire combination; setting $d_2(C) := \mathrm{degQuotDim}\; C.\mathrm{program}\; 2$ (with truncated natural-number subtraction $\dot{-}$, matching Lean's `ℕ` subtraction):
   - if `C.computes (f2MM n)` and `IsDeg3OrHighRankCubicCubicProgram C.program`, then $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n \,\dot{-}\, \lfloor\sqrt{d_2(C)}\rfloor}\right) \le 3150 \cdot C.\mathrm{mcSize}$;
   - if `C.computes (f2MatSq n)` and `IsDeg3OrHighRankCubicCubicProgram C.program`, then $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor \,\dot{-}\, \lfloor\sqrt{d_2(C)}\rfloor}\right) \le 3150 \cdot C.\mathrm{mcSize}$.
9. **Hybrid `(1, 3) + (2, 2)` Decoupling & Simultaneous `(2, 2) + (3, 3)` Headlines (`hybrid_lin_cubic_plus_quad_quad_decoupling`, `hybrid_deg6_cubic_and_deg4_quad_collapse`, `hybrid_deg6_cubic_and_deg4_collapse_to_deg3`, `track42_hybrid_deg6_deg4_mm`, `track42_hybrid_deg6_deg4_matsq_quarter_nsq`):** Under `IsDeg3OrHybridDeg4AndHighRankDeg6Program t₂ t₆ C.program` (at most $t_2$ unstructured `(2, 2)` gates with zero rank cap and at most $t_6$ high-contraction-rank `(3, 3)` gates), setting $d_2(C) := \mathrm{degQuotDim}\; C.\mathrm{program}\; 2$ and $B(t_2, t_6) := 3 t_2^2 + 2 t_2 t_6 + 2 t_2$ (with truncated $\mathbb{N}$-subtraction $\dot{-}$):
   - if `C.computes (f2MM n)`, then $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n \,\dot{-}\, \lfloor\sqrt{d_2(C) + B(t_2, t_6)}\rfloor}\right) \le 3150 \cdot C.\mathrm{mcSize}$;
   - if `C.computes (f2MatSq n)`, then $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor \,\dot{-}\, \lfloor\sqrt{d_2(C) + B(t_2, t_6)}\rfloor}\right) \le 3150 \cdot C.\mathrm{mcSize}$.
10. **Rim Wall 42A & Zero-Hypothesis Master Capstone (`low_contraction_rank_cubic_unbounded_kill_codim`, `track42_master_capstone`):** Constructs for every $m \ge 1$ an alternating 3-form $\tau \in \Lambda^3(\mathbb{F}_2^{3 + 3m})$ having a rank-2 contraction $\operatorname{rank}(\iota_{v_0}\tau) = 2$ that never vanishes on any subspace of codimension $< m$, disproving any universal $O(1)$-cut annihilation guarantee for cubics possessing a rank-2 contraction (even though decomposable $e_0 \wedge e_1 \wedge e_2$ vanishes on a single hyperplane). `track42_master_capstone` packages all headline conclusions across Fronts A, B, and C with zero hypotheses.

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `multiform-cubic-koszul-deg6-mm` |
|---|---|---|
| Timothy J. Hodges, Christophe Petit, & Jacob Schlather (2014), *First fall degree and Weil descent*, *Finite Fields and Their Applications* 30, Def. 2.1, Thms 3.3 & 5.1, [`doi:10.1016/j.ffa.2014.07.001`](https://doi.org/10.1016/j.ffa.2014.07.001) | Weil-descent mechanism producing nontrivial syzygies over extension fields $\mathbb{F}_{2^s}$ | Extended in `galois_cubic_obstruction_family_all_s` to the tower $K = \mathbb{F}_{2^s} \subset L = \mathbb{F}_{2^{3s}}$ on $L^3 \cong \mathbb{F}_2^{9s}$ via dual pairing and $K$-basis expansion at exact uniform contraction rank $6s$ for every $s \ge 1$ |
| Clément de Seguins Pazzis (2014), *On the minimal rank in non-reflexive operator spaces over finite fields*, [`arXiv:1406.3367`](https://arxiv.org/abs/1406.3367), Theorem 1.4 | Algebraic reflexivity of operator spaces over finite fields | Contextual background for embedded all-$(s, k)$ symplectic rigidity in `AllSKDichotomy.lean` |
| Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev (2018), *On ideals generated by two generic quadratic forms in the exterior algebra*, [`arXiv:1803.08918`](https://arxiv.org/abs/1803.08918) | Syzygies of generic skew-symmetric pencils over $\mathbb{C}$ | Distinct from our deterministic contraction-rank theorems over $\mathbb{F}_2$; no unverified global priority claim is made |
| Claude Carlet (2021), *Boolean Functions for Cryptography and Coding Theory*, Cambridge University Press, [`doi:10.1017/9781108606806`](https://doi.org/10.1017/9781108606806) | Boolean ANF, discrete derivatives, and Reed–Muller codes | Underlies `RM3Core.lean`, `ConstDegDCollapse.lean`, and the 3-stage Boolean cascade in `Deg6MMCollapse.lean` |
| Yuki Obuchi (`ObuchiYuki/quadratic-mc-gap`) & Yu Yoshimuta (`my-name-is-yu/math`) | `RM(3)` four-fiber quarter-weight flattening and degree-quotient invariant | Embedded in `RM3Core.lean` as the degree-3 backend |
| Avi Wigderson & Jeroen Zuiddam (2025 survey, [Theorem 11.12, p. 110](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=110)); Josh Alman & Baitian Li (CCC 2026, [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)); Volker Strassen (1987, [`doi:10.1515/crll.1987.375-376.406`](https://doi.org/10.1515/crll.1987.375-376.406)); Claus-Peter Schnorr (1989, [`doi:10.1007/3-540-51083-4_47`](https://doi.org/10.1007/3-540-51083-4_47)) | Matrix compression, bilinear tensor rank, and multiplicative-complexity circuit model | Embedded in `MMBase.lean` and `CoupledDiagonalBase.lean` |

### Honest Scope & Explicit Boundaries

1. **Sufficient vs. Tight Contraction-Rank Thresholds & Open Gaps `(6, 14]` and `(6s, 9s² + 9s + 2]`:**
   - The single-form threshold `14` (`cubic_wedge_cubic_koszul_rigidity_14`, sharpened from `22`) and the multi-form threshold `9 s² + 9 s + 2` (`multiform_cubic_wedge_cubic_koszul_rigidity`) are **sufficient**, not proved tight. At $s = 1$, $m = 3$ (rank $6$) fails ($\dim \ker = 28$), $m = 4$ (rank $8$) is empirically rigid ($\dim \ker = 1$), and Lean proves rigidity unconditionally for rank $\ge 14$ ($m \ge 7$), leaving the open gap $(6, 14]$. For general $s \ge 2$, the universal Galois obstruction achieves exact uniform rank $6s$ while the proved sufficient bound is $9 s^2 + 9 s + 2$, leaving the open gap $(6s, 9s^2 + 9s + 2]$.
   - `multiform_cubic_wedge_cubic_koszul_rigidity` explicitly requires **`τ ≠ 0`** (excluding the trivial 0-dimensional space where the universal rank hypothesis holds vacuously while $\ker = 0 \ne s(s + 1)/2$).
   - The exact minimal rigid dimension $N = 10$ holds among ambient dimensions $N \ge 4$ (at $N = 3$, $\dim \Lambda^3(\mathbb{F}_2^3) = 1$ trivially, and $\Lambda^3 = 0$ for $N \le 2$).
2. **High-Contraction-Rank Hypothesis on `(3, 3)` Gates & Rim Wall 42A (Front C):**
   - Both `IsDeg3OrHighRankCubicCubicProgram` and `IsDeg3OrHybridDeg4AndHighRankDeg6Program` quantify over **existential** earlier-wire factorizations for non-good gates (`¬ IsGoodDeg3Gate P g`) whose chosen left cubic operands satisfy uniform contraction rank across **every nonzero linear combination** (`cubicKoszulRankBound |G|` resp. `hybridCubicRankBound t₂ t₆`), whereas the `(2, 2)` gates in $G_2$ have zero rank cap. Rebuilt programs zero out non-good high-degree gates (`degQuotDim P' 2 ≤ degQuotDim P 2`, resp. `degQuotDimOn P' 2 W₂ ≤ degQuotDim P 2`) while re-expressing every globally `IsDegLe 3` affine wire combination.
   - Rim Wall 42A (`low_contraction_rank_cubic_unbounded_kill_codim`) disproves any **universal** $O(1)$-cut annihilation guarantee for cubics possessing a rank-2 contraction (while acknowledging that individual decomposable cubics such as $e_0 \wedge e_1 \wedge e_2$ vanish on a single hyperplane). Extending `MM_n` lower bounds to completely unstructured `(3, 3)` gates remains open.
3. **Characteristic-2 Specificity & Finite-Size Positivity:**
   - All results are over $\mathbb{F}_2 = \mathrm{ZMod}\; 2$ ($c^2 = c$, $\omega \wedge \omega = 0$). All four `MM_n` / `f2MatSq` extraction bounds require their explicit computation hypotheses (`C.computes (f2MM n)` resp. `C.computes (f2MatSq n)`) and are 100% unconditional in Lean; finite-size positivity requires the total cut budget to be $< n^2$ (for `f2MM n`) or $< \lfloor n/2 \rfloor^2$ (for `f2MatSq n`), and asymptotic lower bounds require an external super-linear bound on `f2MMTensorRank`.

For the complete mathematical exposition and 26-theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout & Complete Per-File `set_option` Inventory

Every `.lean` file in this package is strictly `< 2,725` lines (`21,210` total Lean lines across `20` files). The umbrella [`MultiformCubicKoszul.lean`](./MultiformCubicKoszul.lean) (`18` L) contains **zero** `set_option` directives; every other `.lean` file (`19` files) contains **strictly** `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (**zero** `maxRecDepth`, **zero** `maxHeartbeats`, **zero** `linter.*` anywhere in the package).

| File | Lines | `set_option` Directives | Role |
|---|---:|---|---|
| [`Audit.lean`](./Audit.lean) | 185 | `autoImplicit false`, `relaxedAutoImplicit false` | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, constructor, projection, and foundation audit matching `comparator.json` 1-to-1 |
| [`Challenge.lean`](./Challenge.lean) | 1,086 | `autoImplicit false`, `relaxedAutoImplicit false` | Standalone pure-Mathlib4 statement interface (52 audited definitions/projections + 2 `Prop` projections, zero `sorry` in definitions, 26 `sorry`-stubbed headline theorems, zero proof-witness leaks) |
| [`MultiformCubicKoszul.lean`](./MultiformCubicKoszul.lean) | 18 | *(none)* | Pure library umbrella re-exporting all 16 submodules |
| [`MultiformCubicKoszul/AdaptedExtSplit.lean`](./MultiformCubicKoszul/AdaptedExtSplit.lean) | 1,692 | `autoImplicit false`, `relaxedAutoImplicit false` | Regular vector abundance, adapted `E = 𝔽₂·e ⊕ F ⊕ H₀` splitting, `coeffA`/`coeffB` projections, `mapExt`, and `pushMin` normalization |
| [`MultiformCubicKoszul/AllSKDichotomy.lean`](./MultiformCubicKoszul/AllSKDichotomy.lean) | 1,449 | `autoImplicit false`, `relaxedAutoImplicit false` | Embedded all-`(s, k)` exterior symplectic Koszul rigidity (`2ks + 2` vs `2ks`) backend |
| [`MultiformCubicKoszul/ConstDegDCollapse.lean`](./MultiformCubicKoszul/ConstDegDCollapse.lean) | 1,071 | `autoImplicit false`, `relaxedAutoImplicit false` | Exact `(p, q)` Boolean derivative product law, ANF realization, `linear_quad_sum_unique`, and downward `(2, k)` Koszul collapse |
| [`MultiformCubicKoszul/CoupledDiagonalBase.lean`](./MultiformCubicKoszul/CoupledDiagonalBase.lean) | 1,006 | `autoImplicit false`, `relaxedAutoImplicit false` | Off-diagonal (`5/4 n²`) diagonal compression and `f2MatSq` foundation |
| [`MultiformCubicKoszul/CubicWedgeCubicBase.lean`](./MultiformCubicKoszul/CubicWedgeCubicBase.lean) | 832 | `autoImplicit false`, `relaxedAutoImplicit false` | `(3, 3)` Boolean derivative bridge, universal `4 ≤ N ≤ 9` wall, and exact `2m` single-form Galois `det₃` contraction-rank engine |
| [`MultiformCubicKoszul/Defs.lean`](./MultiformCubicKoszul/Defs.lean) | 705 | `autoImplicit false`, `relaxedAutoImplicit false` | All 52 shared definitions/structures/non-`Prop` projections + 2 `Prop` projections matching `Challenge.lean` identically |
| [`MultiformCubicKoszul/Deg6MMCollapse.lean`](./MultiformCubicKoszul/Deg6MMCollapse.lean) | 1,910 | `autoImplicit false`, `relaxedAutoImplicit false` | Front C: zero-cut 3-stage `(3, 3) → 3` Boolean cascade, hybrid `(1, 3) + (2, 2)` decoupling, pure `(3, 3)` and hybrid `(2, 2) + (3, 3)` `MM_n` / `f2MatSq` headlines, and Rim Wall 42A |
| [`MultiformCubicKoszul/ExtAlg.lean`](./MultiformCubicKoszul/ExtAlg.lean) | 773 | `autoImplicit false`, `relaxedAutoImplicit false` | Internal coordinate exterior algebra `ExtAlg N`, `wedgeAlt` bilinearity/functoriality, and graded isomorphism `toExtAlg_wedgeAlt` / `finrank_altFormOn` |
| [`MultiformCubicKoszul/GaloisCubicObstruction.lean`](./MultiformCubicKoszul/GaloisCubicObstruction.lean) | 739 | `autoImplicit false`, `relaxedAutoImplicit false` | Front B (Part III): infinite multi-form Galois `det₃` rigidity family, universal all-`s` `6s` Galois obstruction on `(𝔽_{2^{3s}})³ ≅ 𝔽₂^{9s}`, and unified bounds summary |
| [`MultiformCubicKoszul/MMBase.lean`](./MultiformCubicKoszul/MMBase.lean) | 1,722 | `autoImplicit false`, `relaxedAutoImplicit false` | Linear-algebra, Boolean-circuit, matrix-flattening, and polarized `MM_n` extraction foundation |
| [`MultiformCubicKoszul/MasterCapstone.lean`](./MultiformCubicKoszul/MasterCapstone.lean) | 100 | `autoImplicit false`, `relaxedAutoImplicit false` | Zero-hypothesis `track42_master_capstone` bundling Fronts A, B, and C |
| [`MultiformCubicKoszul/MultiFormHyperplane.lean`](./MultiformCubicKoszul/MultiFormHyperplane.lean) | 1,401 | `autoImplicit false`, `relaxedAutoImplicit false` | Front B (Part I): exterior hyperplane lemmas, zero-cut `Λ¹ ∧ Λ³ → Λ⁴` (`2s + 2`), zero-cut `Λ² ∧ Λ³ → Λ⁵` (`6s + 2`, pigeonhole), and hyperplane-collapse steps |
| [`MultiformCubicKoszul/MultiFormRigidity.lean`](./MultiformCubicKoszul/MultiFormRigidity.lean) | 1,393 | `autoImplicit false`, `relaxedAutoImplicit false` | Front B (Part II): multi-form peeling budget `B(s, p)`, hyperplane-drop contradiction, global constancy, degree-3 symmetry forcing, and `9 s² + 9 s + 2` rigidity (`dim ker = s(s + 1)/2`) |
| [`MultiformCubicKoszul/RM3Core.lean`](./MultiformCubicKoszul/RM3Core.lean) | 2,724 | `autoImplicit false`, `relaxedAutoImplicit false` | Self-contained `RM(3, N)` quarter-weight dichotomy, non-erasure 1-cut peeling, and isotropic subspace existence |
| [`MultiformCubicKoszul/SingleForm14.lean`](./MultiformCubicKoszul/SingleForm14.lean) | 1,139 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A: double-contraction rank-`14` single-form rigidity, `m ≥ 7` Galois `det₃` family, kernel-certified 9-term `τ₁₀ ∈ Λ³(𝔽₂^{10})`, and exact `N = 9 → 10` minimal dimension |
| [`MultiformCubicKoszul/SympPeelingBase.lean`](./MultiformCubicKoszul/SympPeelingBase.lean) | 892 | `autoImplicit false`, `relaxedAutoImplicit false` | Symplectic restriction, iterative alternating-span peeling, chronological basis, `mkMCProgram`, and `MM_n`/`f2MatSq` output bridges |
| [`Solution.lean`](./Solution.lean) | 373 | `autoImplicit false`, `relaxedAutoImplicit false` | Comparator solution root exporting complete kernel-checked proofs of all 26 headline theorems with zero `sorry` |

Additional files: [`verify_track42.py`](./verify_track42.py) (independent mathematical verification across Fronts A, B, and C + Check D.1 strict raw-substring package hygiene & 1-to-1 metadata/table parity suite), [`comparator.json`](./comparator.json) (`enable_nanoda: true`, 52 `definition_names`, 26 `theorem_names`), [`formalization.yaml`](./formalization.yaml) (Palomar v0.4 metadata), [`PROOF.md`](./PROOF.md), [`lakefile.toml`](./lakefile.toml), [`lean-toolchain`](./lean-toolchain), [`lake-manifest.json`](./lake-manifest.json), and [`LICENSE`](./LICENSE).

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (only the 26 intentional sorry stubs on the headline theorems)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build MultiformCubicKoszul, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail MultiformCubicKoszul Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors (prints Audit OK)
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification & package hygiene suite
python3 -W error -B verify_track42.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
