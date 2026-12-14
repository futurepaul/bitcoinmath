# `universal-exterior-koszul-all-k-s`: Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity (`2ks + 2` vs `2ks`), Constant-Degree-`D` Unstructured `(2, d - 2)` `MM_n` / `f2MatSq` Collapse, & Cubic × Cubic `Λ³ ∧ Λ³ → Λ⁶` Rigidity

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track39.py`). In `Solution.lean` and `UniversalKoszul/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `maxHeartbeats` overrides, zero `maxRecDepth` overrides, and zero `linter.*` overrides (`Challenge.lean` contains only the 21 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 21 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail UniversalKoszul Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature is credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package exports **21 headline theorems** across three fronts in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **71 audited definitions/structures/non-`Prop` projections/instances** and **2 `Prop` structure projections**):

### 1. Front A — Universal All-`(s, k)` Exterior Symplectic Koszul Rigidity Dichotomy (`2ks + 2` vs `2ks`)
1. **Coordinate Exterior Algebra & Coordinate-Free Bridge (`toExtAlg_wedgeAlt`):** Equips `ExtAlg N` with `CommRing (ExtAlg N)`, `Module (ZMod 2) (ExtAlg N)`, and scalar-multiplication compatibility lemmas (`smul_mul_assoc'`, `mul_smul_comm'`), and establishes the exact graded algebra isomorphism $\mathrm{toExtAlg}(\alpha \wedge \beta) = \mathrm{toExtAlg}(\alpha) \cdot \mathrm{toExtAlg}(\beta)$ between coordinate-free `wedgeAlt` on $\mathbb{F}_2^N$ and multiplication in `ExtAlg N`.
2. **Master `q`-Fold Inductive Theorem `Star(q, m)` (`exterior_qfold_koszul_rigidity_ext_fin`):** For every $s, q, m \in \mathbb{N}$ with $q \ge 1$ and $\min_{c \ne 0} \operatorname{rank}(\sum c_i \omega_i) \ge 2(q + m - 1)s + 2$, every homogeneous degree-$m$ $q$-fold syzygy $\sum_{|I| = q} C_I \prod_{i \in I} \omega_i = 0$ in `ExtAlg N` lies in `trivQFoldSubmodule q m ω`.
3. **Universal All-`(s, k)` Positive Koszul Rigidity (`exterior_kform_koszul_rigidity_all_s_k`):** On any finite-dimensional $\mathbb{F}_2$-space $E$, for every $s \ge 1$ and every $k \ge 1$, if $\min_{c \ne 0} \operatorname{rank}(\sum c_i \omega_i) \ge 2ks + 2$ and $\sum_{i=0}^{s-1} \omega_i \wedge \tau_i = 0$ in $\Lambda^{k+2}(E)$, then $k = 1 \Rightarrow \forall i, \tau_i = 0$ and for $k \ge 2$ there exist symmetric $(k - 2)$-forms $A_{ij} = A_{ji} \in \Lambda^{k-2}(E)$ with $\tau_i = \sum_j A_{ij} \wedge \omega_j$.
4. **Exact `s = 1` Symplectic Koszul Complex & Alternating Kernel Dimension (`finrank_ker_wedgeLeftAlt2_add_two`, `finrank_ker_wedgeLeftAlt2_eq_alt_sum`):** Whenever $\operatorname{rank}(\omega) \ge 2k + 2$,
   $$\dim_{\mathbb{F}_2}\ker\!\left(\omega \wedge \cdot : \Lambda^k(E) \to \Lambda^{k+2}(E)\right) \;=\; \sum_{j=1}^{\lfloor k / 2 \rfloor} (-1)^{j - 1}\binom{\dim E}{k - 2j}.$$
5. **Universal Pointwise-Sharp Galois Obstruction Family & Exact Dichotomy (`galois_kform_obstruction_family_all_s_k`, `exterior_kform_koszul_exact_dichotomy_all_s_k`):** For **every** $s \ge 1$ and **every** $k \ge 1$, constructs explicit $\omega_i = b.\mathrm{coord}\; i \circ \Omega$ paired with the dual $k$-forms $\tau_i = \lambda(b_i \cdot T)$ ($\lambda = b.\mathrm{coord}\; 0$) on $(\mathrm{GaloisField}\; 2\; s)^{2k} \cong \mathbb{F}_2^{2ks}$, where every nonzero $\mathbb{F}_2$-combination has exact rank $2ks$ and $\sum_i \omega_i \wedge \tau_i = 0$ is strictly non-Koszul, establishing the exact pointwise-sharp transition between $2ks$ and $2ks + 2$.

### 2. Front B — All-Degree Boolean Bridge & Constant-Degree-`D` Unstructured `(2, d - 2)` `MM_n` / `f2MatSq` Collapse
6. **Exact All-Degree `(p, q)` Boolean Derivative Product Law & Surjective ANF Realization (`f2DerivIter_mul_eq_wedgeAlt`, `exists_isDegLe_with_topFormOn`):** For every $p, q \in \mathbb{N}$ and $f \in \mathrm{IsDegLe}\; p$, $g \in \mathrm{IsDegLe}\; q$, $\Delta_{\mathrm{dirs}}(f \cdot g)(x) = (\mathrm{topFormOn}\; p\; f \wedge \mathrm{topFormOn}\; q\; g)(\mathrm{dirs})$; conversely, every alternating $m$-form on finite-dimensional $E$ is realized as $\mathrm{topFormOn}\; m\; f$ for some $f \in \mathrm{IsDegLe}\; m$.
7. **Uniqueness & Zero-Cut Downward All-Degree Koszul Collapse (`linear_quad_sum_unique`, `downward_koszul_collapse_to_deg3`):** Under $\min\text{-}\operatorname{rank}(\omega) \ge 2(D - 2)s + 2$, any degree-$\le 3$ sum $\sum_i q_i P_i$ ($q_i \in \mathrm{IsDegLe}\; 2$, $P_i \in \mathrm{IsDegLe}\; k$, $k \le D - 2$) collapses identically with zero additional subspace cuts to $\sum_i (L_i + d_i) q_i$ (with uniqueness of $(L_i, d_i)$ established by `linear_quad_sum_unique`).
8. **Constant-Degree-`D` Unstructured `(2, d - 2)` Collapse & Headlines (`unstructured_const_deg_D_collapse_to_deg3`, `track39_const_deg_D_unstructured_mm`, `track39_const_deg_D_unstructured_matsq_quarter_nsq`):** For any $D \ge 4$, `IsDeg3OrUnstructured2DProgram D C.program`, and `nonDeg3GateCount C.program ≤ t`, setting $B(D, t) := (D - 2)\lfloor t(t+1)/2 \rfloor + 2 t^2 + t$:
   - if `C.computes (f2MM n)`, then $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor\sqrt{d_2(C) + B(D, t)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}$;
   - if `C.computes (f2MatSq n)`, then $R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n / 2 \rfloor - \lfloor\sqrt{d_2(C) + B(D, t)}\rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}$.

### 3. Front C — Cubic × Cubic Degree-6 Rigidity (`Λ³ ∧ Λ³ → Λ⁶`)
9. **Exact `(3, 3)` Boolean Bridge, Universal `4 ≤ N ≤ 9` Impossibility Wall, & `AG(2, 3)` Cartan Subspace (`f2DerivIter_six_cubic_mul_cubic`, `cubic_wedge_cubic_wall_4_to_9`, `ag23_cartan_isotropic_4dim_f2_9`):** Establishes $\Delta_{\mathrm{dirs}}(c_1 c_2) = \tau_1 \wedge \tau_2$, proves $\dim \ker(\tau \wedge \cdot) \ge 2$ for every nonzero $\tau \in \Lambda^3(\mathbb{F}_2^N)$ across $4 \le N \le 9$, and constructs an explicit 4-dimensional pairwise wedge-isotropic subspace of $\Lambda^3(\mathbb{F}_2^9)$ from the 4 parallel classes of $\mathrm{AG}(2, 3)$.
10. **Universal Contraction-Rank `≥ 22` Rigidity & Infinite Galois `coord_0(det)` Family (`cubic_wedge_cubic_koszul_rigidity`, `cubic_mul_cubic_deg5_koszul_rigidity`, `galois_det3_contraction_rank_exact`, `galois_det3_koszul_rigidity_all_m_ge_11`):** Proves that if $\tau \in \Lambda^3(E)$ is nonzero with $\operatorname{rank}(\iota_v \tau) \ge 22$ for every nonzero $v \in E$, then $\tau \wedge u = 0 \implies u \in \{0, \tau\}$ ($\dim \ker = 1$), yielding the Boolean degree-6 corollary $\mathrm{IsDegLe}\; 5\;(c_1 c_2) \implies \mathrm{IsDegLe}\; 2\; c_2 \lor \mathrm{IsDegLe}\; 2\;(c_1 + c_2)$. Instantiated unconditionally for all $m \ge 11$ ($N = 3m \ge 33$) by $\tau_m = \lambda \circ \det_{\mathbb{F}_{2^m}}$ on $(\mathrm{GaloisField}\; 2\; m)^3$ via the coordinate-0 projection $\lambda = b.\mathrm{coord}\; 0$, which attains exact uniform contraction rank $2m$ for every $m \ge 1$.

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `universal-exterior-koszul-all-k-s` |
|---|---|---|
| Timothy Hodges, Christophe Petit, & Jacob Schlather (2014), *First Fall Degree and Weil Descent*, *Finite Fields and Their Applications* 30, Def. 2.1, Thms 3.3 & 5.1 | Weil-descent mechanism producing nontrivial syzygies over extension fields $\mathbb{F}_{2^s}$ | Lifted in `galois_kform_obstruction_family_all_s_k` to $(\mathrm{GaloisField}\; 2\; s)^{2k}$ using the dual pairing $\tau_i = \lambda(b_i \cdot T)$ ($\lambda = b.\mathrm{coord}\; 0$) at exact `min_rank = 2ks` for every $s \ge 1, k \ge 1$ |
| Clément de Seguins Pazzis (2014), *On the minimal rank in non-reflexive operator spaces over finite fields*, [`arXiv:1406.3367`](https://arxiv.org/abs/1406.3367), Theorem 1.4 | Algebraic reflexivity of operator spaces over finite fields | Contextual background; Front A resolves all $(s, q, m)$ deterministically via adapted symplectic splitting and strong induction on $D = q + m$ in `ExtAlg N` |
| Verónica Crispin Quiñonez, Samuel Lundqvist, & Gleb Nenashev (2018), *On ideals generated by two generic quadratic forms in the exterior algebra*, [`arXiv:1803.08918`](https://arxiv.org/abs/1803.08918) | Syzygies of generic skew-symmetric pencils over $\mathbb{C}$ | Distinct from our deterministic minimum-rank theorems over $\mathbb{F}_2$; no unverified global priority claim is made |
| Claude Carlet, *Boolean Functions for Cryptography and Coding Theory* (Cambridge University Press) | Boolean ANF, discrete derivatives, and Reed–Muller codes | Underlies `RM3Core.lean` and `ConstDegDCollapse.lean` |
| Yuki Obuchi (`ObuchiYuki/quadratic-mc-gap`) & Yu Yoshimuta (`my-name-is-yu/math`) | `RM(3)` four-fiber quarter-weight flattening and degree-quotient invariant | Embedded in `RM3Core.lean` as the degree-3 backend |
| Avi Wigderson & Jeroen Zuiddam (2025 survey, [Theorem 11.12, p. 110](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=110)); Josh Alman & Baitian Li (CCC 2026, [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)); Volker Strassen (1987); Claus-Peter Schnorr (1989) | Matrix compression, bilinear tensor rank, and multiplicative-complexity circuit model | Embedded in `MMBase.lean` and `CoupledDiagonalBase.lean` |

### Honest Scope & Explicit Boundaries

1. **`ExtAlg N` Algebraic Structure:** `ExtAlg N` is equipped with `CommRing (ExtAlg N)`, `Module (ZMod 2) (ExtAlg N)`, and scalar-multiplication compatibility lemmas (`ExtAlg.smul_mul_assoc'`, `ExtAlg.mul_smul_comm'`), rather than a Mathlib `Algebra (ZMod 2)` instance.
2. **Characteristic-2 Specificity & Exact Kernel Dimension Scope (Front A):** All Front A theorems are over $\mathbb{F}_2 = \mathrm{ZMod}\; 2$, where $\omega_i \wedge \omega_i = 0$ makes $(\Lambda^*(E), \omega \wedge \cdot)$ a cochain complex and Koszul certificates are symmetric ($A_{ij} = A_{ji}$). Exact alternating kernel dimension is formalized in Lean for $s = 1$ (all $k \ge 0$); a closed-form Hilbert series for general $s \ge 2, k \ge 4$ is not formalized. The Galois obstruction family relies on the **dual pairing** $\tau_i = \lambda(b_i \cdot T)$ ($\lambda = b.\mathrm{coord}\; 0$); naive same-basis coordinates $b.\mathrm{coord}\; i \circ T$ fail the syzygy identity already at $s = 3, k = 1$.
3. **Existential `IsGoodDeg3Gate` / `IsDeg3OrUnstructured2DProgram` Semantics & Cancellation (Front B):** Every gate $g$ satisfies either `IsGoodDeg3Gate P g` (there exist earlier-wire affine combinations $L_1, L_2$ multiplying to wire $N + g$ with output, $L_1$, and $L_2$ all in `IsDegLe 3`) or an earlier-wire $(2, D - 2)$ product with zero rank cap on either operand. Either branch is allowed regardless of output degree: a degree-$\le 3$ output can arise from a $\ge 4$-degree factor whose top-degree terms cancel — e.g., over $\mathbb{F}_2$ with $D = 6$ and earlier wires $ab, cd, abcd$, the degree-3 product $(1 + a + ab)(a + cd + abcd) = ab + cd + acd$ qualifies via the $(2, D - 2)$ branch. Because `IsGoodDeg3Gate` is existential over earlier wires, `nonDeg3GateCount P` counts a gate toward $t$ if and only if no alternative earlier-wire degree-$\le 3$ factorization exists. Extraction uses `degQuotDim C.program 2` (not `d_mix`); finite-size positivity requires $d_2(C) + B(D, t) < n^2$ for `f2MM n` and $< \lfloor n / 2 \rfloor^2$ for `f2MatSq n`. All Lean theorems are 100% unconditional; asymptotic lower bounds require an external super-linear bound on `f2MMTensorRank`.
4. **Front C Contraction-Rank Gap, `N = 3` Boundary, & `coord_0(det)` Precision:** At $N = 3$, $\dim \Lambda^3(\mathbb{F}_2^3) = 1$, so $\ker(\tau \wedge \cdot) = \Lambda^3$ has dimension $1$ trivially (and $\Lambda^3 = 0$ for $N \le 2$); the impossibility wall $\dim \ker \ge 2$ holds precisely on $4 \le N \le 9$. The infinite Galois family `galois_det3_contraction_rank_exact` uses the nonzero $\mathbb{F}_2$-linear coordinate-0 projection $\lambda = b.\mathrm{coord}\; 0$ composed with $\det_{\mathbb{F}_{2^m}}$ (valid for any nonzero $\mathbb{F}_2$-linear functional, not specifically the canonical field trace). The contraction-rank threshold $22$ in `cubic_wedge_cubic_koszul_rigidity` is sufficient, not proved tight: empirically (`verify_track39.py` Check C.2), `coord_0(det)` already attains $\dim \ker = 1$ at $m = 4$ ($N = 12$, uniform contraction rank $8$ exhaustively verified across all $4{,}095$ nonzero vectors), and an explicit 9-term 3-form attains $\dim \ker = 1$ at $N = 10$. Closing the $[8, 22]$ gap, generalizing to $s \ge 2$ cubic pairs, and establishing a $(3, 3)$ circuit-collapse theorem remain open.

For the complete mathematical exposition and 21-theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout & Complete Per-File `set_option` Inventory

Every `.lean` file in this package is strictly `< 2,725` lines (`14,416` total Lean lines across `14` files). The umbrella [`UniversalKoszul.lean`](./UniversalKoszul.lean) (`12` L) contains **zero** `set_option` directives; every other `.lean` file (`13` files) contains **strictly** `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` (**zero** `maxRecDepth`, **zero** `maxHeartbeats`, **zero** `linter.*` anywhere in the package).

| File | Lines | `set_option` Directives | Role |
|---|---:|---|---|
| [`Challenge.lean`](./Challenge.lean) | 1,154 | `autoImplicit false`, `relaxedAutoImplicit false` | Standalone pure-Mathlib4 statement interface (71 audited definitions/projections/instances + 2 `Prop` projections, zero `sorry` in definitions, 21 `sorry`-stubbed headline theorems, zero proof-witness leaks) |
| [`Solution.lean`](./Solution.lean) | 274 | `autoImplicit false`, `relaxedAutoImplicit false` | Comparator solution root exporting complete kernel-checked proofs of all 21 headline theorems with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | 195 | `autoImplicit false`, `relaxedAutoImplicit false` | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, constructor, projection, instance, and foundation audit matching `comparator.json` 1-to-1 |
| [`UniversalKoszul.lean`](./UniversalKoszul.lean) | 12 | *(none)* | Pure library umbrella re-exporting all 10 submodules |
| [`UniversalKoszul/Defs.lean`](./UniversalKoszul/Defs.lean) | 899 | `autoImplicit false`, `relaxedAutoImplicit false` | All 71 shared definitions/structures/projections/instances matching `Challenge.lean` identically |
| [`UniversalKoszul/MMBase.lean`](./UniversalKoszul/MMBase.lean) | 1,648 | `autoImplicit false`, `relaxedAutoImplicit false` | Linear-algebra, Boolean-circuit, and pointwise-sharp polarized `MM_n` extraction foundation |
| [`UniversalKoszul/RM3Core.lean`](./UniversalKoszul/RM3Core.lean) | 2,724 | `autoImplicit false`, `relaxedAutoImplicit false` | Self-contained `RM(3, N)` quarter-weight dichotomy, non-erasure 1-cut peeling, and isotropic subspace existence |
| [`UniversalKoszul/CoupledDiagonalBase.lean`](./UniversalKoszul/CoupledDiagonalBase.lean) | 1,006 | `autoImplicit false`, `relaxedAutoImplicit false` | Off-diagonal (`5/4 n²`) diagonal compression and `f2MatSq` foundation |
| [`UniversalKoszul/SympPeelingBase.lean`](./UniversalKoszul/SympPeelingBase.lean) | 892 | `autoImplicit false`, `relaxedAutoImplicit false` | Symplectic restriction, iterative alternating-span peeling, chronological basis, `mkMCProgram`, and `MM_n`/`f2MatSq` output bridges |
| [`UniversalKoszul/ExtAlg.lean`](./UniversalKoszul/ExtAlg.lean) | 583 | `autoImplicit false`, `relaxedAutoImplicit false` | `ExtAlg N` lemmas, `wedgeAlt` bilinearity/functoriality, and exact graded isomorphism `toExtAlg_wedgeAlt` / `finrank_altFormOn` |
| [`UniversalKoszul/AdaptedExtSplit.lean`](./UniversalKoszul/AdaptedExtSplit.lean) | 1,692 | `autoImplicit false`, `relaxedAutoImplicit false` | Regular vector abundance, adapted `E = 𝔽₂·e ⊕ F ⊕ H₀` splitting, `coeffA`/`coeffB` projections, `mapExt`, and `pushMin` normalization |
| [`UniversalKoszul/AllSKDichotomy.lean`](./UniversalKoszul/AllSKDichotomy.lean) | 1,449 | `autoImplicit false`, `relaxedAutoImplicit false` | Front A: master `Star(q, m)`, universal all-`(s, k)` rigidity (`2ks + 2`), exact `s = 1` alternating kernel sum, universal Galois family (`2ks`), and exact dichotomy |
| [`UniversalKoszul/ConstDegDCollapse.lean`](./UniversalKoszul/ConstDegDCollapse.lean) | 1,056 | `autoImplicit false`, `relaxedAutoImplicit false` | Front B: exact `(p, q)` Boolean derivative product law, ANF realization, `linear_quad_sum_unique`, downward Koszul collapse, and constant-degree-`D` `MM_n`/`f2MatSq` collapse |
| [`UniversalKoszul/CubicWedgeCubic.lean`](./UniversalKoszul/CubicWedgeCubic.lean) | 832 | `autoImplicit false`, `relaxedAutoImplicit false` | Front C: `(3, 3)` Boolean bridge, universal `4 ≤ N ≤ 9` wall, 4-dim `AG(2, 3)` Cartan subspace, contraction-rank `≥ 22` rigidity, and infinite Galois `coord_0(det)` family |

Additional files: [`verify_track39.py`](./verify_track39.py) (independent 8-check mathematical verification + strict raw-substring package hygiene & metadata parity suite), [`comparator.json`](./comparator.json) (`enable_nanoda: true`, 71 `definition_names`, 21 `theorem_names`), [`formalization.yaml`](./formalization.yaml) (Palomar v0.4 metadata), [`PROOF.md`](./PROOF.md), [`lakefile.toml`](./lakefile.toml), [`lean-toolchain`](./lean-toolchain), [`lake-manifest.json`](./lake-manifest.json), and [`LICENSE`](./LICENSE).

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (only the 21 intentional sorry stubs on the headline theorems)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build UniversalKoszul, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail UniversalKoszul Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors (prints Audit OK)
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification & package hygiene suite
python3 -W error -B verify_track39.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
