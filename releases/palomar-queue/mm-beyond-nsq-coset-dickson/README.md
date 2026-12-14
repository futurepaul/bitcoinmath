# `mm-beyond-nsq-coset-dickson`: Beyond the `n²` Matrix-Multiplication Frontier via Coset Dickson (`d_mix`), Off-Diagonal (`5/4 n²`) & Block-Orthogonal (`7/6 n²`) Diagonal Compression (`f2MatSq`), Tight Radical-Free Degree-4 Peeling (`d₂ + (r - 1) d₃`), & Five Sealed Rim Walls (`30A`–`30E`)

> **Lean Toolchain:** `leanprover/lean4:v4.36.0` · **Mathlib4:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
> **Verification Standard:** Self-contained, pure-Mathlib4 Lean 4 (`module`) package (`Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, `formalization.yaml`, plus independent verifier `verify_track30.py`). In `Solution.lean`, `MMBeyondNSq.lean`, and `MMBeyondNSq/`, there are zero `sorry`, zero custom `axiom`, zero `native_decide`, and zero `maxHeartbeats` overrides (`Challenge.lean` contains only the 31 intentional `sorry` statement stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions). All 31 headline theorems in `Solution.lean` depend strictly on `[propext, Classical.choice, Quot.sound]` and pass `lake build Challenge`, `lake build --wfail MMBeyondNSq Solution Audit`, and `lake env lean -DwarningAsError=true Audit.lean`.
> **Author & Methodology Disclosure:** Authored by Paul Miller with AI assistance and mechanically verified in the Lean 4.36.0 kernel (`Audit.lean`). Prior literature and foundational components are credited explicitly below. Prior to external peer review, results are stated as *proved and verified here* rather than claimed as peer-reviewed priority results.

---

## Abstract

This standalone pure-Mathlib4 Lean 4 package pushes the binary matrix-multiplication (`MM_n`) multiplicative-complexity frontier past the `cubicSpanDim = n²` and `h = n²` codimension ceilings across **three simultaneous fronts**, while sealing every structural boundary with an exact, machine-checked rim wall (`30A`–`30E`).

The package exports **31 headline theorems** in [`Solution.lean`](./Solution.lean) against [`Challenge.lean`](./Challenge.lean) (together with **5 public supporting bridge theorems**, the explicit separation witness `pureBSeparationCircuit`, affine-shift helpers `shiftProgram`/`shiftProgram_polarForm_eq`, and **10 embedded foundational `RM(3)` / `MM_n` theorems** in `MMBeyondNSq.Proofs`) across five sections:

### 1. Front A — Coset Dickson Cross-Polar Rank Theorem, One-Sided Arbitrary-Degree Preprocessing, `d_mix`, & Explicit `≥ n²` Separation
1. **Coset Dickson Cross-Polar Rank Theorem (`coset_dickson_cross_polar_rank_le_two`, `coset_dickson_coupled_B`, `coset_dickson_coupled_A`):**
   On any direct product $E_1 \times E_2$ of finite-dimensional $\mathbb{F}_2$-spaces — and therefore on **any** subspace $V \le \operatorname{Mat}_n(\mathbb{F}_2)^2$ under **any** coupled rank-nullity split $p_1(A_1) = (A_1, 0)$, $p_2(B_2) = (\Lambda B_2, B_2)$ (**arbitrary coupling $\Lambda \ne 0$!**) — every quarter-weight function $f(x, y) = g(x, y) + h(y)$ with $\deg(g) \le 2$ and **arbitrary-degree** pure-$E_2$ $h(y)$ has cross-polar $\mathbb{F}_2$-bilinear rank **$\le 2$** with **zero cuts** (via the coset Walsh-spectrum inequality $r + \operatorname{rank}(\psi) \le 1 \implies \operatorname{rank}(\varphi) \le 2r + \operatorname{rank}(\psi) \le 2$).
2. **Zero-Cut Pure-Side & `Aff · Pure` Bounds (`pureB_cross_polar_zero`, `pureA_cross_polar_zero`, `aff_mul_pureB_cross_polar_rank_le_one`, `aff_mul_pureA_cross_polar_rank_le_one`):**
   Under arbitrary coupling $\Lambda \ne 0$, arbitrary-degree pure-$B$ wires have cross-polar form identically $0$, and individual $\mathrm{Aff}(A, B) \cdot \mathrm{Pure}_B(B)$ gates have cross-polar separable rank $\le 1$ with **zero cuts** (symmetrically on side $A$). *(Scope note: an individual $\mathrm{Aff} \cdot \mathrm{Pure}_B$ gate admits this zero-cut rank-$\le 1$ decomposition, though mixed terms such as $a_0 b_0 b_1$ do not lie in $\mathrm{Deg}_{\le 2} + \mathrm{Pure}_B$ and may still contribute to `mixedCubicSpanDimB`.)*
3. **One-Sided Arbitrary-Degree Preprocessing & Sharpened Degree-3 `d_mix` Theorems (`deg3_pureB_coset_dickson_peeling`, `deg3_pureA_coset_dickson_peeling`, `track30_pureB_prep_mc_f2mm`, `track30_pureA_prep_mc_f2mm`, `track30_deg3_mc_f2mm_d_mix`):**
   Define $\mathrm{mixedCubicSpanDimB}(P) := \dim(\mathrm{Wires} / (\mathrm{Deg}_{\le 2} + \mathrm{Pure}_B))$, $\mathrm{mixedCubicSpanDimA}(P) := \dim(\mathrm{Wires} / (\mathrm{Deg}_{\le 2} + \mathrm{Pure}_A))$, and $d_{\mathrm{mix}}(P) := \min(\mathrm{mixedCubicSpanDimB}(P), \mathrm{mixedCubicSpanDimA}(P)) \le \mathrm{cubicSpanDim}(P)$:
   - For every unbounded-degree `IsDeg3OrPureBPrep` circuit $C$ computing `f2MM n`,
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{\mathrm{mixedCubicSpanDimB}(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}$$
     (and symmetrically `track30_pureA_prep_mc_f2mm` with `mixedCubicSpanDimA`).
   - For every arbitrary-depth **degree-$\le 3$** (`IsDegLeProgram 3`) circuit $C$ computing `f2MM n`,
     $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_{\mathrm{mix}}(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
4. **Explicit `≥ n²` Separation Circuit Family (`track30_pureB_separation_exceeds_nsq`):**
   For every $n \ge 2$, there exists a degree-$\le 3$ circuit $C$ computing `f2MM n` (witnessed in `MMBeyondNSq.Proofs.pureBSeparationCircuit n`, which computes $n^2$ cyclic pure-$B$ cubic preprocessing gates $b_t b_{t+1} b_{t+2}$ unused by the outputs alongside schoolbook $AB$ products) with:
   - $n^2 \le \mathrm{cubicSpanDim}(C)$ $\implies$ $n - \lfloor\sqrt{\mathrm{cubicSpanDim}(C)}\rfloor = 0$ (total raw-cubic collapse), while
   - $d_{\mathrm{mix}}(C) = 0$ $\implies$ $R_{\mathbb{F}_2}(\mathrm{MM}_n) \le 3150 \cdot C.\mathrm{mcSize}$ (**zero** cut loss).

### 2. Sealed Front A Rim Walls (`30A`, `30B`, `30C`)
5. **Wall 30A — Coupling Asymmetry at $\Lambda = I$ (`wall30A_coupling_asymmetry_pureA`, `wall30A_coupling_asymmetry_quadA_linB`):**
   On $\mathbb{F}_2^4 \times \mathbb{F}_2^4$ at $\Lambda = I$, pure-$A$ $a_0(a_1 a_2 + a_2 a_3) = a_0 a_2(a_1 + a_3)$ ($\mathrm{wt} = 32/256$) has Lean-proved coupled cross-polar rank **$\ge 6 > 2$** (`verify_track30.py`: exact $= 6$), and $(a_0 a_1 + a_2 a_3) b_0$ ($\mathrm{wt} = 48/256$) has Lean-proved rank **$\ge 4 > 2$** (exact $= 4$), proving one cannot quotient out both $\mathrm{Pure}_A$ and $\mathrm{Pure}_B$ simultaneously under coupled cuts.
6. **Wall 30B — Uncoupled Product-Subspace Barrier (`wall30B_product_subspace_uncoupled_cut`):**
   For every $k \in \mathbb{N}$, quarter-weight $g_k(a, b) = (a_0 + b_0) \sum_{i=1}^k a_i b_i$ vanishes on the single coupled hyperplane $a_0 + b_0 = 0$, yet **every** single uncoupled $A$-hyperplane or $B$-hyperplane leaves cross-polar rank **$\ge k - 1$** (forcing $\ge 2$ uncoupled cuts for any target rank $< k - 1$, e.g. $k \ge 4$ for target $\le 2$ or $k \ge 3152$ for target $\le 3150$).
7. **Wall 30C — Linear-Span Trap for $\operatorname{Span}(\mathrm{Aff}_A \cdot \mathrm{Quad}_B)$ (`wall30C_linear_span_trap_affA_quadB`):**
   For every $k \in \mathbb{N}$, quarter-weight $h_k(a, b) = b_0 \sum_{i=1}^k a_i b_i \in \operatorname{Span}(\mathrm{Aff}_A \cdot \mathrm{Quad}_B)$ has **exact** cross-polar separable rank $= k$ ($\le k$ and $\ge k$), proving $\operatorname{Span}(\mathrm{Aff}_A \cdot \mathrm{Quad}_B)$ cannot be quotiented out globally.

### 3. Front B1 — Asymmetric `(h_A, h_B)` Extraction, Wall `30D`, Off-Diagonal (`5/4 n²`) & Direct (`7/6 n²`) Diagonal Compression, & `f2MatSq`
8. **Sharp Asymmetric `(h_A, h_B)` Refinement (`asymmetric_rect_extraction_sharp`, `asymmetric_square_extraction_sharp`, `asymmetric_square_exceeds_nsq_at_c1`):**
   Over **every** field $K$, exact $\mathrm{MM}_c$ ($D = n - c + 1$) is extracted whenever $\lfloor h_A / D \rfloor + \lfloor h_B / D \rfloor < D$, strictly improving $h_A + h_B < D^2$ up to $h_A + h_B = D^2 + D - 2$ (reaching uncoupled product subspaces of codimension $n^2 + n - 2 > n^2$ at $c = 1$ for $n \ge 3$).
9. **Wall 30D — Balanced Product & Diagonal Nilpotent Annihilation (`wall30D_balanced_product_annihilation`, `wall30D_diagonal_nilpotent_annihilation`):**
   Over **every** field $K$: (i) for every $r \le n$, $V_A \times V_B$ has exact codimensions $h_A = (n - r)n$, $h_B = rn$, $h_A + h_B = n^2$ (100% balanced $h_A = h_B = n^2/2$ when $n = 2m, r = m$) with $A B = 0$ identically; and (ii) the upper-right nilpotent block $U_{\mathrm{nil}} \le \operatorname{Mat}_n(K)$ has exact codimension $n^2 - \lfloor n/2 \rfloor (n - \lfloor n/2 \rfloor) = \lceil 3n^2 / 4 \rceil$ and satisfies $A_1 A_2 = 0$ and $A_1 A_2 + A_2 A_1 = 0$ identically. *(For $n \ge 1$ in characteristic $2$, adjoining $I_n$ to $U_{\mathrm{nil}}$ reduces zero-anticommutator codimension by $1$, while $A_1 A_2$ ceases to vanish.)*
10. **Diagonal Compression Past $h = n^2$ Over Every Field $K$ (`offdiag_diagonal_extraction_beyond_nsq`, `coupled_diagonal_extraction_beyond_nsq`):**
    For **any** field $K$ and **any** $U \le \operatorname{Mat}_n(K)$ of codimension $\le h_0$ (diagonal embedding $W_{\mathrm{diag}} = \{(A, A) \mid A \in U\}$ of total codimension $n^2 + \operatorname{codim}(U) \le n^2 + h_0 > n^2$ whenever $U$ is proper):
    - **Sharp Off-Diagonal Compression (`5/4 n²`, Headline):** Pulling $U$ back along the classical off-diagonal matrix-squaring embedding $J(A, B) = \begin{bmatrix} 0 & A \\ B & 0 \end{bmatrix}$ ($m = \lfloor n/2 \rfloor$, zero-padded for odd $n$) and applying Track 23's `polarized_sharp_square_extraction` (`MMBeyondNSq.Proofs.polarized_sharp_square_extraction`) extracts exact **$\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor \sqrt{h_0} \rfloor}$** via $P (\Phi_1 X \cdot \Phi_2 Y + \Phi_2 Y \cdot \Phi_1 X) Q = X Y$ ($\Phi_1 X, \Phi_2 Y \in U$), strictly positive **iff $h_0 < \lfloor n/2 \rfloor^2$** (asymptotic threshold $1/4$, diagonal codimension up to $(5/4) n^2$).
    - **Direct Block-Orthogonal Compression (`7/6 n²`, Companion):** Two-stage $P T = 0$ compression extracts exact **$\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor \sqrt{3 h_0 / 2} \rfloor}$**, strictly positive **iff $3 h_0 < 2 \lfloor n/2 \rfloor^2$** *(note: naive $h_0 < n^2 / 6$ fails at odd $n = 5, h_0 = 3 < 25/6$ where $c = 2 - 2 = 0$; asymptotic threshold $1/6$, diagonal codimension up to $(7/6) n^2$)*.
11. **Arbitrary-Depth Degree-3 Binary Matrix Squaring (`track30_deg3_matsq_sharp_quarter_nsq`, `track30_deg3_matsq_beyond_nsq`):**
    For every $n \in \mathbb{N}$ and every arbitrary-depth degree-$\le 3$ circuit $C$ computing `f2MatSq n` ($A \mapsto A^2$),
    $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{\lfloor n/2 \rfloor - \lfloor \sqrt{\mathrm{cubicSpanDim}(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}$$
    (strictly positive iff $\mathrm{cubicSpanDim}(C) < \lfloor n/2 \rfloor^2$), together with the companion `3 * cubicSpanDim / 2` bound (strictly positive iff $3 \cdot \mathrm{cubicSpanDim}(C) < 2 \lfloor n/2 \rfloor^2$).

### 4. Front B2 — Tight Radical-Free Affine Degree-4 Peeling (`d₂ + (r - 1) d₃`) & Wall `30E`
12. **Radical-Free Affine Collapse & Affine Restriction Invariance (`radical_free_quad_affine_const_codim_le`, `tight_symp_half_rank_affine_collapse`):**
    A **radical-free** quadratic (`IsRadicalFree`, linear part vanishing on $\ker B_f$) of symplectic half-rank **equal to** $r$ with $\mathrm{Arf} = 1$ (e.g. $u v + u + v$ at $r = 1$) resists becoming constant on any linear subspace of codimension $r$, yet **every** radical-free quadratic of half-rank $\le r$ becomes constant on an **affine** subspace $I + s$ of codimension $\le r$. Moreover, `HasTightSympHalfRankLe r` ($r \ge 1$) is invariant under affine restrictions $V + s_0$: if $\operatorname{rank}(B|_V) < 2r$ then evenness gives $\operatorname{rank}(B|_V) \le 2(r - 1)$ and linear collapse takes $\le r$ cuts; if $\operatorname{rank}(B|_V) = 2r$ then $\ker(B|_V) \subseteq \ker B$ preserves radical-freeness and affine collapse takes $\le r$ cuts.
13. **Tight Rank-`r` Degree-4 Peeling & Zero-`d₃`-Penalty Corollary (`track30_tight_rank_bounded_deg4_beyond_track23`, `track30_rank2_quad_factor_deg4_zero_d3_penalty`):**
    For every $n \in \mathbb{N}$, $r \ge 1$, and every unbounded-degree `IsTightRankBoundedAbove3 r` circuit $C$ computing `f2MM n`:
    $$R_{\mathbb{F}_2}\!\left(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C) + (r - 1) \cdot d_3(C)} \rfloor}\right) \;\le\; 3150 \cdot C.\mathrm{mcSize}.$$
    At $r = 1$ (affine or radical-free rank-2 quadratic factors $\ell_1 \ell_2 + c$ or $\ell_1 \ell_2 + \ell_1 + \ell_2 + c$), there is **zero $d_3$ penalty**: $R_{\mathbb{F}_2}(\mathrm{MM}_{n - \lfloor \sqrt{d_2(C)} \rfloor}) \le 3150 \cdot C.\mathrm{mcSize}$.
14. **Wall 30E — Degree-4 Quarter-Weight Dichotomy Wall (`wall30E_deg4_quarter_weight_dichotomy`):**
    For every $k \in \mathbb{N}$, `deg4WallFn k` $= (a \cdot b)(c \cdot d)$ on $4k$ variables has degree $\le 4$, strictly sub-quarter weight $4 \cdot \operatorname{wt} < 2^{4k}$, resists dropping to degree $\le 3$ on **every** affine subspace of codimension $< k$, and has two-argument `polarForm` separable rank **$\ge k^2$**, showing Track 23's `RM(3)` quarter-weight dichotomy has no degree-4 analogue.

---

## Literature Positioning & Honest Scope Disclosure

| Prior Work | Contribution Credited | Relationship to `mm-beyond-nsq-coset-dickson` |
|---|---|---|
| Leonard Eugene Dickson (1901), *Linear Groups: With an Exposition of the Galois Field Theory*; Cahit Arf (1941), *Untersuchungen über quadratische Formen in Körpern der Charakteristik 2. (Teil I.)*, *J. Reine Angew. Math.* 183, 148–167 ([DOI](https://doi.org/10.1515/crll.1941.183.148)); Claude Carlet (2021), *Boolean Functions for Cryptography and Coding Theory*, Cambridge Univ. Press ([DOI](https://doi.org/10.1017/9781108606806)) | Classical Dickson normal form and Arf invariant classification of quadratic forms over fields of characteristic $2$ | Algebraic backdrop for Front B2; `radical_free_quad_affine_const_codim_le`, `tight_symp_half_rank_affine_collapse`, and the Coset Dickson Walsh proof (`coset_dickson_cross_polar_rank_le_two`) are proved directly from scratch in pure Mathlib4 |
| Tadao Kasami & Nobuki Tokura (1970), *IEEE Trans. Inform. Theory* 16(6), 752–759 ([DOI](https://doi.org/10.1109/TIT.1970.1054545)); Tadao Kasami, Nobuki Tokura, & Saburo Azumi (1976), *Information and Control* 30(4), 380–395 ([DOI](https://doi.org/10.1016/S0019-9958(76)90355-7)) | Classical low-weight classification for Reed–Muller codes up to $< 2.5 d_{\min}$ | Historical context for the embedded self-contained `RM(3, N)` quarter-weight dichotomy in `MMBeyondNSq/RM3Core.lean` (proved from scratch without invoking KT70/KTA76) |
| Yuki Obuchi (`ObuchiYuki/quadratic-mc-gap`) & Yu Yoshimuta (`my-name-is-yu/math`) | Track 23 `RM(3)` four-fiber quarter-weight flattening and high-part / degree-quotient wire invariant (`degQuotDim`) | Embedded cleanly in `MMBeyondNSq/RM3Core.lean` and combined with our Coset Dickson peeling (`d_mix`), diagonal squaring compression, and affine-shifted degree-4 peeling |
| Avi Wigderson & Jeroen Zuiddam (2025 survey, *Asymptotic Spectra: Theory, Applications and Extensions*, [Theorem 11.12, p. 110](https://www.math.ias.edu/~avi/PUBLICATIONS/Wigderson_Zuiddam_Final_2025.pdf#page=110)); Josh Alman & Baitian Li (CCC 2026, *Asymptotic Rank Speedup Theorems, Revisited*, [§5.4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html)); Volker Strassen (1987, *J. Reine Angew. Math.* 375/376, 406–443, [DOI](https://doi.org/10.1515/crll.1987.375-376.406)); Claus-Peter Schnorr (1989, LNCS 357, 45–58, [DOI](https://doi.org/10.1007/3-540-51083-4_47)) | Classical large-field Strassen compression, contemporary matrix compression (§5.4), bilinear tensor rank, and Boolean multiplicative-complexity circuits | Refined over every field $K$ (including $\mathbb{F}_2$) in `MMBeyondNSq/MMBase.lean` (Track 19 / Track 23 foundation); `offdiag_diagonal_extraction_beyond_nsq` pairs the classical off-diagonal squaring embedding $J(A, B) = [[0, A], [B, 0]]$ with Track 23's `polarized_sharp_square_extraction` |

### Exact Scope Qualifications & Sealed Boundaries

1. **Radical-Free Scope of `HasTightSympHalfRankLe` (NOT all homogeneous degree-4 / quadratic forms):**
   `HasTightSympHalfRankLe r` requires `IsRadicalFree` at the top half-rank $r$ (linear part vanishes on $\ker B_f$). It covers both `Arf = 0` and `Arf = 1` radical-free quadratics at half-rank $r$ (plus all quadratics of half-rank $\le r - 1$), while **at $r = 1$** it excludes non-radical-free half-rank-$1$ quadratics such as homogeneous $xy + xz + yz$ (radical $(1,1,1)$ where $q = 1$) and $xy + z$ (both are admitted for every $r \ge 2$ via the first disjunct `HasSympHalfRankLe (r - 1)`, and are verified as counterexamples to codim-1 affine constancy in [`verify_track30.py`](./verify_track30.py)).
2. **Arf-1 Obstruction Requires Half-Rank *Equal to* $r$:**
   The linear-subspace Arf-1 obstruction (no codim-$r$ linear subspace on which $q$ is constant) holds for radical-free quadratics of symplectic half-rank **equal to** $r$ with $\mathrm{Arf} = 1$ (not merely half-rank $\le r$).
3. **Exact Comparison of Degree-4 Peeling Budgets:**
   On the radical-free factor class `IsTightRankBoundedAbove3 r`, the codimension budget $d_2 + (r - 1) d_3$ sharpens Track 23's $d_2 + r d_3$ whenever $d_3 > 0$ (Track 23 admits a broader non-radical-free factor class, and the budgets coincide at $d_3 = 0$) and sharpens Track 12's $2 d_2 + (r - 1) d_3$ whenever $d_2 > 0$ (at rank multiplier $3150$ versus Track 12's $2$).
4. **Exact Semantics of `shiftProgram`:**
   In `MMBeyondNSq/TightDeg4AndWalls.lean`, `MMBeyondNSq.Proofs.shiftProgram s P` shifts input-wire constants by $s$ so that its **gate wires** ($i \ge N$) at $x$ equal $P$'s gate wires at $x + s$, while its **input wires** ($i < N$) differ from $P$'s input wires at $x + s$ by the constant $s_i$ (`shiftProgram_wireZ2_diff_const`). Consequently `degQuotDimOn (shiftProgram s P) d V = degQuotDimOnAffine P d V s` (`degQuotDimOn_shiftProgram`), and for every wire $w$, `polarForm ((shiftProgram s P).wireZ2 w) x y = polarForm (fun z => P.wireZ2 w (z + s)) x y` (`shiftProgram_polarForm_eq` — comparing with the translated original wire; general cubic polar forms change under translation, while the bilinear `f2MM n` output polar form is shift-invariant in `separable_polarForm_affine_tensor_rank_le`).
5. **Exact Finite-`n` Positivity Thresholds for Diagonal Compression:**
   - Off-diagonal compression (`offdiag_diagonal_extraction_beyond_nsq`, `5/4 n²`): $c = \lfloor n/2 \rfloor - \lfloor \sqrt{h_0} \rfloor > 0 \iff h_0 < \lfloor n/2 \rfloor^2$.
   - Companion direct block-orthogonal compression (`coupled_diagonal_extraction_beyond_nsq`, `7/6 n²`): $c = \lfloor n/2 \rfloor - \lfloor \sqrt{3 h_0 / 2} \rfloor > 0 \iff 3 h_0 < 2 \lfloor n/2 \rfloor^2$ (naive $h_0 < n^2 / 6$ fails at odd $n = 5, h_0 = 3 < 25/6$ where $c = 2 - 2 = 0$).
6. **Wall 30D Subtleties:**
   - Balanced split codimensions $(h_A, h_B) = (n^2/2, n^2/2)$ do not prevent annihilation (`wall30D_balanced_product_annihilation`), whereas asymmetric uncoupled product subspaces *can* extract `MM_1` past $n^2$ up to $h_A + h_B = n^2 + n - 2$ for $n \ge 3$ (`asymmetric_square_exceeds_nsq_at_c1`).
   - For `wall30D_diagonal_nilpotent_annihilation`, for $n \ge 1$ in characteristic $2$, adjoining $I_n$ to $U_{\mathrm{nil}}$ lowers the zero-anticommutator codimension by $1$ (to $n^2 - \lfloor n/2 \rfloor \lceil n/2 \rceil - 1$) while $A_1 A_2$ no longer vanishes.
7. **Front A Separation & `Aff · Pure_B` Subtleties:**
   - The `n²` cyclic pure-$B$ cubic gates of `MMBeyondNSq.Proofs.pureBSeparationCircuit n` are unused by the outputs, showing Track 23's raw `cubicSpanDim` is fooled by dead/pure-side cubic preprocessing whereas `d_mix` ignores it. In `Challenge.lean`/`Solution.lean`, `track30_pureB_separation_exceeds_nsq` is stated existentially (`∃ C, ...`) so `Challenge.lean` leaks zero circuit witness.
   - Individual `Aff · Pure_B` gates have cross-polar rank $\le 1$ with zero cuts, though mixed cubics like $a_0 b_0 b_1$ lie outside `Deg_≤2 + Pure_B` and may still contribute to `mixedCubicSpanDimB`.
8. **Scoped Axiom & `sorry` Guarantee; Unconditional vs. External Asymptotics:**
   - The zero-`sorry` and `[propext, Classical.choice, Quot.sound]` guarantee applies strictly to `Solution.lean`, `MMBeyondNSq.lean`, and `MMBeyondNSq/` (`Challenge.lean` carries only the 31 intentional `sorry` theorem stubs verified against `Solution.lean` by `Audit.lean`, with zero `sorry` in definitions).
   - All proved Lean theorems are 100% unconditional; asymptotic `liminf` circuit lower bounds follow externally by substituting any super-linear tensor-rank lower bound on `f2MMTensorRank`.

For complete mathematical proofs and theorem concordance, see [`PROOF.md`](./PROOF.md).

---

## Package Layout

| File | Role |
|---|---|
| [`Challenge.lean`](./Challenge.lean) | Standalone pure-Mathlib4 statement interface (69 audited definitions/structures/projections and 31 `sorry`-stubbed headline theorems, zero proof hints and zero witness leaks) |
| [`Solution.lean`](./Solution.lean) | Comparator solution root exporting complete kernel-checked proofs of all 31 headline theorems from `MMBeyondNSq` with zero `sorry` |
| [`Audit.lean`](./Audit.lean) | `#print axioms` and programmatic `Challenge` vs. `Solution` kernel equality, inductive-constructor, and foundation audit matching `comparator.json` 1-to-1 |
| [`MMBeyondNSq.lean`](./MMBeyondNSq.lean) | Library umbrella re-exporting all six submodules |
| [`MMBeyondNSq/Defs.lean`](./MMBeyondNSq/Defs.lean) | Shared tensor-rank, `MCCircuit`, `f2MM`, `f2MatSq`, matrix-pair packing, discrete-derivative, `degQuotDim`, `cubicSpanDim`, `IsPureB`/`IsPureA`, `d_mix`, `IsDeg3OrPureBPrep`/`APrep`, `HasSympHalfRankLe`, `IsRadicalFree`, `HasTightSympHalfRankLe`, `IsTightRankBoundedAbove3`, and `deg4WallFn` definitions matching `Challenge.lean` identically |
| [`MMBeyondNSq/MMBase.lean`](./MMBeyondNSq/MMBase.lean) | Pure-Mathlib4 linear-algebra & Boolean-circuit infrastructure, Rank-Nullity split, pointwise-sharp rectangular compression, pointwise-sharp square polarized extraction $c = n - \lfloor\sqrt{h}\rfloor$, and bi-polar tensor-rank bridge |
| [`MMBeyondNSq/RM3Core.lean`](./MMBeyondNSq/RM3Core.lean) | Pure-Mathlib4 alternating rank parity, arbitrary-field bounded-slice-rank 3-form kernel bound, self-contained `RM(3, N)` quarter-weight dichotomy, four-fiber non-erasure 1-cut peeling, and isotropic subspace existence |
| [`MMBeyondNSq/CosetDickson.lean`](./MMBeyondNSq/CosetDickson.lean) | Coset Dickson cross-polar rank theorem (`≤ 2`), coupled splits (`Λ ≠ 0`), zero-cut `Pure_B/A` & `Aff · Pure_B/A` bounds, affine-shifted cross-polar bridges, one-sided `d_mix` peeling & `MM_n` theorems, and explicit `≥ n²` separation circuit family |
| [`MMBeyondNSq/CoupledDiagonal.lean`](./MMBeyondNSq/CoupledDiagonal.lean) | Sharp asymmetric `(h_A, h_B)` extraction, Wall `30D` (balanced product & diagonal nilpotent), sharp off-diagonal (`5/4 n²`) & companion direct block-orthogonal (`7/6 n²`) diagonal compression over every field $K$, and degree-3 `f2MatSq n` bounds |
| [`MMBeyondNSq/TightDeg4AndWalls.lean`](./MMBeyondNSq/TightDeg4AndWalls.lean) | Front A rim walls (`30A`–`30C`), affine-shifted `shiftProgram` infrastructure, radical-free affine quadratic collapse (Arf 0 & Arf 1), affine restriction invariance of `HasTightSympHalfRankLe r`, tight `d₂ + (r - 1) d₃` degree-4 peeling, zero-`d₃`-penalty `r = 1` corollary, and Wall `30E` |
| [`verify_track30.py`](./verify_track30.py) | Independent 6-suite Python verification (`python3 -W error -B verify_track30.py`) covering exhaustive/random Coset Dickson & coupled $\Lambda \ne 0$, symbolic ANF separation (`n = 2, 3, 4`), Walls `30A`–`30C`, exact finite-$n$ positivity (`n = 2..40`, incl. `n = 5, h₀ = 3`) & constructive `5/4` + `7/6` diagonal extractors, Arf-1 / non-radical-free counterexamples + 300-trial affine restriction sweep, and Wall `30E` (`k = 1..3`, 510/510 affine hyperplanes at `k = 2`) |
| [`comparator.json`](./comparator.json) & [`formalization.yaml`](./formalization.yaml) | `lake comparator` (`enable_nanoda: true`, explicitly enumerating all 68 `definition_names` and all 31 `theorem_names` matching `Audit.lean` 1-to-1) and Palomar v0.4 metadata |

---

## Building and Verifying

```bash
# 1. Fetch Mathlib4 cache (optional)
lake exe cache get

# 2. Build Challenge (only the 31 intentional sorry stubs on the headline theorems)
LEAN_NUM_THREADS=1 lake build Challenge

# 3. Build MMBeyondNSq, Solution, and Audit with warnings-as-errors (zero warnings)
LEAN_NUM_THREADS=1 lake build --wfail MMBeyondNSq Solution Audit

# 4. Run Audit.lean directly with warnings-as-errors
LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true Audit.lean

# 5. Run the independent Python verification suite
python3 -W error -B verify_track30.py
```

For Comparator / Nanoda replay (when `comparator` is installed on `PATH`):

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
lake comparator
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](./LICENSE)).
