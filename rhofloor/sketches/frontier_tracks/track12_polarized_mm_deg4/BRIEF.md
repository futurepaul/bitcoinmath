# Frontier Track 12 (`Track 8B`): Polarized Compression (`1/8 → 1/4`) & Structured Degree-4 Peeling on `MM_n`

## Executive Summary

Track 12 advances BOTH open frontiers flagged after Track 8 ([Track8.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track8.lean)) with exact finite unconditional theorems over $\mathbb{F}_2$, sharp threshold walls, targeted resistance theorems, exploratory/verification Python scripts, and a 100% self-contained Lean 4 formalization ([Track12.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean), `8,257` lines, **zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, **zero warnings**):

1. **Frontier A — Exact `2√h → √(2h)` Step B Upgrade Purely Over $\mathbb{F}_2$ (`1/8 → 1/4` Threshold for $m = o(n^{9/4})$):**
   - **Advance:** Combining **Polarized Constraint Splitting** (Rank-Nullity on $\pi_B : V \to \mathbb{F}_2^{n \times n}$ giving $h_A + h_B = h$ *exactly*), a **Simultaneous Orthogonal-Pair `GL_n(𝔽₂)` Compression Lemma** ($V_{1A} \perp V_{1B}$ via $g$ and $(g^\top)^{-1}$, which is essential to annihilate the correction–correction cross term $C_2 D_2 = 0$), and a **Polarized Degree-2 Bridge** (canceling the coupled pure-$Y$ perturbation $P(\Lambda(\Phi_B Y)\Phi_B Y)Q$ identically in the polar form), we sharpen Track 8's Step B from $k = n - 2\lceil\sqrt{h}\rceil$ to:
     $$k = n - \lceil\sqrt{2h}\rceil \qquad \text{purely over } \mathbb{F}_2$$
     (zero field extension, zero logarithmic slack).
   - **Unconditional circuit bound:** For EVERY arbitrary-depth degree-3 circuit (with $t = \mathrm{cubicSpanDim}(C.\mathrm{program})$) or unbounded `IsAffineSteppedAbove3` circuit (with $t = \mathrm{degQuotDim}(C.\mathrm{program}, 2)$) of multiplicative complexity $m = C.\mathrm{mcSize}$ computing $\mathrm{MM}_n$ over $\mathbb{F}_2$:
     $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lceil\sqrt{4t}\rceil}\bigr) \;\le\; 2m.$$
   - **External consequence (with explicit size hypothesis):** Under an external lower bound $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$ (such as OpenAI Act I's $\omega_{\mathbb{F}_2} = 9/4$, **not** imported into Lean), this gives the exact finite inequality
     $$t \;\ge\; \frac{1}{4}\bigl(\max(0,\ n - 1 - (2m)^{4/9})\bigr)^2,$$
     forcing **$\liminf_{n\to\infty} t/n^2 \ge 1/4$ for every circuit family of size $m = o(n^{9/4})$** (in particular, all quadratic-size families $m = O(n^2)$), doubling Track 8's $1/8$ constant. The size hypothesis $m = o(n^{9/4})$ is essential: schoolbook $\mathrm{MM}_n$ has $m = n^3$, all wires degree $\le 2$, and $t = 0$.
   - **Matching Sharp Frontier A Walls:**
     - **Product-Form Annihilation Wall ($h = n^2/2$):** Explicit codim-$n^2/2$ subspace `prodWallSubspace` kills EVERY product-form embedding $(A,0),(0,B) \in V$ ($AB = 0$ identically), yet polarized coupled embedding extracts exact $\mathrm{MM}_{2m, m, 2m}$; matching converse proves a nonzero product-form pair always exists whenever $2h < n^2$.
     - **Polarized Annihilation Wall ($h = n^2$):** The polarized bilinear map $T_V((A_1,B_1),(A_2,B_2)) = A_1B_2 + A_2B_1$ is always nonzero for $\operatorname{codim} V < n^2$ and vanishes identically at $\operatorname{codim} V = n^2$ ($V = \{(0, B)\}$).

2. **Frontier B — Structured Degree-4 Peeling on `MM_n`, Exact Tightness, & Resistance Theorems:**
   - **Regime 1 (Bounded-Symplectic-Rank Arbitrary-Depth Peeling):** Using the two-level quotient potential $\Phi(V) = 2\,d_2(V) + (r-1)\,d_3(V)$ ($r \ge 1$), any arbitrary-depth circuit whose gates exceeding degree 3 have at least one operand of Dickson symplectic half-rank $\le r$ compresses unconditionally to:
     $$R_{\mathbb{F}_2}\!\bigl(\mathrm{MM}_{n - \lceil\sqrt{4 t_{\ge 3} + 2(r-1) t_{\ge 4}}\rceil}\bigr) \;\le\; 2\,\mathrm{mcSize}(C).$$
     At **$r = 1$** (factorizable-up-to-affine quartics), $(r-1) = 0$: **zero penalty** over degree-3 circuits (retaining the exact same finite bound and the $1/4$ threshold for $m = o(n^{9/4})$ under external $R(k) \ge k^{9/4}$).
   - **Regime 2 (Matrix-Aware Block-Submatrix Pullback):** Zeroing row/column killer subspaces $(R_A, W_A, W_B, C_B)$ preserves an exact $\mathrm{MM}_k$ circuit ($k \le \min(n - \dim R_A, n - \dim W_A - \dim W_B, n - \dim C_B)$) of identical `mcSize`. Under the strong sufficient hypothesis that `C.program.pullback Φ` is `IsRankBoundedAbove3 r` for every linear map `Φ` landing in `blockMatSubspace RA WA WB CB`, this composes directly with Regime 1 + Polarized Step B (`track12_block_plus_rank_bounded_deg4_tensor_rank_le`, [Track12.lean:7127](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7127)). Explicit $\Theta(n)$ separation witness (`row_localized_quartic_separation`, [Track12.lean:7162](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7162)): a row-localized quartic of half-rank $sm$ resists every $< sm$ affine cut on its embedded $4sm$-coordinate domain (ambient codim-$< sm$ resistance follows by projecting onto the $4sm$ active coordinates), yet zeroing $s$ rows of $A$ kills it identically while preserving exact $\mathrm{MM}_{n-s}$.
   - **Regime 3 (Exact Per-Gate Tightness & Separated-Quartic Resistance Theorems):**
     1. *Matching Sharp Cut-Cost Threshold ($c_{4\to 2}(r) = r + 1$):* Explicit $\widehat{w}_r(z) = (A_r + z_{4r})(B_r + z_{4r+1})$ on $\mathbb{F}_2^{4r+2}$ has factor half-ranks $r$, is killed by $r+1$ cuts, and resists EVERY affine subspace of codimension $\le r$ for dropping to `IsDegLe 2` (`deg4_wall_to_deg2_resists_le_r_cuts`, [Track12.lean:7422](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7422)).
     2. *Separated Full-Rank $(A, B)$ Resistance vs. Half-$n$ Killing (`separated_full_rank_quartic_dichotomy`, [Track12.lean:7847](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L7847)):* `sepFullQuartic m` stays exact degree 4 (`¬ IsDegLe 3`) under EVERY pair of **separate** injective linear maps $(\Phi_A(X), \Phi_B(Y))$ with $2k^2 > n^2$, yet an explicit even-column submatrix embedding kills it identically at $k = n/2$ while extracting exact $\mathrm{MM}_{n/2}$. (This theorem is scoped to separate $(\Phi_A, \Phi_B)$ embeddings — not mixed/polarized embeddings — and leaves the intermediate range $n/2 < k \le n/\sqrt{2}$ unresolved.)
     3. *Existence of Delocalized Resistant Quadratic Against Full-Rank Sandwich Embeddings (`exists_delocalized_separated_quartic_resisting_submatrix_mm`, [Track12.lean:8173](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L8173)):* For each admissible pair $(n, k)$ satisfying $2kn < \binom{k^2}{2}$ (nonvacuous for $k \le n$, asymptotically $k \gtrsim (4n)^{1/3}$), there EXISTS a quadratic $q^*(A)$ such that $q^*(A)q^*(B)$ stays exact degree 4 on EVERY full-rank sandwich embedding $A = LXS, B = TYR$. (This establishes resistance of a single separated quartic against full-rank sandwich embeddings, not a universal circuit obstruction or impossibility of arbitrary affine restrictions.)

---

## Literature Attribution & Epistemic Boundaries

- **Matrix-multiplication compression, tensor rank, & shifting:**
  - **V. Strassen** (1986, 1987) — laser/tensor compression and asymptotic spectrum foundations.
  - **A. Wigderson & J. Zuiddam** (*Asymptotic Spectra: Theory, Applications and Extensions*, 2025, Theorem 11.8, p. 107) — **Strassen's shifting theorem for a spanning family** (conceptual motivation for basis-shifting / polarization in Frontier A).
  - **A. Schönhage** (1981) / **P. Bürgisser, M. Clausen, & M. A. Shokrollahi** (*Algebraic Complexity Theory*, 1997) — standard cyclic-Kronecker rectangular-to-square symmetrization ($\mathrm{MM}_{p,k,q}^{\otimes 3} \cong \mathrm{MM}_{pkq}$), independently formalized in `f2MMTensorRank_cube_le_rect` ([Track12.lean:4299](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean#L4299)).
  - **J. Alman & B. Li** (CCC 2026, *Asymptotic Rank Speedup Theorems, Revisited*, `LIPIcs.CCC.2026.36`) — relevant context on matrix multiplication complexity.
- **Multiplicative complexity & Boolean quadratic structure over $\mathbb{F}_2$:**
  - **L. E. Dickson** (1901) — symplectic normal form of quadratic forms over $\mathbb{F}_2$.
  - **J. Boyar & M. G. Find** (2014, `arXiv:1407.6169`) — multiplicative complexity foundations over $\mathbb{F}_2$.
  - **Y. Obuchi** (`ObuchiYuki/math/.../ADDITIVE.md`) — explicit introduction of the high-part quotient invariant (`cubicSpanDim` / `degQuotDim`) and 4-fiber degree-2 product analysis.
  - **C. Carlet, S. Feukoua, & A. Sălăgean** (2025, *The stability of the algebraic degree of Boolean functions when restricted to affine spaces*, *Des. Codes Cryptogr.*, `doi:10.1007/s10623-025-01702-z`) — degree stability of Boolean functions under affine restrictions.
- **External Act I bound:** **OpenAI Act I** ($\omega_{\mathbb{F}_2} = 9/4$ / finite $R_{\mathbb{F}_2}(\mathrm{MM}_k) \ge k^{9/4}$) is strictly external and NOT assumed or imported inside [Track12.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean).

---

## Sharpest Remaining Open Questions / Fences

| Frontier | Proved Unconditional Advance | Proved Walls / Resistance Results | Open Questions / Fences |
|---|---|---|---|
| **Frontier A (Step B Compression)** | Square `MM_{n - ⌈√(2h)⌉}` purely over $\mathbb{F}_2$ ($\liminf t/n^2 \ge 1/4$ for $m = o(n^{9/4})$ under external $R(k) \ge k^{9/4}$) | **Matching sharp walls:** Product-form dies at $h = n^2/2$; polarized bilinear map dies at $h = n^2$ | **$h \in [n^2/2, n^2)$:** Between our oblivious two-sided polarized extraction ($h < n^2/2$) and the polarized annihilation wall ($h = n^2$), can adaptive / non-oblivious Strassen compression or $\mathbb{F}_{2^d}$-extension basis-shifting extract $\mathrm{MM}_k$ at $h > n^2/2$ (pushing $1/4 \to 1/2$ for $m = o(n^{9/4})$)? |
| **Frontier B (Degree-4 Circuits)** | Exact peeling for rank-$\le r$ quartics ($c_{4\to 2}(r) = r+1$, **0 penalty** at $r=1$) + matrix-aware block pullback ($\Theta(n)$ separation) | **Matching sharp per-gate wall:** $c_{4\to 2}(r) = r + 1$; **Resistance theorems:** separate-embedding resistance ($2k^2 > n^2$) & delocalized sandwich-embedding resistance ($k \gtrsim (4n)^{1/3}$) | **Open questions:** (i) Can circuits with $o(n^2)$ delocalized high-rank ($r = \omega(1)$) quartic gates sharing no low-dim row/col blocks be peeled by more general mixed/polarized restrictions, or do they require fundamentally different algebraic lower-bound techniques? (ii) What happens for `sepFullQuartic` in the unresolved gap $n/2 < k \le n/\sqrt{2}$ or under mixed/polarized embeddings? |

---

## Workspace Artifacts

- Lean formalization: [Track12.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track12.lean) (`8,257` lines, verified clean)
- Lean status & axiom audit: [TRACK12_LEAN_STATUS.md](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK12_LEAN_STATUS.md)
- Detailed proof write-up: [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track12_polarized_mm_deg4/PROOF_DRAFT.md)
- Fast Python scripts:
  - [test_stepb_compression.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track12_polarized_mm_deg4/test_stepb_compression.py) — **exploratory probe** whose counterexamples (including an explicit $\mathfrak{so}_3$ counterexample at $n = 3, h = 3$) refuted an early one-sided cover conjecture $(u+1)(w+1) > h$ and directly motivated Track 12's two-sided simultaneous orthogonal correction.
  - [test_9_32_stepb.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track12_polarized_mm_deg4/test_9_32_stepb.py) — numerical verification of simultaneous orthogonal-pair $V_{1A} \perp V_{1B}$ rank-drop past $h = n^2/4$.
  - [verify_polarized_stepb.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track12_polarized_mm_deg4/verify_polarized_stepb.py) — end-to-end check of Polarized Orthogonal-Pair Step B across 25 adversarial constraint instances (up to $h = 0.40\,n^2$), sampling 20 random $(X, Y)$ input pairs per instance (`500` sampled input checks total, all passing).
  - [verify_frontier_b.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track12_polarized_mm_deg4/verify_frontier_b.py) — exhaustive $\mathbb{F}_2^6$ verification of $\widehat{w}_1$ (all 126 codim-1 affine hyperplanes), sampled $\mathbb{F}_2^{10}$ check of $\widehat{w}_2$, Product-Form vs. Polarized wall check at $n = 6, h = 18$, and nonvacuous ($k \le n$) delocalized sandwich-wall threshold checks.
