# Track 7 Brief — Paul's Flipping Triangles, Three-Bead Echoes, & Three Sealed Walls

**For Paul Miller · 13 December 2026**  
**Full Proof Draft:** [PROOF_DRAFT.md](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track7_three_bead_echoes/PROOF_DRAFT.md)  
**Kernel-Verified Lean 4 File:** [Track7.lean](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track7.lean) ([Audit](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK7_LEAN_STATUS.md))

---

## Direct Answer to Paul's Question: *"When 3 points slide along the curve, their triangle flips which side of the curve its hypotenuse is on — is that interesting?"*

**YES — it is deeply interesting, and it hits the exact heart of elliptic curve arithmetic!**

1. **What you saw on the real curve is literally the curve's inflection point and group law:**
   On Bitcoin's curve $y^2 = x^3 + 7$ over the real numbers, the upper arch $y = +\sqrt{x^3 + 7}$ bends **downward** (concave, like a hill) for $x < 0$ and bends **upward** (convex, like a bowl) for $x > 0$, with an exact **inflection point** right at $x = 0$ (the 3-torsion flex $(0, \sqrt{7})$).
   - When 3 points slide along the concave cap ($x < 0$), the middle point sits **above** the chord (hypotenuse) joining the outer two, and the signed triangle area $\Delta(P_1, P_2, P_3) = \det \begin{pmatrix} 1 & x_1 & y_1 \\ 1 & x_2 & y_2 \\ 1 & x_3 & y_3 \end{pmatrix}$ is **negative**.
   - As they slide past $x = 0$ into the convex wing ($x > 0$), the middle point crosses the chord and sits **below** it ($\Delta > 0$).
   - **The exact instant the triangle flips ($\Delta = 0$, collapsed flat into a straight line) is literally $P_1 + P_2 + P_3 = \mathcal{O}$ in the elliptic curve group law** for nonsingular affine points with pairwise distinct $x$-coordinates (verified in Lean over *every* field $K$: `triDet_eq_zero_iff_add_eq_zero`; inside Lean, `real_secp_inflection_sign` also certifies the numerator sign change of $3x(x^3 + 4b)$ across $x = 0$, while analytic differentiation and concavity are prose context).

2. **What happens when the 3 points do NOT collapse to $\mathcal{O}$, but instead balance at a sum $P_1 + P_2 + P_3 = P_H$?**
   Your triangle determinant $\Delta(P_1, P_2, P_3)$ turns out to measure the **exact bending curvature $\alpha = \Delta / V$ of the unique parabola** $y = \alpha x^2 + \beta x + \gamma$ passing through $P_1, P_2, P_3$ AND $-P_H$! Even better, for nonsingular affine points with distinct vertex $x$-coordinates and $x_1 \neq x_H$, we proved a universal algebraic law over every field (`paul_triangle_curvature_slope_identity`):
   $$\frac{\Delta(P_1, P_2, P_3)}{(x_2 - x_1)(x_3 - x_1)(x_3 - x_2)} = \frac{1}{\lambda(P_1, -P_H) + \lambda(P_2, P_3)}.$$
   And on any candidate linear shortcut $x(kG) = c k + d$, this curvature $\alpha$ pins down vertex membership (`paul_curvature_injective_on_hook` proves $u_1 \in \{x_1, x_2, x_3\}$ under explicit pairwise distinctness and $\mathrm{char}\,K \neq 2$, yielding unordered-triple injectivity by permutation), while tracking the oriented $(x, y)$ $4 \times 4$ parabola determinant (for pairwise distinct $x_1, x_2, x_3, x_H$) rejects all `265` reported $x$-only Semaev $f_4$ sign-flipped false positives (empirical one-direction scan across 536 lines up to $p = 1500$: `282` Semaev hits vs. `17` true collisions; unrestricted determinant evaluation without distinctness filters also has `224` degenerate zeroes)!

3. **Does tracking triangle orientation immediately crack the $\sqrt{n}$ barrier?**
   **Honest verdict: it tightens the geometry sharply, eliminates the trivial translates, and drops the dimension — yet stops short of Rudnev's 3D ceiling.**
   - **Real gains from $(x, y)$-orientation:**
     - Drops curve-translate intersection cap from Bézout `16` ($x$-only Semaev) down to **unconditional `4`** ($K_{2, 5}$-free: `curve_translate_inter_le_four`).
     - Completely kills all in-$A$ translates ($t - a \in A$) down to **$\le 3 M^3$** (a full factor of $M$ below $M^4$: `sum_J_inA_le_three_mul_cube`).
     - Drops the balanced incidence linearization dimension from **`9`** ($x$-only Semaev) down to **`7`** (oriented $(x, y)$ chord).
   - **Why it does NOT cross $\sqrt{n}$ yet:**
     - The low-dimensional oriented determinant formulations (`d_lin = 3` in $\mathbb{P}^2$, `d_lin = 4` in $\mathbb{P}^3$) are too sparse ($\le 2$ lines per point / $1$ point per plane) to trigger Szemerédi–Trotter or Rudnev.
     - In the balanced $M^2 \times M^2 \to M^3$ translate problem, `d_lin = 7` STILL sits strictly above Rudnev's $\mathbb{P}^3$ ceiling (`d_lin <= 4`), and pure $K_{2, 5}$-free Cauchy–Schwarz closes cleanly back at $M^4$.

---

## Three Sealed Walls (Lean-Verified Core + Empirical Context)

1. **`[WALL 1]` Disjoint Triple Echo (`p = 433, n = 397, G = (1, 21)`):** Lean (`wall1_disjoint_triple_echo_433`) proves that $x = 331 k + 427$ hits $S = \{15, 26, 119, 129, 139, 140\}$, containing **two completely disjoint triples** $(15, 129, 140)$ and $(26, 119, 139)$ summing to $284$, with $E_3 = 1512$, $E(S, S+S) = 350$, non-collinear $\Delta = 403, 389$, `parabolaDet4 = 0`, and distinct curvatures $303 \neq 314$ *(Python separately confirms $\sum J_a = 350$)*. **Kills absolute "no triple echo" claims.**
2. **`[WALL 2]` Combinatorial Singer Sidon Wall (`q = 7, M = 8, L = 57`):** Lean (`sidon_dense_e3_wall`, `wall2_singer_q7_sidon_witness`) proves $M^6 \le 3L \cdot E_3(S)$ and certifies the finite $q = 7$ Singer set with unordered distinct-pair cap $\le 1$ and positive-difference cap $\le 1$, yet $E_3 = 3326 > \frac{4}{5} M^4$ *(classical Singer sets give an infinite dense family with $M \approx \sqrt{L}$; Python separately confirms $\mu_{\mathrm{out}} = 4$ at $q = 7$ and $M/2$ at $q = 23$)*. **Kills purely additive-combinatorial proofs using only pair/difference bounds.**
3. **`[WALL 3]` Cyclic-Subgroup / Full-Curve Wall (`A = C` in $\mathbb{F}_p \times E(\mathbb{F}_p)$):** For any prime $p \ge 5$ and odd-order point $G$ of order $n \ge 3$, Lean (`wall3_full_curve_e3_wall`) proves that the cyclic-subgroup graph $C = \{(x(kG), kG) : 1 \le k < n\}$ (the full curve graph when $G$ generates $E(\mathbb{F}_p)$) satisfies BOTH $r_{C+C} \le 5$ ordered AND $|(C + d_1) \cap (C + d_2)| \le 4$, yet unconditionally obeys $(n - 1)^6 \le p n \cdot E_3(C)$ (hence $E_3(C) \gtrsim |C|^4$ whenever $n \asymp p$). **Kills any curve-incidence proof in $\mathbb{F}_p \times E(\mathbb{F}_p)$ that ignores the small-set regime $M \ll p^{1 - \delta}$ or the 1D scalar-line constraint.**

---

## The Sharpest Remaining Fence

Either:
- Beat $O(N^{3/2})$ to $O(N^{3/2 - \delta})$ over $\mathbb{F}_p$ for the **oriented 2-parameter curve-translate family** $C + d$ (`d_lin = 7`, $K_{2, 5}$-free) at $N = |T| \approx p$ inside the ambient space $\mathbb{F}_p \times E(\mathbb{F}_p)$ of size $p^2 \approx N^2$, **OR**
- Prove directly that non-$S$ integer difference translates on a lower-half elliptic line cannot stay popular: $\mu_{\mathrm{out}} = \max_{d \notin S} |(S + S) \cap (S + d)| \ll M^{1 - 2\varepsilon}$ (empirically $\mu_{\mathrm{out}} \le 3$ across all 82 maximum-hit lines on the 18 sampled prime-order curves $43 \le p < 2500$, $n \ge 31$, one generator per curve, vs. $\mu_{\mathrm{out}} = M/2$ on Singer sets!).
