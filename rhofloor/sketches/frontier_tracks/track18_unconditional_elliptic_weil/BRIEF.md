# Track 18 Brief: 100% Unconditional Sharp Weil Exponential-Sum Bounds on Smooth Elliptic Curves & Bitcoin's `secp256k1`

## 1. Mission & Breakthrough Summary

In Track 16 ([`Track16.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track16.lean)), Fence 2 (even-degree Bombieri–Stepanov upper/lower twists for all $k \ge 3$, including $p \mid 2k$) was discharged unconditionally for $\eta \ne 0$, leaving **Fence 1** (`L`-polynomiality of degree $\le 4$ for $\eta \ne 0$) as the sole remaining external hypothesis for the sharp $m = 1$ Weil exponential-sum bound $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$.

**Track 18 completely discharges Fence 1 AND unifies Fence 2 for BOTH $\eta \ne 0$ and $\eta = 0, \xi \ne 0$** via a 100% elementary, zero-étale-cohomology algebraic proof formalized end-to-end in Lean 4 ([`Track18.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean)):

- **Unconditional sharp Weil bound ($\eta \ne 0$, all $m \ge 1$ & $m = 1$):** For every prime $p \ge 5$, every smooth short Weierstrass curve $E : y^2 = x^3 + ax + b$ over $\mathbb{F}_p$ ($\Delta = -16(4a^3 + 27b^2) \ne 0$), and every $(\xi, \eta) \in \mathbb{F}_p^2$ with $\eta \ne 0$:
  $$\|S_m(\xi, \eta)\| \le 4 p^{m/2} \quad (\forall m \ge 1), \qquad \left\|\sum_{(x,y) \in E_{\mathrm{aff}}(\mathbb{F}_p)} \psi_p(\xi x + \eta y)\right\| \le 4\sqrt{p}.$$
- **Unconditional sharp Weil bound ($\eta = 0, \xi \ne 0$, all $m \ge 1$ & $m = 1$):** For every prime $p \ge 5$, every smooth $E/\mathbb{F}_p$, and every $\xi \in \mathbb{F}_p \setminus \{0\}$:
  $$\|S_m(\xi, 0)\| \le 3 p^{m/2} \quad (\forall m \ge 1), \qquad \left\|\sum_{(x,y) \in E_{\mathrm{aff}}(\mathbb{F}_p)} \psi_p(\xi x)\right\| \le 3\sqrt{p}.$$
- **Unconditional specialization to general cofactor-1 prime-order curves (including NIST-type $a = -3$ curves) and Satoshi's literal Bitcoin curve `secp256k1` (`Secp256k1.p`, `Secp256k1.n`, `Secp256k1.G`):** ZERO `HasLangSheafEllipticBound`, ZERO external `L`-polynomiality assumption, ZERO Fence 1, ZERO Fence 2:
  $$\left\|\sum_{k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}} \exp\!\left(\frac{2\pi i}{p}\bigl(\xi\, x(kG) + \eta\, y(kG)\bigr)\right)\right\| \le \begin{cases} 4\sqrt{p} & \text{if } \eta \ne 0, \\ 3\sqrt{p} & \text{if } \eta = 0,\; \xi \ne 0. \end{cases}$$

## 2. Key Architectural Discoveries

1. **Universal $a,b$-Free Matrix-Trace Identities (Zero Differentials, Zero Residue Theorem):**
   In $A = \mathbb{F}[x,y]/(y^2 - x^3 - ax - b)$ with canonical pole-order basis $e_0 = 1, e_2 = x, e_3 = y, e_4 = x^2, e_5 = xy, \dots$ (skipping the Weierstrass gap $1$), for every monic $f = e_D + \sum_{k < D, k \ne 1} c_k e_k$ of degree $D \ge 2$, the quotient $A/(f)$ has canonical basis $B_D = \{e_0, e_2, \dots, e_{D-1}, e_{D+1}\}$. Multiplication by $e_3 = y$ lowers degrees by $4$ (for $a$) and $6$ (for $b$), so for $m \ge \max(D, 3)$ every $a, b$ contribution to $\mathrm{coeffE}(e_3 \cdot f, m)$ vanishes identically. Consequently **both** quotient traces are universal $a,b$-free polynomials for **all** $D \ge 2$:
   $$\mathrm{Tr}_K(M_x \mid_{A/(f)}) = -2 c_{D-2} + c_{D-1}^2,$$
   $$\mathrm{Tr}_K(M_y \mid_{A/(f)}) = -3 c_{D-3} \cdot \mathbf{1}_{D \ne 2} + 3 c_{D-2} c_{D-1} - c_{D-1}^3.$$
   (With $c_1 := 0$.)
2. **Zero-Dedekind-Domain Ideal Factorization & Point-Sum Trace Equivalence:**
   Using short-exact-sequence trace additivity (`quotTrace_mul`) together with Mathlib's `WeierstrassCurve.Affine.CoordinateRing` (`XYIdeal_neg_mul`, `XYIdeal_mul_XYIdeal`, `Point.toClass`), we prove:
   - Unique factorization of effective affine divisor ideals (`AffPt.divIdeal_injective`),
   - Forward monic construction AND exact point-sum trace equivalence $\mathrm{Tr}(M_x) = \sum_{P \in D} P.x$, $\mathrm{Tr}(M_y) = \sum_{P \in D} P.y$ (`AffPt.exists_monic_of_divSum_eq_zero`),
   - Surjective factorization of every principal ideal $(f)$ over algebraically closed $L$ of $\mathrm{char} \ne 2$ (`AffPt.exists_divIdeal_eq_span`), handling ramified tangents ($Q.y \ne 0$) via the pure polynomial identity $2 Q.y \cdot (Y - L(X)) = (X + 2 Q.x)(X - Q.x)^2 - (Y - Q.y)^2$ (zero derivatives!) and smooth 2-torsion points ($Q.y = 0$) via $3 Q.x^2 + a \ne 0$.
3. **Exact Frobenius-Descent Bijection & Linear-Shift Cancellation:**
   For every $d \ge 1$, Frobenius-invariant effective affine divisors of degree $d$ over $L = \overline{\mathbb{F}_p}$ biject explicitly onto
   $$\mathrm{MonicDeg}(a, b, d) \;\sqcup\; \bigsqcup_{Q \in E_{\mathrm{aff}}(\mathbb{F}_p)} \mathrm{MonicDegVanish}(a, b, d+1, -Q)$$
   (`divEquivParam`), preserving $(x, y)$ coordinate sums via `quotTrace_X` and `quotTrace_Y` (`divCoordSum_eq_paramSum`). Translating the single free coefficient $c_{D-3}$ (for $\eta \ne 0, d \ge 5$) or $c_{D-2}$ (for $\eta = 0, \xi \ne 0, d \ge 4$) adds $-3\eta t$ or $-2\xi t$ to the character argument, whose linear shift coefficient ($-3\eta$ or $-2\xi$) is nonzero since $p \ge 5$, collapsing $c_d = 0$ for all $d \ge 5$ ($\eta \ne 0$) and all $d \ge 4$ ($\eta = 0, \xi \ne 0$).
4. **Purely Finite `PowerSeries ℂ` Euler Product & Newton's Identities:**
   Avoiding infinite products and analytic $\log/\exp$ entirely, applying the formal Euler operator $\Theta(f)_n = n f_n$ (Leibniz rule `eulerOp_mul`) to the finite product over closed points (Frobenius orbits) of degree $\le d$ proves Newton's identities $d c_d = \sum_{k=1}^d S_k c_{d-k}$ (`divCharSum_newton_rec`), from which factoring the monic reciprocal polynomial $P_{\mathrm{rev}}(Z) = \sum_{d=0}^{D_{\max}} c_d Z^{D_{\max}-d}$ over $\mathbb{C}$ extracts the exact root multiset $R$ (`R.card ≤ 4` for $\eta \ne 0$, `R.card ≤ 3` for $\eta = 0, \xi \ne 0$) with $S_m = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$.
5. **Unified `ArtinSchreierEllipticRing` for Both $\eta \ne 0$ and $\eta = 0, \xi \ne 0$:**
   Parameterizing the Artin–Schreier ring by the pole order $m_\infty \in \{2, 3\}$ handles both $\eta \ne 0$ ($m_\infty = 3$, semigroup $\{3, 2p, 3p\}$, genus $g = 2p - 1$) and $\eta = 0, \xi \ne 0$ ($m_\infty = 2$, semigroup $\{2, 3p\}$, genus $g = (3p - 1)/2$) in a single unified Bombieri–Stepanov ring, discharging Fence 2 for all $(\xi, \eta) \ne (0, 0)$ and all $k \ge 3$ (including $p \mid 2k$).

## 3. Honest Scope & Exact Hypotheses

- **Characteristic / Prime floor:** Every unconditional theorem requires `Fact p.Prime` and `5 ≤ p` (so $2, 3 \ne 0$ in $\mathbb{F}_p$, short Weierstrass form is smooth iff $\Delta \ne 0$, and $4p^2 + 2p \le p^3$ for $k \ge 3$ in Bombieri's auxiliary-function step).
- **Smoothness:** Every theorem requires `(shortWeierstrass a b).Δ ≠ 0` (for `secp256k1`, already proved unconditionally in `Secp256k1.curve_Δ_ne_zero`).
- **Cofactor-1 specialization (`cofactor_one_expSum_sharp_weil`):** Requires prime group order `n`, `G ≠ 0`, `n • G = 0`, and the Hasse upper-margin inequalities `p + 1 ≤ 2 * n` and `4 * p < (2 * n - (p + 1)) ^ 2` (all discharged by `norm_num` for `secp256k1`).
- **Additive vs. Multiplicative / Lang Characters:** Track 18 establishes an elementary Lean 4 formalization of the classical Weil–Bombieri upper bounds ($D = 2g - 1 + m_\infty \in \{3, 4\}$; cf. Bombieri's theorem and Cochrane–Pinner eq. (1.3); note the base-field $x$-only bound was also formalized earlier in [`Track11.lean#L1162`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track11.lean#L1162)) for all nontrivial **additive** coordinate characters $\psi_p(\xi x + \eta y)$ ($\alpha = 0$ slice: degree $\le 4$ / bound $\le 4\sqrt{p}$ for $\eta \ne 0$, and degree $\le 3$ / bound $\le 3\sqrt{p}$ for $\eta = 0, \xi \ne 0$; exact degree and root purity are not separately formalized here). Non-trivial multiplicative/Lang twists ($\alpha \ne 0$, i.e. $\chi(k)\psi_p(\xi x(kG) + \eta y(kG))$) are outside Track 18 scope and are not claimed.
- **Palomar Packaging Note:** Inside this working monorepo, `Track18.lean` is kept as a single standalone file (~10,453 lines) importing only `Mathlib`, `RhoFloor.Secp256k1`, and `RhoFloor.WeilCharSumEngine`. Because the Palomar registry enforces a 10,000-physical-line limit per Lean file, any future standalone Palomar export must split `Track18.lean` at the natural Section 2 / Section 3 boundary (around L4429) into two modules well under Palomar's 10,000-line limit (~4,430 and ~6,030 lines).

## 4. Files Produced

- Computational verification: [`verify_track18.py`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track18_unconditional_elliptic_weil/verify_track18.py)
- Detailed mathematical proof draft: [`PROOF_DRAFT.md`](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/track18_unconditional_elliptic_weil/PROOF_DRAFT.md)
- Lean 4 formalization: [`Track18.lean`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/Track18.lean)
- Lean 4 status & axiom audit report: [`TRACK18_LEAN_STATUS.md`](file:///home/futurepaul/.t3/projects/rhofloor/RhoFloor/Frontier/TRACK18_LEAN_STATUS.md)
