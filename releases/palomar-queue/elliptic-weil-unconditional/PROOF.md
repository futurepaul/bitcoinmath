# Proof Architecture: Elementary Unconditional Sharp Weil Exponential-Sum Bounds on Smooth Elliptic Curves, `secp256k1`, and `NIST P-521`

This document summarizes the verified, zero-`sorry` Lean 4 formalization in `elliptic-weil-unconditional`, noting explicitly where classical background remarks exceed the formalized inequalities.

---

## Setup & Notation

Let $p \ge 5$ be prime, $F = \mathbb{F}_p = \mathrm{ZMod}\, p$, and $E : y^2 = H(x) = x^3 + ax + b$ a smooth short Weierstrass elliptic curve over $F$ with discriminant $\Delta = -16(4a^3 + 27b^2) \ne 0$. Let $L = \overline{\mathbb{F}_p} = \mathrm{AlgebraicClosure}(\mathrm{ZMod}\, p)$.

For any field $K$ and $a, b \in K$, define the concrete elliptic coordinate ring $A_K = \mathrm{EllipticCoordRing}\, K\, 1\, a\, b \cong K[x,y]/(y^2 - x^3 - ax - b)$ (`EllipticWeil/BombieriFence2.lean`) as pairs $(f, g) \in K[X] \times K[X]$ with multiplication
$$(f_1, g_1)(f_2, g_2) = (f_1 f_2 + H g_1 g_2,\; f_1 g_2 + g_1 f_2),$$
norm $\mathrm{normPoly}(f, g) = f^2 - H g^2 \in K[X]$, and pole order $\deg_\infty(u) = \deg(\mathrm{normPoly}(u)) \in \mathbb{N} \cup \{-\infty\}$.

The canonical pole-order $K$-basis $\{e_n : n \ne 1\}$ of $A_K$ is:
$$e_0 = (1, 0), \qquad e_{2m} = (X^m, 0) \; (m \ge 1), \qquad e_{2m+3} = (0, X^m) \; (m \ge 0),$$
with $e_1 := 0$ and $\mathrm{coeffE}(u, 1) := 0$. Every $u \in A_K$ with $\deg_\infty(u) \le M$ expands uniquely as $u = \sum_{k \in [0, M] \setminus \{1\}} \mathrm{coeffE}(u, k)\, e_k$.

For $m \ge 1$ and $(\xi, \eta) \in F^2$, the degree-$m$ additive character sum (`twistedEllipticSumSeq` in `EllipticWeil/Model.lean`) is
$$S_m(\xi, \eta) = \sum_{(x, y) \in E_{\mathrm{aff}}(\mathbb{F}_{p^m})} \psi_p\!\left(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}(\xi x + \eta y)\right), \qquad \psi_p(t) = e^{2\pi i t / p}.$$

The classical Weil–Bombieri theorem (Bombieri 1966) gives $\|S_1(\xi, \eta)\| \le D\sqrt{p}$ with $D = 2g - 1 + m_\infty = 4$ when $\eta \ne 0$ ($m_\infty = 3$) and $D = 3$ when $\eta = 0, \xi \ne 0$ ($m_\infty = 2$). The formalization proves these upper bounds (degree upper bounds $|R| \le 4, 3$ and root modulus bounds $|\omega| \le \sqrt{p}$) completely elementarily without étale cohomology; exact degree equality and root purity are not separately formalized.

---

## 1. Unified Artin–Schreier Bombieri–Stepanov Engine & Fence 2 (`EllipticWeil/BombieriFence2.lean`)

1. **Abstract Arbitrary-Genus Bombieri (1973) Engine (`BombieriCurveRing`, `bombieri_stepanov_point_bound_any_genus`) & Genus-1 Lower Bound (`bombieri_elliptic_affine_lower`):**
   Given a pole-graded integral domain $R$ over a finite field $K$ of cardinality $Q^2$ satisfying an effective Riemann–Roch lower bound $\dim_K L(m) \ge m + 1 - g$ and a Bézout zero-counting bound, Frobenius linear independence constructs a nonzero auxiliary polynomial vanishing to order $\ge \ell$ at every affine point, yielding the Stepanov–Bombieri upper bound. Specializing to $y^2 = c_{\mathrm{lead}}(x^3 + ax + b)$ over $K$ gives both the upper bound on quadratic twists and, via Galois-twist cancellation (`galois_twist_upper_to_charSum_and_lower`), the genus-1 affine lower bound $|E_{\mathrm{aff}}(K)| \ge Q^2 - 3Q$.

2. **Unified `ArtinSchreierEllipticRing` ($m_\infty \in \{2, 3\}$) & Formal `PowerSeries` Bézout Counting (`artinSchreier_elliptic_affine_le`):**
   Over any extension $K / \mathbb{F}_p$ of cardinality $Q^2$ ($Q = p^k$, $k \ge 3$), the Artin–Schreier cover $t^p - t = \xi x + \eta y + c$ of $E$ is modeled as a concrete $p$-dimensional algebra over $A_K$ parameterized by $m_\infty \in \{2, 3\}$:
   - **$\eta \ne 0$ ($m_\infty = 3$):** $\deg_\infty(x) = 2p$, $\deg_\infty(y) = 3p$, $\deg_\infty(t) = 3$; the pole semigroup $\{p d + 3r : d \ne 1, 0 \le r < p\}$ has exact gap set `asEllGaps p` of cardinality $g = 2p - 1$ and maximum gap $4p - 3 = 2g - 1$.
   - **$\eta = 0, \xi \ne 0$ ($m_\infty = 2$):** $\deg_\infty(x) = 2p$, $\deg_\infty(y) = 3p$, $\deg_\infty(t) = 2$; we define the candidate gap set `asEllGaps2 p` of cardinality $g = (3p - 1)/2$ (`asEllGaps2_card_eq`), prove every degree outside `asEllGaps2 p` is attained in $\{p d + 2r : d \ne 1, 0 \le r < p\}$, and deduce $\dim_K L(m) \ge m + 1 - g$ (`asEll2_finrank_ge`). *(Classically `asEllGaps2 p` is the exact gap set with max gap $3p - 2 = 2g - 1$; the converse exclusion is not needed for the Bombieri upper bound and is not separately formalized for $m_\infty = 2$.)*

   In both cases $g \le 2p - 1$ and $g^2 + 3g + 1 < 4p^2 + 2p \le p^3 \le Q$. Taking norms down to $K[X]$ (`normToX_degree_eq`) and embedding locally into formal power series $K\llbracket U \rrbracket$ (`artinSchreier_bezout_zero_count`) proves the uniform affine point upper bound $N_j \le Q^2 + (4p - 1)Q$ for every Artin–Schreier twist $j \in \mathbb{F}_p$.

3. **All-$m$ Additive Hilbert 90 & Complete Fence 2 Discharge (`twistedEllipticSumSeq_fence2_twists`):**
   Proving `additive_hilbert90_all_m` directly via kernel/range cardinality of the Artin–Schreier map $t \mapsto t^p - t$ and surjectivity of $\mathrm{Tr}_{K/\mathbb{F}_p}$ (requiring no coprimality assumption, hence covering $p \mid 2k$) decomposes $S_{2k}(\xi, \eta) = p^{-1}\sum_{j \in \mathbb{F}_p} N_j \psi_p(j)$ with $\sum_j N_j = p |E_{\mathrm{aff}}(K)|$. Together with $N_j \le Q^2 + (4p-1)Q$ and $|E_{\mathrm{aff}}(K)| \ge Q^2 - 3Q$, this discharges all five Fence 2 twist obligations for every $(\xi, \eta) \ne (0, 0)$ and every $k \ge 3$.

4. **Cesàro Power-Sum Descent (`bombieri_stepanov_langSheaf_master_assembly`):**
   Given a finite multiset $R$ of size $|R| \le D$ satisfying $S_m = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$ (Fence 1) together with the even-degree Fence 2 twist bounds at $d_0 = 2, k_0 = 3$, Cesàro / Dirichlet power-sum descent (`norm_le_sqrt_of_power_sum_arithProg_bound`) forces $|\omega| \le \sqrt{p}$ for every $\omega \in R$, and hence $\|S_m\| \le D p^{m/2}$ for all $m \ge 1$ and $\|S_1\| \le D\sqrt{p}$.

---

## 2. Elementary $A/(f)$ Matrix-Trace Theorem (`EllipticWeil/TraceWeilFence1.lean`, lines 40–1240)

1. **Short-Exact-Sequence Trace Additivity (`linearMap_trace_exact_seq`, L53) & Principal-Product Additivity (`quotTrace_mul`, L796):**
   For any exact sequence $0 \to U \xrightarrow{i} V \xrightarrow{\pi} W \to 0$ of finite-dimensional $K$-spaces intertwining $T_U, T_V, T_W$, choosing a block-upper-triangular basis gives $\mathrm{Tr}_K(T_V) = \mathrm{Tr}_K(T_U) + \mathrm{Tr}_K(T_W)$. For monic $f \in A_K$ of degree $D \ge 2$, the images of $B_D = \{e_k : k \in I_D\}$ with $I_D = \{0, 2, 3, \dots, D-1, D+1\}$ form a $K$-basis of $A_K/(f)$ of size $D$, and the exact sequence $0 \to A_K/(f_2) \xrightarrow{\cdot f_1} A_K/(f_1 f_2) \to A_K/(f_1) \to 0$ gives
   $$\mathrm{quotTrace}(f_1 f_2, g) = \mathrm{quotTrace}(f_1, g) + \mathrm{quotTrace}(f_2, g).$$

2. **Universal $a,b$-Free Matrix-Trace Formulas (`quotTrace_X` at L882, `quotTrace_Y` at L1019):**
   For every monic $f = e_D + \sum_{k < D, k \ne 1} c_k e_k \in A_K$ of degree $D \ge 2$ (with $c_1 := 0$), independent of the curve coefficients $a, b$:
   $$\mathrm{quotTrace}(f, e_2) = -2 c_{D-2} + c_{D-1}^2,$$
   $$\mathrm{quotTrace}(f, e_3) = \bigl(\text{if } D = 2 \text{ then } 0 \text{ else } -3 c_{D-3}\bigr) + 3 c_{D-2} c_{D-1} - c_{D-1}^3.$$

   - **Key reduction for `quotTrace_X` at basis index $k = D + 1$ (L924):** Let $q_0 := e_3 - c_{D-1} e_2$, form $u_0 := e_2 e_{D+1} - q_0 f$, and then form $r := u_0 - ([e_D]\, u_0)\, f$. Because $\mathrm{coeffE}(e_3 f, m) = c_{m-3}$ for all $m \ge \max(D, 3)$ (the $aX$ and $b$ terms in $H(X) f_{\mathrm{snd}}$ shift pole order by $-4$ and $-6$, probing only zero coefficients above $D$), $u_0$ already cancels all basis indices $> D + 1$ with $[e_{D+1}]\, u_0 = -c_{D-2} + c_{D-1}^2$, while subtracting $([e_D]\, u_0)\, f$ eliminates the $e_D$ component without altering $[e_{D+1}]$, giving diagonal entry $-c_{D-2} + c_{D-1}^2$. Together with the diagonal entry $-c_{D-2}$ at $k = D - 2$ (and $0$ elsewhere), the trace is $-2 c_{D-2} + c_{D-1}^2$ for all $D \ge 2$.
   - **Reduction for `quotTrace_Y` (L1019):** Reducing $e_3 e_k \bmod (f)$ at the at most three contributing basis indices $k \in \{D-3, D-1, D+1\}$ yields diagonal entries $-c_{D-3}$, $-c_{D-3} + c_{D-2} c_{D-1}$, and $-c_{D-3} + 2 c_{D-2} c_{D-1} - c_{D-1}^3$ (for $D \ge 3$, with $c_1 = 0$ handling $D = 4$; and $0$ for $D = 2$), summing to the closed form above.

---

## 3. Elementary Ideal Factorization, Frobenius Descent, & Vanishing $c_d = 0$ (`EllipticWeil/TraceWeilFence1.lean`, lines 1245–4180)

Via the canonical $K$-algebra isomorphism $A_K \xrightarrow{\sim} W.\mathrm{CoordinateRing}$ (`toCoordRing`) and maximal point ideals $\mathfrak{m}_P = \langle X - x_P, Y - y_P \rangle$ (`ptIdeal P`), define $I(D) = \prod_{P \in D} \mathfrak{m}_P$ (`divIdeal D`) and $\mathrm{divSum}(D) = \sum_{P \in D} P \in E(K)$ for effective affine divisors $D : \mathrm{Multiset}(\mathrm{AffPt}(a, b))$:

1. **Unique Factorization (`AffPt.divIdeal_injective`, L1605):** Cancellation via Mathlib's `XYIdeal_neg_mul` ($\mathfrak{m}_{-P}\mathfrak{m}_P = (X - x_P)$) in the integral domain $W.\mathrm{CoordinateRing}$.
2. **Forward Construction & Point-Sum Trace Equivalence (`AffPt.exists_monic_of_divSum_eq_zero`, L1745):** Whenever $\mathrm{divSum}(D) = O$, induction on $|D|$ using `XYIdeal_mul_XYIdeal`, `quotTrace_mul`, and `quotTrace_X`/`quotTrace_Y` constructs a monic $f \in A_K$ of degree $|D|$ with $(f) = I(D)$ and
   $$\mathrm{quotTrace}(f, e_2) = \sum_{P \in D} P.x, \qquad \mathrm{quotTrace}(f, e_3) = \sum_{P \in D} P.y.$$
3. **Surjective Factorization over Algebraically Closed $L$ (`AffPt.exists_divIdeal_eq_span`, L2141):** For $\mathrm{char}\, L \ne 2$ and $\Delta \ne 0$, every nonzero $f \in A_L$ satisfies $(f) = I(D)$ for some $D$ with $|D| = \deg_\infty f$ and $\mathrm{divSum}(D) = O$. Ramified tangents ($y_Q \ne 0$) are handled with zero derivatives via the polynomial identities $2 y_Q (Y - L(X)) = (X + 2 x_Q)(X - x_Q)^2 - (Y - y_Q)^2 \in \mathfrak{m}_Q^2$ and $H(X) - L(X)^2 = (X - x_Q)^2(X + 2 x_Q - \ell^2)$; smooth 2-torsion points ($y_Q = 0$) use $3 x_Q^2 + a \ne 0$.
4. **Frobenius-Descent Bijection (`divEquivParam`, L3783) & Complete Divisor-Character Vanishing (`divCharSum_eq_zero_of_eta_ne_zero` at L3972, `divCharSum_eq_zero_of_eta_eq_zero` at L4083):**
   For every $d \ge 1$, Frobenius-invariant effective affine divisors of degree $d$ over $L = \overline{\mathbb{F}_p}$ biject explicitly onto
   $$\mathrm{MonicDeg}(a, b, d) \;\sqcup\; \bigsqcup_{Q \in E_{\mathrm{aff}}(\mathbb{F}_p)} \mathrm{MonicDegVanish}(a, b, d+1, -Q),$$
   preserving $(x, y)$ sums via `quotTrace_X` and `quotTrace_Y`. Translating the single free coefficient $c_{D-3}$ (for $\eta \ne 0, d \ge 5$) or $c_{D-2}$ (for $\eta = 0, \xi \ne 0, d \ge 4$) by $t \in \mathbb{F}_p$ adds $-3\eta t$ or $-2\xi t$ to the character phase (with nonzero coefficients $-3\eta$ and $-2\xi$ since $p \ge 5$, hence nonzero phase shift for every $t \ne 0$). In the vanishing-at-$-Q$ summands (`TraceWeilFence1.lean:4026` and `4131`), the same translation of $c_{D-3}$ or $c_{D-2}$ is paired with a compensating constant-term adjustment to $c_0$ so vanishing at $-Q$ is preserved without altering the trace-determining top coefficients, collapsing the degree-$d$ divisor sum $c_d = 0$ for all $d \ge 5$ ($\eta \ne 0$) and all $d \ge 4$ ($\eta = 0, \xi \ne 0$).

---

## 4. Finite `PowerSeries ℂ` Euler Product, Newton's Identities, & Fence 1 (`EllipticWeil/TraceWeilFence1.lean`, lines 4185–5680)

1. **Fixed Subfields (`twistedEllipticSumSeq_eq_fixPt_sum`, L4427):** Identifying $K_m = \{z \in L : z^{p^m} = z\} \cong \mathrm{GaloisField}\, p\, m$ rewrites $S_m(\xi, \eta)$ as a sum over Frobenius-fixed points $\mathrm{FixPt}(m)$.
2. **Finite Truncated Euler Product (`divCharSum_newton_rec`, L5346):** Forming the finite product $F_N(T) = \prod_{\deg \mathfrak{p} \le N} \sum_{m \ge 0} \chi(\mathfrak{p})^m T^{m \deg\mathfrak{p}} \in \mathbb{C}\llbracket T \rrbracket$ over Frobenius orbits of degree $\le N$ and applying the formal Euler operator $\Theta(F)_n = n F_n$ proves Newton's identities $d\, c_d = \sum_{k=1}^d S_k(\xi, \eta)\, c_{d-k}$ for all $d \ge 1$ with zero infinite products or analytic $\log/\exp$.
3. **Algebraic Root Extraction (`exists_roots_of_newton_rec` at L5478, `exists_Lpoly_roots_of_eta_ne_zero` at L5649, `exists_Lpoly_roots_of_eta_eq_zero` at L5665):** Factoring the reciprocal polynomial $\sum_{d=0}^{D_{\max}} c_d Z^{D_{\max}-d}$ over $\mathbb{C}$ extracts the finite root multiset $R$ (`R.card ≤ 4` for $\eta \ne 0$, `R.card ≤ 3` for $\eta = 0, \xi \ne 0$) satisfying $S_m(\xi, \eta) = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$, completely discharging Fence 1.

---

## 5. Cofactor-1 Bijection, Bitcoin `secp256k1`, and `NIST P-521` Capstone (`Solution.lean`, `Secp256k1.lean`, `ECPP.lean`, `P521.lean`)

1. **Cofactor-1 Sum Bijection (`shortWeierstrass_cofactor_one_card_and_sum` in `TraceWeilFence1.lean`):**
   Given a smooth curve $E/\mathbb{F}_p$ ($p \ge 5$), a generator $G \ne 0$ of prime order $n$ with $n \cdot G = 0$, and the **explicit Hasse upper-margin hypotheses** $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$, Hasse's upper bound $|E(\mathbb{F}_p)| \le p + 1 + 2\sqrt{p}$ (from `WeilCharSumEngine.norm_sum_quadraticChar_eval_le`) forces $|E(\mathbb{F}_p)| < 2n$. Since $n \mid |E(\mathbb{F}_p)|$, the cofactor is $1$ ($|E(\mathbb{F}_p)| = n$), so $k \mapsto k \cdot G$ bijects $(\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ onto $E_{\mathrm{aff}}(\mathbb{F}_p)$. *(Note: prime order and cofactor $1$ alone do not imply $p + 1 \le 2n$ for tiny primes—for instance $y^2 = x^3 + 4$ over $\mathbb{F}_7$ is smooth of prime order $n = 3$ while $p + 1 = 8 > 6 = 2n$—so the two Hasse-margin inequalities are carried explicitly in `cofactor_one_expSum_sharp_weil` and `nist_type_a_neg3_expSum_sharp_weil`.)*
2. **Bitcoin's Literal `secp256k1` (`EllipticWeil/Model.lean` + `EllipticWeil/Secp256k1.lean`):**
   Kernel-verified Pocklington primality of $p = 2^{256} - 2^{32} - 977$ and $n$, nonsingularity $\Delta = -21168 \ne 0$, verified zero-inversion Jacobian scalar multiplication $n \cdot G = 0$, and `decide`-verified Hasse margins instantiate `cofactor_one_expSum_sharp_weil` directly.
3. **Literal `NIST P-521` Capstone (`EllipticWeil/Model.lean` + `EllipticWeil/ECPP.lean` + `EllipticWeil/P521.lean`):**
   Kernel-verified Lucas–Lehmer primality of $p_{521} = 2^{521} - 1$ (`p521_p_prime`), nonsingularity $\Delta \ne 0$, verified zero-inversion $a = -3$ Jacobian scalar multiplication $p_{521,n} \cdot G = 0$ (`p521_n_nsmul_G`), Ben Carman's 27-step Goldwasser–Kilian ECPP proof of `Nat.Prime p521_n` (`p521_n_prime`), and `decide`-verified Hasse margins instantiate `nist_type_a_neg3_expSum_sharp_weil` unconditionally in `p521_expSum_sharp_weil`.

---

## 6. Headline Theorem Index (`Challenge.lean` & `Solution.lean`)

| Declaration in `EllipticWeil` | Module | Statement Summary |
| --- | --- | --- |
| `elliptic_expSum_sharp_weil_eta_ne_zero` | `Solution.lean` | $\|S_m(\xi, \eta)\| \le 4 p^{m/2}$ ($\forall m \ge 1$) and $\|S_1(\xi, \eta)\| \le 4\sqrt{p}$ for every prime $p \ge 5$, smooth $E/\mathbb{F}_p$, and $\eta \ne 0$ |
| `elliptic_expSum_sharp_weil_eta_eq_zero` | `Solution.lean` | $\|S_m(\xi, 0)\| \le 3 p^{m/2}$ ($\forall m \ge 1$) and $\|S_1(\xi, 0)\| \le 3\sqrt{p}$ for every prime $p \ge 5$, smooth $E/\mathbb{F}_p$, and $\xi \ne 0$ |
| `cofactor_one_expSum_sharp_weil` | `Solution.lean` | Explicit $\exp(2\pi i(\xi x(kG) + \eta y(kG))/p)$ bound ($\le 4\sqrt{p}$ or $3\sqrt{p}$) over $k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ for prime-order curves satisfying $p+1 \le 2n$ and $4p < (2n-(p+1))^2$ |
| `nist_type_a_neg3_expSum_sharp_weil` | `Solution.lean` | Specialization of `cofactor_one_expSum_sharp_weil` to general NIST-type $y^2 = x^3 - 3x + b$ curves |
| `secp256k1_expSum_sharp_weil_eta_ne_zero` | `Solution.lean` | Unconditional $\le 4\sqrt{p}$ bound on Bitcoin's literal `secp256k1` ($\eta \ne 0$, over `Icc 1 (n - 1)`) |
| `secp256k1_expSum_sharp_weil_eta_eq_zero` | `Solution.lean` | Unconditional $\le 3\sqrt{p}$ bound on Bitcoin's literal `secp256k1` ($\eta = 0, \xi \ne 0$, over `Icc 1 (n - 1)`) |
| `secp256k1_expSum_sharp_weil` | `Solution.lean` | Unified unconditional $\le 4\sqrt{p}$ / $3\sqrt{p}$ bound on Bitcoin's literal `secp256k1` in explicit `Complex.exp` form over $k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}$ |
| `p521_expSum_sharp_weil` | `Solution.lean` | Unified unconditional $\le 4\sqrt{p}$ / $3\sqrt{p}$ bound on literal `NIST P-521` ($p = 2^{521} - 1$, $a = -3$, ECPP-prime $n$) in explicit `Complex.exp` form over $k \in (\mathbb{Z}/p_{521,n}\mathbb{Z}) \setminus \{0\}$ |

---

## 7. Verification Command

```sh
LEAN_NUM_THREADS=2 lake build Challenge
LEAN_NUM_THREADS=2 lake build --wfail EllipticWeil Solution Audit
lake env lean Audit.lean
```
