# Skeptical Mathematical & Cryptographic Audit: `evtrapper.com/secp256k1notes`

**Target audited:** [`https://evtrapper.com/secp256k1notes`](https://evtrapper.com/secp256k1notes) (two 3-page Lean 4 technical notes dated 12 Dec 2026) and its linked companion monograph [`https://evtrapper.com/secp256k1`](https://evtrapper.com/secp256k1) (158 pages, 8 Dec 2026).  
**Standalone verification script:** [audit_evtrapper.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/evtrapper_secp256k1notes_audit/audit_evtrapper.py) (pure Python stdlib, runs in ~1s).

---

## Executive Verdict

- **Not a crank ECDLP attack.** EVTRAPPER is a **defensive lower-bound research effort** proving restrictions on low-degree Boolean polynomials, small circuits, and rational maps attempting to invert `secp256k1` scalar multiplication. Its tone and scope disclaimers are unusually disciplined (repeatedly stating that none of these results yield practically prohibitive circuit bounds, unrestricted transformer impossibility, or general ECDLP lower bounds).
- **The core mathematics checks out — and two techniques are genuinely useful for `rhofloor` Track 1:**
  1. **Elementary Bombieri–Stepanov / Lang-isogeny elimination of étale cohomology (Note 2, §2.2):** Writing the Lang isogeny $x(\Phi(P) - P) = z$ as an explicit monic polynomial $U_z(Y)$ paired with the Artin–Schreier $y$-cover $B_z(Y)$ and descending via Bombieri's Galois-twist inequality gives a **concrete blueprint for formalizing `rhofloor` Track 1's genus-4 `14√p` Lang-sheaf bound in Lean 4 without Mathlib étale cohomology**.
  2. **Sign-preserving modulated Jackson parity kernel + pointwise minorant (Main paper, §§58.2–58.3, 64.4):** Achieves $0 < (-1)^t R_q(t) \le 1$ *everywhere* (including wraparound $t = 0, q-1$) with $\|R_q\|_A \approx 4.50$ instead of $\frac{2}{\pi}\ln q \approx 113$, allowing character sums on $2^t$-fold covers up to $r = 16$ ($t = 4$).
- **Major red flag (Verification Opacity):** Neither Lean source code nor `.olean` files nor `.zip` archives are publicly downloadable (all probed paths return HTTP 403; only SHA-256 hashes are published). Without the Lean files, the claimed kernel verification of `K1Lower.mask_exclusion` — and specifically how the 254 upper scalar bits are handled without `native_decide` — **cannot be independently verified**.
- **Cryptographic/complexity impact is tiny and hits hard walls:**
  - The Lean notes only prove exact $\mathbb{F}_2$-algebraic degree **$\ge 4$** (a constant floor of 4 out of 257; even a 9-bit toy curve $p = 349, n = 313$ already has exact bit degrees `[4,4,5,5,5,5,5,5,5]`), with zero approximate-prediction bound.
  - The 158-page paper's headline numbers (**258 AND gates**, **411 fan-in-2 gates**, **97.02% cubic / 99.3196% quartic accuracy**, **Gowers $U^4 < 0.664938$**, **algebraic immunity $\ge 5$**) hit hard mathematical ceilings: the multiquadratic $2^t$-cover explodes past $\sqrt{p}$ at $t = 5$ (quintics), the Cauchy–Schwarz incidence method has an *intrinsic random-oracle ceiling* of $\ge 97.01\%$ (cubic) / $\ge 99.20\%$ (quartic), and the $U^4$ LP stalls at $0.665$ vs. the needed $0.125$–$0.25$.

---

## 1. Inventory of What Is Actually on the Site

`https://evtrapper.com/secp256k1notes` is a static page hosting base64 PNG first-page previews and links to **two 3-page PDFs** (both dated 12 Dec 2026), plus a header link to the **158-page companion monograph** (8 Dec 2026):

| Document | Core Claim | Public Code / Proof Files? |
|---|---|---|
| **Note 2:** `secp256k1_cubic_exclusion.pdf` (3 pp.) | **Theorem 1 (`K1Lower.mask_exclusion`):** For all $2^{256}-1$ nonzero masks $M(d) = a \cdot \mathrm{bits}_{256}(d)$ and $c \in \{0,1\}$, no exact Boolean polynomial $P(X) \oplus (s \wedge Q(X))$ of total degree $\le 3$ ($\deg P \le 3, \deg Q \le 2$) in compressed pubkey bits $(X(d), s(d))$ equals $M(d) \oplus c$ on all $1 \le d < n$. Claimed Lean 4.36.0 kernel-verified (standard axioms only, zero geometric hypotheses) by discharging `K1Single.Lower` via Bombieri–Stepanov. | **No.** SHA-256 commitments only (`K1_R3_LOWER_FIX1.zip`, `PointBoolean.olean`, etc. not hosted). |
| **Note 1:** `secp256k1_ECDLP_cubic_exclusion.pdf` (3 pp.) | **Corollaries 1–4:** Immediate 2-line specializations of Note 2 Theorem 1: individual scalar bits ($a = e_i$), full 256-bit inverse, invertible $\mathbb{F}_2$-affine recodings $z(d) = Lb(d) \oplus v$ ($a = \ell_i \neq 0$), and binary reflected Gray code all require exact $\mathbb{F}_2$-degree $\ge 4$. | **No.** SHA-256 commitments only (`ECDLP.lean`, `ECDLPAffine.lean`, `.olean` hashes). |
| **Main Paper:** `secp256k1` (158 pp., 71 sections) | Conditional higher-genus character-sum, Boolean spectral, circuit, and GLV analysis: orientation $AI_S(g) \ge 5$, cubic/quartic accuracy $<97.02\%$ / $<99.3196\%$, global cubic separation $W \cap P_3 = \{0\}$, 141-dim quartic-separated mask subspace, $258$ AND gates, $411$ fan-in-2 gates, $U^4 < 0.664938$, GLV lattice digit uniformity for 251 orientation patterns, rational inversion depth $\ge 251$. | **No.** References private local verification archives by hash. |

---

## 2. Toy-Curve & Independent Verification Results (`audit_evtrapper.py`)

Every concrete algebraic, analytic, and combinatorial mechanism claimed across the notes and main paper was tested independently in [audit_evtrapper.py](file:///home/futurepaul/.t3/projects/rhofloor/sketches/frontier_tracks/evtrapper_secp256k1notes_audit/audit_evtrapper.py):

### Test 1 — Note 2 §2.2 Lang-Isogeny & Artin–Schreier System ($B_z(Y), U_z(Y)$)
Note 2 defines $z_i = r^p - r + i$ ($0 \le i < 8$), $D(Y) = Y^p - Y$, $H(Y) = Y^3 + 7$, and adjoins the distinct roots of $(Y - r)\prod_{i=0}^7 B_{z_i}(Y) U_{z_i}(Y)$ where:
$$B_z(Y) = D(Y)^2 - (z^3 + 7), \qquad U_z(Y) = \left(H(Y)^{(p-1)/2} + 1\right)^2 H(Y) - (z + Y^p + Y) D(Y)^2.$$

- **Exact algebraic identity:** Writing $P = (Y, W)$ with $W^2 = H(Y)$, $W^p + W = W(H(Y)^{(p-1)/2} + 1)$, so $U_z(Y) = 0$ is literally the cleared-denominator equation for $x(\Phi(P) - P) = z$ (the **Lang isogeny** $L = \Phi - \mathrm{id}_E$!). The $Y^{3p}$ leading terms cancel identically, leaving a **monic** polynomial of degree $2p + 1$.
- **Verified on $y^2 = x^3 + 7$ at $p = 13$ ($n = 7$), $p = 43$ ($n = 31$), and $p = 349$ ($n = 313$):**
  - $\deg U_z = 2p + 1$ and monic: **PASS** for all tested $z$.
  - $U_z(Y)$ factors identically as a **$z$-independent $\mathbb{F}_p$-polynomial of degree $2p - n + 1$** (double roots at every $Y \in \mathbb{F}_p$ where $Y^3 + 7$ is a non-square) times a degree-$n$ Lang-fiber polynomial $U_z^{\mathrm{prim}}(Y)$: **PASS** (`20+7=27`, `56+31=87`, `386+313=699`).
  - **Subtlety caught & confirmed over $\mathbb{F}_{p^2}$:** On its own, $U_z(Y)$ **leaks quadratic-twist solutions** on every non-square $z$ (`96/96` at $p = 13$, `966/966` at $p = 43$), and has 1 root in $\mathbb{F}_p$ whenever $z = x(-2P)$ for $P \in E(\mathbb{F}_{p^2})$ with $x(P) \in \mathbb{F}_p$. However, intersecting with $B_z(Y) = 0$ forces $z^3 + 7 = y^2$ to be a square in $\mathbb{F}_{p^m}$ with $\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}(y) = 0$, **killing 100% of twist leakage** (`169/169` at $p = 13$ and `1849/1849` at $p = 43$ exact equivalence with $\mathrm{Tr}(y) = 0 \wedge \mathrm{Tr}_E(z, y) = \mathcal{O}$).
  - **Why Bombieri–Stepanov gives a sharp $m = 1$ bound despite arbitrary $C, d_0, L$:** Note 2's descent inequality $qg \le Th + b_0(q + C_0 s) + eg$ ($b_0 = g - h$) simplifies directly to $q \le T + \frac{b_0 C_0 + eg}{h} s$, proving $p^m \le \mathrm{fieldCount}(m) + C p^{m/2}$ along $m = d_0 k$ ($k \ge L$). Because every L-function root multiset satisfies $\sum_{\chi \neq 1}\sum_j \alpha_{\chi, j}^m = p^m - \mathrm{fieldCount}(m) + O(1)$, a one-sided upper bound $\le C p^{m/2}$ along *any* arithmetic progression $m = d_0 k$ forces $|\alpha_{\chi, j}| \le \sqrt{p}$ for every root (by Dirichlet simultaneous approximation), recovering the sharp $\mathbb{F}_p$ ($m = 1$) Weil bound with zero loss from $C$ or $d_0$. This is textbook Bombieri (1973) / Stepanov (1969) / Schmidt (1976).

### Test 2 & Test 7 — Negation Reduction, Carry Identity, and Exact Toy Degrees
- Verified the exact carry identity $D_j(d) = b_j(d \oplus (n - d)) = b_j(n) \oplus \mathbf{1}[(d \bmod 2^j) > (n \bmod 2^j)]$ on $p \in \{43, 67, 79, 97, 211, 349\}$: **100% PASS**.
- On `p = 349, n = 313` (a 9-bit non-anomalous `secp256k1` analog with $n \equiv 1 \pmod 8$):
  - $D_0 \equiv 1$, $D_1 \equiv 0$, and all 7 upper carry functions $D_2, \dots, D_8$ are linearly independent modulo all degree-$\le 2$ monomials in $X$ (`rank = 45 + 7 = 52`).
  - Exact minimum $\mathbb{F}_2$-degrees of $b_0, \dots, b_8$ are already `[4, 4, 5, 5, 5, 5, 5, 5, 5]` (out of 10 input bits).
- Fun edge-case sanity check: on `p = 43, n = 31` (Mersenne $n = 2^5 - 1$), $d \oplus (n - d) \equiv 31$ is all-ones, so every bit has degree 2! The negation-reduction argument genuinely relies on $n$ not being Mersenne (on `secp256k1`, $D_2, \dots, D_{255}$ are all nonconstant).

### Test 3 — Multiquadratic Shifted Curve $C_r : y_i^2 = (x + a_i)^3 + 7$ & Lang-Sheaf Bound $D_r\sqrt{p}$
- Checked Riemann–Hurwitz and Grothendieck–Ogg–Shafarevich by hand:
  - Because $n$ is odd prime, $x^3 + 7$ is irreducible over $\mathbb{F}_p$, and distinct translates have unequal $x^2$-coefficients so their geometric root sets are disjoint.
  - $2g - 2 = 2^{r-1}(3r - 3)$, $2^{r-1}$ points above $\infty$, Swan conductor $\le 3$ $\implies$ $D_r = 2^{r-1}(3r + 1)$.
  - Note: At $r = 2$, $D_2 = 14$ — **identical** to `rhofloor` Track 1's `14√p` genus-4 Lang-sheaf bound, and EVTRAPPER's §59.2 / §66.6 involution proof (`y_i -> -y_i` isolates $(f_i^*\mathcal{L}_{c_i})^2$, forcing $c_i = 0$ for odd prime $n$) is the exact $r$-fold generalization of Track 1's argument!
- Verified exact mixed and scalar-only character sums on $p = 79$ ($n = 67$) and $p = 211$ ($n = 199$) for $r = 2, 3, 4$: **all well inside $D_r \sqrt{p}$** (`max = 39.34` vs `D_4*sqrt(211) = 1510.69`).

### Test 4 & Test 7 — Sign-Preserving Jackson Kernel $R_q(t)$, Minorants, and §§57–59 Constants
- **Exact sign preservation verified (`q = 199, L = 4` and `q = 1009, L = 20`):**
  - $0 < b(t) R_q(t) \le 1$ at **every** $0 \le t < q$, matching §58.2's closed formula to `1.3e-14`. Wrapping pairs $\pm s$ cancel identically; unwrapped pairs add $2 J_L(s)\cos(\pi s/q) \ge 0$.
- **Independent recomputation of `secp256k1` constants matches the paper:**
  - At $L = 256$: $S_{256} = \|R\|_A = 4.495557$ (paper: `< 4.495560`), $Q_{256} = \|R^2\|_A = 1.995318$ (paper: `< 1.995347`), $c_{256} = \mathbb{E}[R^2] = 0.9976591$ (paper: `> 0.9976313`).
  - §58.4 ($r = 16, m = 4, L = 256$, $AI_S(g) \ge 5$): `lower_count/p = 1.3225e-11` (paper: `> 1.32e-11`).
  - §59.3 ($r = 8, t = 3, k = 32$, 3 low masks): `|cond 8-pt signed product| <= 0.008895` (paper: `< 0.008906`).
  - §64.4 minorant $h(u) \ge 1 - \sqrt{u}$ on $[0, 1]$: holds everywhere (min gap `0` at $u = 1$).
- **Hard ceiling exposed on the 97.02% / 99.3196% accuracy method (`Test 4E`):**
  - Even for an **ideal random oracle** with exact density $L_t = \mu_0 / (2 \cdot 2^t)$ and ideal $\mathrm{Var}(D_t)$, the Cauchy–Schwarz cube-incidence inequality $L_t \le e \mu_0 + \sqrt{e(1-e)\mathrm{Var}(D_t)}$ can **never** prove cubic accuracy below **97.01%** ($e \le 0.02992$) or quartic accuracy below **99.20%** ($e \le 0.00795$).

### Test 5 — Section 68.1 Canonical GLV Lattice Digit Law
- Verified EVTRAPPER's Gauss-reduced `secp256k1` GLV lattice basis `u, v`: exact $\det(u, v) = n_{\text{secp}}$, exact $b \equiv \lambda a \pmod n$, torus boundary shift $4(dx + dy) \approx 1.38 \times 10^{-38} \approx 2^{-125.77}$.
- Verified the bit-by-bit carry-inversion uniqueness theorem ($a + (a \oplus x) + (a \oplus y) + k \equiv 0 \pmod{2^r}$ has a unique solution $a$ for all $x, y \in [0, 2^r)$, $k \in \{1, 2\}$) exhaustively for $r = 1, \dots, 6$: **100% PASS**.

---

## 3. Triage: Useful vs. Repackaged vs. Walls / Red Flags

### A. Genuinely Useful / Interesting (Connections to `rhofloor`)
1. **Lean 4 formalization blueprint for `rhofloor` Track 1 (`FixedGenWeilTransferFloor.lean`):** Note 2 §2.2's explicit $(B_z, U_z)$ polynomial system + Bombieri–Stepanov + Galois descent shows how to prove our Track 1 `14√p` genus-4 Lang-sheaf bound **unconditionally in Lean 4** without waiting for étale cohomology in Mathlib. Doing it at $r = 2$ (two shifts $z_0, z_1$) is dramatically smaller than Note 2's $r = 8$.
2. **Sign-preserving modulated Jackson kernel $R_q(t)$ + pointwise minorants (§§58.2–58.3, 64.4):** Directly relevant if Track 1 Phase 2 pushes beyond $r = 2$ (sign-rank / depth-2 `TC⁰`) toward $r = 4, 8, 16$ higher-order $U^d$ / low-degree PTF / Boolean degree barriers where naive $\frac{2}{\pi}\ln p$ completion blows up exponentially.
3. **Orthogonality to Track 1:** $\mathbb{F}_2$-algebraic degree (EVTRAPPER) and sign-rank / depth-2 `TC⁰` (`rhofloor` Track 1) are genuinely **incomparable** models (cubic $\mathbb{F}_2$-polynomials can have exponential sign-rank, while a single threshold gate has $\mathbb{F}_2$-degree $\approx 256$).
4. **Clean GLV pair-word uniformity (§68.1):** Elementary, exact, and directly verified; shows top-$r$-bit XOR differences across the 3-element GLV orbit $(e, \lambda e, \lambda^2 e) \bmod n$ are uniform to $O(2^{r - 126})$ TV distance.

### B. Known / Standard Textbook Facts Repackaged
- **Rational inversion $m(m-1) \le 4DN$ and arithmetic circuit depth $\ge 251$ (§4):** Standard Lange–Winterhof (2002/2003) & Satoh (2005/2006) translation-difference method (`rhofloor` Track 2 already goes beyond single rational maps to routed multi-bucket solvers).
- **258 AND gates (§59.5):** Standard Boyar–Peralta–Pochuev / Find–Boyar degree-span argument ($256 + 2 = 258$ for 256 outputs — trivial linear $n + 2$).
- **411 fan-in-2 Boolean gates (§67.1):** $1.605 \times 256$ gates for a 256-output map (256 designated output gates + 155 internal gates) via a long star-forest / read-once-cone gate-elimination chain — mathematically intricate but cryptographically negligible.
- **Note 1 (`secp256k1_ECDLP_cubic_exclusion.pdf`):** Packaged as a separate 3-page paper, but its four corollaries are trivial 2-line instantiations of Note 2 Theorem 1.

### C. Red Flags, Unverifiable Gaps, and Dead Ends (Walls)
1. **Closed-source Lean proof (Critical Audit Red Flag):** Publishing SHA-256 hashes of `.zip` and `.olean` files proves *commitment*, not correctness. Without inspecting `ECDLP.lean`, `PointBoolean.lean`, and `Upstream Ordinary`, an independent auditor cannot verify:
   - that the formalized `secp256k1` parameters, bit encoding, and `U17Boolean.Poly`/`Split` match the prose without vacuous premises;
   - **how the 254 upper scalar bits were certified in Lean 4 without `native_decide`** (in the main paper §59.1, those 254 bits relied on a $33,982 \times 33,151$ C++ $\mathbb{F}_2$ rank matrix — far too large for pure Lean kernel reduction — yet Note 2 does not explain how `Upstream Ordinary` bridges them without `native_decide`);
   - that the upstream "meta-level helpers" flagged by the author's own prohibited-token scan do not affect soundness.
2. **Hard degree-4 wall for $2^t$-fold covers:** At $t = 4$ ($r = 16$), the minorant beats $\sqrt{p} \approx 2^{128}$ by only $\sim 56\times$ (`8.82e-7` vs `1.56e-8`). At $t = 5$ ($r = 32$, quintics), $D_{32} T^{32} \sim 10^{44} \gg \sqrt{p} \approx 3.4 \times 10^{38}$ — a **hard exponential wall** preventing even degree-5 exclusion on 256-bit curves.
3. **Dead end on Gowers $U^4$ via reflection-positivity LPs:** Stalls at $U^4 < 0.664938$ vs. the needed $0.125$–$0.25$ threshold; the dense binary XOR remainder is not controlled by additive/curve translations (a real wall between $\mathbb{F}_p$-addition and $\mathbb{F}_2^{256}$-XOR).
4. **Dead end on cube-incidence accuracy bounds:** Intrinsic random-oracle ceiling at $\ge 97.01\%$ (cubic) and $\ge 99.20\%$ (quartic), nowhere near the true $50\%$ unpredictability.
5. **No real constraint on transformers or ECDLP algorithms:** Neither $\deg_{\mathbb{F}_2} \ge 4$ nor $411$ gates nor $AI \ge 5$ constrains modern neural networks, Pollard rho, or non-generic ECDLP algorithms.
