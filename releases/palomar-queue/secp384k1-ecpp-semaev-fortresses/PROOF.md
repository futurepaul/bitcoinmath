# Mathematical Proof Exposition & 49-Theorem Concordance (`secp384k1-ecpp-semaev-fortresses`)

This document provides the complete mathematical proof architecture and theorem-by-theorem concordance for [`Solution.lean`](./Solution.lean) (49 unconditional headline theorems in namespace `Secp384k1Fortress`, verified against [`Challenge.lean`](./Challenge.lean) by [`Audit.lean`](./Audit.lean) strictly within `[propext, Classical.choice, Quot.sound]`).

---

## Section 1: Pocklington Base Primes & Exact Multiplicative-Order Certification

### 1.1 Pocklington Primality Tree (`32` Base/Intermediate Nodes + `2` Giant 1-Step Links)
Using `Secp384k1Fortress.Primality.pocklington_single` and `pocklington_prime` (following Pocklington 1914):
- If $1 < m$, $m - 1 < 2^{\text{fuel}}$, $F = \prod q_i^{e_i} \mid (m - 1)$ with $m < F^2$, every $q_i$ is prime, $a^{m-1} \equiv 1 \pmod m$, and $\gcd(a^{(m-1)/q_i} - 1, m) = 1$ for every $q_i$, then $m$ is prime.
- In [`Secp384k1Fortress/Secp384k1ECPP.lean`](./Secp384k1Fortress/Secp384k1ECPP.lean), all 32 base/intermediate primes ($\le 56$ bits, including $1948091 \mid \text{roasbeefLeanCert384k1.n} - 1$) reduce to 20 leaf primes $\le 27,283$ discharged unconditionally by `norm_num`.

### 1.2 Exact Multiplicative-Order Criterion (`orderOf_eq_of_factorProd`)
Given $1 < m$, $0 < d < 2^{\text{fuel}}$, and a prime-power list `qs` with `factorProd qs = d` and every $q \in \text{qs}$ prime:
1. `powModFuel fuel a d m = 1` implies $(a : \mathbb{Z}/m\mathbb{Z})^d = 1$, hence $\operatorname{ord}_m(a) \mid d$.
2. For each prime $q \mid d$, $v_q(\operatorname{ord}_m(a)) < v_q(d)$ would force $\operatorname{ord}_m(a) \mid d/q$, hence $(a : \mathbb{Z}/m\mathbb{Z})^{d/q} = 1$, contradicting `powModFuel fuel a (d / q) m ≠ 1` (remainder $< m$).
3. Therefore $v_q(\operatorname{ord}_m(a)) = v_q(d)$ for all primes $q$, so $\operatorname{ord}_m(a) = d$.

---

## Section 2: Upgrade B7 — Unconditional Primality of All 18 Giant `secp384k1` Primes

### 2.1 Goldwasser–Kilian ECPP Step (`Secp384k1Fortress.ECPP.ecpp_step_of_check`, Ben Carman)
Following Goldwasser & Kilian (1999, *J. ACM* 46(4), 450–472, [DOI](https://doi.org/10.1145/320211.320213)): for any odd $m > 1$ with $\gcd(m, 6) = 1$, nonsingular curve $E : y^2 = x^3 + ax + b \pmod m$, on-curve point $P = (p_x, p_y)$, and certified prime $q$ with $4m < (q - 1)^2$:
- Compute $Q = s \cdot P$ and $R = (q - 1) \cdot Q$ via denominator-accumulating Jacobian arithmetic `jacSMulC`.
- If $\gcd(d_1, m) = \gcd(Q_z, m) = \gcd(d_2, m) = \gcd(R_z, m) = 1$ and $R = -Q$ projectively, then assuming for contradiction that $m$ is composite, modulo its smallest prime factor $r = \operatorname{minFac}(m) \le \sqrt{m}$, $Q$ projects to a nonzero point of exact prime order $q$ on $E(\mathbb{F}_r)$.
- By the elementary bound $|E(\mathbb{F}_r)| \le 2r + 1$, we obtain $q \le 2r + 1 \implies (q - 1)^2 \le 4r^2 \le 4m$, contradicting $4m < (q - 1)^2$. Thus $m$ is prime.

### 2.2 Three Algebraic Compressions Yielding 91 Unique ECPP Steps + 34 Pocklington Steps
1. **Literal-Curve 1-Step `c.n → c.p` Link (All 5 Curves):**
   Because every `secp384k1` candidate $c$ is a prime-order $j = 0$ curve $y^2 = x^3 + c.b \pmod{c.p}$ with $4 c.p < (c.n - 1)^2$ ($386$ bits vs. $768$ bits), exhibiting a single generator $G = (p_x, p_y)$ on $y^2 = x^3 + c.b \pmod{c.p}$ with $s = 1, q = c.n$ reduces `Nat.Prime c.p` directly to `Nat.Prime c.n` in **1 ECPP step**:
   - `roasbeefTwistOptB11` ($b = 11$): $p_x = 2$
   - `callebtc384k1` ($b = 10$): $p_x = 4$
   - `roasbeefMain384k1` ($b = 7$): $p_x = 1$
   - `roasbeefSmallC384k1` ($b = 7$): $p_x = 1$
   - `roasbeefLeanCert384k1` ($b = 7$): $p_x = 1$
2. **1-Step Pocklington `q → c.n` for Both Completely-Factored Orders:**
   - $\text{roasbeefTwistOptB11.n} - 1 = 16 \cdot 3 \cdot 49 \cdot q_{373}$ with $q_{373}^2 > 2^{744} > n$ (witness $a = 2$).
   - $\text{roasbeefLeanCert384k1.n} - 1 = 4 \cdot 3 \cdot 7 \cdot 1571 \cdot 15937 \cdot 1948091 \cdot q_{333}$ with $q_{333}^2 > 2^{664} > n$ (witness $a = 2$).
3. **Shared `D = -3` CM Tail on `roasbeefMain384k1`:**
   Because $n = N(\pi - 1)$ and $E_3 = 3 \cdot q_{\text{Tw}} = N(\pi + 1)$ share the $D = -3$ sextic-twist norm $N(\pi + \omega^2)$ (differing only by a factor of $3$ in the cofactor $s = 12584942076$ vs. $s = 4194980692$), both `roasbeefMain384k1.n` and `qTwRoasbeefMain` reduce in 1 ECPP step to the exact same 351-bit prime `q_351`.
4. **Atkin–Morain CM-ECPP Chains ($h(D) \le 6$):**
   Every remaining giant prime (`q373_twistOpt`, `q333_leanCert`, `callebtc384k1.n`, `roasbeefMain384k1.n`, `roasbeefSmallC384k1.n`, all five `qTw*`, and `q_calle_E1`) descends via 7–10 CM-ECPP steps down to $< 56$-bit Pocklington bases, kernel-checked unconditionally by `by decide` (and independently audited in [`verify_track29.py`](./verify_track29.py)).

---

## Section 3: Concrete `j = 0` Jacobian Engine, Cofactor-1 `n < p` Hasse Closure, Cheon, MOV, & Sharp Weil Bounds

### 3.1 Generic `a = 0` Jacobian Verification (`j0JacSMul`, `j0_nsmul_eq_zero_of_check`)
For any prime $p \ge 5$ and $b \not\equiv 0 \pmod p$:
- $\Delta = -432 b^2 = -2^4 \cdot 3^3 \cdot b^2 \neq 0$ in $\mathbb{F}_p$ (`j0_curve_Δ_ne_zero`).
- The pure-`ℕ` Jacobian formulas `j0JacDbl` ($M = 3 X^2$), `j0JacAdd`, and `j0JacSMulFuel` preserve `ECPP.JacRep` on $y^2 = x^3 + b$ over $\mathbb{F}_p$ (proved by `field_simp; ring` in [`Secp384k1Fortress/Secp384k1CofactorWeil.lean`](./Secp384k1Fortress/Secp384k1CofactorWeil.lean)).
- Whenever `(j0JacSMul p 384 n (px, py, 1)).2.2 % p = 0`, `JacRep` forces $n \cdot G = 0$ in Mathlib's `WeierstrassCurve.Affine.Point`.

### 3.2 Cofactor-1 `n < p` Hasse Closure & Exact Bijection (All 5 Curves)
Combining the unconditional `PrimeOrderJ0Curve` instances (Section 2), Hasse's bound on $j = 0$ curves (`HasseJ0.lean`), and the verified nonzero generators $G$ with $c.n \cdot G = 0$ proves unconditionally across all five curves — including all four $c.n < c.p$ curves — that:
$$\operatorname{addOrderOf}(G) = c.n, \quad [\mathbb{E}(\mathbb{F}_p) : \langle G \rangle] = 1, \quad |E(\mathbb{F}_p)| = c.n, \quad \langle G \rangle = \top, \quad (x \mapsto x \cdot G) : \mathbb{Z}/c.n\mathbb{Z} \xrightarrow{\sim} E(\mathbb{F}_p).$$

### 3.3 Unconditional Cheon Immunity & Exact 383-Bit MOV / Doubling Orders
- Passing `q373_twistOpt_prime` into `Secp384k1Base.lean`'s Cheon $n - 1$ auxiliary-input model (Cheon 2010) proves `cheonCost > 2^{186}` on `roasbeefTwistOptB11` and a `> 2^{56}×` separation over `callebtc384k1`.
- Applying `orderOf_eq_of_factorProd` to the completely factored $n - 1$ values proves:
  - `roasbeefTwistOptB11`: $\operatorname{ord}_n(p) = (n - 1)/2 > 2^{382}$, $\operatorname{ord}_n(2) = (n - 1)/4 > 2^{381}$.
  - `roasbeefLeanCert384k1`: $\operatorname{ord}_n(p) = (n - 1)/2 > 2^{382}$, $\operatorname{ord}_n(2) = (n - 1)/3 > 2^{382}$.

### 3.4 Unconditional Sharp Weil Additive Exponential-Sum Bounds (All 5 Curves)
Because every candidate satisfies $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$, instantiating the elementary Bombieri–Stepanov engine (`WeilCharSumEngine.lean`, `BombieriFence2.lean`, `TraceWeilFence1.lean`, `SharpWeil.lean`, adapting Bombieri 1966/1973 and Stepanov 1969 without étale cohomology) proves for all five literal 384-bit curves and all $(\xi, \eta) \neq (0, 0)$:
$$\left\|\sum_{k \in (\mathbb{Z}/n\mathbb{Z}) \setminus \{0\}} \exp\!\left(\frac{2\pi i\,(\xi x(kG) + \eta y(kG))}{p}\right)\right\| \le \begin{cases} 4\sqrt{p} & \text{if } \eta \neq 0, \\ 3\sqrt{p} & \text{if } \eta = 0,\; \xi \neq 0. \end{cases}$$

---

## Section 4: Upgrade B8 — Unconditional Radix-2 Semaev `S₃` & `S₄` Direct Dynamic PC Lockout

Let $p > 200$ be any prime (discharged unconditionally for all five `secp384k1` primes) and $b \in \mathbb{F}_p$. Following Semaev (2004) and Ben Carman's mixed-radix quotient algebra `BoxAlg` and raising-operator rank engine (`SemaevPCRaising.lean`, `SemaevPCBounds.lean`), all concrete `secp384k1` and `NIST P-521` bounds hold under:
- **Encoding scope:** radix-2 ($B = 2$) affine factor-base encodings $x_a = c_a + \sum_j w_{a,j} z_{a,j}$ with $\mathrm{rem}_{a,j}(0) = 0$ and $w_{a,j} \neq 0$, for **direct dynamic Polynomial Calculus refutations deriving `1`**.
- **Sparse Gröbner caveat vs. sparse PC monomial size:** dense Macaulay binomial bounds count dense degree-layer monomial columns (without asserting that every sparse Gröbner implementation materializes all dense columns), whereas `proofMonomialSize L` lower-bounds total nonzero monomials summed over every line of **any** unbounded-degree dynamic PC refutation.
- **IPS-extension exclusion:** none of these bounds apply to Ideal Proof Systems (IPS) extended with fresh Tseitin extension variables or arbitrary algebraic circuits.

Specifically, across all five `secp384k1` curves:
1. **Semaev $S_3$ ($k = 128$, 2 blocks = $256$ Boolean variables):**
   - Total-degree PC locked at $D = 66$ ($2(66 - 4) + 3 = 127 \le 128$), forcing $D_{\text{PC}} \ge 67$; multidegree PC locked at $(64, 64)$.
   - Dense Macaulay column width: $\binom{256}{67} > 2^{208} > 2^{207} > 2^{192}$ ($\log_2 \approx 208.17$).
   - Unbounded-degree sparse PC monomial-size lower bound (achieving the maximum over the restriction bounds enumerated in `verify_track29.py` at $T = 79, D = 25$ via multidegree restriction $k - T = 49 = 2(25 - 2) + 3$):
     $$\mathrm{proofMonomialSize}(L) \ge \left\lfloor\frac{\binom{128}{26}}{\binom{49}{26}}\right\rfloor = 17{,}046{,}077{,}302{,}411 > 2^{43}.$$
2. **Semaev $S_4$ ($k = 96$, 3 blocks = $288$ Boolean variables):**
   - Total-degree PC locked at $D = 57$ ($2(57 - 12) + 5 = 95 \le 96$), forcing $D_{\text{PC}} \ge 58$; multidegree PC locked at $(49, 49, 49)$.
   - Dense Macaulay column width: $\binom{288}{58} > 2^{204} > 2^{192}$ ($\log_2 \approx 204.62$; strictly $< 2^{205}$).
   - Unbounded-degree sparse PC monomial-size lower bound (achieving the maximum over the restriction bounds enumerated in `verify_track29.py` at $T = 91, D = 12$ via total-degree Schur-concave restriction $k - T = 5 = 2(12 - 12) + 5$):
     $$\mathrm{proofMonomialSize}(L) \ge \left\lfloor\frac{\binom{96}{91}^3}{\binom{91}{91}\binom{92}{91}^2}\right\rfloor = 26{,}981{,}184{,}434{,}653{,}034{,}496 > 2^{64}.$$

---

## Sections 5–7: Dual Zero-Hypothesis Seven-Shield Fortresses & Cross-Curve Numeric Ladder

1. **`roasbeefTwistOptB11_seven_shield_semaev_pc_fortress` (Capstone 1):** Packages all 7 shields directly in its signature with zero unproved primality/group-order/analytic hypotheses: (1) 4 certified primes + `AlgebraicCoreValid` + `GLVCubeRootValid` + `n < p` + cofactor-1 generator + sharp Weil; (2) GLV-6 GGM `> 2^{190}` + `> 2^{63}×` square-root Pollard-rho jump over `secp256k1`; (3) AI-GGM `2^{126}/2^{157}/2^{189}`; (4) `+127`-bit group-order / Fiat–Shamir soundness jump; (5) Cheon `> 2^{186}` (`> 2^{56}×` over `callebtc384k1`) + exact `383b` MOV `(n-1)/2 > 2^{382}` + exact `382b` doubling period `(n-1)/4 > 2^{381}`; (6) `h₃ = 3` twist prime `> 2^{382}` (`√ > 2^{191}`) + **`> 2^{81}×` square-root twist Pollard-rho jump over `secp256k1`** (the explicit `> 2^{163}×` twist-order jump appears in Capstone 3's ladder at `Challenge.lean:2311`); and (7) radix-2 `S₃`/`S₄` dense Macaulay widths (`> 2^{208}`, `> 2^{204}`), direct dynamic PC lockout + sparse monomial-size lower bounds, and free-oracle `m = 2, 3` IC floors *(universal `S₃`/`S₄` algebraic identities are proved in `SemaevIdentities.lean`)*. Accompanied by standalone companion theorems `roasbeefTwistOptB11_plain_ggm_unconditional` (`> 2^{191}` via pure-Mathlib4 `PlainGenericAdv`, `m = 1`), `roasbeefTwistOptB11_glv6_ggm_unconditional`, and `roasbeefTwistOptB11_ai_ggm_unconditional`.
2. **`nist_p521_seven_shield_semaev_pc_fortress` (Capstone 2):** Packages all 7 shields directly in its signature (6 certified primes via Ben Carman's 27-step ECPP certificate + cofactor-1 + non-anomalous/Hasse + `drand48` seed provenance + squarefree CM `f = 1`; exact MOV/doubling/twist-MOV/primitive-root; sharp Weil; AI-GGM `2^{172}/2^{226}/2^{258}` + `+265`/`+137`-bit soundness jumps; `S₃` Waring rank-5 + `S₄` square lc/discriminant; radix-2 `S₃`/`S₄` direct dynamic PC lockout + free-oracle IC floor; and Shield 7's exact ideal 2D coset-QFT Shor single-shot recovery probability `(p521_n - 1) / p521_n > 1 - 2^{-520}` + Toffoli/logical-qubit scaling `4,719` qubits, `500·521³ < 2^{37}` vs. `2^{63}/2^{127}`). Accompanied by standalone companion theorems `p521_embedding_degree_ge_2_128_unconditional`, `p521_twist_embedding_degree_ge_2_93_unconditional`, `p521_plain_ggm_half_gt_2pow260` (`> 2^{260}` via pure-Mathlib4 `PlainGenericAdv`), and `p521_ai_ggm_floors` (while the underlying `SHRINCS` BBBV oracle-model query lower bounds live in `Secp384k1Fortress/P521Base.lean` under an explicit state-separation hypothesis).
3. **`secp256k1_secp384k1_p521_unconditional_ladder` (Capstone 3):** Kernel-verifies all 9 core certified primes, strict group-order & quadratic-twist jumps, individual dense Macaulay binomial lower bounds (`C(170,46) > 2^{139}`, `C(256,67) > 2^{208}`, `C(348,90) > 2^{282}`, `C(192,42) > 2^{141}`, `C(288,58) > 2^{204}`, `C(390,75) > 2^{271}`), and strict ordering of certified numerical sparse PC monomial-size thresholds across `secp256k1 → roasbeefTwistOptB11 → NIST P-521`.

---

## Complete 49-Theorem Concordance (`Solution.lean`)

All 49 theorems below are exported publicly in namespace `Secp384k1Fortress` in [`Solution.lean`](./Solution.lean), verified 1-to-1 against [`Challenge.lean`](./Challenge.lean) and [`comparator.json`](./comparator.json) by [`Audit.lean`](./Audit.lean), and depend strictly on `[propext, Classical.choice, Quot.sound]`:

| # | Public Declaration (`Secp384k1Fortress.*`) | Proof Module | Mathematical Result |
|---:|---|---|---|
| 1 | `q373_twistOpt_prime` | `Secp384k1ECPP.lean` | `Nat.Prime q373_twistOpt` (`373b`, 9 CM-ECPP steps) |
| 2 | `roasbeefTwistOptB11_n_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefTwistOptB11.n` (`384b`, 1-step Pocklington) |
| 3 | `roasbeefTwistOptB11_p_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefTwistOptB11.p` (`384b`, 1-step literal ECPP) |
| 4 | `qTwRoasbeefTwistOpt_prime` | `Secp384k1ECPP.lean` | `Nat.Prime qTwRoasbeefTwistOpt` (`383b`, 9 CM-ECPP steps) |
| 5 | `callebtc384k1_n_prime` | `Secp384k1ECPP.lean` | `Nat.Prime callebtc384k1.n` (`384b`, 8 CM-ECPP steps) |
| 6 | `callebtc384k1_p_prime` | `Secp384k1ECPP.lean` | `Nat.Prime callebtc384k1.p` (`384b`, 1-step literal ECPP) |
| 7 | `qTwCallebtc_prime` | `Secp384k1ECPP.lean` | `Nat.Prime qTwCallebtc` (`383b`, 8 CM-ECPP steps) |
| 8 | `q_calle_E1_prime` | `Secp384k1ECPP.lean` | `Nat.Prime q_calle_E1` (`279b`, 7 CM-ECPP steps) |
| 9 | `roasbeefMain384k1_n_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefMain384k1.n` (`384b`, 10 CM-ECPP steps) |
| 10 | `roasbeefMain384k1_p_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefMain384k1.p` (`384b`, 1-step literal ECPP) |
| 11 | `qTwRoasbeefMain_prime` | `Secp384k1ECPP.lean` | `Nat.Prime qTwRoasbeefMain` (`383b`, shared-tail CM-ECPP) |
| 12 | `roasbeefSmallC384k1_n_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefSmallC384k1.n` (`384b`, 8 CM-ECPP steps) |
| 13 | `roasbeefSmallC384k1_p_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefSmallC384k1.p` (`384b`, 1-step literal ECPP) |
| 14 | `qTwRoasbeefSmallC_prime` | `Secp384k1ECPP.lean` | `Nat.Prime qTwRoasbeefSmallC` (`381b`, 9 CM-ECPP steps) |
| 15 | `q333_leanCert_prime` | `Secp384k1ECPP.lean` | `Nat.Prime q333_leanCert` (`333b`, 8 CM-ECPP steps) |
| 16 | `roasbeefLeanCert384k1_n_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefLeanCert384k1.n` (`384b`, 1-step Pocklington) |
| 17 | `roasbeefLeanCert384k1_p_prime` | `Secp384k1ECPP.lean` | `Nat.Prime roasbeefLeanCert384k1.p` (`384b`, 1-step literal ECPP) |
| 18 | `qTwRoasbeefLeanCert_prime` | `Secp384k1ECPP.lean` | `Nat.Prime qTwRoasbeefLeanCert` (`367b`, 9 CM-ECPP steps) |
| 19 | `all_secp384k1_eighteen_primes_certified` | `Secp384k1ECPP.lean` | Conjunction of all 18 certified `secp384k1` primes |
| 20 | `roasbeefTwistOptB11_n_nsmul_G` | `Secp384k1CofactorWeil.lean` | `c.n • G = 0` for `x = 2` on `roasbeefTwistOptB11` |
| 21 | `callebtc384k1_n_nsmul_G` | `Secp384k1CofactorWeil.lean` | `c.n • G = 0` for `x = 4` on `callebtc384k1` |
| 22 | `roasbeefMain384k1_n_nsmul_G` | `Secp384k1CofactorWeil.lean` | `c.n • G = 0` for `x = 1` on `roasbeefMain384k1` |
| 23 | `roasbeefSmallC384k1_n_nsmul_G` | `Secp384k1CofactorWeil.lean` | `c.n • G = 0` for `x = 1` on `roasbeefSmallC384k1` |
| 24 | `roasbeefLeanCert384k1_n_nsmul_G` | `Secp384k1CofactorWeil.lean` | `c.n • G = 0` for `x = 1` on `roasbeefLeanCert384k1` |
| 25 | `all_five_secp384k1_cofactor_one_and_bijective` | `Secp384k1CofactorWeil.lean` | Cofactor `h = 1`, `#E = c.n`, `⟨G⟩ = ⊤`, and `ZMod c.n ≃ E(𝔽_p)` across all 5 curves |
| 26 | `roasbeefTwistOptB11_cheon_nm1_floor_unconditional` | `Secp384k1CofactorWeil.lean` | Unconditional Cheon `n - 1` immunity `> 2^{186}` on `roasbeefTwistOptB11` |
| 27 | `callebtc_vs_roasbeefTwistOptB11_cheon_separation_unconditional` | `Secp384k1CofactorWeil.lean` | Unconditional `> 2^{56}×` Cheon separation over `callebtc384k1` |
| 28 | `roasbeefTwistOptB11_embedding_degree_exact` | `Secp384k1CofactorWeil.lean` | Exact `orderOf(p mod n) = (n - 1)/2 > 2^{382}` on `roasbeefTwistOptB11` |
| 29 | `roasbeefTwistOptB11_doubling_order_exact` | `Secp384k1CofactorWeil.lean` | Exact `orderOf(2 mod n) = (n - 1)/4 > 2^{381}` on `roasbeefTwistOptB11` |
| 30 | `roasbeefLeanCert384k1_embedding_degree_exact` | `Secp384k1CofactorWeil.lean` | Exact `orderOf(p mod n) = (n - 1)/2 > 2^{382}` on `roasbeefLeanCert384k1` |
| 31 | `roasbeefLeanCert384k1_doubling_order_exact` | `Secp384k1CofactorWeil.lean` | Exact `orderOf(2 mod n) = (n - 1)/3 > 2^{382}` on `roasbeefLeanCert384k1` |
| 32 | `roasbeefTwistOptB11_expSum_sharp_weil` | `Secp384k1CofactorWeil.lean` | Sharp Weil `≤ 4√p` / `≤ 3√p` on literal `roasbeefTwistOptB11` |
| 33 | `callebtc384k1_expSum_sharp_weil` | `Secp384k1CofactorWeil.lean` | Sharp Weil `≤ 4√p` / `≤ 3√p` on literal `callebtc384k1` |
| 34 | `roasbeefMain384k1_expSum_sharp_weil` | `Secp384k1CofactorWeil.lean` | Sharp Weil `≤ 4√p` / `≤ 3√p` on literal `roasbeefMain384k1` |
| 35 | `roasbeefSmallC384k1_expSum_sharp_weil` | `Secp384k1CofactorWeil.lean` | Sharp Weil `≤ 4√p` / `≤ 3√p` on literal `roasbeefSmallC384k1` |
| 36 | `roasbeefLeanCert384k1_expSum_sharp_weil` | `Secp384k1CofactorWeil.lean` | Sharp Weil `≤ 4√p` / `≤ 3√p` on literal `roasbeefLeanCert384k1` |
| 37 | `secp384k1_macaulay_and_sparse_arithmetic` | `FortressesAndLadder.lean` | Exact `C(256,67) > 2^{208}`, `C(288,58) > 2^{204}`, and optimal sparse PC arithmetic |
| 38 | `roasbeefTwistOptB11_semaev_pc_floor` | `FortressesAndLadder.lean` | Radix-2 Semaev `S₃`/`S₄` direct dynamic PC lockout on `roasbeefTwistOptB11` |
| 39 | `all_secp384k1_semaev_pc_and_macaulay_floors` | `FortressesAndLadder.lean` | Unified radix-2 Semaev `S₃`/`S₄` PC & Macaulay floors across all 5 `secp384k1` curves |
| 40 | `roasbeefTwistOptB11_plain_ggm_unconditional` | `FortressesAndLadder.lean` | Companion pure-Mathlib4 plain GGM lower bound `> 2^{191}` (`PlainGenericAdv`) |
| 41 | `roasbeefTwistOptB11_glv6_ggm_unconditional` | `FortressesAndLadder.lean` | Companion GLV-6 GGM lower bound `> 2^{190}` (`GLVGenericAdv`) |
| 42 | `roasbeefTwistOptB11_ai_ggm_unconditional` | `FortressesAndLadder.lean` | Companion AI-GGM lower bounds (`2^{126}` / `2^{157}` / `2^{189}`) |
| 43 | `roasbeefTwistOptB11_seven_shield_semaev_pc_fortress` | `FortressesAndLadder.lean` | **Capstone 1:** Zero-hypothesis `roasbeefTwistOptB11` Seven-Shield Semaev PC Fortress |
| 44 | `p521_embedding_degree_ge_2_128_unconditional` | `FortressesAndLadder.lean` | Companion unconditional `NIST P-521` MOV bound `≥ 2^{128}` |
| 45 | `p521_twist_embedding_degree_ge_2_93_unconditional` | `FortressesAndLadder.lean` | Companion unconditional `NIST P-521` twist MOV bound `≥ 2^{93}` |
| 46 | `p521_plain_ggm_half_gt_2pow260` | `FortressesAndLadder.lean` | Companion pure-Mathlib4 `NIST P-521` plain GGM lower bound `> 2^{260}` (`PlainGenericAdv`) |
| 47 | `p521_ai_ggm_floors` | `FortressesAndLadder.lean` | Companion `NIST P-521` AI-GGM lower bounds (`2^{172}` / `2^{226}` / `2^{258}`) |
| 48 | `nist_p521_seven_shield_semaev_pc_fortress` | `FortressesAndLadder.lean` | **Capstone 2:** Zero-hypothesis `NIST P-521` Seven-Shield Semaev PC Fortress |
| 49 | `secp256k1_secp384k1_p521_unconditional_ladder` | `FortressesAndLadder.lean` | **Capstone 3:** `secp256k1 → secp384k1 → NIST P-521` Unconditional Security Ladder |
