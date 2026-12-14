# Proof Architecture: `bitcoin-bip32-rpole-and-shared-bip340`

This document gives the complete mathematical architecture, literature citations, exact scope qualifications, and 31-theorem concordance for the pure-Mathlib4 Lean 4 formalization in `bitcoin-bip32-rpole-and-shared-bip340`, matching every theorem hypothesis in `Challenge.lean` and `Solution.lean` verbatim.

---

## 1. Mathematical Foundation & Embedded Pure-Mathlib4 Base (`BitcoinBIP32RPole/`)

All curve, primality, character-sum, and circuit-complexity infrastructure is self-contained over Mathlib4 v4.36.0 (`0` external repositories, `0` custom axioms, `0` `G4` hypotheses, `0` étale cohomology):

- **Exact Curves & Kernel-Verified Primality (`Model.lean`, `Secp256k1.lean`, `ECPP.lean`, `P521.lean`):**
  - Bitcoin `secp256k1` (`SEC 2 v2.0`): $E : y^2 = x^3 + 7$ over $\mathbb{F}_{p_{\mathrm{secp}}}$ ($p_{\mathrm{secp}} = 2^{256} - 2^{32} - 977$, prime order $n_{\mathrm{secp}}$, base point $G_{\mathrm{secp}}$, GLV cube root of unity $\beta_{\mathrm{secp}}$), with Pocklington primality of $p_{\mathrm{secp}}$ (`secp256k1_p_prime`) and $n_{\mathrm{secp}}$ (`secp256k1_n_prime`), nonsingularity $\Delta = -21168 \neq 0$, and verified zero-inversion Jacobian scalar multiplication $n_{\mathrm{secp}} \cdot G_{\mathrm{secp}} = 0$.
  - Literal `NIST P-521` (`secp521r1`, `SEC 2 v2.0`): $E : y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{p_{521}}$ ($p_{521} = 2^{521} - 1$), with Lucas–Lehmer primality of $p_{521}$, verified $a = -3$ Jacobian $p_{521,n} \cdot G_{521} = 0$, and **Ben Carman's** 27-step Goldwasser–Kilian ECPP proof of `Nat.Prime p521_n` (`ECPP.lean`, `P521.lean`).
- **Embedded 1-Pole Full `E1` Lang–Weil & Forster–Paturi–Simon–Muroga Engines (`WeilCharSumEngine.lean`, `LangWeilStage1.lean`, `LangWeilStage2.lean`, `ForsterMurogaEngine.lean`, `TaprootFloors.lean`):**
  - Supplies the elementary Hasse bound, 1-pole Lang-twisted sharp Weil bounds ($\le 4\sqrt{p}$ for $\eta \neq 0$, $\le 3\sqrt{p}$ for $\eta = 0, \xi \neq 0$, and exact $S_m(\chi, 0, 0) = -1$ whenever $\chi \neq 1$), cofactor-1 group isomorphism $\mathbb{Z}/n\mathbb{Z} \simeq_+ E(\mathbb{F}_p)$ under explicit Hasse margins $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$, Forster (2002) sign-rank, Paturi–Simon (1986) `UPP`, odd-harmonic nuclear-norm staircase `stairConst`, Hadamard–Muroga (1971) LP rounding (`RealThrOfLTF`), anti-aliased `sineMask`, and symbolic trigonometric minorant $L_{M_0}$.

---

## 2. Part I — Projective/Jacobian Genus-0 Jacobi Floors, 2-Party Shared BIP-340 ECDLP, & Public-Key Transport (`ProjectiveJacobiAndSharedBIP340.lean`)

### 2.1 Front A — Elementary Genus-0 Jacobi Sums & `libsecp256k1` Projective / Jacobian Floors
*(ZERO Stepanov, ZERO Weil, ZERO `G4`!)*

1. **Exact Unweighted $\pm 1$ Structure (`secp256k1_seven_not_cube`):** For $p = p_{\mathrm{secp}}$, we verify in the kernel that $3 \mid (p - 1)$, $\beta_{\mathrm{secp}}^3 = 1 \neq \beta_{\mathrm{secp}}$, and $7^{(p - 1)/3} \not\equiv 1 \pmod p$. Since $-1 = (-1)^3$ is a cube, $x^3 + 7 \neq 0$ for every $x \in \mathbb{F}_p$. Hence `boolSign (isSquareBool (x^3 + 7)) = -χ₂(x^3 + 7)` is an exact unweighted $\pm 1$ matrix on both projective $(X, Z) \mapsto X/Z$ and Jacobian $(X, Z) \mapsto X/Z^2$ domains (zero minorant loss and zero $B_E$ error).
2. **Exact $2/3$ Vanishing & 3-Jacobi-Sum Collapse (`norm_mulChar_cubic_quadChar_sum_le`, `secp256k1_mulChar_jacobi_vanishing_and_bound`):** For $p \ge 3$ prime with $3 \mid (p - 1)$, $b \in \mathbb{F}_p^\times$, and $\chi : \mathbb{F}_p^\times \to \mathbb{C}^\times$, let $\widehat{f}(\chi) = \sum_{u \in \mathbb{F}_p^\times} \chi(u)\chi_2(u^3 + b)$.
   - Substituting $u \mapsto \beta u$ gives $(\chi(\beta) - 1)\widehat{f}(\chi) = 0$, forcing $\widehat{f}(\chi) = 0$ whenever $\chi(\beta) \neq 1$ (covering $2/3$ of the $p - 1$ characters by cyclicity).
   - When $\chi(\beta) = 1$, writing $\chi = \alpha^3$ and substituting $w = u^3 = -b a$ (over $u \in \mathbb{F}_p^\times$, so $w = 0$ is excluded) with a cubic character $\rho$ of order $3$ collapses $\widehat{f}(\chi)$ to a sum of at most $3$ genus-0 Jacobi sums $J(\alpha \rho^j, \chi_2)$ with unimodular scalar prefactors: each Jacobi sum satisfies $|J(\alpha \rho^j, \chi_2)| \le \sqrt{p}$ (where a degenerate trivial-character term contributes $J(1, \chi_2) = -1$ with modulus $1 \le \sqrt{p}$, a quadratic-character term contributes $J(\chi_2, \chi_2) = -\chi_2(-1)$ with modulus $1 \le \sqrt{p}$, and every non-degenerate term has $|J(\alpha \rho^j, \chi_2)| = \sqrt{p}$ by elementary Gauss sums, `ProjectiveJacobiAndSharedBIP340.lean:127–160`), giving $|\widehat{f}(\chi)| \le 3\sqrt{p}$ for **all $p - 1$ characters**.
3. **Multiplicative Parseval & Concrete Floors (`cubic_quadChar_proj_and_jac_hasOpNormLe`, `secp256k1_projective_valid_floors`, `secp256k1_jacobian_valid_floors`):** Parseval on $\mathbb{F}_p^\times$ yields $\|M_{\mathrm{proj}}\|_{\mathrm{op}} \le 3\sqrt{p}$; Cauchy–Schwarz across the 2-to-1 squaring fibers $\{Z, -Z\}$ of $Z \mapsto Z^2$ adds an exact $\sqrt{2}$ factor, giving $\|M_{\mathrm{jac}}\|_{\mathrm{op}} \le 3\sqrt{2}\sqrt{p}$. Unweighted Forster, Paturi–Simon `UPP`, nuclear-norm staircase (`stairConst (2^255) + 1 ≤ 116`), and Muroga ($M(56) \le 2^{118}$) discharge all concrete projective (`2^{126}/127`, `2^{125}/126`, `2^{118}`, **`57`** gates) and Jacobian (`2^{125}/126`, `2^{124}/125`, `2^{118}`, **`57`** gates) floors.

### 2.2 Front B — 2-Party Additively Shared BIP-340 Public-Key ECDLP (`x(k • G) = u + v mod p`, ZERO `G4`!)
1. **Smooth Odd Scalar Masks:** Pair `sineMask p y = (-1)^{y \bmod 2} \sin(\pi y/p)` ($L^1 = 1$) with either `sineMask n k` (`sc = 1`, $L^1 = 1$, beating `oddParitySign` by $+5$ bits) for `lsb(k)`, or `msbSinMask n k = \sin(2\pi k / n)` (`sc = 2`, $L^1 = 1$) for the upper-half predicate `decide (n < 2 * k.val)` ($2k > n$).
2. **Unscaled Fiber-Sum Witness & Exact Zero on Non-Curve Pairs:** On a prime-order cofactor-1 curve ($n$ odd prime, so no $2$-torsion), define the unscaled fiber sums on $\mathbb{F}_p$:
   $$W(x) := \sum_{\substack{k \in (\mathbb{Z}/n\mathbb{Z})^\times \\ x(k \cdot G) = x}} s_p(y(k \cdot G))\, t(k), \qquad m(x) := \sum_{\substack{k \in (\mathbb{Z}/n\mathbb{Z})^\times \\ x(k \cdot G) = x}} L_{M_0}\!\left(\frac{\pi y(k \cdot G)}{p}\right)\, L_{M_0}\!\left(\frac{sc \cdot \pi k}{n}\right).$$
   - On every non-curve $x$: $W(x) = m(x) = 0$ identically, so **every** total Boolean completion $F$ is completely unconstrained on invalid pairs $u + v$.
   - On every valid $x = x(k_e \cdot G)$ with canonical even $y_e \neq 0$: the fiber $\{k_e, -k_e\}$ pairs constructively under odd $\times$ odd symmetry to yield $W(x) = 2\sin(\pi y_e / p)\, t(k_e)$, sign-aligned with $(-1)^{\mathrm{tgt}(k_e)}$ and dominating $m(x) \ge 0$.
3. **Direct `E1`-Only Spectral Discharge & Concrete Floors (`secp256k1_shared_bip340_{lsb,msb}_floors`, `p521_shared_bip340_{lsb,msb}_floors`):**
   - Expanding $W$ into 4 pure `E1` sums of total coefficient mass $1$ with $\eta = \pm h_p \neq 0$ gives $|\widehat{W}(\xi)| \le B_M = 4\sqrt{p}$ for all $\xi \in \mathbb{F}_p$.
   - Setting $\mu_{\mathrm{tot}} = \mu_{M_0}^2 (n - 1)/p$ and $e(x) = m(x) - \mu_{\mathrm{tot}}$: at $\xi = 0$, the $(0, 0)$ mass $\mu_{M_0}^2 (n - 1)$ cancels $\sum_x \mu_{\mathrm{tot}}$ identically, while pure-scalar terms with $\alpha \neq 0$ equal $-1$ (modulus $1 \le 3\sqrt{p}$), giving $|\widehat{e}(0)| \le (4 + 3 + 4)\mu^2\sqrt{p} = 11\mu^2\sqrt{p}$; at $\xi \neq 0$, the $(0, 0)$, pure-$y$, pure-$k$, and cross terms give $|\widehat{e}(\xi)| \le (3 + 4 + 3 + 4)\mu^2\sqrt{p} = 14\mu^2\sqrt{p} = B_E$.
   - Hankel Parseval + weighted Forster (`B_M + B_E = (4 + 14\mu^2)\sqrt{p}`) + nuclear-norm staircase + Muroga ($M_0 = 100$) prove all four zero-hypothesis shared BIP-340 ECDLP capstones on literal `secp256k1` (`2^{123}/124`, `2^{122}/123`, `3·2^{115}`, **`57`** gates) and literal `NIST P-521` (`2^{255}/256`, `2^{254}/255`, `2^{248}`, **`102`** gates).

### 2.3 Front C — Universal Bijection Transport & Public-Key BIP-32 / MuSig2 / FROST / Adaptor
`bijection_transport_opNorm` and `bijection_transport_floors` pull back `HasOpNormLe`, `signRank`, `UPPProtocol.depth`, `ThrOfLTF.weightSum`, `MajOfLTF`, and `RealThrOfLTF` verbatim across arbitrary bijections $e_X : X' \simeq X$, $e_Y : Y' \simeq Y$. Composing with the cofactor-1 group isomorphism $e : \mathbb{Z}/n\mathbb{Z} \xrightarrow{\sim} E(\mathbb{F}_p)$ ($k \mapsto k \cdot G$) and affine scalar re-indexing $P \mapsto c \cdot e^{-1}(P) + q$ ($c \neq 0$) discharges `secp256k1_bip32_xpub_unconditional_floors`, `secp256k1_musig2_frost_adaptor_floors`, `secp256k1_schnorr_adaptor_floors` ($c_1 = c_2 = 1, Q_0 = 0$), and `p521_bip32_xpub_and_musig2_unconditional_floors`.

---

## 3. Part II — `r`-Pole Genus-1 Lang-Twisted Sharp Weil Bounds (`RPoleLangWeil.lean`) & Multi-Child BIP-32 Floors (`MultiChildBIP32Floors.lean`)

### 3.1 Front A, Stage 1 — Translation Automorphism, Shift-Invariance, & Fence 1 (`RPoleLangWeil.lean`)
1. **Translation Automorphism & Purely Algebraic Shift-Invariance:** Over any field $L$ ($\mathrm{char}\, L \neq 2$) and $Q_0 \in E(L)$, elliptic addition induces an $L$-algebra automorphism $\tau_{Q_0}$ of $K(E)$ strictly equivariant with local Laurent embeddings $\iota_P(\tau_{Q_0}(z)) = \iota_{P + Q_0}(z)$ (`exists_translation_aut`). Translating a finite active pole $-S_0$ back to $\infty$ via $\tau_{-S_0}$ and invoking `quotTrace_X` / `quotTrace_Y` proves that if $\mathrm{ord}_{-S_0}(g - 1) \ge d_0 + 1$ ($d_0 \in \{2, 3\}$), then $\sum_{P \in D_1} (\xi x(P + S_0) + \eta y(P + S_0)) = \sum_{P \in D_2} (\xi x(P + S_0) + \eta y(P + S_0))$ (`shifted_divCoordSum_eq_of_val_sub_ge`).
2. **Euler Product, Newton Identities, & Monic-Perturbation Vanishing (`c_d = 0` for `d > 4 m_y + 3 m_x`):** Translating one active pole to $-S_0 = \infty$ (order $d_0 \in \{2, 3\}$), the closed-point Euler product gives Newton's exact identities $d c_d = \sum_{k=1}^d S_k c_{d-k}$. Parametrizing Frobenius-invariant divisors via `divEquivParam` splits into `Sum.inl` (where $\chi(\mathrm{divSum}(D)) = \chi(0) = 1$ is **globally constant**) and `Sum.inr ⟨Q, f⟩` (where $\chi(\mathrm{divSum}(D)) = \chi(Q)$ is **constant within each fixed-$Q$ fiber**). For $d > D_0 = 4 m_y + 3 m_x$, constructing a monic perturbation $v$ of exact degree $N - d_0$ vanishing to order $\ge \mathrm{mult}_{E_{\mathrm{ex}}}(-S_j) + (d_j + 1)$ at every finite active pole $-S_j$ ($j \neq 0$) makes $(f + t_s v)/f - 1$ vanish to order $\ge d_j + 1$ at every finite pole (leaving all finite-pole sums strictly invariant) while shifting the $\infty$ trace sum linearly by $c_0 t_s$ ($c_0 = -3\eta_0$ or $-2\xi_0 \neq 0$ since $p \ge 5$). Orthogonality forces $c_d = 0$ for all $d > D_0$, yielding a finite inverse-root multiset $R$ of cardinality **$|R| \le D_0 = 4 m_y + 3 m_x$** satisfying $S_m = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$.

### 3.2 Front A, Stage 2 — Multi-Pole Bombieri–Stepanov Engine (Fence 2) & Sharp Weil Flagships (`RPoleLangWeil.lean`)
1. **Lang–Artin–Schreier Cover (`Frob_p - id`) & Balanced Denominator `H`:** Pulling back $f(P) = \sum_{j=1}^t (\xi_j x(P + S_j) + \eta_j y(P + S_j))$ along the Lang isogeny $\mathcal{L} = \mathrm{Frob}_p - \mathrm{id}$ yields $F_{R_0, c}(Q) = f(\mathcal{L}(Q) + R_0) + c \in K(E)$ (`exists_rPole_langRatFn_spec`) with $N = t \cdot n$ poles of orders $\{2, 3\}$ and balanced principal denominator $H$ (`divSum(D_H) = 0`).
2. **Bundled `RMPSetup` Stepanov Bound, Trace-1 $\theta$ Double-Counting, & Root-Descent:** Over sufficiently large **even** extensions $K = \mathbb{F}_{p^{2k}}$ ($q = (p^k)^2$), `rPole_lang_artinSchreier_affine_le` proves $|\mathrm{Pts}| \le q + (2g + N + 2p + 1)\sqrt{q}$. Using a fixed element $\theta \in K$ with $\mathrm{Tr}_{K/\mathbb{F}_p}(\theta) = 1$ and shift map $c_{\mathrm{of}}(j) = -(j \cdot \theta)$ handles all $m = 2k$ (including $p \mid m$), and `bombieri_stepanov_langSheaf_master_assembly` pulls the even-degree $O(p^k)$ twist bounds down to $|\omega| \le \sqrt{p}$ for every $\omega \in R$, establishing:
   - `elliptic_rPole_lang_expSum_sharp_weil_normalized`: $\|S_m\| \le (4 m_y + 3 m_x) p^{m/2}$ for all $m \ge 1$;
   - `elliptic_rPole_lang_expSum_sharp_weil`, `cofactor_one_rPole_E1_sharp_weil`, `secp256k1_rPole_E1_sharp_weil`, and `p521_rPole_E1_sharp_weil`: active-pole $\le (4 m_y + 3 m_x)\sqrt{p}$ and all-$r$ $\le (4 m_y + 3 m_x)\sqrt{p} + (r - m_y - m_x)$ (hence $\le 4r\sqrt{p}$ general and $\le 3r\sqrt{p}$ $x$-only).

### 3.3 Front B — Quantitative Multi-Child XOR-Bias, 24 Concrete Floor Tuples, & Public-Key Transport (`MultiChildBIP32Floors.lean`)
1. **Product-Sine Spectrum & Raw XOR Spectral Bound (`multichild_sineProd_fourier_le`, `multichild_raw_xor_fourier_and_opNorm`, `secp256k1_and_p521_multichild_independence`):** Expanding $W(k) = \prod_{j=1}^r s_p(f(k + s_j))$ into $2^r$ coordinate-domain terms of total product-expansion coefficient mass $(1/2 + 1/2)^r = 1$ bounds $|\widehat{W}(\alpha)| \le C_{\text{pole}} r \sqrt{p}$ for all $\alpha$; at $r = 2, \alpha = 0$, dividing by $n$ yields explicit pairwise smooth `y`-correlation ceilings **`< 2^{-124}`** ($\le 2^{-124.99}$) on `secp256k1` and **`< 2^{-257}`** ($\le 2^{-257.49}$) on `NIST P-521`. Expanding `oddParitySign` directly yields $\|M_{\text{raw XOR}}\|_{\text{op}} \le r(1 + z_{\text{cnt}}) + C_{\text{pole}} r \sqrt{p}((2/\pi)\ln p + 1)^r$ ($z_{\text{cnt}} = 0$ for $y$, $z_{\text{cnt}} \le 2$ for $x$).
2. **Oscillatory Subset-Sum Minorant & All 24 Concrete Floor Tuples:** Pairing $W(k)$ with $m(k) = \prod_{j=1}^r L_{M_0}(\pi f(k + s_j)/p) = \mu^r + \sum_{\emptyset \neq J \subseteq \mathrm{Fin}\, r} \mu^{r - |J|} \prod_{j \in J}(-\delta_j(k))$ gives error spectrum $B_E = \mu^r r 2^{r-1}(C_{\text{pole}}\sqrt{p} + 1)$. At $M_0 = 1000$ ($0.6362 < \mu_{1000} < 0.6364$), paired with 10 kernel-verified exact integer Muroga certificates (`murogaWeightBound_track32_certs`: $s \in \{46, 51, 53, 55, 56, 93, 97, 99, 100, 101\}$), this discharges all 24 zero-hypothesis floor tuples across `(secp256k1, NIST P-521) × (y_parity, LSB(x)) × {2, 3, 4, 8, 16, 32}` (`secp256k1_multichild_bip32_{yParity,xLsb}_floors`, `p521_multichild_bip32_{yParity,xLsb}_floors`).
3. **Public-Key Transport:** `cofactor_one_multichild_xpub_and_musig2_transport` transports all 7 components of any `MultiChildConcreteFloors` tuple verbatim via `bijection_transport_floors` onto public-key `xpub` and fixed-coefficient MuSig2/FROST multi-nonce domains, explicitly instantiated at $r = 2$ in `secp256k1_and_p521_multichild_xpub_and_musig2_floors`.

---

## 4. Headline Theorem Index (31 Flagship Theorems in `Challenge.lean` & `Solution.lean`)

| # | Declaration in `BitcoinBIP32RPole` | Implementation Module | Summary |
|---:|---|---|---|
| 1 | `norm_mulChar_cubic_quadChar_sum_le` | `ProjectiveJacobiAndSharedBIP340.lean` | Universal genus-0 3-Jacobi-sum bound `≤ 3√p` (`p ≥ 3, 3 ∣ p - 1, b ≠ 0`, all `χ`) |
| 2 | `cubic_quadChar_proj_and_jac_hasOpNormLe` | `ProjectiveJacobiAndSharedBIP340.lean` | Polymorphic projective (`≤ 3√p`) & Jacobian (`≤ 3√2 √p`) spectral norm bounds |
| 3 | `secp256k1_seven_not_cube` | `ProjectiveJacobiAndSharedBIP340.lean` | Kernel-verified `∀ x, x³ + 7 ≠ 0`, `3 ∣ p - 1`, and cube root of unity `secp256k1_beta` |
| 4 | `secp256k1_mulChar_jacobi_vanishing_and_bound` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` vanishing (`χ(β) ≠ 1 ⟹ sum = 0`) & uniform `≤ 3√p` bound |
| 5 | `secp256k1_projective_valid_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` projective `X / Z` floors (`≤ 3√p`, `2^126/127`, `2^125/126`, `2^118`, `57` gates) |
| 6 | `secp256k1_jacobian_valid_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` Jacobian `X / Z²` floors (`≤ 3√2 √p`, `2^125/126`, `2^124/125`, `2^118`, `57` gates) |
| 7 | `secp256k1_shared_bip340_lsb_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` 2-party shared BIP-340 `lsb(k)` floors across all total completions (`2^123/124`, `2^122/123`, `3·2^115`, `57` gates) |
| 8 | `secp256k1_shared_bip340_msb_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` 2-party shared BIP-340 upper-half `2k > n` floors across all total completions (`2^123/124`, `2^122/123`, `3·2^115`, `57` gates) |
| 9 | `p521_shared_bip340_lsb_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `NIST P-521` 2-party shared BIP-340 `lsb(k)` floors across all total completions (`2^255/256`, `2^254/255`, `2^248`, `102` gates) |
| 10 | `p521_shared_bip340_msb_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `NIST P-521` 2-party shared BIP-340 upper-half `2k > n` floors across all total completions (`2^255/256`, `2^254/255`, `2^248`, `102` gates) |
| 11 | `bijection_transport_opNorm` | `ProjectiveJacobiAndSharedBIP340.lean` | Exact invariance of `HasOpNormLe` under arbitrary input bijections |
| 12 | `bijection_transport_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Exact invariance of `signRank`, `UPP`, `ThrOfLTF`, `MajOfLTF`, `RealThrOfLTF` under bijections |
| 13 | `secp256k1_bip32_xpub_unconditional_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` public-key BIP-32 `xpub` floors (`y_parity` & `LSB(x)`) |
| 14 | `secp256k1_musig2_frost_adaptor_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` fixed-coefficient MuSig2 / FROST / adaptor floors (`∀ c₁ ≠ 0, c₂ ≠ 0, Q₀`) |
| 15 | `secp256k1_schnorr_adaptor_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `secp256k1` Schnorr adaptor / Lightning PTLC `R' = R + T` full-domain floors |
| 16 | `p521_bip32_xpub_and_musig2_unconditional_floors` | `ProjectiveJacobiAndSharedBIP340.lean` | Literal `NIST P-521` public-key BIP-32 `xpub` (full + restricted `102/103` gates) & MuSig2/FROST/adaptor (full) |
| 17 | `elliptic_rPole_lang_expSum_sharp_weil_normalized` | `RPoleLangWeil.lean` | All-`m ≥ 1` `r`-pole sharp Weil bound `‖S_m‖ ≤ (4 m_y + 3 m_x) p^{m/2}` on smooth curves |
| 18 | `elliptic_rPole_lang_expSum_sharp_weil` | `RPoleLangWeil.lean` | General smooth-curve `r`-pole sharp Weil bounds (`≤ (4 m_y + 3 m_x)√p`, `+(r - m_y - m_x)`, `≤ 4r√p`, `≤ 3r√p`) |
| 19 | `cofactor_one_rPole_E1_sharp_weil` | `RPoleLangWeil.lean` | Cofactor-1 prime-order curve `r`-pole `E1` sharp Weil bounds under explicit Hasse margins |
| 20 | `secp256k1_rPole_E1_sharp_weil` | `RPoleLangWeil.lean` | Zero-hypothesis `r`-pole `E1` sharp Weil bounds on literal Bitcoin `secp256k1` |
| 21 | `p521_rPole_E1_sharp_weil` | `RPoleLangWeil.lean` | Zero-hypothesis `r`-pole `E1` sharp Weil bounds on literal `NIST P-521` (ECPP `p521_n_prime`) |
| 22 | `cofactor_one_hasRPoleCoordBound` | `MultiChildBIP32Floors.lean` | Unconditional `HasRPoleCoordBound` discharge for `y` (`C=4`) and `x` (`C=3`) |
| 23 | `multichild_sineProd_fourier_le` | `MultiChildBIP32Floors.lean` | Universal `r`-child product-sine Fourier ceiling `≤ C_pole · r · √p` (all `α`) |
| 24 | `multichild_raw_xor_fourier_and_opNorm` | `MultiChildBIP32Floors.lean` | Direct unweighted `±1` `r`-child XOR-parity Fourier & `HasOpNormLe` bound |
| 25 | `secp256k1_and_p521_multichild_independence` | `MultiChildBIP32Floors.lean` | Literal all-`r` smooth `y` & raw `±1` bounds + pairwise (`r=2`) smooth `y`-correlation `< 2^{-124}` / `< 2^{-257}` |
| 26 | `secp256k1_multichild_bip32_yParity_floors` | `MultiChildBIP32Floors.lean` | 6 zero-hypothesis `secp256k1` `y_parity` concrete multi-child floor tuples (`r ∈ {2,3,4,8,16,32}`) |
| 27 | `secp256k1_multichild_bip32_xLsb_floors` | `MultiChildBIP32Floors.lean` | 6 zero-hypothesis `secp256k1` `LSB(x)` concrete multi-child floor tuples (`r ∈ {2,3,4,8,16,32}`) |
| 28 | `p521_multichild_bip32_yParity_floors` | `MultiChildBIP32Floors.lean` | 6 zero-hypothesis `NIST P-521` `y_parity` concrete multi-child floor tuples (`r ∈ {2,3,4,8,16,32}`) |
| 29 | `p521_multichild_bip32_xLsb_floors` | `MultiChildBIP32Floors.lean` | 6 zero-hypothesis `NIST P-521` `LSB(x)` concrete multi-child floor tuples (`r ∈ {2,3,4,8,16,32}`) |
| 30 | `cofactor_one_multichild_xpub_and_musig2_transport` | `MultiChildBIP32Floors.lean` | Generic 7-component public-key `xpub` BIP-32 & MuSig2/FROST multi-nonce bijection transport |
| 31 | `secp256k1_and_p521_multichild_xpub_and_musig2_floors` | `MultiChildBIP32Floors.lean` | Named literal `r = 2` zero-hypothesis public-key `xpub` & MuSig2/FROST multi-nonce floors (`secp256k1` & `NIST P-521`) |

---

## 5. References

1. E. Bombieri, *On exponential sums in finite fields*, American Journal of Mathematics **88**(1) (1966), 71–105 (`https://doi.org/10.2307/2373048`).
2. E. Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire Bourbaki, Vol. 15 (1972/1973), Exp. No. 430, pp. 234–241 (`https://www.numdam.org/item/SB_1972-1973__15__234_0/`).
3. S. A. Stepanov, *On the number of points of a hyperelliptic curve over a finite prime field*, Izv. Akad. Nauk SSSR Ser. Mat. **33** (1969), 1171–1181 (`https://www.mathnet.ru/eng/im2197`).
4. D. Kohel and I. E. Shparlinski, *On Exponential Sums and Group Generators for Elliptic Curves over Finite Fields*, Algorithmic Number Theory (ANTS 2000), Theorem 1.
5. S. Goldwasser and J. Kilian, *Primality testing using elliptic curves*, Journal of the ACM **46**(4) (1999), 450–472 (`https://doi.org/10.1145/320211.320213`); ECPP verifier & 27-step `NIST P-521` certificate contributed by Ben Carman (`ECPP.lean`, `P521.lean`).
6. J. Forster, *A linear lower bound on the unbounded error probabilistic communication complexity*, Journal of Computer and System Sciences (2002).
7. R. Paturi and J. Simon, *Probabilistic communication complexity*, Journal of Computer and System Sciences (1986).
8. S. Muroga, *Threshold Logic and Its Applications*, Wiley-Interscience (1971).
9. Certicom Research, *SEC 2: Recommended Elliptic Curve Domain Parameters (Version 2.0)* (2010) (`https://www.secg.org/sec2-v2.pdf`).
