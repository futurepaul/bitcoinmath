# Proof Architecture: Unconditional Full `E1` Lang-Twisted Sharp Weil Bounds & Taproot Key-Tweak Circuit, Sign-Rank, and `UPP` Lower Bounds on `secp256k1` and `NIST P-521`

This document summarizes the verified, pure-Mathlib4 Lean 4 formalization in `bitcoin-taproot-full-e1`, matching every theorem hypothesis in `Challenge.lean` and `Solution.lean` verbatim.

---

## 1. Mathematical Setup & Definitions (`BitcoinTaprootFullE1/Model.lean`)

Let $p \ge 5$ be prime and $E : y^2 = H(x) = x^3 + ax + b$ a smooth short Weierstrass curve over $\mathbb{F}_p = \mathrm{ZMod}\, p$ ($\Delta = -16(4a^3 + 27b^2) \ne 0$). For any finite extension $K / \mathbb{F}_p$ of cardinality $p^m$, let $\mathrm{Frob}_p : E(K) \to E(K)$ (`frobPtK`) denote the Frobenius endomorphism $(x, y) \mapsto (x^p, y^p)$, let $\mathrm{Tr}_m(P) = \sum_{i=0}^{m-1} \mathrm{Frob}_p^i(P) \in E(\mathbb{F}_p)$ (`tracePtBase`), and for any group character $\chi : E(\mathbb{F}_p) \to \mathbb{C}$ (`AddChar E(𝔽_p) ℂ`) and $(\xi, \eta) \in \mathbb{F}_p^2$, define the degree-$m$ Lang-twisted elliptic character sum (`langEllipticSumSeq`):
$$S_m(\chi, \xi, \eta) = \sum_{P \in E_{\mathrm{aff}}(\mathbb{F}_{p^m})} \chi\bigl(\mathrm{Tr}_m(P)\bigr)\,\psi_p\!\Bigl(\mathrm{Tr}_{\mathbb{F}_{p^m}/\mathbb{F}_p}\bigl(\xi x(P) + \eta y(P)\bigr)\Bigr), \qquad \psi_p(t) = e^{2\pi i t / p}.$$

For concrete curves:
- **Bitcoin `secp256k1`** (`SEC 2 v2.0`): $y^2 = x^3 + 7$ over $\mathbb{F}_{p_{\mathrm{secp}}}$ ($p_{\mathrm{secp}} = 2^{256} - 2^{32} - 977$, prime subgroup order $n_{\mathrm{secp}}$, base point $G_{\mathrm{secp}}$), with Pocklington-certified primality of $p_{\mathrm{secp}}$ (`secp256k1_p_prime` in `Model.lean`) and $n_{\mathrm{secp}}$ (`secp256k1_n_prime` in `Secp256k1.lean`), nonsingularity $\Delta = -21168 \ne 0$, and verified zero-inversion Jacobian scalar multiplication $n_{\mathrm{secp}} \cdot G_{\mathrm{secp}} = 0$ (`secp256k1_n_nsmul_G`).
- **Literal `NIST P-521` (`secp521r1`)** (`SEC 2 v2.0` / `FIPS 186-4`): $y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{p_{521}}$ ($p_{521} = 2^{521} - 1$), with Lucas–Lehmer primality of $p_{521}$ (`p521_p_prime`), nonsingularity $\Delta \ne 0$, verified $a = -3$ Jacobian scalar multiplication $p_{521,n} \cdot G_{521} = 0$ (`p521_n_nsmul_G`), and Ben Carman's 27-step Goldwasser–Kilian ECPP proof of `Nat.Prime p521_n` (`p521_n_prime` in `P521.lean` via `ECPP.lean`).

For forward additive key-tweak parity on a prime-order curve with base point $G$, define the total Boolean functions (with convention `false` at infinity $a + b = 0$, since `affPointX 0 = affPointY 0 = 0`):
- $F_y(a, b) = \mathrm{LSB}(y((a + b)\cdot G))$ (`secpTaprootYParity`, `p521TaprootYParity`),
- $F_x(a, b) = \mathrm{LSB}(x((a + b)\cdot G))$ (`secpTaprootXLsb`, `p521TaprootXLsb`),
and their binary-cube restrictions on `Cube b × Cube b` via little-endian decoding `cubeToZMod n b` (`b = 255` for `secp256k1`, `b = 520` for `NIST P-521`).

---

## 2. Stage 1 — Lang-Twisted Divisor Sums, Newton Identities & Fence 1 (`LangWeilStage1.lean`)

1. **Universal $a, b$-Free Matrix-Trace Formulas & Ideal Factorization:**
   Working in the elliptic coordinate ring $A_K \cong K[x, y]/(y^2 - x^3 - ax - b)$ (`EllipticCoordRing`), multiplication by $e_2 = x$ and $e_3 = y$ on $A_K/(f)$ for monic $f = e_D + \sum_{k < D,\, k \ne 1} c_k e_k$ ($D \ge 2$) obeys the curve-independent trace formulas
   $$\mathrm{quotTrace}(f, e_2) = -2c_{D-2} + c_{D-1}^2, \qquad \mathrm{quotTrace}(f, e_3) = (\text{if } D = 2 \text{ then } 0 \text{ else } -3c_{D-3}) + 3c_{D-2}c_{D-1} - c_{D-1}^3.$$
   Elementary ideal factorization in $W.\mathrm{CoordinateRing}$ over $L = \overline{\mathbb{F}_p}$ bijects Frobenius-invariant effective affine divisors of degree $d$ onto `MonicDeg (a, b, d)` $\sqcup \bigsqcup_{Q \in E_{\mathrm{aff}}(\mathbb{F}_p)} \mathrm{MonicDegVanish}(a, b, d+1, -Q)$ (`divEquivParam`), recording the exact elliptic divisor sum $\mathrm{divSum}(D) = Q \in E(\mathbb{F}_p)$ on each fiber!
2. **Fiber-Constant Lang Cancellation & Vanishing of $c_d(\chi, \xi, \eta)$:**
   Because the group-character factor $\chi(\mathrm{divSum}(D))$ is constant on each $Q$-fiber, translating the free top coefficient $c_{D-3}$ (for $\eta \ne 0, d \ge 5$) or $c_{D-2}$ (for $\eta = 0, \xi \ne 0, d \ge 4$) — paired with a constant-term compensation in the vanishing-at-$-Q$ fibers — yields `langDivCharSum_eq_zero_of_eta_ne_zero` ($c_d = 0$ for $d \ge 5$) and `langDivCharSum_eq_zero_of_eta_eq_zero` ($c_d = 0$ for $d \ge 4$) for **every** character $\chi$. For $\xi = \eta = 0$ and $\chi \ne 1$, orthogonality over $Q \in E(\mathbb{F}_p)$ gives $c_1 = -1$ (`langDivCharSum_one_of_zero_zero`) and $c_d = 0$ for all $d \ge 2$ (`langDivCharSum_eq_zero_of_zero_zero`).
3. **Finite `PowerSeries ℂ` Euler Product, Fence 1 & All-$m$ Exact Lang Sequence:**
   Forming the finite truncated Euler product over Frobenius orbits proves Newton's identities `langDivCharSum_newton_rec` ($d c_d = \sum_{k=1}^d S_k(\chi, \xi, \eta) c_{d-k}$) and extracts a finite root multiset $R$ of cardinality $|R| \le 4$ ($\eta \ne 0$, `exists_lang_Lpoly_roots_of_eta_ne_zero`) or $|R| \le 3$ ($\eta = 0, \xi \ne 0$, `exists_lang_Lpoly_roots_of_eta_eq_zero`) satisfying $S_m(\chi, \xi, \eta) = -\sum_{\omega \in R} \omega^m$ for all $m \ge 1$, as well as $S_m(\chi, 0, 0) = -1$ for all $m \ge 1$ whenever $\chi \ne 1$ (`langEllipticSumSeq_eq_neg_one_of_nontriv`) and the all-$m$ exact Lang sequence (`lang_exact_sequence_all_smooth_all_m`) valid for every smooth $E/\mathbb{F}_p$ (including $n \mid m$, $p \mid m$, and even $n$).

---

## 3. Stage 2 — Multi-Pole Bombieri–Stepanov Fence 2 & Full `E1` Assembly (`LangWeilStage2.lean`)

1. **Abstract Multi-Pole Bombieri–Stepanov Engine (`multiPole_bombieri_point_bound`):**
   Generalizes Bombieri (1973) from single-pole curves to function rings with $n = |E(\mathbb{F}_p)|$ distinct points at infinity (`MultiPoleVal`), establishing upper bounds on rational points over $K = \mathbb{F}_{p^{2k}}$ ($Q = p^k$) directly from an effective Riemann–Roch dimension lower bound and multi-pole zero counting.
2. **Formal Laurent Embeddings & Elliptic Product Formula:**
   Proves exact Laurent orders $v_O(X_L) = -2$, $v_O(Y_L) = -3$ (`lang_laurent_orders`), translated Laurent expansions $P_u + S$ at arbitrary $S \in E_{\mathrm{aff}}(L)$ (`add_const_laurent_orders`), the exact Artin–Schreier Riemann–Roch dimension sum (`artinSchreier_rr_dim_sum`), and the elliptic product formula $\sum_{P \in E(L)} v_P(f) = 0$ (`product_formula_elliptic`, `product_formula_le_zero`).
3. **Concrete Lang–Artin–Schreier Cover & Complete Fence 2 Discharge:**
   Constructs the exact rational function $f_{P_0, c} \in F(E_K)$ (`exists_langRatFn_spec`) and Galois-descended denominator/numerator pair $H, N_{P_0} = H^{m_\infty} f_{P_0, c} \in E_0(K)$ (`exists_multiPole_H_and_NP0`), yielding the multi-pole point upper bound $N(R_0, c) \le Q^2 + (2g + n + 2p + 1)Q$ (`multiPole_lang_artinSchreier_affine_le`) and discharging Fence 2 at $d_0 = 2$ for **every** $\chi$ and $(\xi, \eta) \ne (0, 0)$ (`langEllipticSumSeq_fence2_twists`).
4. **Power-Sum Root Descent & Concrete Curve Instantiations:**
   `bombieri_stepanov_langSheaf_master_assembly` pulls the asymptotic Fence 2 bounds at $m = 2k$ ($k \ge k_0$) down to $|\omega| \le \sqrt{p}$ for every $\omega \in R$, proving `elliptic_lang_expSum_sharp_weil_eta_ne_zero` ($\le 4 p^{m/2}$, $\le 4\sqrt{p}$) and `elliptic_lang_expSum_sharp_weil_eta_eq_zero` ($\le 3 p^{m/2}$, $\le 3\sqrt{p}$). Combining with the cofactor-1 group isomorphism `shortWeierstrass_cofactor_one_addEquiv` ($\mathbb{Z}/n\mathbb{Z} \simeq_+ E(\mathbb{F}_p)$ via Hasse's upper bound from `WeilCharSumEngine` under explicit margins $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$) yields `cofactor_one_full_E1_sharp_weil`, `nist_type_a_neg3_full_E1_sharp_weil`, `secp256k1_full_E1_sharp_weil`, and `p521_full_E1_sharp_weil`.

---

## 4. Forster–Paturi–Simon–Muroga Engine (`ForsterMurogaEngine.lean`) & Unconditional Taproot Floors (`TaprootFloors.lean`)

1. **Forster (2002) Sign-Rank & Paturi–Simon (1986) `UPP`:**
   Proves Barthe/Forster radial balancing with zero general-position assumptions (`forster_isotropic_subset`), weighted partial-to-total sign-rank lower bounds (`weighted_partial_to_total_signRank_lower`), and the Paturi–Simon bound `upp_ge_log_signRank` ($\lceil \log_2 \mathrm{signRank}(f) \rceil \le \mathrm{depth}(P)$).
2. **Sharp Odd-Harmonic Nuclear-Norm Staircase & Hadamard–Muroga Rounding:**
   Proves the trigonometric nuclear-norm staircase bound `weighted_partial_thrOfLTF_weightSum_floor` with constant `stairConst m`, Hadamard's determinant inequality (`hadamard_det_le_prod_rowNorm`), sharp $\{0, 1\}$-matrix Hadamard rounding (`hadamard_det_zeroOne_lastColOne_le`), and finite-dimensional LP vertex extraction (`realLTF_exists_intLTF_hadamard`, `realThrOfLTF_gates_lower_of_weightSum_lower`) lifting any `THR_W ∘ RealLTF` weight-sum floor to unrestricted real-weight depth-2 `THR_s ∘ THR` (`RealThrOfLTF`).
3. **Hankel Fourier Diagonalization & Anti-Aliased Sine Witness (`TaprootFloors.lean`):**
   - For any Hankel matrix $M_w(a, b) = w(a + b)$ on $\mathbb{Z}/n\mathbb{Z}$, Parseval diagonalization (`hankelMatrix_hasOpNormLe_of_fourier_le`) gives $\|M_w\|_{\mathrm{op}} \le \max_{\alpha \in \mathbb{Z}/n\mathbb{Z}} |\widehat{w}(\alpha)|$, inherited by arbitrary injective cube submatrices (`hasOpNormLe_submatrix_inj`).
   - The anti-aliased sine mask $s_p(t) = -\sin(2\pi ((p - 1)/2) t / p)$ (`sineMask`) has exact 2-term exponential decomposition (`‖s_p‖_A = 1`, zero DC mode) and matches $(-1)^{t.\mathrm{val}}\sin(\pi t.\mathrm{val}/p)$ on $1 \le t < p$.
   - The symbolic trigonometric Fourier minorant $L_{M_0}(\theta) = \mu_{M_0} - \frac{4}{\pi}\sum_{m=1}^{M_0} \frac{\cos(2m\theta)}{4m^2 - 1}$ of highest frequency $2M_0$ in $\theta$ ($M_0$ cosine harmonics; `M₀ = 100`, $\mu_{100} \in (0.6334, 0.6335)$) satisfies $0 \le L_{M_0}(\theta) \le |\sin \theta|$ everywhere (`absSinMinorant_bounds`), while exact DFT calculation for `oddParitySign` gives Fourier $L^1$ norm $\le \frac{2}{\pi}\ln p + 1$ (`oddParitySign_fourier_L1_le`).
   - Master transfer (`taproot_keyTweak_master_floors`, `taproot_direct_signMatrix_hasOpNormLe`) combined with unconditional `E1` discharge from `secp256k1_full_E1_sharp_weil` and `p521_full_E1_sharp_weil` plus kernel-verified Muroga thresholds (`murogaWeightBound_track22_certs`: $M(56) < 2^{117}$, $M(101) < 2^{248}$, $M(102) < 9\cdot 2^{246}$) proves all 5 unconditional Taproot/key-tweak circuit and operator-norm capstones on literal `secp256k1` and literal `NIST P-521`, alongside exact 50/50 `y_parity` balance (`secp256k1_yParity_exact_balance`) and `LSB(x)` equidistribution (`secp256k1_xLsb_unconditional_equidistribution`).

---

## 5. Headline Theorem Index (`Challenge.lean` & `Solution.lean`)

| # | Declaration in `BitcoinTaprootFullE1` | Module | Statement Summary |
|---:|---|---|---|
| 1 | `elliptic_lang_expSum_sharp_weil_eta_ne_zero` | `Solution.lean` | $\|S_m(\chi, \xi, \eta)\| \le 4 p^{m/2}$ ($\forall m \ge 1$) and $\|S_1(\chi, \xi, \eta)\| \le 4\sqrt{p}$ for every prime $p \ge 5$, smooth $E/\mathbb{F}_p$, every $\chi$, and $\eta \ne 0$ |
| 2 | `elliptic_lang_expSum_sharp_weil_eta_eq_zero` | `Solution.lean` | $\|S_m(\chi, \xi, 0)\| \le 3 p^{m/2}$ ($\forall m \ge 1$) and $\|S_1(\chi, \xi, 0)\| \le 3\sqrt{p}$ for every prime $p \ge 5$, smooth $E/\mathbb{F}_p$, every $\chi$, and $\xi \ne 0$ |
| 3 | `elliptic_lang_expSum_zero_zero_eq_neg_one` | `Solution.lean` | $S_m(\chi, 0, 0) = -1$ ($\forall m \ge 1$) and $\sum_{P \in E_{\mathrm{aff}}(\mathbb{F}_p)} \chi(P) = -1$ for every prime $p \ge 5$, smooth $E/\mathbb{F}_p$, and $\chi \ne 1$ |
| 4 | `cofactor_one_full_E1_sharp_weil` | `Solution.lean` | Full `E1` bound ($\le 4\sqrt{p}$ / $3\sqrt{p}$, all $\alpha \in \mathbb{Z}/n\mathbb{Z}$) on prime-order smooth curves satisfying $p + 1 \le 2n$ and $4p < (2n - (p + 1))^2$ |
| 5 | `nist_type_a_neg3_full_E1_sharp_weil` | `Solution.lean` | Specialization of `cofactor_one_full_E1_sharp_weil` to general NIST-type $y^2 = x^3 - 3x + b$ curves (all $\alpha \in \mathbb{Z}/n\mathbb{Z}$) |
| 6 | `secp256k1_full_E1_sharp_weil` | `Solution.lean` | Unconditional full `E1` bound ($\le 4\sqrt{p}$ / $3\sqrt{p}$, all $\alpha \in \mathbb{Z}/n\mathbb{Z}$) on Bitcoin's literal `secp256k1` |
| 7 | `p521_full_E1_sharp_weil` | `Solution.lean` | Unconditional full `E1` bound ($\le 4\sqrt{p}$ / $3\sqrt{p}$, all $\alpha \in \mathbb{Z}/p_{521,n}\mathbb{Z}$) on literal `NIST P-521` (ECPP-verified prime order $p_{521,n}$) |
| 8 | `secp256k1_yParity_exact_balance` | `Solution.lean` | Unconditional exact 50/50 BIP-340 `y_parity(k • secp256k1_G)` balance ($\sum (-1)^{y\text{-par}} = 0$, counts $= (n - 1)/2$, $\sum s_p(y) = 0$) |
| 9 | `secp256k1_xLsb_unconditional_equidistribution` | `Solution.lean` | Unconditional `sineMask(x)` ($\le 3\sqrt{p}$) and `LSB(x)` ($\le 3\sqrt{p}(\frac{2}{\pi}\ln p + 1) < 345\sqrt{p} < (n-1)/2^{119}$) equidistribution on `secp256k1` |
| 10 | `secp256k1_taproot_yParity_unconditional_floors` | `Solution.lean` | Unconditional `secp256k1` `y_parity((a+b)•G)` floors: `signRank > 2^124` (`ZMod n`) / `> 2^123` (`Cube 255`), `UPP ≥ 125/124`, `THR_W ∘ RealLTF > 2^117`, `MAJ_s ∘ RealLTF > 2^117`, 510-bit `MAJ_s ∘ evalLTF > 2^117`, `THR_s ∘ THR ≥ 57` |
| 11 | `secp256k1_taproot_xLsb_unconditional_floors` | `Solution.lean` | Unconditional `secp256k1` `LSB(x((a+b)•G))` floors: `signRank > 2^125` (`ZMod n`) / `> 2^124` (`Cube 255`), `UPP ≥ 126/125`, `THR_W ∘ RealLTF > 2^117`, `MAJ_s ∘ RealLTF > 2^117`, 510-bit `MAJ_s ∘ evalLTF > 2^117`, `THR_s ∘ THR ≥ 57` |
| 12 | `secp256k1_taproot_direct_signMatrix_opNorm_unconditional` | `Solution.lean` | Unconditional direct unweighted $\pm 1$ `HasOpNormLe` bounds $\le 1 + 4\sqrt{p}(\frac{2}{\pi}\ln p + 1) \le 460\sqrt{p}$ (`y_parity`) and $\le 1 + 3\sqrt{p}(\frac{2}{\pi}\ln p + 1) \le 346\sqrt{p}$ (`LSB(x)`) |
| 13 | `p521_taproot_yParity_unconditional_floors` | `Solution.lean` | Unconditional literal `NIST P-521` `y_parity((a+b)•p521_G)` floors: `signRank > 2^257/2^256`, `UPP ≥ 258/257`, `THR_W ∘ RealLTF > 2^248`, `MAJ_s ∘ RealLTF > 2^248`, 1040-bit `MAJ_s ∘ evalLTF > 2^248`, `THR_s ∘ THR ≥ 102` |
| 14 | `p521_taproot_xLsb_unconditional_floors` | `Solution.lean` | Unconditional literal `NIST P-521` `LSB(x((a+b)•p521_G))` floors: `signRank > 2^257/2^256`, `UPP ≥ 258/257`, `THR_W ∘ RealLTF > 9·2^246`, `MAJ_s ∘ RealLTF > 9·2^246`, 1040-bit `MAJ_s ∘ evalLTF > 9·2^246`, `THR_s ∘ THR ≥ 103` |

---

## 6. Verification Commands

```sh
LEAN_NUM_THREADS=2 lake build Challenge
LEAN_NUM_THREADS=2 lake build --wfail BitcoinTaprootFullE1 Solution Audit
lake env lean Audit.lean
```
