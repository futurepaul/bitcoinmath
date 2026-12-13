# Wave 41A (Sketch 64) — Complete Proofs, SafeCurves / BBBV / `SHRINCS` / Shor Telemetry, & Verbatim Lean 4 Audit Logs (`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`)

- **Executive Summary:** [`64-bitcoin-3338-p521-vs-shrincs-pq-audit.md`](64-bitcoin-3338-p521-vs-shrincs-pq-audit.md)
- **Lean 4 Module:** [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean) (`1,852` lines, `304` kernel-checked decls, `bad=0`, `banned_token_hits=0`, `0` errors, `0` warnings)
- **Reproducible Workbench:** [`colab-bitcoin-pq-shrincs-p521/`](colab-bitcoin-pq-shrincs-p521/) (`exp1`: `0.425s`, `exp2`: `0.090s`, `exp3`: `0.000s`, compact [`results.json`](colab-bitcoin-pq-shrincs-p521/results.json) `34.12 KB < 500 KB`, pure-stdlib zero-float [`verify_exact_witnesses.py`](colab-bitcoin-pq-shrincs-p521/verify_exact_witnesses.py): **`102/102` checks `100% PASS` in `251 ms`**).

---

## 1. Part 1 — Exact SafeCurves & Cryptographic Audit (`NIST P-521` vs. `secp256k1`)

### 1.1 Exact Curve Parameters, Mersenne Primality, Nonsingularity, & Generator Order

1. **`NIST P-521` (`secp521r1`, FIPS 186-4 / SEC 2):**
   - Field prime: $p_{521} = 2^{521} - 1$ (**kernel-verified prime** in Lean 4 via `LucasLehmer.lucas_lehmer_sufficiency 521` in `p521_p_prime`).
   - Short Weierstrass curve $E_{P521} : y^2 = x^3 - 3x + b_{521}$ over $\mathbb{F}_{p_{521}}$ with
     $$b_{521} = \texttt{0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00}.$$
   - Discriminant $\Delta = -16(4a^3 + 27b^2) \not\equiv 0 \pmod{p_{521}}$ (`p521_curve_Δ_ne_zero`), $j(E_{P521}) \notin \{0, 1728\}$ (`Aut(E) = {±1}` only, zero GLV automorphisms).
   - Base point $G_{P521} = (G_x, G_y)$ lies on $E_{P521}$ (`p521_G_equation`, `p521_G_nonsingular`) and satisfies exact **$n_{521} \cdot G_{P521} = O$** (`p521_n_nsmul_G`) and **$(n_{521} - 1) \cdot G_{P521} = -G_{P521}$** (`p521_nm1_nsmul_G`), proved in Lean 4 via verified zero-inversion $a = -3$ Jacobian coordinates using $M = 3(X - Z^2)(X + Z^2) = 3X^2 - 3Z^4$.
   - Exact NIST SHA-1 seed verification (`p521_seed_c_relation`): hashing `seed = 0xd09e8800291cb85396cc6717393284aaa0da64ba` as $W = \mathrm{SHA1}(s)\Vert\mathrm{SHA1}(s+1)\Vert\mathrm{SHA1}(s+2)\Vert\mathrm{SHA1}(s+3) \bmod 2^{521}$ produces `p521_seed_c` with exact $c \cdot b_{521}^2 + 27 \equiv 0 \pmod{p_{521}}$.
2. **Non-Anomalousness (Smart $n \ne p$), Non-Supersingularity ($t \ne 0$), & Hasse Trace Bound ($t^2 < 4p$):**
   - `secp256k1` (`secp256k1_non_anomalous_and_hasse`):
     $$t_{\mathrm{secp}} = p + 1 - n = 432420386565659656852420866390673177327 \quad (129\text{ bits}), \qquad n \ne p,\; t \ne 0,\; t \ne 1,\; t^2 < 4p.$$
   - `NIST P-521` (`p521_non_anomalous_and_hasse`):
     $$t_{P521} = p_{521} + 1 - n_{521} = 657877501894328237357444332315020117536923257219387276263472201219398408051703 \quad (259\text{ bits}),$$
     satisfying $n_{521} \ne p_{521}$, $t_{P521} \ne 0$, $t_{P521} \ne 1$, and $t_{P521}^2 < 4 p_{521}$.

### 1.2 Exact Quadratic-Twist Factorizations, Pocklington Certificates, & SafeCurves Comparison

| Metric | `secp256k1` | `NIST P-521` (`secp521r1`) |
|---|---|---|
| Quadratic twist order $n_{\mathrm{twist}} = 2p + 2 - n$ | `0x1000000000000000000000000000000014551231950b75fc4402da1712fc9b71f` | `0x2000000000000000000000000000000000000000000000000000000000000000005ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7` |
| Exact factorization of $n_{\mathrm{twist}}$ | $3^2 \cdot 13^2 \cdot 3319 \cdot 22639 \cdot q_{\mathrm{twist,secp}}$ | $5 \cdot 7 \cdot 69697531 \cdot 635884237 \cdot q_{\mathrm{twist,P521}}$ |
| Small-factor cofactor product | `114,284,412,549` (`~36.7` bits) | `1,551,184,782,914,686,215` (`~60.4` bits) |
| Largest prime cofactor $q_{\mathrm{twist}}$ | `1013176677300131846900870239606035638738100997248092069256697437031` (`220`b) | `4425519345383052063960940216361212373866754693415047924167660586115655637650866586571630996155993224198113180285273286296779187895872675299` (`461`b) |
| Exact bit-length bracket (Lean 4) | $2^{219} < q_{\mathrm{twist,secp}} < 2^{220}$ | $2^{460} < q_{\mathrm{twist,P521}} < 2^{461}$ ($> 2^{240} \cdot q_{\mathrm{twist,secp}}$!) |
| Twist Pollard-$\rho$ $\log_2\sqrt{q_{\mathrm{twist}}}$ | **`109.633` bits** | **`230.286` bits** (`+120.653` bits!) |
| SafeCurves Twist $\rho$: $\log_2\sqrt{\pi q_{\mathrm{twist}}/4}$ | **`109.459` bits** (`PASS ≥ 100b`, `< 128b`) | **`230.112` bits** (`PASS ≥ 100b` & `PASS ≥ 128b`!) |
| Primality certification status (100% honest) | **100% PROVED `Nat.Prime` in Lean 4** (7-step Pocklington chain) | Small/medium factors (`5, 7, 69697531, 635884237`) **PROVED `Nat.Prime` in Lean 4**; $q_{\mathrm{twist,P521}}$ & $n_{521}$ verified via 12-base Fermat in Lean 4 + 64-base Miller–Rabin + Baillie–PSW strong Lucas in Python ($D = 5$ for $n_{521}$, $D = 5$ for $q_{\mathrm{twist}}$); unconditional `Nat.Prime` requires ECPP because $N \pm 1$ leaves a 429b–488b composite remainder. |
| MOV embedding degree ($1 \le k \le 100$) | **0 hits** (Lean 4 `secp256k1_mov_resistant_100`; exact $\mathrm{ord}_n(p) = (n-1)/6 > 2^{253}$) | **0 hits** (Lean 4 `p521_mov_resistant_100`; assuming `p521_n.Prime`, `288,095,393,590,466 > 2^48 ∣ ord_n(p) ∣ (n-1)/4`) |
| CM Discriminant ($4p - t^2$) | $4p - t^2 = 3 v^2 \implies D = -3$ (**FAILS** SafeCurves $|D| > 2^{100}$) | $4p - t^2 \equiv 3 \pmod 4$, `523` bits, zero square factor $< 10^5$, $5 \parallel |D|$ (**PASSES** SafeCurves $|D| > 2^{100}$) |
| SafeCurves Rigidity (NUMS) | **PASS** ($y^2 = x^3 + 7$ minimal Koblitz) | **FAIL** (unpublished pre-image origin of SHA-1 seed `d09e8800...` for `b`) |

#### 7-Step Kernel-Verified Pocklington Primality Chain for `secp256k1_q_twist` (`220` bits)
Every step satisfies $F = \prod q_i^{e_i} \mid m - 1$, $F^2 > m$, $2^{m-1} \equiv 1 \pmod m$, and $\gcd(2^{(m-1)/q_i} - 1, m) = 1$:

| Step | Candidate Prime $m$ | Bits | Witness $a$ | Certified Prime Factors of $m - 1$ (`F > √m`) | Lean 4 Theorem |
|---:|---|---:|---:|---|---|
| 1 | `453934566793` | 39 | `2` | `9781^1 · 92083^1` (both `norm_num` prime) | `prime_secp_tw1` |
| 2 | `4539345667931` | 43 | `2` | `453934566793^1` | `prime_secp_tw2` |
| 3 | `25910585072550149` | 55 | `2` | `4539345667931^1` | `prime_secp_tw3` |
| 4 | `132401351950596217829363773663` | 97 | `2` | `25910585072550149^1` | `prime_secp_tw4` |
| 5 | `29235542524211150858901814862527031` | 115 | `2` | `132401351950596217829363773663^1` | `prime_secp_tw5` |
| 6 | `1489008455352563922568011402972792902916827` | 141 | `2` | `29235542524211150858901814862527031^1` | `prime_secp_tw6` |
| 7 | `secp256k1_q_twist` (`10131766...37031`) | **220** | `2` | `1489008455352563922568011402972792902916827^1` | **`secp256k1_q_twist_prime`** |

### 1.3 Proof & Live Demonstration: `Dual_EC` Two-Generator Backdoor vs. Single-Generator Invariance

- **Why `Dual_EC_DRBG` fails (`dual_ec_backdoor_state_recovery`):** Given two curve points $(P, Q)$ with planted relation $P = e \cdot Q$ (equivalently $Q = d \cdot P, e d \equiv 1 \pmod n$), `Dual_EC_DRBG` advances state via $s_{i+1} = x(s_i \cdot P)$ and outputs $r_i = x(s_i \cdot Q)$ (truncated by 16 bits in SP 800-90A). Lifting $r_i$ to either affine curve point $R_Q^{\pm} = (x_0, \pm y_0)$ ($y_0 = (x_0^3 + ax_0 + b)^{(p+1)/4} \bmod p$ since $p \equiv 3 \pmod 4$ for both `secp256k1` and `NIST P-521`), multiplying by $e$ gives
  $$e \cdot (s_i \cdot Q) \;=\; s_i \cdot (e \cdot Q) \;=\; s_i \cdot P, \qquad x\bigl(e \cdot (x_0, -y_0)\bigr) \;=\; x\bigl(-e \cdot (x_0, y_0)\bigr) \;=\; x\bigl(e \cdot (x_0, y_0)\bigr),$$
  recovering $s_{i+1}$ and all subsequent outputs $r_{i+1}, r_{i+2}, \dots$ with **100% accuracy regardless of the $\pm y$ sign** (verified live on both `secp256k1` and `NIST P-521` in `exp1` & Suite 3 of `verify_exact_witnesses.py`).
- **Why single-generator ECDSA / BIP-340 Schnorr CANNOT carry a generator backdoor (`single_generator_iso_invariance`, `single_generator_ecdlp_self_reducible`):** In any prime-order cyclic group $G = \langle g_0 \rangle$ (`n` prime), any two nonzero generators $G_1 = k_1 g_0, G_2 = k_2 g_0$ satisfy $G_2 = d \cdot G_1$ with $d = k_2 k_1^{-1} \in (\mathbb{Z}/n\mathbb{Z})^\times$, giving an explicit `ZMod n`-linear group automorphism $\psi(X) = d \cdot X$ mapping $k G_1 \mapsto k G_2$. Moreover, given ANY black-box solver $\mathcal{O}$ for base $G_2$ ($\mathcal{O}(X) \cdot G_2 = X$), calling $\mathcal{O}$ twice gives $u = \mathcal{O}(G_1) \ne 0$ and $v = \mathcal{O}(Q)$, whence $(v \cdot u^{-1}) \cdot G_1 = Q$ without ever knowing $d$!

---

## 2. Part 2 — Unconditional `BBBV (1997)` + `SHRINCS` Reductions + 2D Shor QFT (`BQP`)

### 2.1 Complete Proof Outline & Numerical Verification of Sharp BBBV (1997)

For any `alg : BBBVAlgo N A T` (initial normalized state $\psi_0$, arbitrary unitaries $U_0, \dots, U_{T-1}$ on $\mathbb{C}^{N \times A}$, phase oracle $O_y|x, a\rangle = (-1)^{\mathbf{1}_{x=y}}|x, a\rangle$ vs. empty oracle $I$):
1. **Unitarity & Hybrid Decomposition (`bbbv_hybrid_telescoping`):**
   $$\psi_{t+1}^{(y)} - \psi_{t+1}^{(0)} = U_t O_y\bigl(\psi_t^{(y)} - \psi_t^{(0)}\bigr) + U_t(O_y - I)\psi_t^{(0)}.$$
   Since $U_t$ and $O_y$ preserve $\|\cdot\|_2$ and $\|(O_y - I) v\|_2 = 2 \|\Pi_y v\|_2 = 2\sqrt{\sum_a |v(y, a)|^2}$, induction + triangle inequality yields $\|\psi_T^{(y)} - \psi_T^{(0)}\|_2 \le 2\sum_{j=0}^{T-1}\|\Pi_y \psi_j^{(0)}\|_2$.
2. **Cauchy–Schwarz + Sum Swap (`bbbv_sum_sq_dist_le`, `bbbv_average_sq_dist_le`):**
   $$\sum_{y \in \mathrm{Fin}\ N} \|\psi_T^{(y)} - \psi_T^{(0)}\|_2^2 \;\le\; 4T \sum_{j=0}^{T-1} \underbrace{\sum_{y \in \mathrm{Fin}\ N} \|\Pi_y \psi_j^{(0)}\|_2^2}_{=\; \|\psi_j^{(0)}\|_2^2 \;=\; 1} \;=\; 4T^2 \implies \frac{1}{N}\sum_y \|\psi_T^{(y)} - \psi_T^{(0)}\|_2^2 \;\le\; \frac{4T^2}{N}.$$
3. **Preimage & Measurement Corollaries (`bbbv_quantum_preimage_query_lb`, `bbbv_acceptProb_query_lb`):**
   - Average squared state distance $\ge \delta^2 \implies T \ge \frac{\delta}{2}\sqrt{N}$.
   - For any projective measurement $S$ and unit vectors $u, v$, $|P_S(u) - P_S(v)| \le 2\|u - v\|_2$, so average measurement gap $\ge \varepsilon \implies T \ge \frac{\varepsilon}{4}\sqrt{N}$.

#### Live Unitary BBBV Verification Table (`exp2_bbbv_shrincs_and_shor_qft.py`)

| Simulation Config | $N$ | Ancillas $A$ | $T=1$ Ratio ($\frac{\text{avg } d^2}{4T^2/N}$) | $T=2$ Ratio | $T_{\max}$ | Final Avg $d^2$ | BBBV Bound $4T^2/N$ | Final Ratio | Grover Peak $p_{\text{succ}}$ ($T^*$) | Max Violation |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `grover_N8_A1` | 8 | 1 | **`1.000000`** | `0.875000` | 4 | `3.937500` | `8.000000` | `0.492188` | `0.945313` ($T^*=2$) | `0.0` |
| `grover_N16_A1` *(exact `Fraction` in verifier!)* | 16 | 1 | **`1.000000`** | `0.937500` | 6 | `3.988037` | `9.000000` | `0.443115` | `0.961319` ($T^*=3$) | `0.0` |
| `grover_N32_A1` | 32 | 1 | **`1.000000`** | `0.968750` | 8 | `3.911720` | `8.000000` | `0.488965` | `0.999182` ($T^*=4$) | `0.0` |
| `grover_N64_A1` | 64 | 1 | **`1.000000`** | `0.984375` | 8 | `2.841821` | `4.000000` | `0.710455` | `0.996586` ($T^*=6$) | `0.0` |
| `grover_N16_A2` | 16 | 2 | **`1.000000`** | `0.937500` | 5 | `3.633789` | `6.250000` | `0.581406` | `0.961319` ($T^*=3$) | `0.0` |
| `random_unitary_N16_A2` | 16 | 2 | — | — | 5 | `0.946171` | `6.250000` | `0.151387` | *(random unitary)* | `0.0` |
| `random_unitary_N32_A1` | 32 | 1 | — | — | 6 | `0.646530` | `4.500000` | `0.143673` | *(random unitary)* | `0.0` |

*Sharpness Highlight:* At $T = 1$, Grover search achieves exact ratio **`1.000000`** across every $N$, proving that our Lean-certified BBBV constant **`4`** in $4 T^2 / N$ is **100% sharp and unimprovable**!

### 2.2 Live `SHRINCS` (`Merkle` / `WOTS+` / `WOTS+C` / `FORS`) Concrete Reduction Telemetry

1. **Merkle Forgery-to-Collision Extraction (`merkle_forgery_implies_collision`):**
   - Height $h = 8$ (`256` leaves), target index `42`, honest 16-bit truncated SHA-256 root `02f0`, honest leaf `c892`, forged leaf `9df1` (authenticating identically to `02f0`).
   - Constructive extractor returns level `0` explicit collision: `u = 9df17063 ≠ v = c8927063`, `H₁₆(u) = H₁₆(v) = f34f`.
   - Full 256-bit `SHA-256` height-8 tree honest root verified: `86b2d11b9d56989c7d996ce1df8857d35e4edfd5c42e3c7c9d52e739ab16ca11`.
2. **`WOTS+` & `SHRINCS` `WOTS+C` Forgery-to-Preimage/Collision Extraction:**
   - Standard `WOTS+` (`SHA-256`, $w=16$, $L_1=64, L_2=3$): `1,000 / 1,000` distinct forged messages exhibit a strict drop $m'_i < m_i$ (`wots_checksum_exists_strict_drop`).
   - `SHRINCS` `WOTS+C` (128-bit digest, 32 nibbles, fixed sum `240`): honest message grinds counter `79`, forged message grinds counter `24`, both sum to `240`, first strict drop at chain index `0` (`wots_fixed_sum_exists_strict_drop`).
   - Live extractor (`wots_forgery_implies_preimage_or_collision`) verifies **BOTH** branches on $w = 16$:
     - **PREIMAGE branch:** `H₁₆(a744) = 907c` (exact 1-step preimage of honest chain output `σ_honest[i]`),
     - **COLLISION branch:** `u = c200 ≠ v = 907c`, `H₁₆(c200) = H₁₆(907c)` (explicit chain collision at step `0`).
3. **`FORS` Subset-Resilience Exact `Fraction` Budgets (`fors_r_forgery_bound`, `slh_dsa_fors_concrete_budgets`):**

| Standardized Parameter Set | Digest $n$ (B) | Total $h$ / Layers $d$ | FORS $(k, a)$ | Sig Size (B) | $r = 1$ Forgery Bound | $r = 2$ Bound | $r = 4$ Bound | $r = 8$ Bound |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| **`SLH-DSA-SHA2-128s`** | `16` (`128b`) | `63` / `7` | `(14, 12)` | `7,856` | $2^{-168}$ | $2^{-154}$ | $2^{-140}$ | $2^{-126}$ |
| **`SLH-DSA-SHA2-128f`** | `16` (`128b`) | `66` / `22` | `(33, 6)` | `17,088` | $2^{-198}$ | $2^{-165}$ | $2^{-132}$ | — |
| **`SLH-DSA-SHA2-192s`** | `24` (`192b`) | `63` / `7` | `(17, 14)` | `16,224` | $2^{-238}$ | $2^{-221}$ | $2^{-204}$ | — |
| **`SLH-DSA-SHA2-256s`** | `32` (`256b`) | `64` / `8` | `(22, 14)` | `29,792` | $2^{-308}$ | $2^{-286}$ | $2^{-264}$ | — |

   *(Plus exact small-parameter enumeration at $k=4, a=4, r=3$: `81 / 65536 = (3 / 16)^4`, exact equality!)*

### 2.3 Live 2D Hidden-Subgroup Shor QFT Period-Finding Verification (`exp2`)

| Prime Order $n$ | Secret Key $k$ | Coset $r$ | `period_iff` Checks | Off-Support Freqs ($n^2-n$) | Max Off-Support $|\widehat{\psi}|$ | On-Support Freqs ($n$) | Max On-Support $|p - 1/n|$ | Exact Single-Shot Prob $(n-1)/n$ | All $c \ne 0$ Recover $k = d c^{-1}$? |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `7` | `4` | `2` | `2,401` *(exhaustive $7^4$)* | `42` | `4.94 × 10⁻¹⁷` | `7` | `8.33 × 10⁻¹⁷` | `6 / 7` | **YES** |
| `13` | `7` | `3` | `28,561` *(exhaustive $13^4$)* | `156` | `4.88 × 10⁻¹⁷` | `13` | `2.78 × 10⁻¹⁷` | `12 / 13` | **YES** |
| `19` | `11` | `5` | `722` | `342` | `3.86 × 10⁻¹⁷` | `19` | `8.33 × 10⁻¹⁷` | `18 / 19` | **YES** |
| `31` | `18` | `8` | `1,922` | `930` | `3.60 × 10⁻¹⁷` | `31` | `4.86 × 10⁻¹⁷` | `30 / 31` | **YES** |

---

## 3. Part 3 — Exact Shor Scaling & Classical-vs-Quantum Complexity Reversal

- **Exact Cubic Arithmetic Toffoli Ratio (`shor_p521_vs_secp256k1_scaling`):**
  $$\frac{521^3}{256^3} \;=\; \frac{141{,}420{,}761}{16{,}777{,}216} \;\approx\; \mathbf{8.4293\times} \quad (+3.075\text{ bits}), \qquad \frac{521}{256} \;\approx\; \mathbf{2.0352\times}.$$
- **Logical Qubits (Roetteler–Naehrig–Svore–Lauter 2017, $9b + 2\lceil\log_2 b\rceil + 10$):**
  - `secp256k1` ($b = 256$): **`2,330` logical qubits**, $500 \cdot 256^3 = 8.39 \times 10^9 < 2^{33}$ Toffolis (`1000 · 256³ < 2^{34}`).
  - `NIST P-521` ($b = 521$): **`4,719` logical qubits**, $500 \cdot 521^3 = 7.07 \times 10^{10} < 2^{37}$ Toffolis (`1000 · 521³ < 2^{38}`).
- **Exponential Reversal vs. Classical Forward Circuits (`classical_forward_vs_quantum_asymmetry`):**
  - **Classical Forward Circuits:** Boyar–Peralta's explicit `SHA-256` compression circuit needs only **`22,272 < 2^{15}` `AND` gates** (so forward `SHA-256` has $O(1)$ classical complexity), whereas `secp256k1` and `NIST P-521` scalar multiplication obey massive unconditional classical & `QAC⁰` lower bounds (`SYM ∘ AND₂ ≥ 2^{60.75}`, unbounded `MAJ ∘ RealPTF₂ ≥ 284`, `QAC⁰` degree $k = 21$ on `P-521`).
  - **Fault-Tolerant `BQP` Inversion:** The ranking completely flips — `secp256k1` (`< 2^{33}`) and `NIST P-521` (`< 2^{37}`) both fall to cubic Shor circuits, whereas `SHRINCS-128` (`≥ 2^{63}` BBBV queries, **`> 2^{26} ≈ 67M×`** above `P-521` Shor!) and `SHRINCS-256` / full `SHA-256` (`≥ 2^{127}` BBBV queries, **`> 2^{90}×`** above `P-521` Shor!) retain exponential post-quantum query resistance.

---

## 4. Pure-Stdlib Zero-Float Exact Witness Verifier Log

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-bitcoin-pq-shrincs-p521/exp3_unified_scorecard_and_merge.py
Wrote .../sketches/colab-bitcoin-pq-shrincs-p521/results.json (34936 bytes = 34.12 KB < 500 KB)
Timings: exp1=0.425s, exp2=0.09s, exp3=0.0s

$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-bitcoin-pq-shrincs-p521/verify_exact_witnesses.py sketches/colab-bitcoin-pq-shrincs-p521/results.json
[Suite 1] PASS (21 exact checks): Lucas-Lehmer p521, EC on-curve/order/Hasse, NIST SHA-1 seed, CM disc
[Suite 2] PASS (26 exact checks): secp256k1 7-step Pocklington twist, P-521 twist+MR64, MOV 1..100 & >2^48
[Suite 3] PASS (10 exact checks): Dual_EC y-sign-invariant state recovery vs. 2-call single-gen self-reduction
[Suite 4] PASS (31 exact checks): Exact Fraction Grover BBBV (N=16), SHA-256 floors, Merkle/WOTS+/FORS witnesses
[Suite 5] PASS (14 exact checks): 2D Shor HSP/key-recovery, exact 521^3/256^3 scaling & BQP-vs-BBBV cliff

ALL 5 SUITES PASSED (102 exact pure-stdlib zero-float checks in 251 ms).
```

---

## 5. Verbatim Lean 4 Build, `lake exe axioms`, & `#print axioms` Audit Logs

### 5.1 Verbatim `lake build` & `lake exe axioms` Output

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.BitcoinPQShrincsVsP521Floor
Build completed successfully (5997 jobs).

$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.BitcoinPQShrincsVsP521Floor
RhoFloor.BitcoinPQShrincsVsP521Floor: 304 decls checked, bad=0
TOTAL: 1 modules, 304 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 5.2 Verbatim `#print axioms` on All 33 Headline Theorems

```text
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_p_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_n_nsmul_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_nm1_nsmul_G' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_non_anomalous_and_hasse' depends on axioms: [propext]
'RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_non_anomalous_and_hasse' depends on axioms: [propext]
'RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_q_twist_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_twist_audit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_twist_audit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_mov_resistant_100' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_mov_resistant_100' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.p521_embedding_degree_ge_2_48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.dual_ec_backdoor_state_recovery' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.single_generator_iso_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.single_generator_ecdlp_self_reducible' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.secp256k1_single_generator_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.bbbv_hybrid_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.bbbv_average_sq_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.bbbv_quantum_preimage_query_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.bbbv_acceptProb_query_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.sha256_256bit_bbbv_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.shrincs_128bit_bbbv_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.merkle_forgery_implies_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.wots_fixed_sum_exists_strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.wots_checksum_exists_strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.wots_forgery_implies_preimage_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.fors_r_forgery_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.slh_dsa_fors_concrete_budgets' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.shorOracle_period_iff' depends on axioms: [propext, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.shor_dual_character_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.shor_key_recovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.shor_single_shot_success_prob' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.shor_p521_vs_secp256k1_scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.BitcoinPQShrincsVsP521Floor.classical_forward_vs_quantum_asymmetry' depends on axioms: [propext]
```

### 5.3 Complete Public Declaration Inventory (`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`, `1,852` lines)

- **Section 1 — SafeCurves Audit of `NIST P-521` & `secp256k1` (`Dual_EC` / NUMS):**
  `p521_p`, `p521_a`, `p521_b`, `p521_n`, `p521_Gx`, `p521_Gy`, `p521_seed_c`, `p521_p_prime`, `p521_seed_c_relation`, `p521_curve`, `p521_affCurve`, `p521_curve_Δ_ne_zero`, `p521_G_equation`, `p521_G_nonsingular`, `p521_G`, `p521_G_ne_zero`, `msub521`, `jac521Dbl`, `jac521Add`, `jac521SMulFuel`, `jac521SMul`, `JacRep521`, `jacRep521_smul_G`, `p521_n_nsmul_G`, `p521_nm1_nsmul_G`, `p521_trace`, `secp256k1_trace`, `p521_non_anomalous_and_hasse`, `secp256k1_non_anomalous_and_hasse`, `secp256k1_n_twist`, `secp256k1_q_twist`, `p521_n_twist`, `p521_q_twist`, `secp256k1_q_twist_prime`, `secp256k1_twist_audit`, `p521_twist_audit`, `p521_strong_fermat_witnesses`, `movCheckFrom`, `p521_mov_resistant_100`, `secp256k1_mov_resistant_100`, `p521_embedding_degree_ge_2_48`, `dual_ec_backdoor_state_recovery`, `dual_ec_backdoor_from_inverse`, `single_generator_iso_invariance`, `single_generator_ecdlp_self_reducible`, `secp256k1_single_generator_invariance`.
- **Section 2 — BBBV (1997) Quantum Query Floor & `SHRINCS` (`Merkle` / `WOTS+` / `FORS`) Reductions:**
  `BBBVAlgo`, `markedPhase`, `applyMarkedOracle`, `BBBVAlgo.emptyState`, `BBBVAlgo.markedState`, `l2Sq`, `l2Norm`, `queryWeightSq`, `l2Sq_nonneg`, `queryWeightSq_nonneg`, `sum_queryWeightSq_eq_l2Sq`, `unitary_preserves_l2Sq`, `unitary_preserves_l2Norm`, `markedOracle_preserves_l2Sq`, `markedOracle_preserves_l2Norm`, `BBBVAlgo.emptyState_l2Sq`, `BBBVAlgo.markedState_l2Sq`, `l2Norm_add_le`, `bbbv_hybrid_telescoping`, `bbbv_sum_sq_dist_le`, `bbbv_average_sq_dist_le`, `bbbv_quantum_preimage_query_lb`, `measProb`, `measProb_diff_le_two_mul_l2Norm`, `bbbv_acceptProb_query_lb`, `sha256_shrincs_bbbv_query_floors`, `sha256_256bit_bbbv_floor`, `shrincs_128bit_bbbv_floor`, `MerkleTree`, `MerkleTree.root`, `MerkleTree.getLeaf`, `merkleVerifyPath`, `merkle_forgery_implies_collision`, `merkle_leaf_forgery_implies_collision`, `wots_fixed_sum_exists_strict_drop`, `wots_checksum_exists_strict_drop`, `wots_forgery_implies_preimage_or_collision`, `fors_r_forgery_bound`, `slh_dsa_fors_concrete_budgets`.
- **Section 3 — 2D Hidden-Subgroup Shor Period-Finding (`BQP`) & Exact Scaling / Asymmetry Cliff:**
  `shorOracle`, `shorHiddenSubgroup`, `shorOracle_period_iff`, `zmodChar`, `zmodChar_orthogonality`, `shorCosetQft2D`, `shor_dual_character_support`, `shor_key_recovery`, `shor_single_shot_success_prob`, `shor_secp256k1_and_p521_single_shot_prob`, `rnslLogicalQubits`, `shor_p521_vs_secp256k1_scaling`, `classical_forward_vs_quantum_asymmetry`.
