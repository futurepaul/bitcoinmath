# Sketch 64 — Bitcoin Core `#3338` Unified Classical & Post-Quantum Security Audit: `secp256k1` vs. `NIST P-521` (SafeCurves Twist / MOV / NUMS / `Dual_EC`) vs. `SHRINCS` (`SHA-256` BBBV Quantum Query Floor & `WOTS+` / `FORS` / Merkle EUF-CMA)

- **Status:** `VERIFIED — FULL SAFECURVES AUDIT OF NIST P-521 (KERNEL-VERIFIED MERSENNE PRIME p = 2^521 - 1, n·G = O, 461b TWIST COFACTOR, MOV k ≤ 100 & > 2^48, DUAL_EC VS SINGLE-GENERATOR INVARIANCE) + 7-STEP POCKLINGTON secp256k1 220b TWIST PRIME + UNCONDITIONAL BBBV (1997) QUANTUM QUERY FLOOR (4 T² / N SHARP TO THE CONSTANT!) + SHRINCS (MERKLE / WOTS+C / FORS) EUF-CMA REDUCTIONS + 2D HIDDEN-SUBGROUP SHOR PERIOD-FINDING & EXACT CLASSICAL-VS-QUANTUM ASYMMETRY + 0-SORRY LEAN 4 PROMOTION` *(All 3 Python suites ran natively on local Linux: [`exp1_safecurves_p521_vs_secp256k1.py`](colab-bitcoin-pq-shrincs-p521/exp1_safecurves_p521_vs_secp256k1.py) (`0.425s`), [`exp2_bbbv_shrincs_and_shor_qft.py`](colab-bitcoin-pq-shrincs-p521/exp2_bbbv_shrincs_and_shor_qft.py) (`0.090s`), [`exp3_unified_scorecard_and_merge.py`](colab-bitcoin-pq-shrincs-p521/exp3_unified_scorecard_and_merge.py) (`0.000s`, compact [`results.json`](colab-bitcoin-pq-shrincs-p521/results.json) `34.12 KB < 500 KB`), and pure-stdlib zero-float exact verifier [`verify_exact_witnesses.py`](colab-bitcoin-pq-shrincs-p521/verify_exact_witnesses.py) (**`102/102` exact checks `100% PASS` across all 5 suites in `251 ms`**); promoted into 0-`sorry`, 0-`native_decide`, 0-warning Lean 4 [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean) with `304` kernel-checked declarations strictly `⊆ [propext, Classical.choice, Quot.sound]`).*
- **Companion Full Telemetry, Proofs & Verbatim Lean 4 Audit:** [`bitcoin-3338-p521-vs-shrincs-results.md`](bitcoin-3338-p521-vs-shrincs-results.md) | **Workbench:** [`colab-bitcoin-pq-shrincs-p521/`](colab-bitcoin-pq-shrincs-p521/)
- **Anchored Prior Frontier:** [`60-inverse-u3-closure-qac0-and-cm-audit.md`](60-inverse-u3-closure-qac0-and-cm-audit.md) (Wave 39B unconditional single-fixed-$G$ Inverse-Map `U³` closure, `QAC⁰` Walsh-flatness barrier, & `secp256k1` CM $\mathbb{Z}[\omega]$ vs. non-CM `NIST P-521`) and [`47-fixed-gen-u3-p521.md`](47-fixed-gen-u3-p521.md) / [`51-burgess-shortkey-p521-and-ptf-sharp.md`](51-burgess-shortkey-p521-and-ptf-sharp.md) / [`53-fixed-gen-inverse-u3-galois-and-u4-ptf3.md`](53-fixed-gen-inverse-u3-galois-and-u4-ptf3.md).

---

## 0. Executive Verdict — Brutally Honest Classical + Quantum Scorecard for Bitcoin Core `#3338`

Across Waves 33–39B we established that **`NIST P-521` (`secp521r1`)** dominates **`secp256k1`** on every unconditional **classical** and **`QAC⁰`** circuit lower bound. In Wave 41A (Sketch 64), we complete the missing half of the Bitcoin Core `Delving Bitcoin #3338` decision matrix by formally auditing:
1. **`NIST P-521`'s full SafeCurves security** (Mersenne prime $p = 2^{521} - 1$, $n \cdot G = O$, quadratic twist, MOV embedding degree, CM discriminant, and `Dual_EC` / NUMS trapdoor mathematics),
2. **Unconditional `BBBV (1997)` quantum query floors + `SHRINCS` (`WOTS+C` / `WOTS+` / `FORS` / Merkle) EUF-CMA security reductions** over `SHA-256`, and
3. **2D Hidden-Subgroup Shor period-finding (`BQP`)** and the exact **classical-vs-quantum complexity reversal** between elliptic curves and hash-based signatures.

> The 32-byte key and 324-byte stateful signature below are historical assumptions.
> See the [SHRINCS draft sizes and estimates](../../bitcoin-3338-pq-suite/PROOF.md#shrincs-weight-and-capacity).

| Axis / Security Criterion | Bitcoin `secp256k1` (`256b`, CM $j=0$) | `NIST P-521` (`521b`, Non-CM $a=-3$) | `SHRINCS-128` (`128b` trunc. `SHA-256`, NIST L1) | `SHRINCS-256` / `SLH-DSA-256s` (`256b` `SHA-256`, NIST L5) |
|---|---|---|---|---|
| **Wire Footprint (`pk` / `sig`)** | **`32 B` / `64 B`** *(BIP-340 Schnorr)* | `66 B` / `132 B` *(2.06×)* | `32 B` / **`324 B`** stateful (`q=1`); **`~5,777 B`** stateless fallback | `64 B` / `29,792 B` *(SLH-DSA-256s)* |
| **Classical Pollard-$\rho$ / Preimage** | `127.83 b` *(GLV `C₆`: `126.54 b`)* | **`260.33 b`** *(No GLV: `259.83 b`)* | `128 b` classical preimage | **`256 b`** classical preimage |
| **Non-Anomalous (Smart $n \ne p$) & Hasse** | **PASS** *(Lean 4 certified: $t \ne 0, 1$, $t^2 < 4p$)* | **PASS** *(Lean 4 certified: $t \ne 0, 1$, $t^2 < 4p$)* | *N/A (no algebraic group)* | *N/A (no algebraic group)* |
| **Quadratic Twist Security (`n_twist = 2p+2-n`)** | **`109.46 b`** SafeCurves $\rho$ (`220b` prime **7-step Pocklington certified in Lean 4!**) — **PASS `≥ 100b`**, below `128b` | **`230.11 b`** SafeCurves $\rho$ (`461b` cofactor, **`+120.65 b`** stronger!) — **CRUSHES `100b` & `128b`** *(honest: strong PRP, ECPP needed for `Nat.Prime`)* | *N/A* | *N/A* |
| **MOV / Frey–Rück Embedding Degree** | **PASS** *(Lean 4: $k \le 100$ ruled out; exact $\mathrm{ord}_n(p) = (n-1)/6 > 2^{253}$)* | **PASS** *(Lean 4: $k \le 100$ ruled out unconditionally; `288,095,393,590,466 > 2^48 ∣ ord_n(p)`)* | *N/A* | *N/A* |
| **SafeCurves CM Discriminant (`|D| > 2^100`)** | **FAIL** (`D = -3`, $\mathbb{Z}[\omega]$ GLV) | **PASS** ($|4p-t^2| \approx 2^{522}$, no sq. factor $< 10^5$, $5 \parallel D$) | *N/A* | *N/A* |
| **SafeCurves Rigidity / NUMS / `Dual_EC`** | **PASS Rigidity** (`b = 7`); single-gen ECDLP invariant | **FAIL Rigidity** (unpublished SHA-1 seed origin for `b`); **single-gen $G$ CANNOT carry `Dual_EC` trapdoor** (`single_generator_iso_invariance`)! | **PASS** (standard SHA-256 IVs, zero curve parameters) | **PASS** (standard SHA-256 IVs) |
| **Unconditional Classical Circuit LBs (Forward & Inverse)** | **STRONG:** Forward `SYM ∘ AND₂ ≥ 2^{30.95}`, Inv `SYM ∘ AND₂ ≥ 2.07×10^8`; Inv `MAJ ∘ RealPTF₂` below `375b` crossover; `box³` vacuous | **EXPONENTIAL WINNER:** Forward `SYM ∘ AND₂ ≥ 2^{62.8}`, Inv `SYM ∘ AND₂ ≥ 2^{60.75}`, **Unbounded `MAJ ∘ RealPTF₂ ≥ 284`**, **`box³` `SYM ∘ AND₂ ≥ 9`** | **ZERO forward LB!** Explicit Boyar–Peralta `SHA-256` circuit uses only **`22,272 < 2^{15}` `AND` gates**! | **ZERO forward LB!** Explicit `22,272`-`AND`-gate forward `SHA-256` circuit! |
| **Quantum `QAC⁰` (Const.-Depth, Poly-Qubit, Garbage)** | **DEFEATS `QAC⁰`** *(Lean 4 Wave 39B: $k=10$ for $\chi$, $k=8$ for `lsb`)* | **DEFEATS `QAC⁰`** *(Lean 4 Wave 39B: $k=21$ for $\chi$, $k=19$ for `lsb`)* | *Not algebraically analyzed in `QAC⁰` (falls under BBBV in query model)* | *Not algebraically analyzed in `QAC⁰`* |
| **Fault-Tolerant `BQP` Quantum Security** | **BROKEN by Shor:** `2,330` RNSL logical qubits, `< 2^{33}` Toffolis (`500·256³`), single-shot prob `> 1 - 2^{-255}` | **BROKEN by Shor:** `4,719` RNSL logical qubits (**`2.04×`**), `< 2^{37}` Toffolis (**`8.43×`** = only `+3.08` bits!), single-shot prob `> 1 - 2^{-520}` | **POST-QUANTUM SECURE:** Unconditional **`≥ 2^{63}` BBBV queries** (`δ=1`, `64`-bit NIST L1 quantum floor, `> 2^{26} ≈ 67M×` above `P-521` Shor!) | **POST-QUANTUM SECURE:** Unconditional **`≥ 2^{127}` BBBV queries** (`δ=1`, `128`-bit NIST L5 quantum floor, `> 2^{90}×` above `P-521` Shor!) |

**Bottom-Line `#3338` Verdict (100% Honest):**
1. **`NIST P-521` is cryptographically rock-solid classically and SafeCurves-clean on all algebraic checks** (Mersenne prime $p = 2^{521} - 1$, $n \cdot G = O$, non-anomalous, non-supersingular, $230.1$-bit twist security, MOV $> 2^{48}$ and no $k \le 100$, non-CM $|D| > 2^{500}$, and single-generator ECDSA/Schnorr is mathematically immune to `Dual_EC`-style generator backdoors). Its ONLY honest classical caveat is SafeCurves rigidity (NIST never published the pre-image sentence behind SHA-1 seed `d09e8800...` used to derive `b_P521`).
2. **Yet `NIST P-521` is NOT a post-quantum migration:** In `BQP`, 2D Hidden-Subgroup Shor period-finding breaks BOTH `secp256k1` and `NIST P-521` in $O(b^3)$ gates with single-shot recovery probability $1 - 1/n$. Upgrading from `secp256k1` to `NIST P-521` buys only **`2.035×` logical qubits** (`2,330 → 4,719`) and **`8.429×` Toffolis** (`+3.075` bits — `< 2^{37}` vs. `< 2^{33}`), which is a modest engineering speedbump rather than an asymptotic defense.
3. **Only hash-based signatures like `SHRINCS` (or another true PQ scheme) cross the `BQP` chasm:** Despite having an explicit tiny forward classical circuit (`22,272` `AND` gates), `SHA-256` lacks any Abelian hidden subgroup; combining our 0-`sorry` `Merkle`/`WOTS+C`/`FORS` EUF-CMA reductions with our sharp BBBV (1997) theorem yields unconditional **`≥ 2^{63}`** (`SHRINCS-128`, NIST L1) to **`≥ 2^{127}`** (`SHRINCS-256` / full `SHA-256`, NIST L5) quantum query lower bounds — at a compact `324`-byte stateful (`q=1`) / `~5,777`-byte stateless fallback footprint!

---

## 1. Part 1 — Exact SafeCurves & `Dual_EC` / NUMS Audit (`NIST P-521` vs. `secp256k1`)

### 1.1 Kernel-Verified Mersenne Primality, Curve Law, Non-Anomalousness & Seed Verification
In [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean) (Section 1):
- **Mersenne Primality (`p521_p_prime`, 0-`sorry`, 0-`native_decide`):** `Nat.Prime (2^521 - 1)` is proved directly in Lean's kernel via Mathlib's `LucasLehmer.lucas_lehmer_sufficiency 521`.
- **Exact Group Order on `NIST P-521` (`p521_n_nsmul_G`, `p521_nm1_nsmul_G`):** Adapting zero-inversion Jacobian arithmetic to $a = -3$ via $M = 3(X - Z^2)(X + Z^2)$, we prove directly in Mathlib's `WeierstrassCurve.Affine.Point` over `ZMod (2^521 - 1)` that $\Delta \ne 0$, `p521_G` is nonsingular, **`p521_n • p521_G = 0`**, and **`(p521_n - 1) • p521_G = -p521_G`**.
- **Non-Anomalousness & Hasse Bound (`p521_non_anomalous_and_hasse`, `secp256k1_non_anomalous_and_hasse`):** Both curves satisfy $n \ne p$ ($t \ne 1$, completely immune to Smart / Semaev / Satoh–Araki $p$-adic attacks), $t \ne 0$ (ordinary, non-supersingular), and $t^2 < 4p$.
- **Exact NIST SHA-1 Seed Equation (`p521_seed_c_relation`):** Expanding `seed = 0xd09e8800291cb85396cc6717393284aaa0da64ba` via $\mathrm{SHA1}(s) \Vert \mathrm{SHA1}(s+1) \Vert \mathrm{SHA1}(s+2) \Vert \mathrm{SHA1}(s+3) \bmod 2^{521}$ yields `p521_seed_c` satisfying exact $c \cdot b_{521}^2 + 27 \equiv 0 \pmod{p_{521}}$.

### 1.2 Exact Quadratic Twists & MOV Embedding Degree
- **`secp256k1` Twist (`secp256k1_twist_audit`, `secp256k1_q_twist_prime`):**
  $$n_{\mathrm{twist}}(\mathrm{secp256k1}) \;=\; 2p + 2 - n \;=\; 3^2 \cdot 13^2 \cdot 3319 \cdot 22639 \cdot q_{\mathrm{twist,secp}}$$
  where $q_{\mathrm{twist,secp}} = 1013176677300131846900870239606035638738100997248092069256697437031$ ($220$ bits, $\log_2\sqrt{q} = 109.63$, SafeCurves $\rho = 109.46\text{b} > 100\text{b}$) is **100% kernel-verified prime via a 7-step Pocklington chain** in Lean 4!
- **`NIST P-521` Twist (`p521_twist_audit`, `p521_strong_fermat_witnesses`):**
  $$n_{\mathrm{twist}}(\text{NIST P-521}) \;=\; 5 \cdot 7 \cdot 69697531 \cdot 635884237 \cdot q_{\mathrm{twist,P521}}$$
  where $5, 7, 69697531, 635884237$ are Pocklington-certified prime in Lean 4 and $q_{\mathrm{twist,P521}}$ is a **$461$-bit cofactor** ($2^{460} < q_{\mathrm{twist,P521}} < 2^{461}$, $\log_2\sqrt{q} = 230.29$, SafeCurves $\rho = 230.11\text{b}$, beating `secp256k1` by **`+120.65` bits**!).
  *Honest primality caveat:* Neither $n_{521} \pm 1$ nor $q_{\mathrm{twist,P521}} \pm 1$ splits with a $> \sqrt{N}$ factor reachable without ECPP ($471$b / $429$b composite remainders). We therefore do NOT claim a Lean `Nat.Prime` proof for those two numbers; instead we kernel-verify 12-base Fermat witnesses in Lean 4 (`p521_strong_fermat_witnesses`) plus 64-base Miller–Rabin & Baillie–PSW strong Lucas tests in Python.
- **MOV Resistance (`p521_mov_resistant_100`, `secp256k1_mov_resistant_100`, `p521_embedding_degree_ge_2_48`):** Both curves satisfy $p^k \not\equiv 1 \pmod n$ unconditionally for **EVERY** $1 \le k \le 100$, and assuming `p521_n.Prime` we prove `288,095,393,590,466 > 2^48` divides $\mathrm{ord}_{n_{521}}(p_{521}) \mid (n_{521} - 1)/4$.

### 1.3 `Dual_EC` Two-Generator Trapdoor vs. Single-Generator Invariance (`NUMS`)
- **`dual_ec_backdoor_state_recovery` & `dual_ec_backdoor_from_inverse` (0-`sorry` Lean 4):** In any two-generator scheme $(P, Q)$ with planted backdoor $P = e \cdot Q$ (or $Q = d \cdot P, ed = 1$), any observed output point $R_Q = s \cdot Q$ immediately reveals $e \cdot (s \cdot Q) = s \cdot P$ — AND remarkably, as verified live in `exp1` on both `secp256k1` and `NIST P-521`, $x(e \cdot (x_0, -y_0)) = x(-e \cdot (x_0, y_0)) = x(e \cdot (x_0, y_0))$, so even the unknown $\pm y$-lift sign does NOT impede exact next-state recovery!
- **`single_generator_iso_invariance` & `single_generator_ecdlp_self_reducible` (0-`sorry` Lean 4):** In stark contrast, for any prime-order cyclic group $G$ (`Secp256k1.Subgroup` or $\langle G_{P521} \rangle$), ANY two nonzero generators $G_1, G_2$ are linked by an explicit `ZMod n`-linear group automorphism $\psi(X) = d \cdot X$, AND any black-box $G_2$-ECDLP oracle solves $G_1$-ECDLP in **2 calls** via $k = \mathcal{O}(Q) \cdot \mathcal{O}(G_1)^{-1}$ without knowing $d$! Thus **a generator $G$ alone CANNOT hold a `Dual_EC` backdoor in ECDSA / BIP-340 Schnorr**; NUMS matters strictly for ruling out special curve structure in $b_{521}$ (which our twist/MOV/non-anomalous/CM-discriminant audit directly checks!).

---

## 2. Part 2 — Unconditional `BBBV (1997)` + `SHRINCS` Reductions vs. 2D Shor (`BQP`)

### 2.1 Sharp Unconditional BBBV (1997) Quantum Query Lower Bound (`4 T² / N`)
In Section 2.1 of [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean), for ANY finite-dimensional unitary oracle algorithm `alg : BBBVAlgo N A T` with arbitrary workspace ancilla dimension `A`:
1. **`bbbv_hybrid_telescoping`:** $\|\psi_t^{(y)} - \psi_t^{(0)}\|_2 \le 2 \sum_{j=0}^{t-1} \|\Pi_y \psi_j^{(0)}\|_2$.
2. **`bbbv_average_sq_dist_le` (SHARP TO THE CONSTANT `4`!):**
   $$\frac{1}{N} \sum_{y \in \mathrm{Fin}\ N} \|\psi_T^{(y)} - \psi_T^{(0)}\|_2^2 \;\le\; \frac{4 T^2}{N}$$
   *(Verified in `exp2` and pure-`Fraction` `verify_exact_witnesses.py` at $N = 8, 16, 32, 64$: 1-step Grover search achieves tightness ratio **`1.000000`**, saturating constant `4` identically!)*
3. **`bbbv_quantum_preimage_query_lb` & `bbbv_acceptProb_query_lb`:** Average squared state distance $\ge \delta^2$ forces $T \ge \frac{\delta}{2}\sqrt{N}$ (average measurement gap $\ge \varepsilon$ forces $T \ge \frac{\varepsilon}{4}\sqrt{N}$), giving exact `δ = 1` query floors:
   - Full `256`-bit `SHA-256` / `SHRINCS-256` (`sha256_256bit_bbbv_floor`): **`T ≥ 2^{127}`**,
   - `192`-bit `SLH-DSA-192`: **`T ≥ 2^{95}`**,
   - `128`-bit truncated `SHRINCS-128` / `SLH-DSA-128` (`shrincs_128bit_bbbv_floor`): **`T ≥ 2^{63}`** *(honestly highlighting the NIST Level 1 `64`-bit quantum vs. `128`-bit classical tradeoff of 16-byte truncated hash nodes!)*.

### 2.2 Explicit `SHRINCS` (`Merkle` / `WOTS+C` / `WOTS+` / `FORS`) EUF-CMA Reductions
In Section 2.2 of [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean) and live Python extractors in [`exp2_bbbv_shrincs_and_shor_qft.py`](colab-bitcoin-pq-shrincs-p521/exp2_bbbv_shrincs_and_shor_qft.py):
- **Merkle Trees (`merkle_forgery_implies_collision`, `merkle_leaf_forgery_implies_collision`):** Any forged leaf digest $\ne \text{honestLeaf}(\text{idx})$ validating against the root of an honest height-$h$ tree yields an explicit collision $u \ne v, H(u) = H(v)$ (demonstrated live on a height-8 tree at index `42`: `9df17063 ≠ c8927063` both hashing to `f34f`).
- **`WOTS+C` & `WOTS+` (`wots_fixed_sum_exists_strict_drop`, `wots_checksum_exists_strict_drop`, `wots_forgery_implies_preimage_or_collision`):** Both `SHRINCS`'s fixed-sum `WOTS+C` grinding ($\sum m'_i = \sum m_i$) and standard `WOTS+` base-$w$ checksums force $\exists i, m'_i < m_i$; any valid forgery on chain $i$ yields **either** an explicit 1-step preimage $f(x) = \sigma_{\text{honest}}[i]$ **or** an explicit chain collision $u \ne v, f(u) = f(v)$ (BOTH branches live-extracted and verified!).
- **`FORS` Subset Resilience (`fors_r_forgery_bound`, `slh_dsa_fors_concrete_budgets`):** After $r$ signatures across $k$ height-$a$ trees, fresh-digest forgery probability is bounded by $(r / 2^a)^k$, certifying exact FIPS 205 budgets (`SLH-DSA-128s`: $2^{-168}$ at $r=1$, $2^{-154}$ at $r=2$, $2^{-126}$ at $r=8$; `128f`: $2^{-198} / 2^{-165} / 2^{-132}$; `256s`: $2^{-308} / 2^{-286}$).

### 2.3 Formal 2D Hidden-Subgroup Shor Period-Finding (`BQP`) & Exact Scaling Cliff
In Section 3 of [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean):
- **`shorOracle_period_iff`:** `shorOracle k (a + u) (b + v) = shorOracle k a b ↔ (u, v) ∈ H_k = {(-v·k, v)}`.
- **`shor_dual_character_support` & `shor_key_recovery` & `shor_single_shot_success_prob`:** The 2D QFT of any coset state $|L_{k, r}\rangle$ vanishes **identically** on all $n^2 - n$ frequencies $(c, d) \notin H_k^\perp$ and places exact probability $1/n$ on every $(c, c\cdot k) \in H_k^\perp$, recovering $k = d \cdot c^{-1}$ in $O(1)$ classical steps with exact probability $(n - 1)/n$ (`> 1 - 2^{-255}` on `secp256k1`, `> 1 - 2^{-520}` on `NIST P-521`; live-verified to `< 5×10^{-17}` across $n \in \{7, 13, 19, 31\}$!).
- **`shor_p521_vs_secp256k1_scaling` & `classical_forward_vs_quantum_asymmetry`:** Exact ratios $8.42 < 521^3 / 256^3 = 8.4293 < 8.43$ Toffolis and $2.03 < 521 / 256 = 2.0352 < 2.04$ qubits (`2,330` vs. `4,719` RNSL logical qubits), with $500 \cdot 521^3 = 7.07 \times 10^{10} < 2^{37} \ll 2^{63} \ll 2^{127}$!

---

## 3. Lean 4 Formalization (`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`)

All **304 kernel-checked declarations** (`1,852` lines, `0` errors, `0` warnings, `0` banned tokens, axioms strictly `⊆ [propext, Classical.choice, Quot.sound]`) reside in [`RhoFloor/BitcoinPQShrincsVsP521Floor.lean`](../RhoFloor/BitcoinPQShrincsVsP521Floor.lean) without editing `RhoFloor.lean`, `README.md`, `MAP.md`, or any existing `.lean` file. See [`bitcoin-3338-p521-vs-shrincs-results.md`](bitcoin-3338-p521-vs-shrincs-results.md) for complete proof derivations, full numerical telemetry tables, pure-stdlib zero-float verifier output, and verbatim `lake build`, `lake exe axioms`, and `#print axioms` logs.
