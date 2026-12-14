# Track 29 Brief — Upgrades B7 + B8: Unconditional 384-Bit `secp384k1` ECPP Primality & Zero-Hypothesis `secp384k1` / `NIST P-521` Seven-Shield Semaev PC Fortresses

## 1. Executive Summary

Track 29 completes **Upgrades B7 and B8** of the Cross-Era Audit in a single zero-`sorry`, zero-`native_decide`, zero-heavy-Era-2-shard Lean 4 module (`rhofloor/RhoFloor/Frontier/Track29.lean`, 17 lightweight transitive `RhoFloor` imports, axioms strictly `[propext, Classical.choice, Quot.sound]`):

1. **Upgrade B7 — 100% Unconditional Kernel-Verified Primality of ALL 18 Giant `secp384k1` Primes:**
   Building directly on **Ben Carman's** Goldwasser–Kilian ECPP verifier (`RhoFloor.ECPP`) and `RhoFloor.Primality`, we eliminate **every single primality assumption** (`[Fact c.p.Prime]`, `[Fact c.n.Prime]`, `(hq : Nat.Prime q373_twistOpt)`) across ALL FIVE 384-bit `secp384k1` candidates in `RhoFloor.Secp384k1CurveFloor` (`roasbeefTwistOptB11`, `callebtc384k1`, `roasbeefMain384k1`, `roasbeefSmallC384k1`, `roasbeefLeanCert384k1`) — plus ALL FIVE quadratic-twist primes `qTw*`, `q373_twistOpt`, `q333_leanCert`, and `q_calle_E1` (`18` giant primes total, `279–384` bits each) using only **91 unique ECPP steps** + **34 Pocklington steps** (2 giant 1-step + 32 base nodes).
   - **Algebraic Compression Exploited:**
     - For every `j = 0` (`D = -3` CM) curve, the literal curve `y² = x³ + b` over `𝔽_p` itself has order `n` with `4p < (n - 1)²`, reducing `Nat.Prime c.p` to `Nat.Prime c.n` in **1 single literal-curve ECPP step** (`s = 1, q = c.n`) on all 5 curves!
     - Both `roasbeefTwistOptB11.n` (`n - 1 = 2352 · q373_twistOpt`) and `roasbeefLeanCert384k1.n` (`n - 1 = 4·3·7·1571·15937·1948091 · q333_leanCert`) discharge in **1 single Pocklington step** from their ECPP-certified large factors!
     - On `roasbeefMain384k1`, `D = -3` CM symmetry links both `roasbeefMain384k1.n` and its quadratic-twist prime `qTwRoasbeefMain` into the **same 351-bit prime** `q_351`, saving 9 redundant ECPP steps!

2. **Concrete Cofactor-1 `n < p` Hasse Closure, Exact 383-Bit MOV Orders, & Unconditional Sharp Weil Bounds on ALL FIVE `secp384k1` Curves:**
   Using a verified pure-`ℕ` `j = 0` Jacobian scalar-multiplication engine (`j0JacSMul`, `j0_nsmul_eq_zero_of_check`), we exhibit concrete nonzero generators `G` (`x = 2, 4, 1, 1, 1`) with kernel-verified `c.n • G = 0` on ALL FIVE 384-bit curves, proving unconditionally:
   - Exact order `addOrderOf G = c.n`, cofactor `h = 1`, `#E(𝔽_p) = c.n`, `⟨G⟩ = ⊤`, and bijection `ZMod c.n ≃ E(𝔽_p)` — closing the `n < p` Hasse + primality bottleneck completely (`all_five_secp384k1_cofactor_one_and_bijective`).
   - Exact 383-bit MOV embedding degrees: `orderOf (p : ZMod n) = (n - 1) / 2 > 2^{382}` on both `roasbeefTwistOptB11` and `roasbeefLeanCert384k1`, plus exact doubling-orbit periods `(n - 1) / 4 > 2^{381}` and `(n - 1) / 3 > 2^{382}`.
   - Unconditional Cheon `n - 1` immunity on `roasbeefTwistOptB11`: `∀ d ∣ (n - 1), 2^{186} < cheonCost n d ∧ 2^{186} < cheonSDHCost n d`, and `> 2^{56}×` separation over `callebtc384k1` with ZERO `hq` hypothesis.
   - **100% Unconditional Sharp Weil Additive Exponential-Sum Bounds (`≤ 4√p` for `η ≠ 0`, `≤ 3√p` for `η = 0, ξ ≠ 0`)** on ALL FIVE literal 384-bit `secp384k1` curves via `Track18.cofactor_one_expSum_sharp_weil`!

3. **Upgrade B8 — Unconditional Radix-2 Semaev `S₃` (`k = 128`) & `S₄` (`k = 96`) Direct Dynamic PC Floors on ALL FIVE `secp384k1` Curves + Dual Seven-Shield Fortresses (`secp384k1` & `NIST P-521`):**
   Instantiating **Ben Carman's** PR #5 (`RhoFloor.SemaevPCGroebnerFloor`) directly on all five literal 384-bit `secp384k1` curves (zero primality hypotheses, zero Fröberg / semi-regularity conjectures; radix-2 `B = 2` affine factor-base encodings with `rem a j 0 = 0` and nonzero weights `w i j ≠ 0`, for direct dynamic PC refutations deriving `1`):
   - **`secp384k1` `S₃` (`k = 128`):** Total-degree PC locked at `D = 66` (`D_PC ≥ 67`), multidegree locked at `(64, 64)`, dense Macaulay degree-layer column count **`C(256, 67) > 2^{208} > 2^{207} > 2^{192}`** (`log₂ ≈ 208.17`), unbounded-degree sparse PC monomial size **`≥ 17,046,077,302,411` (`≥ 1.70 × 10^{13}`, `> 2^{43}`, `log₂ ≈ 43.95`)** (optimal at `T = 79, D = 25`).
   - **`secp384k1` `S₄` (`k = 96`):** Total-degree PC locked at `D = 57` (`D_PC ≥ 58`), multidegree locked at `(49, 49, 49)`, dense Macaulay degree-layer column count **`C(288, 58) > 2^{204} > 2^{192}`** (`log₂ ≈ 204.62`; exact `< 2^{205}`), unbounded-degree sparse PC monomial size **`≥ 26,981,184,434,653,034,496` (`≥ 2.69 × 10^{19}`, `> 2^{64}`, `log₂ ≈ 64.55`)** (optimal at `T = 91, D = 12`).
   - Assembles **two unified zero-hypothesis Seven-Shield Semaev PC Fortresses** (plus standalone companion Shoup GGM and Pointcheval–Stern Schnorr EUF-CMA reduction theorems):
     1. **`roasbeefTwistOptB11_seven_shield_semaev_pc_fortress`** (`secp384k1` Twist-Optimal `b = 11`, accompanied by `roasbeefTwistOptB11_shoup_ggm_unconditional` and `roasbeefTwistOptB11_schnorr_euf_cma_unconditional`), and
     2. **`nist_p521_seven_shield_semaev_pc_fortress`** (`NIST P-521`, unifying core results from Ben Carman's PRs #1–#5 with AI-GGM and ideal 2D coset-QFT Shor scaling comparisons, accompanied by `p521_shoup_ggm_half_gt_2pow260`, `p521_schnorr_euf_cma_and_soundness_jump`, and `BitcoinPQShrincsVsP521Floor`'s canonical roots / RFC 9380 `Z = -4` / state-separated BBBV oracle-model theorems),
     plus the side-by-side **Grand Cross-Curve Numeric Ladder** (`secp256k1_secp384k1_p521_unconditional_ladder`: 9 certified primes, strict group/twist jumps, individual dense Macaulay binomial lower bounds, and strict ordering of certified sparse PC size thresholds).

## 2. All 18 Certified Giant `secp384k1` Primes (Zero Uncertified Primes Remaining)

| Curve / Constant | Bit Length | Certificate Method | Unique ECPP Steps | Base / Link |
|---|---:|---|---:|---|
| `q373_twistOpt` | 373 | CM-ECPP (`h ≤ 6`) | 9 | Pocklington `54b` |
| `roasbeefTwistOptB11.n` | 384 | 1-step Pocklington | 0 | from `q373_twistOpt` |
| `roasbeefTwistOptB11.p` | 384 | 1-step literal-curve ECPP (`b=11, G_x=2`) | 1 | from `roasbeefTwistOptB11.n` |
| `qTwRoasbeefTwistOpt` | 383 | CM-ECPP (`h ≤ 6`) | 9 | Pocklington `54b` |
| `callebtc384k1.n` | 384 | CM-ECPP (`h ≤ 6`) | 8 | Pocklington `53b` |
| `callebtc384k1.p` | 384 | 1-step literal-curve ECPP (`b=10, G_x=4`) | 1 | from `callebtc384k1.n` |
| `qTwCallebtc` | 383 | CM-ECPP (`h ≤ 6`) | 8 | Pocklington `45b` |
| `q_calle_E1` | 279 | CM-ECPP (`h ≤ 6`) | 7 | Pocklington `44b` |
| `roasbeefMain384k1.n` | 384 | CM-ECPP (`h ≤ 6`, step 1 → `q_351`) | 10 | Pocklington `55b` |
| `roasbeefMain384k1.p` | 384 | 1-step literal-curve ECPP (`b=7, G_x=1`) | 1 | from `roasbeefMain384k1.n` |
| `qTwRoasbeefMain` | 383 | 1-step shared-tail CM-ECPP (`D=-3`) | 1 | shares `q_351` tail! |
| `roasbeefSmallC384k1.n` | 384 | CM-ECPP (`h ≤ 6`) | 8 | Pocklington `47b` |
| `roasbeefSmallC384k1.p` | 384 | 1-step literal-curve ECPP (`b=7, G_x=1`) | 1 | from `roasbeefSmallC384k1.n` |
| `qTwRoasbeefSmallC` | 381 | CM-ECPP (`h ≤ 6`) | 9 | Pocklington `34b` |
| `q333_leanCert` | 333 | CM-ECPP (`h ≤ 6`) | 8 | Pocklington `42b` |
| `roasbeefLeanCert384k1.n` | 384 | 1-step Pocklington | 0 | from `q333_leanCert` |
| `roasbeefLeanCert384k1.p` | 384 | 1-step literal-curve ECPP (`b=7, G_x=1`) | 1 | from `roasbeefLeanCert384k1.n` |
| `qTwRoasbeefLeanCert` | 367 | CM-ECPP (`h ≤ 6`) | 9 | Pocklington `49b` |
| **Total** | **18 primes** | **ECPP + Pocklington** | **91 unique** | **+34 Pocklington steps** |

## 3. Grand Cross-Curve Classical & Algebraic Security Ladder (100% Unconditional)

| Metric | Bitcoin `secp256k1` | `roasbeefTwistOptB11` (`secp384k1`) | `NIST P-521` (`secp521r1`) |
|---|---|---|---|
| Field / Order / Twist Primality | Pocklington (all 3) | **ECPP + Pocklington (all 4)** | Lucas–Lehmer + ECPP (all 6) |
| Cofactor-1 `#E = n` & Sharp Weil (`≤ 4√p`/`3√p`) | Unconditional (`Track18`) | **Unconditional (`Track29`)** | Unconditional (`P521UnconditionalWeil`) |
| Shoup–Maurer GGM Query Floor | `> 2^{127}` | **`> 2^{191}`** | **`> 2^{260}`** |
| AI-GGM `S · T²` (`S ≤ T` / `S ≤ 2^{64}` / `S = 0`) | `2^{83}` / `2^{93}` / `2^{125}` | **`2^{126}` / `2^{157}` / `2^{189}`** | **`2^{172}` / `2^{226}` / `2^{258}`** |
| Quadratic-Twist Prime `q_twist` | `220b` (`h₃ ≈ 2^{36.7}`) | **`383b` (`h₃ = 3` optimal!)** | `461b` (`h₃ ≈ 2^{60.4}`) |
| Exact MOV Embedding Degree `ord_n(p)` | `> 100` (MOV checked) | **`(n - 1) / 2` (`383b` exact!)** | `(n - 1) / 4` (`519b` exact) |
| Semaev `S₃` PC Degree / Dense Macaulay Layer | `D ≥ 46`, `C(170,46) > 2^{139}` | **`D ≥ 67`, `C(256,67) > 2^{208}`** | `D ≥ 90`, `C(348,90) > 2^{282}` |
| Semaev `S₃` Sparse PC Size (Unbounded Deg) | `≥ 1.97 × 10^9` (`≈ 1.98×10^9`, `> 2^{30}`) | **`≥ 1.70 × 10^{13}` (`> 2^{43}`)** | `≥ 4.82 × 10^{17}` (`> 2^{58}`) |
| Semaev `S₄` PC Degree / Dense Macaulay Layer | `D ≥ 42`, `C(192,42) > 2^{141}` | **`D ≥ 58`, `C(288,58) > 2^{204}`** | `D ≥ 75`, `C(390,75) > 2^{271}` |
| Semaev `S₄` Sparse PC Size (Unbounded Deg) | `≥ 1.23 × 10^{17}` (`> 2^{56}`) | **`≥ 2.69 × 10^{19}` (`≈ 2.70×10^{19}`, `> 2^{64}`)** | `≥ 1.47 × 10^{21}` (`≈ 1.48×10^{21}`, `> 2^{70}`) |
| Quantum `BQP` Shor Scaling (Honest!) | `500·256³ < 2^{33}` (`2,330` q) | Poly-time Shor (`~3,484` q) | `500·521³ < 2^{37}` (`4,719` q) vs. `2^{63}/2^{127}` (BBBV in `BitcoinPQShrincsVsP521Floor`) |

## 4. Attribution & Honest Scope Boundaries

- **Credit:** Ben Carman authored PR #1 (`RhoFloor.BitcoinPQShrincsVsP521Floor` P-521 improvements), PR #2 (`RhoFloor.ECPP` verifier & `RhoFloor.P521UnconditionalECPP`), PR #3 (`RhoFloor.SemaevS3S4Identities` & `RhoFloor.MersenneSwapAndMV8x`), PR #4 (`RhoFloor.P521UnconditionalWeil` & `RhoFloor.P521UnconditionalLang`), and PR #5 (`RhoFloor.SemaevPCGroebnerFloor`). Track 29 builds strictly on top of those verified engines without altering them.
- **Polynomial Calculus Scope:** All concrete `secp384k1` and `NIST P-521` Semaev `S₃`/`S₄` degree and sparse monomial-size bounds proved in `Track29.lean` apply to **direct dynamic Polynomial Calculus refutations deriving `1`** for **radix-2 (`B = 2`)** affine factor-base encodings modulo monic digit polynomials with zero constant remainder (`rem a j 0 = 0`) and nonzero affine weights (`w i j ≠ 0`). The Macaulay binomial inequalities count dense degree-layer monomial columns (they do not establish that every sparse Gröbner solver materializes all dense columns, whereas the sparse monomial-size theorems lower-bound total nonzero monomials across all lines of any unbounded-degree dynamic PC refutation). None of these bounds rule out Ideal Proof Systems (IPS) extended with fresh Tseitin variables or general `P/poly` algebraic circuits.
- **Post-Quantum Honesty:** Shield 7 of `nist_p521_seven_shield_semaev_pc_fortress` proves the ideal 2D coset-QFT Shor single-shot recovery expression `(p521_n - 1) / p521_n > 1 - 2^{-520}` together with the Toffoli/logical-qubit scaling comparisons (`4,719` logical qubits, `500·521³ < 2^{37}` vs. `2^{63}/2^{127}`); the underlying `SHRINCS` / `SHA-256` BBBV oracle-model query lower bounds live in `BitcoinPQShrincsVsP521Floor` under an explicit state-separation hypothesis. Larger elliptic curves strengthen classical/generic/algebraic barriers while remaining broken in polynomial time by fault-tolerant quantum computers.
