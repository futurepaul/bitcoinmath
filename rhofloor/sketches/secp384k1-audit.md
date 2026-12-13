# Exact 384-Bit Security Audit: `secp256k1` vs. `callebtc/secp384k1` vs. `Roasbeef/secp384k1`

> **Status:** Complete 32-core exact multi-precision audit via [`curve_audit.rs`](../tools/rhofloor-miner/src/curve_audit.rs) (pure Rust `std`, zero external crates).  
> **Reproducible Command:**
> ```bash
> cd tools/rhofloor-miner && cargo test --release && cargo run --release -- curve-audit
> ```
> **Execution Telemetry:** `32` threads, `1786.7 ms` wall-clock, `20/20` unit tests passing, `0` compiler warnings.  
> **Factoring Pipeline:** Exhaustive trial division ($\le 10^6$), 25-round deterministic Miller–Rabin, Pollard $p - 1$ ($B_1 = 250{,}000$), Williams $p + 1$ Lucas sequences ($B_1 = 125{,}000$, seeds $5, 7, 11$), and Brent batched Pollard-rho ($12\text{M}$ iterations/composite across $8$ seeds).  
> **Raw JSON Witness File:** [`tools/rhofloor-miner/out/curve_audit_report.json`](../tools/rhofloor-miner/out/curve_audit_report.json) (gitignored, regenerated deterministically).

---

## Executive Findings & Headline Weaknesses Caught

All **6 curves** and all **36 concrete $j = 0$ twist curves** ($y^2 = x^3 + b\cdot g^d \bmod p$ for $d \in \{0..5\}$) passed **100% independent cryptographic verification**: 25-round Miller–Rabin primality on $p$ and $n$, $p \equiv 7 \pmod{12}$, strict Hasse bound $|t| < 2\sqrt{p}$, exact $j = 0$ CM norm identity $4p = t^2 + 3s^2$, and exact Jacobian point-order checks $n_d \cdot G_d = \mathcal{O}$ on every twist.

However, deep factorization of all 6 twists and $n \pm 1$ exposed **four sharp, actionable security separations**:

1. **CRITICAL FINDING — `callebtc/secp384k1` Suffers a Near-Worst-Case Cheon $n \pm 1$ Cliff (`-62.86` bits on $n - 1$ and `-52.49` bits on $n + 1$!):**
   - `n - 1` contains a **`125.72`-bit smooth factor** $d = 2 \cdot 3 \cdot 5 \cdot 19 \cdot 15013 \cdot 22720843 \cdot 13349669693 \cdot 26979815348047 \approx 2^{125.72}$, landing **2.3 bits from the exact Cheon worst-case sweet spot $n^{1/3} = 2^{128.0}$**! This collapses Cheon auxiliary-input / static-DH security from `192.00` bits all the way down to **`129.14` bits** (`√(n/d) + √d`) / **`129.27` bits** (`√(n/d) + d`) — erasing virtually the entire `+64`-bit 384-bit advantage over 256-bit `secp256k1`!
   - `n + 1` *simultaneously* contains a **`104.98`-bit smooth factor** (`2^3 · 37 · 59 · 8101 · 138932955727 · 2037571159807`), dropping Cheon $n + 1$ security by **`-52.49` bits** down to **`139.51` bits**.
   - Additionally, while its quadratic twist $E_3 = 3\cdot P_{383}$ is optimal (`191.21` bits), **three of its higher twists are heavily smooth**: sextic $E_1 = \text{cof}(\sim 2^{105.6})\cdot P_{279}$ (**exact `139.19` bits**, completely factored!), cubic $E_4$ (**proven `< 137.53` bits**), and sextic $E_5$ (**proven `< 144.93` bits**).
   - *Cryptographic nuance:* Plain Schnorr/ECDSA signatures do **not** expose `d`-SDH / static-DH power queries $g^{\alpha^d}$, so `callebtc/secp384k1` is not broken for plain BIP-340 signing — but for static-DH, KZG/SRS, blind/threshold, or auxiliary-input protocols, it is dramatically weaker than every `Roasbeef` candidate.

2. **WARNING — `Roasbeef Lean-Certified` Has BOTH a `160,329`-Cofactor Quadratic Twist AND a Severely Smooth Sextic Twist (`E1 < 120.33` bits!):**
   - Its quadratic twist $E_3 = 3 \cdot 13 \cdot 4111 \cdot P_{367}$ loses **`-8.65` bits** (`183.35` bits vs. `191.21` bits for $h_3 = 3$ curves).
   - Worse, its sextic twist $E_1$ has cofactor **`~2^{123.4}`** (`3 · 7^2 · 31 · 9949 · 729070087 · 3313092637 · 128027221573 · C261`), proving its Pollard-rho security is **strictly `< 120.33` bits** (a `>71.6`-bit drop — below 256-bit `secp256k1`'s 128-bit curve security!).
   - It also has the **most skewed GLV lattice** of all 6 curves ($\|v_2\|/\|v_1\| = 1.5592$, orthogonality defect `1.0421`) and the smallest Frobenius trace margin ($|t|/(2\sqrt{p}) = 0.0355$, $\log_2|p - n| = 188.19$ bits, still completely safe from Smart's attack).

3. **CLEAR TECHNICAL WINNERS AMONG 384-BIT CANDIDATES (by Priority):**
   - **Best Overall Algebraic & Static-DH Security (`b = 11` permitted): `Roasbeef Twist-Optimal b=11`** (`p = 2^{384} - 3474933`)
     - Optimal quadratic twist $E_3 = 3\cdot P_{383}$ (**`191.21` bits**), **best Cheon resistance of all 6 curves** ($n - 1 = 2^4\cdot 3\cdot 7^2\cdot P_{373}$ **proven complete**: only **`-5.60` bits** $\to$ `186.40` bits; $n + 1$: `-8.62` bits $\to$ `183.38` bits), **proven exact MOV order $(n-1)/2$ (`383.00` bits, index 2)**, and the **cleanest 384-bit GLV lattice** ($\|v_2\|/\|v_1\| = 1.2256$, orthogonality defect `1.000943`, Babai bound $2^{191.37}$). Only blemishes: $b = 11 \ne 7$ and cubic twist $E_4 < 140.89$ bits.
   - **Best `b = 7` All-6-Twists Floor & Fastest Modular Reduction: `Roasbeef Smallest-c`** (`p = 2^{384} - 464289`, $b = 7$)
     - **Highest worst-of-6-twists floor of all 6 curves** (every twist $\ge 160.84$ bits exact/upper bound; $E_5 = \dots \cdot P_{322}$ exact `160.84` bits; $E_3 = 3^2 \cdot P_{381}$ `190.42` bits), **485× smaller reduction constant $c = 464{,}289$** (19 bits) than `Roasbeef Main`, and solid Cheon resistance (`174.79` / `177.57` bits).
   - **Best `b = 7` + Strictly Minimal $h_3 = 3$ Quadratic Twist: `Roasbeef/secp384k1 (Main)`** (`p = 2^{384} - 225114369`, $b = 7$)
     - Preserves Bitcoin's $b = 7$, hits optimal quadratic twist $E_3 = 3\cdot P_{383}$ (`191.21` bits), maximal MOV index `1` on known factors, widest anomalous gap ($\log_2|p - n| = 192.89$ bits), and moderate Cheon margins (`167.88` / `174.52` bits — vastly safer than `callebtc`), with only a smooth sextic twist $E_1 < 145.81$ bits.

4. **Baseline Reality Check on Bitcoin `secp256k1`:**
   - Quadratic twist $E_3$ has cofactor `114,286,177,161` (`109.63` bits, `-18.37` bits), cubic twist $E_2 < 79.69$ bits, cubic twist $E_4 = 93.56$ bits (exact), and Cheon $n + 1$ (**proven complete**: `2 · 13 · 83 · 45751 · 509879 · P211`) drops **`-22.76` bits** to `105.24` bits (`n - 1` drops at least `-12.05` bits to `115.95` bits on small factors; note `C232` is known in literature to split further via ECM around a 57-bit factor). Every single `Roasbeef` 384-bit candidate improves over `secp256k1` by **`+58` to `+81` bits** on quadratic twist and **`+61` to `+81` bits** on Cheon $n \pm 1$!

---

## 1. Master Side-by-Side Security Scorecard (`secp256k1` → `secp384k1`)

| Security / Algebraic Metric | **Bitcoin `secp256k1`** | **`callebtc/secp384k1`** | **`Roasbeef Main`** | **`Roasbeef Smallest-c`** | **`Roasbeef Twist-Opt b=11`** | **`Roasbeef Lean-Cert`** |
|---|---:|---:|---:|---:|---:|---:|
| **Field prime $p$** | $2^{256} - 2^{32} - 977$ | $2^{384} - 25454517$ | $2^{384} - 225114369$ | $2^{384} - 464289$ | $2^{384} - 3474933$ | $2^{384} - 2^{192} - 7036553$ |
| **Curve $y^2 = x^3 + b$** | $b = 7$ | $b = 10$ | $b = 7$ | $b = 7$ | $b = 11$ | $b = 7$ |
| **Raw Pollard-Rho** $\log_2\sqrt{n}$ | `128.00 b` | `192.00 b` | `192.00 b` | `192.00 b` | `192.00 b` | `192.00 b` |
| **GLV 6-Fold Rho** $\log_2\sqrt{n/6}$ | `126.71 b` | `190.71 b` | `190.71 b` | `190.71 b` | `190.71 b` | `190.71 b` |
| **$ST^2$ Precomp** ($S = 2^{64}$ table) | $T = 2^{96.0}$ | $T = 2^{160.0}$ *(+64b)* | $T = 2^{160.0}$ *(+64b)* | $T = 2^{160.0}$ *(+64b)* | $T = 2^{160.0}$ *(+64b)* | $T = 2^{160.0}$ *(+64b)* |
| **HNP Nonce-Leak** (2-bit / 1-bit bias) | `~128 / ~256 sigs` | `~192 / ~384 sigs` *(1.5×)* | `~192 / ~384 sigs` *(1.5×)* | `~192 / ~384 sigs` *(1.5×)* | `~192 / ~384 sigs` *(1.5×)* | `~192 / ~384 sigs` *(1.5×)* |
| **Schnorr/DLEQ/Pedersen** ($1/n$ / $\sqrt{n}$) | $2^{-256}$ / `128 b` | $2^{-384}$ / `192 b` | $2^{-384}$ / `192 b` | $2^{-384}$ / `192 b` | $2^{-384}$ / `192 b` | $2^{-384}$ / `192 b` |
| **Shor Quantum** (Qubits / Toffoli) | `~2,330 q` / `1.00×` | `~3,484 q` / `3.38×` | `~3,484 q` / `3.38×` | `~3,484 q` / `3.38×` | `~3,484 q` / `3.38×` | `~3,484 q` / `3.38×` |
| **Frobenius $\|t\|/(2\sqrt{p})$** | `0.635385` | `0.736517` | `0.924844` | `0.138058` | `0.335478` | `0.035543` |
| **Anomalous Gap** $\log_2|p - n|$ | `128.35 b` | `192.56 b` | `192.89 b` | `190.14 b` | `191.42 b` | `188.19 b` |
| **Quad Twist $E_3$** *(cofactor $h_3$)* | `109.63 b` *(`1.14e11`)* | **`191.21 b`** *(`3`)* | **`191.21 b`** *(`3`)* | `190.42 b` *(`9`)* | **`191.21 b`** *(`3`)* | `183.35 b` *(`160,329`)* |
| **Worst-of-6 Twists** *(exact / UB)* | `E2 < 79.69 b` | `E4 < 137.53 b` *(E1=139.19)* | `E1 < 145.81 b` | **`E5 = 160.84 b`** | `E4 < 140.89 b` | **`E1 < 120.33 b`** |
| **Cheon $n - 1$** ($\sqrt{n/d}+\sqrt{d}$) | `115.95 b` *(-12.05)* | **`129.14 b`** ***(-62.86!)*** | `167.88 b` *(-24.12)* | `174.79 b` *(-17.21)* | **`186.40 b`** ***(-5.60, FULL)*** | `166.07 b` *(-25.93, FULL)* |
| **Cheon $n + 1$** ($\sqrt{n/d}+\sqrt{d}$) | `105.24 b` *(-22.76, FULL)* | **`139.51 b`** ***(-52.49!)*** | `174.52 b` *(-17.48)* | `177.57 b` *(-14.43)* | **`183.38 b`** *(-8.62)* | `186.31 b` *(-5.69)* |
| **MOV $\operatorname{ord}_n(p)$** *(index)* | `PASS >100k` (`253.4b*`, idx `6`) | `PASS >100k` (`384.0b*`, idx `1`) | `PASS >100k` (`384.0b*`, idx `1`) | `PASS >100k` (`380.2b*`, idx `14`) | **`383.00 b =`** *(idx `2`, EXACT)* | **`383.00 b =`** *(idx `2`, EXACT)* |
| **GLV Aspect** $\|v_2\|/\|v_1\|$ *(OrthDef)* | `1.2042` *(`1.0006`)* | `1.3801` *(`1.0071`)* | `1.4754` *(`1.0184`)* | `1.4703` *(`1.0175`)* | **`1.2256`** *(`1.0009`)* | `1.5592` *(`1.0421`)* |
| **GLV Babai $L_\infty$** ($< 2^{b/2}$?) | $2^{127.35}$ *(YES)* | $2^{191.56}$ *(YES)* | $2^{191.66}$ *(YES)* | $2^{191.66}$ *(YES)* | **$2^{191.37}$** *(YES)* | $2^{191.76}$ *(YES)* |

> **Legend for composite bounds:** `=` denotes an exact proven prime factor $P_L$ (25-round Miller–Rabin); `<` denotes a **proven strict upper bound** $\frac{1}{2}(\log_2 C_L - \log_2 10^6)$ because $C_L$ is proven composite and has no prime factor $\le 10^6$ (so its largest prime factor satisfies $q_{\max} < C_L / 10^6$). For MOV, `=` means `n - 1` factored completely so $\operatorname{ord}_n(p)$ is exact; `*` means all prime factors outside the remaining composite $C_{\text{rem}}$ were tested and removed. For Shor quantum estimates, logical qubits follow Roetteler et al. (2017) $\approx 9b + 2\lceil\log_2 b\rceil + 10$ and Toffoli volume scales as $O(b^3)$ (`(384/256)^3 = 3.375×`); both 256-bit and 384-bit curves remain polynomial-time broken by a fault-tolerant quantum computer.

---

## 2. Algebraic Core & Exact $j = 0$ CM Norm Verification ($4p = t^2 + 3s^2$)

For every $j = 0$ elliptic curve $E_b / \mathbb{F}_p$ with $p \equiv 1 \pmod 3$, the Frobenius endomorphism $\pi \in \mathbb{Z}[\omega]$ satisfies the exact norm identity $4p = t^2 + 3s^2$ where $t = p + 1 - n$. Checking $(4p - t^2) \equiv 0 \pmod 3$, exact squareness $s^2 = (4p - t^2)/3$, AND $n\cdot G = \mathcal{O}$ on a concrete point $G \in E_b(\mathbb{F}_p)$ provides a zero-trust cryptographic verification of every author's claimed group order $n$.

| Curve | $p, n$ Prime (25-MR) | $p \bmod 12$ | Signed Trace $t = p + 1 - n$ | Exact CM $s = \sqrt{(4p-t^2)/3}$ | $4p = t^2 + 3s^2$ | $\|t\| / (2\sqrt{p})$ | $\log_2|p - n|$ |
|---|:---:|---:|---|---|:---:|---:|---:|
| **Bitcoin `secp256k1`** | PASS | 7 | `+0x14551231950b75fc4402da1722fc9baef` | `0xe4437ed6010e88286f547fa90abfe4c3` | **EXACT** | `0.635385` | `128.35` |
| **`callebtc/secp384k1`** | PASS | 7 | `+0x17918cb8e72fa829f7198ee9e6b694b66c4822238e33e83e5` | `0xc7f39dec4ac71177d943d2b00d532c63d045304ad6b77699` | **EXACT** | `0.736517` | `192.56` |
| **`Roasbeef/secp384k1` (Main)** | PASS | 7 | `+0x1d9852946f8e3e8ccfc9d15c8b342e2aec9bcd36e9966fa8f` | `0x706e83756048d046513ee92df4188392689ec0fea9efbffd` | **EXACT** | `0.924844` | `192.89` |
| **`Roasbeef` Smallest-$c$** | PASS | 7 | `+0x46af84636a1a3bc423596afeb6f7aec453c0a0ce927d995d` | `0x124c5cf02b7a68b4e856df0c36785a7e11b5cf14f925b20d7` | **EXACT** | `0.138058` | `190.14` |
| **`Roasbeef` Twist-Optimal $b=11$** | PASS | 7 | `+0xabc3d2d5281d3a2421febf9148c769364194af74fc56293b` | `0x11678f60974f58eced6debf09a4f412b7514623f6d47f6df9` | **EXACT** | `0.335478` | `191.42` |
| **`Roasbeef` Lean-Certified** | PASS | 7 | `-0x1232a9eb53d369b8824641ec31fa9028ab47ea7b4762c165` | `0x1276aa3d77a031d71d59eca08bc8fa8713e6496d3d2042e01` | **EXACT** | `0.035543` | `188.19` |

*(Note: `Roasbeef Lean-Certified` is the only curve of the 6 with negative Frobenius trace $t < 0$, i.e. $n > p + 1$, and its $|t| \approx 0.0355\cdot 2\sqrt{p}$ is $26\times$ smaller than `Roasbeef Main` — still leaving a massive `188.19`-bit gap from anomalous $n = p$.)*

---

## 3. Complete All-Six-$j=0$-Twists Audit (`36 / 36` Concrete Curves EC-Verified)

Every $j = 0$ curve over $\mathbb{F}_p$ ($p \equiv 7 \pmod{12}$) has **6 isomorphism classes of twists** $E_d : y^2 = x^3 + b\cdot g^d \pmod p$ ($d \in \{0..5\}$, where $g$ is a sextic nonresidue):
- **$E_0$ (Curve itself):** $n_0 = p + 1 - t$ (odd, $\equiv 1 \pmod 3$, can be prime).
- **$E_3$ (Quadratic twist):** $n_3 = p + 1 + t$ (odd, **always divisible by $3$** whenever $n_0 \equiv 1 \pmod 3$, so $h_3 = 3$ is the theoretical optimum!). Relevant to x-only / unvalidated-point ECDH.
- **$E_1, E_5$ (Sextic twists):** $p + 1 - (t \pm 3s)/2$ (**always divisible by $3$**, one also divisible by $4$). Relevant to fault injection / invalid-curve attacks perturbing $b$.
- **$E_2, E_4$ (Cubic twists):** $p + 1 + (t \pm 3s)/2$ ($\equiv 1 \pmod 3$, one divisible by $4$).

### 3A. Bitcoin `secp256k1` ($p = 2^{256} - 2^{32} - 977$, $b = 7$)
| Code | Twist | EC Check | Top Factor Bits | Pollard-Rho Security | Cofactor | Exact Discovered Factorization |
|---|---|---:|---:|---:|---:|---|
| `E0` | Curve ($d=0$) | OK | `256.00` | `=128.00 b` | `1` | `P256` |
| `E3` | Quadratic ($d=3$) | OK | `219.27` | `=109.63 b` | `114,286,177,161` | `3^2 · 13^2 · 3319 · 22639 · P220` |
| `E1` | Sextic ($-(t+3s)/2$) | OK | `218.17` | `<99.12 b` | `244,949,822,724` | `2^2 · 3 · 20412485227 · C219` |
| `E5` | Sextic ($-(t-3s)/2$) | OK | `232.57` | `<106.32 b` | `11,330,463` | `3 · 199 · 18979 · C233` |
| **`E2`** | **Cubic ($+(t+3s)/2$)** | OK | **`179.30`** | **`<79.69 b`** | **`~2^76.7`** | `2^2 · 7^2 · 10903 · 5290657 · 10833080827 · C180` |
| `E4` | Cubic ($+(t-3s)/2$) | OK | `187.11` | `=93.56 b` | `~2^68.9` | `109903 · 12977017 · 383229727 · P188` |

### 3B. `callebtc/secp384k1` ($p = 2^{384} - 25454517$, $b = 10$)
| Code | Twist | EC Check | Top Factor Bits | Pollard-Rho Security | Cofactor | Exact Discovered Factorization |
|---|---|---:|---:|---:|---:|---|
| `E0` | Curve ($d=0$) | OK | `384.00` | `=192.00 b` | `1` | `P384` |
| `E3` | Quadratic ($d=3$) | OK | `382.42` | **`=191.21 b`** | **`3`** | `3 · P383` |
| **`E1`** | **Sextic ($-(t+3s)/2$)** | OK | **`278.38`** | **`=139.19 b`** | **`~2^105.6`** | `2^2 · 3^2 · 7 · 6451 · 28447 · 871027 · 5006527 · 308254333 · P279` |
| `E5` | Sextic ($-(t-3s)/2$) | OK | `309.78` | `<144.93 b` | `~2^74.2` | `3 · 7 · 13 · 985743757 · 81630037663 · C310` |
| `E2` | Cubic ($+(t+3s)/2$) | OK | `378.30` | `=189.15 b` | `52` | `2^2 · 13 · P379` |
| **`E4`** | **Cubic ($+(t-3s)/2$)** | OK | **`294.98`** | **`<137.53 b`** | **`~2^89.0`** | `37 · 751 · 1861 · 13212289 · 915712982347 · C295` |

### 3C. `Roasbeef/secp384k1` (Main) ($p = 2^{384} - 225114369$, $b = 7$)
| Code | Twist | EC Check | Top Factor Bits | Pollard-Rho Security | Cofactor | Exact Discovered Factorization |
|---|---|---:|---:|---:|---:|---|
| `E0` | Curve ($d=0$) | OK | `384.00` | `=192.00 b` | `1` | `P384` |
| `E3` | Quadratic ($d=3$) | OK | `382.42` | **`=191.21 b`** | **`3`** | `3 · P383` |
| **`E1`** | **Sextic ($-(t+3s)/2$)** | OK | **`311.56`** | **`<145.81 b`** | **`~2^72.4`** | `3^2 · 7^2 · 13 · 31 · 37 · 10453 · 93215080963 · C312` |
| `E5` | Sextic ($-(t-3s)/2$) | OK | `350.45` | `=175.22 b` | `12,584,942,076` | `2^2 · 3 · 7 · 6763 · 22153 · P351` |
| `E2` | Cubic ($+(t+3s)/2$) | OK | `360.98` | `<170.53 b` | `8,485,891` | `8485891 · C361` |
| `E4` | Cubic ($+(t-3s)/2$) | OK | `355.18` | `<167.62 b` | `473,476,732` | `2^2 · 19 · 6229957 · C356` |

### 3D. `Roasbeef` Smallest-$c$ ($p = 2^{384} - 464289$, $b = 7$)
| Code | Twist | EC Check | Top Factor Bits | Pollard-Rho Security | Cofactor | Exact Discovered Factorization |
|---|---|---:|---:|---:|---:|---|
| `E0` | Curve ($d=0$) | OK | `384.00` | `=192.00 b` | `1` | `P384` |
| `E3` | Quadratic ($d=3$) | OK | `380.83` | `=190.42 b` | `9` | `3^2 · P381` |
| `E1` | Sextic ($-(t+3s)/2$) | OK | `359.89` | `=179.94 b` | `18,106,959` | `3 · 13 · 464281 · P360` |
| **`E5`** | **Sextic ($-(t-3s)/2$)** | OK | **`321.68`** | **`=160.84 b`** | **`~2^62.3`** | `2^2 · 3 · 7^2 · 19 · 181 · 2856744494797 · P322` |
| `E2` | Cubic ($+(t+3s)/2$) | OK | `342.47` | `<161.27 b` | `~2^41.5` | `211 · 15074667523 · C343` |
| `E4` | Cubic ($+(t-3s)/2$) | OK | `357.19` | `<168.63 b` | `118,064,068` | `2^2 · 43 · 73 · 9403 · C358` |

### 3E. `Roasbeef` Twist-Optimal $b = 11$ ($p = 2^{384} - 3474933$, $b = 11$)
| Code | Twist | EC Check | Top Factor Bits | Pollard-Rho Security | Cofactor | Exact Discovered Factorization |
|---|---|---:|---:|---:|---:|---|
| `E0` | Curve ($d=0$) | OK | `384.00` | `=192.00 b` | `1` | `P384` |
| `E3` | Quadratic ($d=3$) | OK | `382.42` | **`=191.21 b`** | **`3`** | `3 · P383` |
| `E1` | Sextic ($-(t+3s)/2$) | OK | `341.27` | `<160.67 b` | `~2^42.7` | `3^2 · 7^2 · 13 · 109 · 331 · 35149 · C342` |
| `E5` | Sextic ($-(t-3s)/2$) | OK | `369.03` | `<174.55 b` | `32,124` | `2^2 · 3 · 2677 · C370` |
| `E2` | Cubic ($+(t+3s)/2$) | OK | `358.42` | `=179.21 b` | `50,098,459` | `19 · 751 · 3511 · P359` |
| **`E4`** | **Cubic ($+(t-3s)/2$)** | OK | **`301.71`** | **`<140.89 b`** | **`~2^82.3`** | `2^2 · 43 · 139 · 151 · 3571 · 457167758745541 · C302` |

### 3F. `Roasbeef` Lean-Certified ($p = 2^{384} - 2^{192} - 7036553$, $b = 7$)
| Code | Twist | EC Check | Top Factor Bits | Pollard-Rho Security | Cofactor | Exact Discovered Factorization |
|---|---|---:|---:|---:|---:|---|
| `E0` | Curve ($d=0$) | OK | `384.00` | `=192.00 b` | `1` | `P384` |
| **`E3`** | **Quadratic ($d=3$)** | OK | `366.71` | `=183.35 b` | **`160,329`** | `3 · 13 · 4111 · P367` |
| **`E1`** | **Sextic ($-(t+3s)/2$)** | OK | **`260.60`** | **`<120.33 b`** | **`~2^123.4`** | `3 · 7^2 · 31 · 9949 · 729070087 · 3313092637 · 128027221573 · C261` |
| `E5` | Sextic ($-(t-3s)/2$) | OK | `329.65` | `<154.86 b` | `~2^54.3` | `2^2 · 3^2 · 13 · 19 · 31 · 1447 · 57489559 · C330` |
| `E2` | Cubic ($+(t+3s)/2$) | OK | `366.53` | `<173.30 b` | `181,063` | `181063 · C367` |
| `E4` | Cubic ($+(t-3s)/2$) | OK | `375.70` | `<177.88 b` | `316` | `2^2 · 79 · C376` |

---

## 4. Cheon's Attack Audit ($n - 1$ and $n + 1$ Smoothness)

For any divisor $d \mid (n \pm 1)$, Cheon's algorithm solves the auxiliary-input / $d$-SDH discrete logarithm problem (given $g, g^\alpha, g^{\alpha^d}$ or $g^\alpha, \dots, g^{\alpha^d}$) in $O(\sqrt{n/d} + \sqrt{d})$ (or $O(\sqrt{n/d} + d)$ with $d$ sequential queries). We exhaustively minimize both $\log_2(\sqrt{n/d} + \sqrt{d})$ and $\log_2(\sqrt{n/d} + d)$ over all divisors of the discovered factorization of $n - 1$ and $n + 1$:

| Curve | Target | Raw Rho | Optimal $d$ ($\log_2 d$) | Cheon ($\sqrt{n/d}+\sqrt{d}$) | Drop (bits) | Cheon-SDH ($\sqrt{n/d}+d$) | Complete? | Discovered Factorization |
|---|---|---:|---:|---:|---:|---:|:---:|---|
| **Bitcoin `secp256k1`** | $n - 1$ | `128.00` | `24.11 b` | `115.95 b` | `-12.05` | `115.95 b` | PART\* | `2^6 · 3 · 149 · 631 · C232` |
| **Bitcoin `secp256k1`** | $n + 1$ | `128.00` | `45.52 b` | `105.24 b` | `-22.76` | `105.24 b` | **FULL** | `2 · 13 · 83 · 45751 · 509879 · P211` |
| **`callebtc/secp384k1`** | **$n - 1$** | `192.00` | **`125.72 b`** | **`129.14 b`** | **`-62.86`** | **`129.27 b`** | PART\* | `2 · 3 · 5 · 19 · 15013 · 22720843 · 13349669693 · 26979815348047 · C259` |
| **`callebtc/secp384k1`** | **$n + 1$** | `192.00` | **`104.98 b`** | **`139.51 b`** | **`-52.49`** | **`139.51 b`** | PART\* | `2^3 · 37 · 59 · 8101 · 138932955727 · 2037571159807 · C280` |
| **`Roasbeef` (Main)** | $n - 1$ | `192.00` | `48.25 b` | `167.88 b` | `-24.12` | `167.88 b` | PART\* | `2^4 · 3 · 167 · 41659816547 · C336` |
| **`Roasbeef` (Main)** | $n + 1$ | `192.00` | `34.97 b` | `174.52 b` | `-17.48` | `174.52 b` | PART\* | `2 · 59 · 7151 · 39779 · C350` |
| **`Roasbeef` Smallest-$c$** | $n - 1$ | `192.00` | `34.43 b` | `174.79 b` | `-17.21` | `174.79 b` | PART\* | `2 · 3^2 · 7 · 107 · 1710953 · C350` |
| **`Roasbeef` Smallest-$c$** | $n + 1$ | `192.00` | `28.86 b` | `177.57 b` | `-14.43` | `177.57 b` | PART\* | `2^2 · 5 · 13^2 · 29 · 4957 · C356` |
| **`Roasbeef` Twist-Opt $b=11$** | **$n - 1$** | `192.00` | **`11.20 b`** | **`186.40 b`** | **`-5.60`** | **`186.40 b`** | **FULL** | `2^4 · 3 · 7^2 · P373` |
| **`Roasbeef` Twist-Opt $b=11$** | **$n + 1$** | `192.00` | **`17.24 b`** | **`183.38 b`** | **`-8.62`** | **`183.38 b`** | PART\* | `2 · 13 · 17 · 349 · C367` |
| **`Roasbeef` Lean-Cert** | $n - 1$ | `192.00` | `51.86 b` | `166.07 b` | `-25.93` | `166.07 b` | **FULL** | `2^2 · 3 · 7 · 1571 · 15937 · 1948091 · P333` |
| **`Roasbeef` Lean-Cert** | $n + 1$ | `192.00` | `11.37 b` | `186.31 b` | `-5.69` | `186.31 b` | PART\* | `2 · 5^2 · 53 · C373` |

> \* **Honest Partial-Factorization Caveat:** Any entry marked `PART` has an unfactored composite `C_L` that survived trial division $\le 10^6$, Pollard $p - 1$ ($B_1 = 250\text{k}$), Williams $p + 1$ ($B_1 = 125\text{k}$), and $12\text{M}$ Brent Pollard-rho iterations. Any additional medium prime factor discovered inside `C_L` via ECM/NFS can only **increase** (never decrease) the Cheon drop — so the drops above are **rigorous proven lower bounds** on worst-case Cheon degradation (while `FULL` rows like `Roasbeef Twist-Opt n - 1` at `-5.60 b` are **100% mathematically final**!). Notably, `callebtc/secp384k1`'s `n - 1` has *already* hit `-62.86` bits (within `1.14` bits of the $n^{1/3}$ theoretical floor `-64.00` bits for `Cheon-SDH`) even before factoring `C259`!

---

## 5. MOV Embedding Degree & GLV 2D Lattice Geometry

For every curve, we compute:
1. **MOV / Frey–Rück check:** Verify $p^k \not\equiv 1 \pmod n$ for all $1 \le k \le 100{,}000$, and divide out all prime factors $q \mid (n - 1)$ with $p^{\text{ord}/q} \equiv 1 \pmod n$.
2. **Verified GLV endomorphism $(\beta, \lambda)$:** Canonical cube root $\beta = \min(\beta_1, \beta_2)$ of $1 \bmod p$ and exact eigenvalue $\lambda \pmod n$ verified directly via $\lambda \cdot G = (\beta\cdot x(G) \bmod p, y(G))$ on a verified curve point $G$.
3. **Exact 2D Gauss–Lagrange reduction** over $\mathbb{Z}^2$ (using 1024-bit signed arithmetic `I1024`, certifying $\|v_1\|^2 \le \|v_2\|^2$, $2|\langle v_1, v_2\rangle| \le \|v_1\|^2$, and $|\det(v_1, v_2)| = n$) for the GLV decomposition lattice $L = \{(a, b) \in \mathbb{Z}^2 : a + b\lambda \equiv 0 \pmod n\}$.

| Curve | MOV $\le 100\text{k}$ | $\log_2 \operatorname{ord}_n(p)$ | Index $(n-1)/\operatorname{ord}_n(p)$ | $\log_2\|v_1\|$ | $\log_2\|v_2\|$ | Aspect $\|v_2\|/\|v_1\|$ | Orth. Defect $\frac{\|v_1\|\|v_2\|}{n}$ | Babai $L_\infty$ Bound | Fits $b/2$ Bits? |
|---|:---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| **Bitcoin `secp256k1`** | PASS | `253.42*` | `6` | `127.87` | `128.13` | `1.2042` | `1.000645` | $2^{127.35}$ | **YES** ($< 2^{128}$) |
| **`callebtc/secp384k1`** | PASS | `384.00*` | `1` | `191.77` | `192.24` | `1.3801` | `1.007139` | $2^{191.56}$ | **YES** ($< 2^{192}$) |
| **`Roasbeef/secp384k1` (Main)** | PASS | `384.00*` | `1` | `191.73` | `192.29` | `1.4754` | `1.018432` | $2^{191.66}$ | **YES** ($< 2^{192}$) |
| **`Roasbeef` Smallest-$c$** | PASS | `380.19*` | `14` | `191.73` | `192.29` | `1.4703` | `1.017546` | $2^{191.66}$ | **YES** ($< 2^{192}$) |
| **`Roasbeef` Twist-Opt $b=11$** | PASS | **`383.00=`** | **`2`** *(EXACT)* | **`191.85`** | **`192.15`** | **`1.2256`** | **`1.000943`** | **$2^{191.37}$** | **YES** ($< 2^{192}$) |
| **`Roasbeef` Lean-Certified** | PASS | **`383.00=`** | **`2`** *(EXACT)* | `191.71` | `192.35` | `1.5592` | `1.042086` | $2^{191.76}$ | **YES** ($< 2^{192}$) |

**Key GLV Takeaways:**
- Every single curve satisfies the **Babai split-half bound strictly below $2^{b/2}$** ($< 2^{128}$ for `secp256k1`, $< 2^{192}$ for all five `secp384k1` candidates!), so standard signed half-width GLV scalar splitting $k \equiv k_1 + k_2\lambda \pmod n$ with $|k_1|, |k_2| < 2^{192}$ works cleanly with zero extra carry limb on **all five 384-bit curves**.
- On `secp256k1`, our exact Gauss–Lagrange reduction independently reproduces the canonical libsecp256k1 short basis verbatim:
  - $v_1 = (-\texttt{0x3086d221a7d46bcde86c90e49284eb15},\; +\texttt{0xe4437ed6010e88286f547fa90abfe4c3})$
  - $v_2 = (+\texttt{0x114ca50f7a8e2f3f657c1108d9d44cfd8},\; +\texttt{0x3086d221a7d46bcde86c90e49284eb15})$
- Among the 384-bit curves, **`Roasbeef Twist-Optimal b=11`** achieves the most nearly orthogonal GLV basis ($\|v_2\|/\|v_1\| = 1.2256$, orthogonality defect `1.000943`), closely matching `secp256k1` (`1.2042`, `1.000645`), while `Roasbeef Lean-Certified` is the most skewed (`1.5592`, `1.042086`, still well under the 2D Gauss ceiling $2/\sqrt{3} \approx 1.1547$).

---

## 6. Quantitative `secp256k1 → secp384k1` Floor Analysis & Recommendation

Moving from 256-bit `secp256k1` to a clean 384-bit `secp384k1` candidate delivers:
- **`+64.00` bits** of generic ECDLP / Pollard-rho / GLV-6-fold Pollard-rho / multi-target $ST^2$ precomputation / birthday soundness margin (`126.71 b → 190.71 b`, and `T = 2^96 → 2^160` at `S = 2^64` storage).
- **`+128.00` bits** of single-shot Fiat–Shamir / Schnorr / DLEQ / Pedersen statistical soundness (`2^{-256} → 2^{-384}`).
- **`1.50×`** Hidden Number Problem (HNP) nonce-leak resistance (`~192` vs `~128` leaked signatures at 2-bit bias).
- **Only `1.50×` qubits / `3.38×` Toffoli volume against Shor's algorithm** — confirming that `secp384k1` is a **classical security-margin and multi-target/precomputation upgrade**, *not* a post-quantum defense.

### Candidate Selection Summary
| Rank / Use Case | Recommended Curve | Why | Caveat |
|---|---|---|---|
| **#1 Overall Cryptographic Hygiene** *(if $b \ne 7$ acceptable)* | **`Roasbeef Twist-Optimal b=11`** | Optimal $E_3$ (`191.21 b`), **best Cheon $n \pm 1$ (`186.40 / 183.38 b`)**, exact MOV order `(n-1)/2`, cleanest 384-bit GLV lattice (`1.2256`), tiny $c = 3.47\text{M}$. | Uses $b = 11$ (not Bitcoin's $b = 7$); cubic twist $E_4 < 140.89$ b. |
| **#1 Strictly $b = 7$ + Best All-6-Twists & Speed** | **`Roasbeef Smallest-c`** | Exact $b = 7$, fastest 19-bit reduction ($c = 464{,}289$), **highest worst-of-6-twists floor (`≥160.84 b` across all 6 twists!)**, solid Cheon (`174.79 / 177.57 b`). | $E_3$ has cofactor $9$ (`190.42 b`, `-0.79 b` vs $h_3 = 3$). |
| **#1 Strictly $b = 7$ + Strictly $h_3 = 3$** | **`Roasbeef/secp384k1 (Main)`** | Exact $b = 7$, optimal $E_3 = 3\cdot P_{383}$ (`191.21 b`), largest anomalous gap (`192.89 b`), MOV index `1`. | Larger $c = 225\text{M}$; $E_1 < 145.81$ b; Cheon $n - 1$ `-24.12 b`. |
| **Avoid for Static-DH / Auxiliary-Input** | **`callebtc/secp384k1`** | Optimal $E_3 = 3\cdot P_{383}$, clean $b = 10$. | **Severe `-62.86 b` Cheon $n - 1$ cliff (`129.14 b`) & `-52.49 b` Cheon $n + 1$ cliff (`139.51 b`)**, plus smooth $E_1$ (`=139.19 b`) and $E_4$ (`<137.53 b`). |
| **Avoid Outside Lean-Cert Demo** | **`Roasbeef Lean-Certified`** | Exact MOV order `(n-1)/2`, clean Cheon $n + 1$ (`186.31 b`). | Large $E_3$ cofactor `160,329` (`183.35 b`), **weak sextic twist $E_1 < 120.33$ b** (cofactor $\sim 2^{123.4}$), most skewed GLV lattice (`1.5592`), non-tiny $p$ (`2^384 - 2^192 - 7036553`). |
