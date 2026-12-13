# Independent Cryptographic Audit: `callebtc/secp384k1` vs. `Roasbeef/secp384k1` vs. `secp256k1`

This note summarizes an independent security audit comparing Bitcoin's `secp256k1` against `callebtc/secp384k1` ($y^2 = x^3 + 10$) and all four `Roasbeef/secp384k1` candidates across:
- exact $j = 0$ CM norm verification ($4p = t^2 + 3s^2$),
- **all six** $j = 0$ twists (curve $E_0$, quadratic $E_3$, sextic $E_1, E_5$, cubic $E_2, E_4$),
- **Cheon's algorithm** on $n - 1$ and $n + 1$,
- **MOV / Frey–Rück** embedding degree, and
- **2D Gauss–Lagrange GLV lattice** geometry and Babai split bounds.

Every number below is independently reproducible in ~1 second with zero external dependencies using the accompanying Python 3 stdlib script:

```bash
python3 verify_secp384k1_audit.py
```

---

## Key Findings

### 1. `callebtc/secp384k1` (`y² = x³ + 10`, `p = 2^384 - 25,454,517`) Has a Near-Worst-Case Cheon Cliff
- **`n - 1` has a `125.72`-bit smooth divisor** — just `2.3` bits from the theoretical $n^{1/3} = 2^{128}$ worst-case $d$-SDH point:
  $$d = 2 \cdot 3 \cdot 5 \cdot 19 \cdot 15013 \cdot 22720843 \cdot 13349669693 \cdot 26979815348047 \mid (n - 1), \qquad \log_2 d = 125.72.$$
  - Cheon auxiliary-input complexity $\sqrt{n/d} + \sqrt{d}$ drops by **`-62.86` bits** from `192.00` bits down to **`129.14` bits** (`129.27` bits for $\sqrt{n/d} + d$), erasing almost the entire `+64`-bit upgrade over 256-bit `secp256k1`.
- **`n + 1` simultaneously has a `104.98`-bit smooth divisor**:
  $$d_+ = 2^3 \cdot 37 \cdot 59 \cdot 8101 \cdot 138932955727 \cdot 2037571159807 \mid (n + 1), \qquad \log_2 d_+ = 104.98,$$
  dropping Cheon $n + 1$ security by **`-52.49` bits** down to **`139.51` bits**.
- **Higher $j = 0$ twists:** While its quadratic twist $E_3 = 3 \cdot P_{383}$ is optimal (`191.21` bits), three higher twists are quite smooth: sextic $E_1$ (`= 139.19` bits exact, cofactor $\sim 2^{105.6}$), cubic $E_4$ (`< 137.53` bits), and sextic $E_5$ (`< 144.93` bits).
- **Why `tools/verify_secp384k1_certs.py` didn't catch this:**
  1. Line 442 (`_, _ = trial_factor_bound(mod + 1, bound)`) discards the return value without checking any smoothness bound.
  2. `trial_factor_bound` stops at `1,000,000`, so it missed the 25-bit, 34-bit, and 45-bit prime factors of `n - 1` (`22720843`, `13349669693`, `26979815348047`) and the 37-bit and 41-bit factors of `n + 1`.
- **Important scope note:** Plain BIP-340 Schnorr / ECDSA signatures do **not** expose $g^{\alpha^d}$ static-DH power queries, so plain signing is **not** broken by Cheon's algorithm. The drop specifically hits static-DH / auxiliary-input / $d$-SDH / blind / KZG-style protocols (and any SafeCurves Cheon claim).

### 2. `Roasbeef Lean-Certified` (`p = 2^384 - 2^192 - 7,036,553`, `b = 7`)
- Beyond its `160,329` quadratic twist cofactor (`183.35` bits), its **sextic twist $E_1$ has cofactor $\sim 2^{123.4}$** (`3 · 7^2 · 31 · 9949 · 729070087 · 3313092637 · 128027221573 · C261`), forcing its Pollard-rho security strictly **`< 120.33` bits** (below 256-bit `secp256k1`'s 128-bit curve floor). It also has the highest GLV lattice skewness (`1.5592`, still within Babai $< 2^{192}$).

### 3. Strongest `secp384k1` Candidates
- **`Roasbeef Twist-Optimal b=11` (`p = 2^384 - 3,474,933`):** Cleanest overall algebraic/Cheon/GLV profile — optimal $E_3 = 3 \cdot P_{383}$ (`191.21` b), **completely factored** $n - 1 = 2^4 \cdot 3 \cdot 7^2 \cdot P_{373}$ (**only `-5.60` bits → `186.40` bits**, final!), $n + 1$ only `-8.62` bits (`183.38` b), **proven exact MOV order `(n - 1)/2`** (index `2`), and cleanest 384-bit GLV lattice (`1.2256`). Only caveats: $b = 11 \ne 7$ and cubic twist $E_4 < 140.89$ bits.
- **`Roasbeef Smallest-c` (`p = 2^384 - 464,289`, `b = 7`):** Fastest modular reduction ($485\times$ smaller $c$ than Main), **highest worst-of-6-twists floor** (every twist $\ge 160.84$ bits; $E_3 = 9 \cdot P_{381}$ at `190.42` bits), and solid Cheon (`174.79` / `177.57` bits).
- **`Roasbeef/secp384k1 (Main)` (`p = 2^384 - 225,114,369`, `b = 7`):** Keeps $b = 7$ + strictly minimal quadratic twist $E_3 = 3 \cdot P_{383}$ (`191.21` b), widest anomalous gap (`192.89` b), moderate Cheon (`167.88` / `174.52` b), with sextic twist $E_1 < 145.81$ bits.

---

## Side-by-Side Comparison

### Classical, Twist, Cheon & GLV Security

| Curve | Raw Rho ($\sqrt{n}$) | GLV-6 Rho ($\sqrt{n/6}$) | Quad Twist $E_3$ | Worst-of-6 Twists | Cheon $n - 1$ ($\sqrt{n/d}+\sqrt{d}$) | Cheon $n + 1$ ($\sqrt{n/d}+\sqrt{d}$) | MOV Index | GLV Skew |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| **Bitcoin `secp256k1`** | `128.00 b` | `126.71 b` | `109.63 b` ($h=1.14\cdot 10^{11}$) | `E2 < 79.69 b` | `115.95 b`* | `105.24 b` (exact) | `6`* | `1.2042` |
| **`callebtc/secp384k1` ($b=10$)** | `192.00 b` | `190.71 b` | **`191.21 b`** ($h=3$) | `E4 < 137.53 b` (`E1 = 139.19`) | **`129.14 b`**\* **(-62.86)** | **`139.51 b`**\* **(-52.49)** | `1`* | `1.3801` |
| **`Roasbeef Main` ($b=7$)** | `192.00 b` | `190.71 b` | **`191.21 b`** ($h=3$) | `E1 < 145.81 b` | `167.88 b`* (-24.12) | `174.52 b`* (-17.48) | `1`* | `1.4754` |
| **`Roasbeef Smallest-c` ($b=7$)** | `192.00 b` | `190.71 b` | `190.42 b` ($h=9$) | **`E5 = 160.84 b`** | `174.79 b`* (-17.21) | `177.57 b`* (-14.43) | `14`* | `1.4703` |
| **`Roasbeef Twist-Opt` ($b=11$)** | `192.00 b` | `190.71 b` | **`191.21 b`** ($h=3$) | `E4 < 140.89 b` | **`186.40 b`** **(exact, -5.60)** | **`183.38 b`**\* (-8.62) | **`2` (exact)** | **`1.2256`** |
| **`Roasbeef Lean-Cert` ($b=7$)** | `192.00 b` | `190.71 b` | `183.35 b` ($h=160,329$) | **`E1 < 120.33 b`** | `166.07 b` (exact, -25.93) | `186.31 b`* (-5.69) | **`2` (exact)** | `1.5592` |

*\*Partial factorization: the remaining composite $C_L$ has no prime factor $\le 10^6$ (certified by the verifier script). Any further medium factor found in $C_L$ via ECM can only lower the Cheon or composite-twist bound further; rows without `*` are completely factored and final.*

### What `secp256k1 → secp384k1` Buys Overall

| Security Model | `secp256k1` | Clean `secp384k1` | Gain |
|---|---:|---:|---:|
| **Pollard-Rho / Generic Group ($\sqrt{n}$)** | `128.00 b` | `192.00 b` | **`+64.00 b`** ($1.84 \times 10^{19}\times$) |
| **GLV 6-Fold Symmetry Pollard-Rho ($\sqrt{n/6}$)** | `126.71 b` | `190.71 b` | **`+64.00 b`** |
| **Precomputation Tradeoff ($ST^2 = \Omega(n)$, at $S = 2^{64}$)** | $T = 2^{96.0}$ | $T = 2^{160.0}$ | **`+64.00 b`** |
| **Quadratic Twist Pollard-Rho ($E_3$)** | `109.63 b` | `191.21 b` | **`+81.58 b`** |
| **Fiat–Shamir / Schnorr / DLEQ Soundness ($1/n$)** | $2^{-256}$ | $2^{-384}$ | **`+128.00 b`** |
| **Biased-Nonce ECDSA / HNP Tolerance (2-bit bias)** | `~128 sigs` | `~192 sigs` | **`1.5×`** |
| **Shor's Algorithm (Quantum — Roetteler et al.)** | `~2,330` logical qubits | `~3,484` logical qubits (`3.38×` Toffoli) | *Polynomial only* |

*(One minor Lean note specifically for Roasbeef's `lean-certified` candidate: moving away from `2^384 - 2^192 - c` to `Roasbeef Main` / `Smallest-c` / `Twist-Opt` only needs Hasse's theorem $|p + 1 - n| \le 2\sqrt{p}$ to close the $n < p$ group-order proof — which eliminates the `160,329` quadratic twist cofactor and the `< 120.33 b` sextic twist $E_1$!)*
