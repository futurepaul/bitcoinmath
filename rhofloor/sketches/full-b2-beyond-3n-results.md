# Wave 41B (Sketch 65) — Complete Verification Telemetry, Farkas Certificates, & Verbatim Lean 4 Audit Logs

This document records the complete numerical, exact-rational, simulation, and machine-checked Lean 4 verification results for Wave 41B (`RhoFloor/FullB2Beyond3nFloor.lean` and `sketches/colab-full-b2-beyond-3n/`). All Python checks use pure Python standard library (`fractions.Fraction` / arbitrary-precision `int`) with **zero floats** and with `numpy`, `scipy`, `mpmath`, `sympy`, `torch`, and `pandas` actively blocked in `sys.modules` during `verify_exact_witnesses.py`.

---

## 1. Exact Rational Farkas LP Primal/Dual Certificates (`exp1_beyond_3n_potential_audit.py`)

Source data: [`sketches/colab-full-b2-beyond-3n/results.json`](colab-full-b2-beyond-3n/results.json) (`exp1_potential_and_mirror.certificates`).

| Certificate Label | Primal Optimal Variables | Primal Opt | Dual Opt | Active Dual Binding Rows (Exact Weights) | Exact Match |
| :--- | :--- | :---: | :---: | :--- | :---: |
| `DK11_3n_minus_4d` | `γ = 3, α = 1` | `3` | `3` | `1 · DK1_deg_ge_2` | `true` |
| `DK11_Gamma_min_eq_4` | `α = 1` (`max -α` at `γ = 3`) | `-1` | `-1` | `1 · DK2_at_gamma3` (proves `Γ_min = 3 + 1 = 4`) | `true` |
| `LY22_3_10n_exact_core` | `γ = 31/10, aQ = 8/5, λ = 1/5` | `31/10` | `31/10` | `(4/5) · LY_P4_const_troubled + (1/10) · LY_P4D3_quad_inclRQ + (1/10) · LY_P0Q_partner_ct2` | `true` |
| `Wave28D_3_125n_minus_5d` | `γ = 25/8, aQ = 7/4, λ = 1/4` | `25/8` | `25/8` | `(3/4) · W28D_P4_const_troubled + (1/8) · W28D_P4D3_quad_exclRQ + (1/8) · W28D_P0Q_partner_N4` | `true` |
| `MS26_4n_minus_10d` | `γ = 4, α = 6, β = 4` | `4` | `4` | `1 · Case1b_deg2 + 1 · Case4_both_unpaired` | `true` |
| **`Lean4_Tightened_4n_minus_8d`** | **`γ = 4, α = 4, β = 2`** | **`4`** | **`4`** | **`1 · Case1b_deg2 + 1 · Case4_both_unpaired`** | **`true`** |
| **`Optimality_Gamma_min_eq_8`** | **`α = 4, β = 2`** (`max -α` at `γ = 4`) | **`-4`** | **`-4`** | **`2 · Case4_at_gamma4 + 1 · Case5_k2_at_gamma4`** (proves `Γ_min = 4 + 4 = 8`) | **`true`** |

**Takeaway:** The dual certificate `2 · Case4 + 1 · Case5_k2` proves that no choice of `(α, β)` for `W = s + β q + α I` can push the `d`-penalty below `8d` at slope `4n`. Our Lean 4 potential `W = s + 2q + 4I` attains the exact optimum `4n - 8d`.

---

## 2. Exhaustive Constant-Wire Collision Lemma & End-to-End `FairState` Mirror Telemetry

### 2.1 Exhaustive Collision DAG Verification (`simplifyAcyc_collision`)

| Regime | Constant Sources `k` | Total Distinct DAG Topologies Checked | Output-Collapsed-to-Constant Wins | Min Downstream Gates Deleted (non-const) | Min Total Deleted incl. Head `G` | Failures |
| :--- | :---: | ---: | ---: | :---: | :---: | :---: |
| `DK1` & `Case5_k1` | `2` | `294` | `48` | `2` | `3` | **`0`** |
| `Case5_k2` | `3` | `624` | `246` | `3` | `4` | **`0`** |

### 2.2 End-to-End Lean 4 `FairState` Mirror Simulation (`100` Circuits)

- **Circuits tested:** `100` random normalized `B_2` circuits.
- **Total reduction steps verified:** `399` steps for `4n - 8d` (`W = s + 2q + 4I`) and `240` steps for DK `3n - 4d` (`W_DK = s + I`).
- **Exact semantic point checks across all `phiMap` embeddings:** `18,824` point evaluations.
- **Potential or semantic invariant violations:** **`0`**.

| `4n - 8d` Step Case | Count (`399` total) | | `DK 3n - 4d` Step Case | Count (`240` total) |
| :--- | ---: | :---: | :--- | ---: |
| `Case4` (both unpaired) | `231` | | `DK1` (degree `≥ 2` / `eq` read) | `199` |
| `Case1b` (paired `deg ≥ 2`) | `78` | | `DK2` (both unique child) | `36` |
| `Case1a` (unused paired) | `68` | | `SIMPLE` (output collapsed) | `5` |
| `Case5_k1` (`1` paired input) | `10` | | | |
| `SIMPLE` (output collapsed) | `5` | | | |
| `Case3` (paired in `eqs`) | `4` | | | |
| `Case5_k2` (`2` paired inputs) | `2` | | | |
| `Case2` (shared gate / `eq`) | `1` | | | |

---

## 3. Small-`n` Explicit Affine Dispersers & Walsh–Parseval Audit (`exp2_dispersers_ec_smart_audit.py`)

Every tested explicit function (`n ∈ {4..8}`) obeys both the exact Parseval barrier (`max_α |W_f(α)| ≥ 2^{n/2}`) and the exact Fourier disperser bound (`2^{d_const} ≤ max_α |W_f(α)|`, where `d_const = exact_disp_d - 1`):

| Function | `n` | ANF Deg | Hamming Weight | `max_α \|W_f(α)\|` | Walsh-Implied `d` | Exact `d` | Beats `n/2`? |
| :--- | :---: | :---: | ---: | ---: | :---: | :---: | :---: |
| `IP_2` | `4` | `2` | `6` | `4` | `3` | `3` | `false` |
| `IP_3` | `6` | `2` | `28` | `8` | `4` | `4` | `false` |
| `IP_4` | `8` | `2` | `120` | `16` | `5` | `5` | `false` |
| `Tr_F32(x^3)` | `5` | `2` | `16` | `8` | `4` | `3` | `false` |
| `Tr_F32(x^7)` | `5` | `3` | `16` | `8` | `4` | `3` | `false` |
| `Tr_F64(x^7)` | `6` | `3` | `14` | `36` | `6` | `5` | `false` |
| `Tr_F64(x^3 + x^7)` | `6` | `3` | `38` | `20` | `5` | `4` | `false` |
| `Tr_F128(x^7)` | `7` | `3` | `64` | `40` | `6` | `4` | `false` |
| `Tr_F128(x^15)` | `7` | `4` | `64` | `16` | `5` | `4` | `false` |
| `Tr_F128(x^3 + x^7)` | `7` | `3` | `84` | `40` | `6` | `5` | `false` |
| `MOD3_n7` | `7` | `7` | `43` | `54` | `6` | `5` | `false` |
| `Tr_F256(x^7)` | `8` | `3` | `128` | `64` | `7` | `6` | `false` |
| `Tr_F256(x^15)` | `8` | `4` | `120` | `16` | `5` | `5` | `false` |
| `Tr_F256(x^3 + x^7 + x^15)` | `8` | `4` | `136` | `48` | `6` | `6` | `false` |

---

## 4. Exact Curve Witnesses & Brutally Honest Single-Key Weil / Smart Audit

### 4.1 Kernel-Verified Opposite-`x`-LSB Point Pairs

- **`secp256k1`** (`y² = x³ + 7 mod p`, `p = 2²⁵⁶ - 2³² - 977 = 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f`):
  - `G.x = 0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798` (`LSB = 0`)
  - `G.y = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8`
  - `(2G).x = 0xc6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5` (`LSB = 1`)
  - `(2G).y = 0x1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a`
- **`NIST P-521`** (`y² = x³ - 3x + b mod p`, `p = 2⁵²¹ - 1 = 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff`):
  - `G.x = 0xc6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66` (`LSB = 0`)
  - `G.y = 0x11839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650`
  - `(2G).x = 0x433c219024277e7e682fcb288148c282747403279b1ccc06352c6e5505d769be97b3b204da6ef55507aa104a3a35c5af41cf2fa364d60fd967f43e3933ba6d783d` (`LSB = 1`)
  - `(2G).y = 0xf4bb8cc7f86db26700a7f3eceeeed3f0b5c6b5107c4da97740ab21a29906c42dbbb3e377de9f251f6b93937fa99a3248f4eafcbe95edc0f4f71be356d661f41b02`
- **Smart Anomalous Curve `E/𝔽₁₁`** (`y² = x³ + x + 5 mod 11`, `Δ_short = 4·1³ + 27·5² ≡ 8 ≢ 0 (mod 11)`):
  - All `10` affine points: `(0,4), (0,7), (2,2), (2,9), (5,5), (5,6), (7,5), (7,6), (10,5), (10,6)`, plus `∞` ⇒ **`#E(𝔽₁₁) = 11 = p`** (anomalous!).
  - `G = (0, 4)` (`LSB = 0`), `2G = (5, 5)` (`LSB = 1`), `11 • G = ∞`.

### 4.2 Single-Key Weil `p^{-1/8}` Vacuity Audit

| Curve | Field Bits `m` | Single-Key Weil `d = ⌈7m/8⌉` | DK `3m - 4d` | Tightened `4m - 8d` | Verdict |
| :--- | :---: | :---: | ---: | ---: | :--- |
| `secp256k1` | `256` | `224` | `-128` | `-768` | **VACUOUS** (even optimal bent `d = m/2 + 1 = 129` gives `4m - 8d = -8`) |
| `NIST P-521` | `521` | `456` | `-261` | `-1564` | **VACUOUS** (even optimal bent `d = 262` gives `4m - 8d = -12`) |

---

## 5. Verbatim Verification & Audit Logs

### 5.1 Verbatim Python Zero-Float Verifier (`verify_exact_witnesses.py`)

```text
$ PYTHONDONTWRITEBYTECODE=1 python3 sketches/colab-full-b2-beyond-3n/verify_exact_witnesses.py
=== Wave 41B Independent Zero-Float Witness Verifier ===

[1/4] Verifying exact potential case tables (W = s + 2q + 4I & W_DK = s + I)...
  PASS: 10 cases for 4n-8d, 5 cases for DK 3n-4d.

[2/4] Verifying Lean 4 O(log n) affine-disperser counting budget...
  PASS: all n in 1..2048 plus {4096, 8192, 65536, 1048576} (n=256: d=14, 4n-8d=912; n=521: d=15, 4n-8d=1964).

[3/4] Independently verifying secp256k1, NIST P-521, & Smart F_11 anomalous curve witnesses...
  PASS: secp256k1 (G, 2G), NIST P-521 (G, 2G), Smart E/F_11 (#E=11=p, G=(0,4), 2G=(5,5), 11G=O).

[4/4] Re-running exp1 & exp2 audits live (zero floats) and writing unified results.json...

ALL CHECKS PASSED! Unified .../sketches/colab-full-b2-beyond-3n/results.json written (16485 bytes, 1.782s).
```

### 5.2 Verbatim Lean 4 Build (`lake build RhoFloor.FullB2Beyond3nFloor`)

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake build RhoFloor.FullB2Beyond3nFloor
Build completed successfully (3439 jobs).
```
*(Exit code `0`, **zero errors**, **zero warnings** across all `9,038` lines!)*

### 5.3 Verbatim Lean 4 Axiom Checker (`lake exe axioms RhoFloor.FullB2Beyond3nFloor`)

```text
$ LEAN_NUM_THREADS=2 taskset -c 0-3 lake exe axioms RhoFloor.FullB2Beyond3nFloor
RhoFloor.FullB2Beyond3nFloor: 1347 decls checked, bad=0
TOTAL: 1 modules, 1347 declarations checked, bad=0, banned_token_hits=0
PASS: all declarations use only [propext, Classical.choice, Quot.sound]
```

### 5.4 Verbatim `#print axioms` Output on All 27 Headline Theorems

```text
'RhoFloor.FullB2Beyond3nFloor.affineDisperser_b2_size_ge_3n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.affineDisperser_b2_size_ge_4n_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.affineDisperser_b2_size_ge_beyond_3n' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.mishra_santhanam_4n_minus_10d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.exists_affineDisperser_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.exists_sublinear_affineDisperser' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.exists_func_b2_size_ge_4n_sub_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.walsh_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.walsh_parseval_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.isAffineDisperser_of_walshBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.innerProd_isAffineDisperser' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.innerProd_b2_size_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.bitSurjective_pullback_b2_size_ge_4m_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.bitSurjective_pullback_b2_size_ge_3m_minus_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.secp256k1_G_on_curve' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.secp256k1_G2_on_curve' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.secp256k1_opposite_lsb' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.secp256k1_multipoint_b2_size_ge_4m_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.p521_p_eq' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.p521_G_on_curve' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.p521_G2_on_curve' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.p521_opposite_lsb' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.p521_multipoint_b2_size_ge_4m_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.smart11_nonsingular' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.smart11_anomalous_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.FullB2Beyond3nFloor.smart11_G_and_G2_witness' depends on axioms: [propext]
'RhoFloor.FullB2Beyond3nFloor.smart_anomalous_multipoint_b2_size_ge_4m_minus_8d' depends on axioms: [propext, Classical.choice, Quot.sound]
```
