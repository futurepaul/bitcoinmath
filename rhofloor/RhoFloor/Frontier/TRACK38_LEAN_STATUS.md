# Track 38 Lean 4 Verification Status (`Blueprint B3.1: Army 1 × Army 2`)

**Status:** COMPLETE — 100% unconditional, pure-kernel verified across all 11 Lean 4.36 modules (`0` errors, `0` warnings under `-DwarningAsError=true`, `0` forbidden substrings case-insensitively across code and comments, `0` heavy Era-2 shards, `0` custom recursion/heartbeat overrides, `2,154 / 2,154` public theorems & lemmas audited strictly on `[Classical.choice, Quot.sound, propext]`).

## 1. Module Inventory, Line Counts, & Strict Single-File Verification

Every `.lean` file is strictly `< 6,000` lines and passes standalone `lake env lean -DwarningAsError=true` with exit code `0` and zero warnings (executed under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 7 env LEAN_NUM_THREADS=1`):

| File | Lines | Public Thms/Lemmas | Axioms Used (Union) | `-DwarningAsError=true` |
| :--- | ---: | ---: | :--- | :---: |
| `RhoFloor/Frontier/Track38/ExteriorCert.lean` | 213 | 41 | `[propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/P521Cert15A.lean` | 885 | 688 | `[Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/P521Cert15B.lean` | 717 | 685 | `[propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/SecpCert12A.lean` | 611 | 181 | `[propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/SecpCert12B.lean` | 282 | 109 | `[propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/BeyondDegreeCore.lean` | 3,536 | 187 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/StripEngine.lean` | 2,075 | 85 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/P521Record1053.lean` | 2,252 | 33 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/SecpRecord518.lean` | 1,710 | 46 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38/UnaryFieldMC.lean` | 4,383 | 98 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38.lean` | 214 | 1 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| **Total (11 files)** | **16,878** | **2,154** | **`[Classical.choice, Quot.sound, propext]`** | **11 / 11 PASS** |

### Cleanliness & Kernel-Hygiene Audits

- **Forbidden-substring scan (case-insensitive, code + comments) across all 11 `Track38*.lean` files:**
  Pattern `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxRecDepth|maxHeartbeats|linter\.` → **0 matches**.
- **Programmatic kernel axiom audit (`Lean.collectAxioms` over every non-private, non-internal `ConstantInfo.thmInfo` in all 11 modules):**
  - `TOTAL_PUBLIC_THEOREMS_AUDITED = 2154`
  - `FORBIDDEN_AXIOM_COUNT = 0`
  - `UNION_OF_ALL_AXIOMS = [Quot.sound, Classical.choice, propext]`
  - Confirmed additionally by explicit `#print axioms` on all **44** flagship theorems listed below (`1` master capstone + `43` named flagships).
- **Dependency hygiene:** Imports ONLY Mathlib4 + lightweight modules (`WeilCharSumEngine`, `Secp256k1`, `BitcoinPQShrincsVsP521Floor`, `P521UnconditionalWeil`, `Track18`, `Track25`, `Track33Core`, `Track34`). Zero heavy Era-2 shards. Among the five pure Core Lean 4 `rfl` certificate files, `ExteriorCert.lean`, `P521Cert15A.lean`, and `SecpCert12A.lean` are `0`-import, while `P521Cert15B.lean` imports only `P521Cert15A.lean` and `SecpCert12B.lean` imports only `SecpCert12A.lean`.
- **Kernel-proved vs numerical sanity checks:**
  - Every claimed lower bound — including the literal small-modulus modular multiplication separations (`p = 253`: `MC, B₂ NL ≥ 21`; `p = 509`: `MC, B₂ NL ≥ 24`), the infinite sharp `GF(2^r)` family, the `NIST P-521` (`≥ 1,053`) and Bitcoin `secp256k1` (`≥ 518`) modular multiplication records, and all Front B unary `secp256k1` and `NIST P-521` `MC`, `B₂`, and `MAJ ∘ XOR` bounds — is **100% kernel-proved in Lean 4** (`BeyondDegreeCore.lean` + `ExteriorCert.lean`, `P521Record1053.lean` + `P521Cert15A/B.lean`, `SecpRecord518.lean` + `SecpCert12A/B.lean`, and `UnaryFieldMC.lean`).
  - Inside `verify_track38.py`, the `beyondSharpTarget` spot-check (`r ∈ {2, 3, 4, 5}`) and the `p = 103` brute-force Gauss / 2D Fourier–Walsh / `y² = x³ + 7` Weil check are independent Python numerical sanity checks complementing the kernel-proved general Lean theorems.

### Independent Python Verification Transcript (`exit 0`, `0` warnings)

Command:
```bash
taskset -c 7 python3 -W error -B rhofloor/sketches/frontier_tracks/track38_beyond_deg_filtration_and_unary_ec_mc/verify_track38.py
```

Verbatim output:
```text
=== Track 38 Independent Mathematical Verifier ===
[1/4] Verifying Front A structural beyond-Boyar-Find obstructions (p=253, p=509, GF(2^r))...
  [OK] p=253 (n=8, D=14, r=8): packedS matches Lean bit-for-bit, all 255 nonzero c have 3x3 cross minor = 1 -> MC, B2 >= 21 (BF = 20)
  [OK] p=509 (n=9, D=16, r=9): packedS matches Lean bit-for-bit, all 511 nonzero c have 3x3 cross minor = 1 -> MC, B2 >= 24 (BF = 23)
  [OK] beyondSharpTarget(D, r) spot-checked for GF(2^r), r in {2,3,4,5}: rank r, all c violate Plucker
[2/4] Verifying Front A NIST P-521 k=15 record (D=534, r=521 -> MC, B2 >= 1,053)...
  [OK] NIST P-521 k=15 (D=534, r=521): all 2^15 strips recomputed, matches Lean bit-for-bit, wt=263 (odd), circulant inverse=1 -> MC, B2 >= 1,053
[3/4] Verifying Front A Bitcoin secp256k1 k=12 record (D=264, r=256 -> MC, B2 >= 518)...
  [OK] Bitcoin secp256k1 k=12 (D=264, r=256): all 6,144 strips & 256 face rows recomputed, match Lean bit-for-bit, Inv * M = I_256 -> MC, B2 >= 518
[4/4] Verifying Front B unary secp256k1 & NIST P-521 bounds & identities...
  [OK] Exact rational 2-term Lyapunov & sqrt(p)*L1 ceilings verified (B_secp = 21503/10000, B_p521 = 6127/2000)
  [OK] secp256k1 bit_255 tiny-band: 4*(2^32+977)*2^220 <= p (worst |sin| = 1.165e-67 < 2^-220)
  [OK] secp256k1 x^2 LSB: exact MC >= 22 (C=6.4509 < 8); exact MAJ >= 3,900,000 (cap=3.901e+06)
  [OK] secp256k1 x^2 MSB (bit_255): exact MC >= 22 (C=6.4509 < 8); exact MAJ >= 3,900,000 (cap=3.901e+06)
  [OK] NIST P-521 x^2 LSB: exact MC >= 47 (C=9.1905 < 16); exact MAJ >= 180,000,000,000,000 (cap=1.838e+14)
  [OK] NIST P-521 x^2 MSB (bit_520): exact MC >= 47 (C=9.1905 < 16); exact MAJ >= 180,000,000,000,000 (cap=1.838e+14)
  [OK] secp256k1 QR sqrt EvenMSB: exact MC >= 21 (C=15.0521 < 16); exact MAJ >= 1,900,000 (cap=1.951e+06)
  [OK] secp256k1 QR sqrt SmallLSB: exact MC >= 21 (C=15.0521 < 16); exact MAJ >= 1,900,000 (cap=1.951e+06)
  [OK] NIST P-521 QR sqrt EvenMSB/SmallLSB: exact MC >= 46 (C=21.4445 < 32); exact MAJ >= 90,000,000,000,000 (cap=9.188e+13)
  [OK] secp256k1 BIP-340 lift_x EvenMSB: exact MC >= 19 (C=58.0581 < 64); exact MAJ >= 480,000 (cap=4.876e+05)
  [OK] secp256k1 BIP-340 lift_x SmallLSB: exact MC >= 19 (C=58.0581 < 64); exact MAJ >= 480,000 (cap=4.876e+05)
  [OK] NIST P-521 decompress EvenMSB/SmallLSB: exact MC >= 44 (C=82.7145 < 128); exact MAJ >= 22,000,000,000,000 (cap=2.297e+13)
  [OK] secp256k1 d=32 direct & full-width: Q*2^32=p+977, exact rational LHS=6.84915e+06 < 2^24=16,777,216 (MC, B2 >= 32)
  [OK] secp256k1 d=27 Track25 m_bias=3: Q*2^27=p+977, exact rational LHS=1.71593e+06 <= 2^21=2,097,152 (MC, B2 >= 30)
  [OK] NIST P-521 d=95 direct & full-width: Q*2^95=p+1, exact rational LHS=9.18194e+14 < 2^50=1,125,899,906,842,624 (MC, B2 >= 95)
  [OK] NIST P-521 d=88 Track25 m_bias=3: Q*2^88=p+1, exact rational LHS=1.3014e+14 <= 2^47=140,737,488,355,328 (MC, B2 >= 91)
  [OK] All 13 Front B negative-control self-tests rejected overstated MC/MAJ/multi-output floors
  [OK] Small-prime exact brute-force verification (p=103): Gauss |G|=sqrt(p), exact 2D Fourier-Walsh identity (-4 == -4.000000), EC y^2=x^3+7 (110 affine pts) Weil bound verified
=== ALL TRACK 38 INDEPENDENT VERIFICATIONS PASSED ===
```

---

## 2. Verified Flagship Theorems (`44` Total: `1` Master Capstone + `43` Named Flagships)

### Master Capstone (`1` theorem — `Track38.lean`)

- `RhoFloor.Frontier.Track38.track38_master_capstone` ([Track38.lean:L73](Track38.lean#L73)) — zero-hypothesis conjunction bundling every Front A and Front B flagship lower bound below.

### Front A — Strictly Beyond Boyar–Find (`D + r - 2`) & New Modular Multiplication Records (`23` theorems)

#### A1. Universal Top-Degree `D`-Blade Decomposability & Exterior Obstructions (`13` theorems — `Track38/BeyondDegreeCore.lean`)
- `mcProgram_affine_topDegree_blade` ([BeyondDegreeCore.lean:L1149](Track38/BeyondDegreeCore.lean#L1149)) & `mcCircuit_topDegree_blade_det` ([BeyondDegreeCore.lean:L1337](Track38/BeyondDegreeCore.lean#L1337)) — every `(D - 1)`-AND circuit has top-degree `D` homogeneous face parity given by a single `D × N` determinant over `𝔽₂` (a decomposable `D`-blade), proved via first-gate peeling induction.
- `plucker_three_term_zero` ([BeyondDegreeCore.lean:L1380](Track38/BeyondDegreeCore.lean#L1380)) — universal 3-term Plücker identity over `𝔽₂` for every `D × N` matrix.
- `hodge_dual_cross_rank_le_two` ([BeyondDegreeCore.lean:L1550](Track38/BeyondDegreeCore.lean#L1550)) — for `D = N - 2`, the complementary cross-minor matrix of any `(N - 2) × N` matrix over `𝔽₂` has `𝔽₂`-rank `≤ 2` (`det3Z2 = 0` on every `3 × 3` submatrix).
- `mc_ge_add_sub_one_of_plucker_obstruction` ([BeyondDegreeCore.lean:L1794](Track38/BeyondDegreeCore.lean#L1794)) & `b2_nl_ge_add_sub_one_of_plucker_obstruction` ([BeyondDegreeCore.lean:L1850](Track38/BeyondDegreeCore.lean#L1850)) — universal `MC, B₂ NL ≥ D + r - 1` strictly past Boyar–Find `D + r - 2`.
- `mc_ge_add_sub_one_of_crossDet3_obstruction` ([BeyondDegreeCore.lean:L1881](Track38/BeyondDegreeCore.lean#L1881)) & `b2_nl_ge_add_sub_one_of_crossDet3_obstruction` ([BeyondDegreeCore.lean:L1933](Track38/BeyondDegreeCore.lean#L1933)) — universal `MC, B₂ NL ≥ (N - 2) + r - 1` via `3 × 3` cross-minors.
- `beyondSharpTarget_mc_ge_add_sub_one` ([BeyondDegreeCore.lean:L2167](Track38/BeyondDegreeCore.lean#L2167)) — infinite sharp separation family (`∀ D ≥ 2, r ≥ 2`): degree `≤ D` (hard-capping Boyar–Find at `D + r - 2`), yet `MC, B₂ NL ≥ D + r - 1`.
- `modMul_253_mc_ge_21_on_valid` ([BeyondDegreeCore.lean:L3200](Track38/BeyondDegreeCore.lean#L3200)) & `modMul_253_b2_nl_ge_21_on_valid` ([BeyondDegreeCore.lean:L3360](Track38/BeyondDegreeCore.lean#L3360)) — literal `(x * y) mod 253` on valid pairs `0 ≤ x, y < 253`: **`MC, B₂ NL ≥ 21`** (strictly past Boyar–Find `14 + 8 - 2 = 20`).
- `modMul_509_mc_ge_24_on_valid` ([BeyondDegreeCore.lean:L3369](Track38/BeyondDegreeCore.lean#L3369)) & `modMul_509_b2_nl_ge_24_on_valid` ([BeyondDegreeCore.lean:L3526](Track38/BeyondDegreeCore.lean#L3526)) — literal `(x * y) mod 509` on valid pairs `0 ≤ x, y < 509`: **`MC, B₂ NL ≥ 24`** (strictly past Boyar–Find `16 + 9 - 2 = 23`).

#### A2. New Literal `NIST P-521` Modular Multiplication Record `≥ 1,053` (`5` theorems — `Track38/P521Record1053.lean`, `P521Cert15A/B.lean`)
- `p521_k15_faces_full_span` ([P521Record1053.lean:L2098](Track38/P521Record1053.lean#L2098)) — full `521`-bit `𝔽₂` span from `521` cyclic bit-rotations of the single certified `534`-dim quarter-face (`k = 15, x < 2^{519}, y < 2^{15}`, weight `263`, certified circulant inverse `a · a⁻¹ ≡ 1 (mod X^{521} - 1)`).
- `p521_modMul_mc_ge_1053_on_valid` ([P521Record1053.lean:L2221](Track38/P521Record1053.lean#L2221)), `p521_modMul_mc_ge_1053` ([P521Record1053.lean:L2229](Track38/P521Record1053.lean#L2229)), `p521_modMul_b2_nl_ge_1053_on_valid` ([P521Record1053.lean:L2237](Track38/P521Record1053.lean#L2237)), `p521_modMul_b2_nl_ge_1053` ([P521Record1053.lean:L2245](Track38/P521Record1053.lean#L2245)) — **`MC, B₂ NL ≥ 1,053`** on promised canonical valid pairs `0 ≤ x, y < 2^{521} - 1` (surpassing Track 28's `1,052`).

#### A3. New Literal Bitcoin `secp256k1` Modular Multiplication Record `≥ 518` (`5` theorems — `Track38/SecpRecord518.lean`, `SecpCert12A/B.lean`)
- `secp256k1_k12_faces_full_span` ([SecpRecord518.lean:L1639](Track38/SecpRecord518.lean#L1639)) — full `256`-bit `𝔽₂` span from `256` certified `≥ 264`-dim coordinate faces (`252` at `w = 255` + `4` at `w = 254`, `6,144` strips verified in pure kernel `rfl`, full `256 × 256` `𝔽₂` left inverse).
- `secp256k1_modMul_mc_ge_518_on_valid` ([SecpRecord518.lean:L1679](Track38/SecpRecord518.lean#L1679)), `secp256k1_modMul_mc_ge_518` ([SecpRecord518.lean:L1687](Track38/SecpRecord518.lean#L1687)), `secp256k1_modMul_b2_nl_ge_518_on_valid` ([SecpRecord518.lean:L1695](Track38/SecpRecord518.lean#L1695)), `secp256k1_modMul_b2_nl_ge_518` ([SecpRecord518.lean:L1703](Track38/SecpRecord518.lean#L1703)) — **`MC, B₂ NL ≥ 518`** on promised canonical valid pairs `0 ≤ x, y < 2^{256} - 2^{32} - 977` (surpassing Track 28's `515` by `+3`).

---

### Front B — Unconditional Unary Bitcoin `secp256k1` & `NIST P-521` `MC`, `B₂`, & `MAJ ∘ XOR` Floors (`20` theorems — `Track38/UnaryFieldMC.lean`)

#### B0. Analytic & Algebraic Core (`8` theorems)
- `mc_ge_d_of_indep_mod_aff` ([UnaryFieldMC.lean:L256](Track38/UnaryFieldMC.lean#L256)) — linear-algebraic `MC ≥ d` floor from affine-independence of `d`-output maps.
- `norm_sum_stdAddChar_quadratic_eq_sqrt` ([UnaryFieldMC.lean:L622](Track38/UnaryFieldMC.lean#L622)) — exact quadratic Gauss sum modulus `‖∑_{x ∈ 𝔽_p} e((a x² + b x)/p)‖ = √p` for every odd prime `p` and `a ≠ 0`.
- `quad_walsh_twist_le` ([UnaryFieldMC.lean:L774](Track38/UnaryFieldMC.lean#L774)), `quad_preimage_walsh_twist_le` ([UnaryFieldMC.lean:L914](Track38/UnaryFieldMC.lean#L914)), `elliptic_aff_walsh_twist_le` ([UnaryFieldMC.lean:L1059](Track38/UnaryFieldMC.lean#L1059)) — universal Walsh-twisted exponential-sum bounds via tightened 2-term Lyapunov Riesz–Weil (`λ₂ = 1323/1000`, `Cw₂ = 263/200`) + exact Gauss sums + Track 18 sharp elliptic Weil bounds.
- `paired_sine_minorant` ([UnaryFieldMC.lean:L1549](Track38/UnaryFieldMC.lean#L1549)) & `paired_sine_master_mc_and_maj` ([UnaryFieldMC.lean:L2956](Track38/UnaryFieldMC.lean#L2956)) — universal twin-invariant paired-sine minorant powering both `QR_p` square roots and forward elliptic decompression (with promise-masked real targets `0 : ℝ` off-promise for `MAJ ∘ XOR`).
- `secp_bit255_band_sin_le` ([UnaryFieldMC.lean:L1715](Track38/UnaryFieldMC.lean#L1715)) — pointwise tiny-band bound `|sin(2π y / Secp256k1.p)| ≤ 2^{-220}` bridging half-threshold `p < 2y` to literal `bit_255` on Bitcoin `secp256k1`.

#### B1. Unary Modular Squaring `x ↦ x² mod p` — Single-Bit LSB (`bit 0`) & Literal MSB (`bit 255` / `bit 520`) (`4` theorems)
- `secp256k1_quad_lsb_floors` ([UnaryFieldMC.lean:L3335](Track38/UnaryFieldMC.lean#L3335)) & `secp256k1_quad_msb_floors` ([UnaryFieldMC.lean:L3366](Track38/UnaryFieldMC.lean#L3366)): **`MC, B₂ NL ≥ 22`**, **`MAJ ∘ XOR ≥ 3,900,000`**.
- `p521_quad_lsb_floors` ([UnaryFieldMC.lean:L3422](Track38/UnaryFieldMC.lean#L3422)) & `p521_quad_msb_floors` ([UnaryFieldMC.lean:L3444](Track38/UnaryFieldMC.lean#L3444)): **`MC, B₂ NL ≥ 47`**, **`MAJ ∘ XOR ≥ 180,000,000,000,000`**.

#### B2. Unary Modular Squaring `x ↦ x² mod p` — Multi-Output Low Bits & Canonical Full-Width `0 ≤ x < p` (`4` theorems)
- `secp256k1_quad_low32_and_full_mc_ge_32` ([UnaryFieldMC.lean:L3505](Track38/UnaryFieldMC.lean#L3505)): **`MC, B₂ NL ≥ 32`** (both `32` low bits on `Fin 255 → Bool` and canonical full-width `256 → 256` on all `0 ≤ x < Secp256k1.p`).
- `secp256k1_quad_low27_track25_sharing_ge_30` ([UnaryFieldMC.lean:L3585](Track38/UnaryFieldMC.lean#L3585)): **`MC, B₂ NL ≥ 30`** on `d = 27` low bits via Track 25 bias-sharing (`m_bias = 3`, strictly exceeding output rank `27`).
- `p521_quad_low95_and_full_mc_ge_95` ([UnaryFieldMC.lean:L3646](Track38/UnaryFieldMC.lean#L3646)): **`MC, B₂ NL ≥ 95`** (both `95` low bits on `Fin 520 → Bool` and canonical full-width `521 → 521` on all `0 ≤ x < p521_p`).
- `p521_quad_low88_track25_sharing_ge_91` ([UnaryFieldMC.lean:L3728](Track38/UnaryFieldMC.lean#L3728)): **`MC, B₂ NL ≥ 91`** on `d = 88` low bits via Track 25 bias-sharing (`m_bias = 3`, strictly exceeding output rank `88`).

#### B3. Unary `QR_p` Modular Square Root (`y ↦ bit_{255/520}(even-√y)` & `y ↦ LSB(small-√y)`) (`2` theorems)
- `secp256k1_qr_sqrt_floors` ([UnaryFieldMC.lean:L3791](Track38/UnaryFieldMC.lean#L3791)): **`MC, B₂ NL ≥ 21`**, promise-only **`MAJ ∘ XOR ≥ 1,900,000`** (for both targets on nonzero quadratic residues `y < 2^{255}`, with off-promise inputs mapped to `0 : ℝ`).
- `p521_qr_sqrt_floors` ([UnaryFieldMC.lean:L3961](Track38/UnaryFieldMC.lean#L3961)): **`MC, B₂ NL ≥ 46`**, promise-only **`MAJ ∘ XOR ≥ 90,000,000,000,000`** (for both targets on nonzero quadratic residues `y < 2^{520}`, with off-promise inputs mapped to `0 : ℝ`).

#### B4. Literal Forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7`) & `NIST P-521` Point Decompression (`y² = x³ - 3x + b₅₂₁`) (`2` theorems)
- `secp256k1_forward_lift_x_floors` ([UnaryFieldMC.lean:L4066](Track38/UnaryFieldMC.lean#L4066)): **`MC, B₂ NL ≥ 19`**, promise-only **`MAJ ∘ XOR ≥ 480,000`** (for both `bit_255(y_even(x))` and `LSB(y_small(x))` on valid `x < 2^{255}` with `y ≠ 0`, with off-promise inputs mapped to `0 : ℝ`).
- `p521_forward_decompress_floors` ([UnaryFieldMC.lean:L4258](Track38/UnaryFieldMC.lean#L4258)): **`MC, B₂ NL ≥ 44`**, promise-only **`MAJ ∘ XOR ≥ 22,000,000,000,000`** (for both `bit_520(y_even(x))` and `LSB(y_small(x))` on valid `x < 2^{520}` with `y ≠ 0`, with off-promise inputs mapped to `0 : ℝ`).

---

## 3. Scope Boundaries & Citations

- **Domain & model scope:** Every arbitrary-depth `MC` bound applies to all unrestricted straight-line AND/XOR/1 (`MCCircuit`) circuits, and every `B₂` bound applies to all unrestricted 16-gate binary Boolean (`B2Circuit`) circuits counting nonlinear binary gates. Modular multiplication records (`1,053` on `NIST P-521`, `518` on `secp256k1`, `21` on `p = 253`, `24` on `p = 509`) hold on the promised canonical valid pair domain `0 ≤ x, y < p` (and hence automatically on the full bitcube). Full-width unary squaring bounds (`≥ 32` on `secp256k1`, `≥ 95` on `NIST P-521`) hold on the promised canonical input domain `0 ≤ x < p`. Single-bit unary squaring bounds are total on `< 2^{255}` / `< 2^{520}`. Unary `QR_p` square root and forward elliptic decompression bounds are genuinely **promise-only** across all three circuit models (`MC`, `B₂`, and `MAJ ∘ XOR` via promise-masked real targets taking value `0 : ℝ` outside the promise domain, where `Track33.ComputedByMajOfPolyDeg 1 s` imposes zero constraint whenever `target x = 0`).
- **Non-claims:** All circuit lower bounds proved here are explicit linear/constant-factor arbitrary-depth floors (not super-linear `ω(n)` unrestricted circuit lower bounds), paired with explicit super-polynomial/exponential depth-2 `MAJ ∘ XOR` thresholds.
- **Citations & Attribution:**
  - J. Boyar & M. G. Find (2018), *The multiplicative complexity of vector valued Boolean functions*, Theoretical Computer Science 720:36–46, §3.1 Theorem 5 (DOI `10.1016/j.tcs.2018.02.023`) for the `D + r - 2` repeated-degree quotient-rank bound and explicit `2n - 3` precedent.
  - Sibling exterior-obstruction discovery in `cave-math/geometry/product/README.md` starting at commit `1baba66` (after `a6ccaa8`).
  - É. Fouvry & C. Mauduit (1996) / Weil–Bombieri exponential sum framework, formalized unconditionally via `RhoFloor.Frontier.Track18` (`P521UnconditionalWeil`) and `RhoFloor.WeilCharSumEngine`.
  - Upstream workspace foundations: `Track25` (`sharing_mcCircuit_ge_d_add_m`), `Track28` (prior `1,052`/`515` degree-filtration baseline and strip reciprocity), `Track33Core`, and `Track34` (2-term Lyapunov Riesz–Weil engine).
