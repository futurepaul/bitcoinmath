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
| `RhoFloor/Frontier/Track38/UnaryFieldMC.lean` | 4,321 | 98 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| `RhoFloor/Frontier/Track38.lean` | 195 | 1 | `[Classical.choice, Quot.sound, propext]` | PASS (exit 0) |
| **Total (11 files)** | **16,797** | **2,154** | **`[Classical.choice, Quot.sound, propext]`** | **11 / 11 PASS** |

### Cleanliness & Kernel-Hygiene Audits

- **Forbidden-substring scan (case-insensitive, code + comments) across all 11 `Track38*.lean` files:**
  Pattern `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|maxRecDepth|maxHeartbeats` → **0 matches**.
- **Programmatic kernel axiom audit (`Lean.collectAxioms` over every non-private, non-internal `ConstantInfo.thmInfo` in all 11 modules):**
  - `TOTAL_PUBLIC_THEOREMS_AUDITED = 2154`
  - `FORBIDDEN_AXIOM_COUNT = 0`
  - `UNION_OF_ALL_AXIOMS = [Classical.choice, Quot.sound, propext]`
  - Confirmed additionally by explicit `#print axioms` on `track38_master_capstone` and all 35 flagship theorems listed below.
- **Dependency hygiene:** Imports ONLY Mathlib4 + lightweight modules (`WeilCharSumEngine`, `Secp256k1`, `BitcoinPQShrincsVsP521Floor`, `P521UnconditionalWeil`, `Track18`, `Track25`, `Track33Core`, `Track34`). Zero heavy Era-2 shards; all five certificate files (`ExteriorCert`, `P521Cert15A/B`, `SecpCert12A/B`) are `0`-import pure Core Lean 4 `rfl` kernels.
- **Independent Python verification:**
  `python3 -W error -B rhofloor/sketches/frontier_tracks/track38_beyond_deg_filtration_and_unary_ec_mc/verify_track38.py` → **exit 0, 0 warnings** (independently recomputes from scratch `p = 253` & `p = 509` cross-matrices and all `255`/`511` rank-3 minor witnesses, `GF(2^r)` Plücker obstructions, all `32,768` `NIST P-521` `k = 15` strips and circulant inverse, all `6,144` Bitcoin `secp256k1` `k = 12` strips and `256 × 256` inverse, every Front B exact rational bound, tiny-band `|sin| ≤ 1.165e-67 < 2^{-220}`, and exact `p = 103` brute-force Gauss/Walsh/EC-Weil checks).

---

## 2. Verified Flagship Theorems

### Master Capstone (`Track38.lean`)

- `RhoFloor.Frontier.Track38.track38_master_capstone` — zero-hypothesis conjunction bundling every Front A and Front B flagship lower bound below.

### Front A — Strictly Beyond Boyar–Find (`D + r - 2`) & New Modular Multiplication Records

#### A1. Universal Top-Degree `D`-Blade Decomposability & Exterior Obstructions (`BeyondDegreeCore.lean`)
- `mcProgram_affine_topDegree_blade` & `mcCircuit_topDegree_blade_det` — every `(D - 1)`-AND circuit has top-degree `D` homogeneous face parity given by a single `D × N` determinant over `𝔽₂` (a decomposable `D`-blade).
- `plucker_three_term_zero` — universal 3-term Plücker identity over `𝔽₂` for every `D × N` matrix.
- `hodge_dual_cross_rank_le_two` — for `D = N - 2`, the complementary cross-minor matrix of any `(N - 2) × N` matrix over `𝔽₂` has `𝔽₂`-rank `≤ 2` (`det3Z2 = 0` on every `3 × 3` submatrix).
- `mc_ge_add_sub_one_of_plucker_obstruction` & `b2_nl_ge_add_sub_one_of_plucker_obstruction` — universal `MC, B₂ NL ≥ D + r - 1` strictly past Boyar–Find `D + r - 2`.
- `mc_ge_add_sub_one_of_crossDet3_obstruction` & `b2_nl_ge_add_sub_one_of_crossDet3_obstruction` — universal `MC, B₂ NL ≥ (N - 2) + r - 1` via `3 × 3` cross-minors.
- `beyondSharpTarget_mc_ge_add_sub_one` — infinite sharp separation family (`∀ D ≥ 2, r ≥ 2`): degree `≤ D` (hard-capping Boyar–Find at `D + r - 2`), yet `MC, B₂ NL ≥ D + r - 1`.
- `modMul_253_mc_ge_21_on_valid` & `modMul_253_b2_nl_ge_21_on_valid` — literal `(x * y) mod 253` on valid pairs `0 ≤ x, y < 253`: **`MC, B₂ NL ≥ 21`** (strictly past Boyar–Find `14 + 8 - 2 = 20`).
- `modMul_509_mc_ge_24_on_valid` & `modMul_509_b2_nl_ge_24_on_valid` — literal `(x * y) mod 509` on valid pairs `0 ≤ x, y < 509`: **`MC, B₂ NL ≥ 24`** (strictly past Boyar–Find `16 + 9 - 2 = 23`).

#### A2. New Literal `NIST P-521` Modular Multiplication Record `≥ 1,053` (`P521Record1053.lean`, `P521Cert15A/B.lean`)
- `p521_k15_faces_full_span` — full `521`-bit `𝔽₂` span from `521` cyclic bit-rotations of the single certified `534`-dim quarter-face (`k = 15, x < 2^{519}, y < 2^{15}`, odd weight `263`, certified circulant inverse).
- `p521_modMul_mc_ge_1053_on_valid`, `p521_modMul_mc_ge_1053`, `p521_modMul_b2_nl_ge_1053_on_valid`, `p521_modMul_b2_nl_ge_1053` — **`MC, B₂ NL ≥ 1,053`** on promised canonical valid pairs `0 ≤ x, y < 2^{521} - 1` (surpassing Track 28's `1,052`).

#### A3. New Literal Bitcoin `secp256k1` Modular Multiplication Record `≥ 518` (`SecpRecord518.lean`, `SecpCert12A/B.lean`)
- `secp256k1_k12_faces_full_span` — full `256`-bit `𝔽₂` span from `256` certified `≥ 264`-dim coordinate faces (`252` at `w = 255` + `4` at `w = 254`, `6,144` strips verified in pure kernel `rfl`, full `256 × 256` `𝔽₂` left inverse).
- `secp256k1_modMul_mc_ge_518_on_valid`, `secp256k1_modMul_mc_ge_518`, `secp256k1_modMul_b2_nl_ge_518_on_valid`, `secp256k1_modMul_b2_nl_ge_518` — **`MC, B₂ NL ≥ 518`** on promised canonical valid pairs `0 ≤ x, y < 2^{256} - 2^{32} - 977` (surpassing Track 28's `515` by `+3`).

---

### Front B — Unconditional Unary Bitcoin `secp256k1` & `NIST P-521` `MC`, `B₂`, & `MAJ ∘ XOR` Floors (`UnaryFieldMC.lean`)

#### B0. Analytic & Algebraic Core
- `mc_ge_d_of_indep_mod_aff` — linear-algebraic `MC ≥ d` floor from affine-independence of `d`-output maps.
- `norm_sum_stdAddChar_quadratic_eq_sqrt` — exact quadratic Gauss sum modulus `‖∑_{x ∈ 𝔽_p} e((a x² + b x)/p)‖ = √p` for every odd prime `p` and `a ≠ 0`.
- `quad_walsh_twist_le`, `quad_preimage_walsh_twist_le`, `elliptic_aff_walsh_twist_le` — universal Walsh-twisted exponential-sum bounds via tightened 2-term Lyapunov Riesz–Weil (`λ₂ = 1323/1000`, `Cw₂ = 263/200`) + exact Gauss sums + Track 18 sharp elliptic Weil bounds.
- `paired_sine_minorant`, `paired_sine_master_mc_and_maj` — universal twin-invariant paired-sine minorant powering both `QR_p` square roots and forward elliptic decompression.
- `secp_bit255_band_sin_le` — pointwise tiny-band bound `|sin(2π y / Secp256k1.p)| ≤ 2^{-220}` bridging half-threshold `p < 2y` to literal `bit_255` on Bitcoin `secp256k1`.

#### B1. Unary Modular Squaring `x ↦ x² mod p` — Single-Bit LSB (`bit 0`) & Literal MSB (`bit 255` / `bit 520`)
- `secp256k1_quad_lsb_floors` & `secp256k1_quad_msb_floors`: **`MC, B₂ NL ≥ 22`**, **`MAJ ∘ XOR ≥ 3,900,000`**.
- `p521_quad_lsb_floors` & `p521_quad_msb_floors`: **`MC, B₂ NL ≥ 47`**, **`MAJ ∘ XOR ≥ 180,000,000,000,000`**.

#### B2. Unary Modular Squaring `x ↦ x² mod p` — Multi-Output Low Bits & Canonical Full-Width `0 ≤ x < p`
- `secp256k1_quad_low32_and_full_mc_ge_32`: **`MC, B₂ NL ≥ 32`** (both `32` low bits on `Fin 255 → Bool` and canonical full-width `256 → 256` on all `0 ≤ x < Secp256k1.p`).
- `secp256k1_quad_low27_track25_sharing_ge_30`: **`MC, B₂ NL ≥ 30`** on `d = 27` low bits via Track 25 bias-sharing (`m_bias = 3`, strictly exceeding output rank `27`).
- `p521_quad_low95_and_full_mc_ge_95`: **`MC, B₂ NL ≥ 95`** (both `95` low bits on `Fin 520 → Bool` and canonical full-width `521 → 521` on all `0 ≤ x < p521_p`).
- `p521_quad_low88_track25_sharing_ge_91`: **`MC, B₂ NL ≥ 91`** on `d = 88` low bits via Track 25 bias-sharing (`m_bias = 3`, strictly exceeding output rank `88`).

#### B3. Unary `QR_p` Modular Square Root (`y ↦ bit_{255/520}(even-√y)` & `y ↦ LSB(small-√y)`)
- `secp256k1_qr_sqrt_floors`: **`MC, B₂ NL ≥ 21`**, **`MAJ ∘ XOR ≥ 1,900,000`** (for both targets on nonzero quadratic residues `y < 2^{255}`).
- `p521_qr_sqrt_floors`: **`MC, B₂ NL ≥ 46`**, **`MAJ ∘ XOR ≥ 90,000,000,000,000`** (for both targets on nonzero quadratic residues `y < 2^{520}`).

#### B4. Literal Forward Bitcoin BIP-340 `lift_x` (`y² = x³ + 7`) & `NIST P-521` Point Decompression (`y² = x³ - 3x + b₅₂₁`)
- `secp256k1_forward_lift_x_floors`: **`MC, B₂ NL ≥ 19`**, **`MAJ ∘ XOR ≥ 480,000`** (for both `bit_255(y_even(x))` and `LSB(y_small(x))` on valid `x < 2^{255}`).
- `p521_forward_decompress_floors`: **`MC, B₂ NL ≥ 44`**, **`MAJ ∘ XOR ≥ 22,000,000,000,000`** (for both `bit_520(y_even(x))` and `LSB(y_small(x))` on valid `x < 2^{520}`).

---

## 3. Scope Boundaries & Citations

- **Domain & model scope:** Every arbitrary-depth `MC` bound applies to all unrestricted straight-line AND/XOR/1 (`MCCircuit`) circuits, and every `B₂` bound applies to all unrestricted 16-gate binary Boolean (`B2Circuit`) circuits counting nonlinear binary gates. Modular multiplication records (`1,053` on `NIST P-521`, `518` on `secp256k1`, `21` on `p = 253`, `24` on `p = 509`) hold on the promised canonical valid pair domain `0 ≤ x, y < p` (and hence automatically on the full bitcube). Full-width unary squaring bounds (`≥ 32` on `secp256k1`, `≥ 95` on `NIST P-521`) hold on the promised canonical input domain `0 ≤ x < p`. Single-bit unary squaring, `QR_p` square root, and forward elliptic decompression bounds hold on the stated `< 2^{255}` / `< 2^{520}` domains (with `MAJ ∘ XOR` meaning `ComputedByMajOfPolyDeg 1 s`, i.e., depth-2 unweighted majority of `s` affine parity gates).
- **Non-claims:** All circuit lower bounds proved here are explicit linear/constant-factor arbitrary-depth floors (not super-linear `ω(n)` unrestricted circuit lower bounds), paired with explicit super-polynomial/exponential depth-2 `MAJ ∘ XOR` thresholds.
- **Citations & Attribution:**
  - J. Boyar & M. G. Find (2018), *The multiplicative complexity of vector valued Boolean functions*, Theoretical Computer Science 720:36–46, §3.1 Theorem 5 (DOI `10.1016/j.tcs.2018.02.023`) for the `D + r - 2` degree-filtration bound.
  - É. Fouvry & C. Mauduit (1996) / Weil–Bombieri exponential sum framework, formalized unconditionally via `RhoFloor.Frontier.Track18` (`P521UnconditionalWeil`) and `RhoFloor.WeilCharSumEngine`.
  - Upstream workspace foundations: `Track25` (`sharing_mcCircuit_ge_d_add_m`), `Track28` (prior `1,052`/`515` degree-filtration baseline and strip reciprocity), `Track33Core`, and `Track34` (2-term Lyapunov Riesz–Weil engine).
