# Track 28 Lean 4 Formalization Status (`ModMulMC`: NIST `P-521 ≥ 1,052` & Bitcoin `secp256k1 ≥ 515`)

## Executive Summary

Track 28 delivers a **100% pure-Mathlib4 Lean 4.36 kernel formalization** (`0` pre-existing `RhoFloor.*` imports, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`, `0 unsafe`/`implemented_by`/`extern`, `0 maxHeartbeats` overrides; every single one of all **842** public theorems and lemmas across all three modules depends strictly on `⊆ [propext, Classical.choice, Quot.sound]`) of unrestricted arbitrary-depth Boolean circuit multiplicative complexity (`MCCircuit`, AND/XOR/1 with arbitrary fan-out and affine constants) and full 16-gate `B₂` nonlinear gate lower bounds (`B2Circuit`) for **literal cryptographic modular multiplication** on promised canonical valid operand pairs `0 ≤ x, y < p`:

1. **Flagship Target 1 — Literal NIST `P-521` Modular Multiplication (`p = 2^521 - 1`):**
   - `p521_modMul_mc_ge_1052_on_valid`: **`MC ≥ 1,052`** (`D = 533, r = 521 ⇒ 533 + 521 - 2 = 1,052`) on canonical valid pairs `0 ≤ x, y < 2^521 - 1`.
   - `p521_modMul_b2_nl_ge_1052_on_valid`: **`B₂ NL ≥ 1,052`** on canonical valid pairs.
   - Total-domain corollaries: `p521_modMul_mc_ge_1052`, `p521_modMul_b2_nl_ge_1052`.
2. **Flagship Target 2 — Literal Bitcoin `secp256k1` Modular Multiplication (`p = 2^256 - 2^32 - 977`):**
   - `secp256k1_modMul_mc_ge_515_on_valid`: **`MC ≥ 515`** (`D = 261, r = 256 ⇒ 261 + 256 - 2 = 515`) on canonical valid pairs `0 ≤ x, y < secp256k1P`.
   - `secp256k1_modMul_b2_nl_ge_515_on_valid`: **`B₂ NL ≥ 515`** on canonical valid pairs.
   - Total-domain corollaries: `secp256k1_modMul_mc_ge_515`, `secp256k1_modMul_b2_nl_ge_515`.
3. **Self-Contained Circuit Degree Filtration & Exact Sharpness:**
   - `mc_ge_of_face_rowSpan_finrank`, `mc_ge_add_sub_two_of_face_rank`, `mc_ge_of_face_full_span`, `b2_nl_ge_of_face_full_span`.
   - `sharpness_degree_filtration_exact`: exact `MC = D + r - 2` achieved for all `D ≥ 2, r ≥ 1` by `sharpTarget D r`.
4. **Unified Master Capstone:**
   - `track28_modmul_mc_master`: bundles all four flagship lower bounds and exact sharpness in one theorem.

---

## Attribution & Mathematical Lineage

- **High-degree modular multiplication faces & arithmetic reductions:** Credited to **Track 3 (`cave-math/geometry/product`, commit `1baba66`)**, which discovered the `533`/`534`-dim Mersenne faces for NIST `P-521` (`≥ 1,052`), the `261`-dim `w ∈ {255, 254}` faces for Bitcoin `secp256k1` (`≥ 515`), Mersenne cyclic bit-rotation, strip-partition / threshold-crossing reciprocity, and the `±`-pairing coprimality shortcut.
- **Repeated-degree quotient-rank lower bound (`MC ≥ D + r - 2`):** Precedent in **Boyar & Find (2018)**, *"Multiplicative Complexity of Vector Valued Boolean Functions"*, Theoretical Computer Science 720:36–46, §3.1 Theorem 5.
- **Compact rank witnesses:** Refereed 243-rotation `1 + X` witness for `P-521` and `256 × 256` left-inverse witness for `secp256k1` (`modmul_1baba66_ranks.json`), both independently certified from first principles inside the Lean 4.36 kernel.
- **Kernel-fast zero-parity `D`-vector recurrence:** Track 28 derived and formally proved the zero-parity, single-`D`-loop reciprocal reduction (`evalOddD`, `p521OddU`, `secpStripFast`) so that all `8,192` odd `P-521` `u`'s and all `1,280` `secp256k1` strip evaluations reduce inside the pure Lean 4.36 kernel via `rfl` without `native_decide` or `maxHeartbeats` overrides, with flat memory usage (`set_option Elab.async false` on `P521Cert.lean`).

---

## Module Architecture

| File | Lines | Public Thms/Lemmas | Role | Imports |
|---|---:|---:|---|---|
| `RhoFloor/Frontier/Track28/P521Cert.lean` | 1,128 | 706 | Pure Core Lean 4 kernel certificate for NIST `P-521` (`r₀` across all `8,192` odd `u < 2^14`, half-face bit `0`, 243-rot `1 + X` witness, 31-candidate small-factor check) | Core Lean 4 only (`0` Mathlib, `0` `RhoFloor.*`) |
| `RhoFloor/Frontier/Track28/SecpCert.lean` | 413 | 32 | Pure Core Lean 4 kernel certificate for Bitcoin `secp256k1` (`1,024` `w=255` + `256` `w=254` strips, `256` face rows, `256 × 256` `𝔽₂` left inverse) | Core Lean 4 only (`0` Mathlib, `0` `RhoFloor.*`) |
| `RhoFloor/Frontier/Track28.lean` | 7,796 | 104 | Sections 1–5: circuit models, degree filtration, sharpness, soundness of `fsRaw` / strips / reciprocity / `D`-loop / `p521OddU` / `secpStripFast`, coprimality, `±`-pairing, full rank spans, flagship theorems & master capstone | Pure Mathlib4 + own `Track28.P521Cert` & `Track28.SecpCert` (`0` pre-existing `RhoFloor.*`) |
| **Total** | **9,337** | **842** | | |

---

## Key Public Theorem Inventory (`RhoFloor.Frontier.Track28`)

### Section 1 — Self-Contained Unrestricted Boolean Circuit Models, Degree Filtration & Sharpness
- `b2Circuit_to_mcCircuit_mcSize`, `b2Circuit_to_mcCircuit_eval`, `b2Circuit_to_mcCircuit_computesOn`, `b2Circuit_to_mcCircuit_computes`
- `mcProgram_wire_mem_polyLe`, `mcProgram_gate_mem_polyLe` (Boyar–Find / Schnorr ANF degree bound `deg(gate_i) ≤ i + 1`)
- `faceSum_monom_eq_zero`, `faceSum_eq_zero_of_mem_polyLe` (subcube face-functional annihilation)
- `mc_ge_of_face_rowSpan_finrank`, `mc_ge_add_sub_two_of_face_rank`, `mc_ge_of_face_full_span`, `b2_nl_ge_of_face_full_span` (`MC ≥ D + r - 2` on promise domains `P`)
- `sharpness_degree_filtration_exact` (`∃ C, C.Computes (sharpTarget D r) ∧ C.mcSize = D + r - 2` and matching lower bound `∀ C, C.Computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize`)

### Section 2 — Shared Binary Arithmetic & Soundness of Euclidean / Strip / `D`-Loop Reductions
- `fsRaw_sound`, `bit0_mod_odd_sum`, `strip_partition_sum`, `threshold_reciprocity`, `quot_split`, `quot_split_odd_mod2`
- `rotMod_lt`, `bitZ2_rotMod`, `buildA_spec`, `prefXorLoop_spec`, `prefXor10_spec`, `suffXorLoop_spec`, `suffXorNo0_buildA_spec`, `oddMaskRev_spec`, `evalOddDLoop_spec`, `evalOddD_sound`

### Section 3 — Flagship Target 1: Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`)
- `p521Mod_eq`, `p521Mod_pos`, `p521Mod_odd`, `p521Mod_lt`, `rotL521_lt`, `bitZ2_rotL521`, `rotL521_eq_mul_two_pow_mod`, `bitZ2_mul_two_pow_mod_p521`
- `p521OddU_sound`: exact bit-for-bit soundness of `P521Cert.p521OddU u` for every odd `u < 16,384`
- `p521_quarter_faceRow_eq`: exact 521-bit face-parity row `r₀ = P521Cert.p521QuarterVal` (Hamming weight `274`) on `x < 2^519, y < 2^14` (`D = 533`)
- `p521_coprime_of_lt_32768`: `Nat.Coprime y (2^521 - 1)` for all `1 ≤ y < 32,768` (via `orderOf` / Mersenne prime divisor criterion `q ≡ 1 (mod 1042)` + 31-candidate kernel check)
- `mersenne_half_all_bits_eq` & `p521_half_faceRow_eq_ones`: exact all-ones row `2^521 - 1` on `x < 2^520, 2^14 ≤ y < 2^15` (`D = 534`) via `±`-pairing + bit-0 kernel certificate
- `p521_faces_full_span`: 521 circulant rotations (243-rotation `1 + X` witness spanning the 520-dim even subspace) + all-ones half-face row span all of `Fin 521 → ZMod 2` (`r = 521`)
- `p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_mc_ge_1052`, `p521_modMul_b2_nl_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052`

### Section 4 — Flagship Target 2: Literal Bitcoin `secp256k1` Modular Multiplication (`MC ≥ 515`)
- `secp256k1P_eq`, `secp256k1P_pos`, `secp256k1P_odd`, `secp256k1P_lt`, `secp256k1P_gt_half`
- `secpStripFast_sound`: exact bit-for-bit soundness of `SecpCert.secpStripFast y w` for all `w ∈ {254, 255}` and all `y < 1,024`
- `secp256k1_faces_full_span`: `252` `w = 255` faces + `4` `w = 254` faces (all `D ≥ 261`, strictly inside canonical valid pairs `0 ≤ x, y < secp256k1P`) with kernel-verified `256 × 256` `𝔽₂` left inverse (`r = 256`)
- `secp256k1_modMul_mc_ge_515_on_valid`, `secp256k1_modMul_mc_ge_515`, `secp256k1_modMul_b2_nl_ge_515_on_valid`, `secp256k1_modMul_b2_nl_ge_515`

### Section 5 — Unified Master Capstone
- `track28_modmul_mc_master`

---

## Verification & Hygiene Ledger (All Verified Exit 0)

All Lean commands executed under strict single-core/single-thread isolation (`taskset -c 5 env LEAN_NUM_THREADS=1`):

1. **Full Lake Build (`--wfail`):**
   - Command: `taskset -c 5 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track28`
   - Result: **PASS** (`Build completed successfully (6375 jobs).`, `59.5s` incremental / `~6m45s` cold including `P521Cert` `3m18.7s` + `SecpCert` `2m25.6s`, exit 0, zero warnings).
2. **Strict Single-File Checks (`-DwarningAsError=true`):**
   - `taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track28.lean` → **PASS** (`52.9s`, exit 0, zero output).
   - `taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track28/SecpCert.lean` → **PASS** (`2m25.6s`, exit 0, zero output).
   - `RhoFloor/Frontier/Track28/P521Cert.lean` built via `lake build --wfail` → **PASS** (`3m18.7s`, exit 0, zero warnings).
3. **Axiom Audit (`#print axioms` on ALL 842 public theorems & lemmas across all 3 modules):**
   - Total audited: **842** (`104` in `Track28.lean`, `706` in `P521Cert.lean`, `32` in `SecpCert.lean`); **0** non-standard axioms.
   - Breakdown: `[(none)]: 1`, `[propext]: 740`, `[Quot.sound, propext]: 4`, `[Classical.choice, Quot.sound, propext]: 97`.
   - Flagship axioms verified strictly `[propext, Classical.choice, Quot.sound]` for:
     - `p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_mc_ge_1052`, `p521_modMul_b2_nl_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052`
     - `secp256k1_modMul_mc_ge_515_on_valid`, `secp256k1_modMul_mc_ge_515`, `secp256k1_modMul_b2_nl_ge_515_on_valid`, `secp256k1_modMul_b2_nl_ge_515`
     - `sharpness_degree_filtration_exact`, `track28_modmul_mc_master`.
4. **Hygiene & Import Scan (across all 3 Lean files):**
   - `sorry`: **0**
   - `admit`: **0**
   - custom `axiom`: **0**
   - `native_decide`: **0**
   - `unsafe` / `implemented_by` / `extern`: **0**
   - `maxHeartbeats` overrides: **0**
   - pre-existing `RhoFloor.*` imports: **0** (only pure Mathlib4 + own `P521Cert` / `SecpCert`)
   - Note on options: standard `autoImplicit false`, `relaxedAutoImplicit false`, `maxRecDepth 65536` (required by Lean 4.36 term traversal/linters on 521-bit/256-bit `Nat` expressions and `rfl` binary-tree reductions), plus `Elab.async false` in `P521Cert.lean` to keep peak RSS flat `< 500 MB`.
5. **Independent Python Cross-Check:**
   - Command: `python3 -W error -B sketches/frontier_tracks/track28_modmul_mc_secp_p521/verify_track28.py`
   - Result: **PASS** (exit 0, zero warnings; verified small literal controls, `P-521` `r₀` wt=274 / 243-rot / half bit-0 / `≥ 1,052`, and `secp256k1` all 256 faces + `256 × 256` inverse / `≥ 515`).
