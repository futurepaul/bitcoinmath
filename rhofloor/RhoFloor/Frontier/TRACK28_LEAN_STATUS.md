# Track 28 Lean 4 Formalization Status (`ModMulMC`: NIST `P-521 ≥ 1,052` & Bitcoin `secp256k1 ≥ 515`)

## Executive Summary

Track 28 delivers a **100% pure-Mathlib4 Lean 4.36 kernel formalization** (`0` pre-existing `RhoFloor.*` imports, `0 sorry`, `0 admit`, `0` custom `axiom`, `0 native_decide`, `0 unsafe`/`implemented_by`/`extern`, `0 maxHeartbeats` overrides; every single one of all **854** public theorems and lemmas across all three modules depends strictly on `⊆ [propext, Classical.choice, Quot.sound]`, with `0` `Lean.ofReduceBool`) of unrestricted arbitrary-depth Boolean circuit multiplicative complexity (`MCCircuit`, AND/XOR/1 with arbitrary fan-out and affine constants) and full 16-gate `B₂` nonlinear AND-type gate lower bounds (`B2Circuit`) for **literal cryptographic modular multiplication** on promised canonical valid operand pairs `0 ≤ x, y < p`:

1. **Flagship Target 1 — Literal NIST `P-521` Modular Multiplication (`p = 2^521 - 1`):**
   - `p521_modMul_mc_ge_1052_on_valid` ([L5997](Track28.lean#L5997)): **`MC ≥ 1,052`** (`D = 533, r = 521 ⇒ 533 + 521 - 2 = 1,052`) on canonical valid pairs `0 ≤ x, y < 2^521 - 1`.
   - `p521_modMul_b2_nl_ge_1052_on_valid` ([L6014](Track28.lean#L6014)): **`B₂ NL ≥ 1,052`** on canonical valid pairs.
   - Total-domain corollaries: `p521_modMul_mc_ge_1052` ([L6006](Track28.lean#L6006)), `p521_modMul_b2_nl_ge_1052` ([L6021](Track28.lean#L6021)).
2. **Flagship Target 2 — Literal Bitcoin `secp256k1` Modular Multiplication (`p = 2^256 - 2^32 - 977`):**
   - `secp256k1_modMul_mc_ge_515_on_valid` ([L7743](Track28.lean#L7743)): **`MC ≥ 515`** (`D = 261, r = 256 ⇒ 261 + 256 - 2 = 515`) on canonical valid pairs `0 ≤ x, y < secp256k1P`.
   - `secp256k1_modMul_b2_nl_ge_515_on_valid` ([L7757](Track28.lean#L7757)): **`B₂ NL ≥ 515`** on canonical valid pairs.
   - Total-domain corollaries: `secp256k1_modMul_mc_ge_515` ([L7751](Track28.lean#L7751)), `secp256k1_modMul_b2_nl_ge_515` ([L7765](Track28.lean#L7765)).
3. **Self-Contained Circuit Degree Filtration & Exact Sharpness:**
   - `mc_ge_of_face_rowSpan_finrank` ([L869](Track28.lean#L869)), `mc_ge_add_sub_two_of_face_rank` ([L977](Track28.lean#L977)), `mc_ge_of_face_full_span` ([L989](Track28.lean#L989)), `b2_nl_ge_of_face_full_span` ([L1002](Track28.lean#L1002)).
   - `sharpness_degree_filtration_exact` ([L1110](Track28.lean#L1110)): exact `MC = D + r - 2` achieved for all `D ≥ 2, r ≥ 1` by `sharpTarget D r`.
4. **Unified Master Capstone:**
   - `track28_modmul_mc_master` ([L7781](Track28.lean#L7781)): bundles all four flagship lower bounds and exact sharpness in one theorem.

---

## Attribution & Mathematical Lineage

- **High-degree modular multiplication faces & arithmetic reductions:** Credited to **Track 3 (`cave-math/geometry/product`, commit `1baba66`)**, which provided the computational proof and discovered the `533`/`534`-dim Mersenne faces for NIST `P-521` (`≥ 1,052`), the `261`-dim `w ∈ {255, 254}` faces for Bitcoin `secp256k1` (`≥ 515`), Mersenne cyclic bit-rotation, strip-partition / threshold-crossing reciprocity, and the `±`-pairing coprimality shortcut.
- **Repeated-degree quotient-rank lower bound (`MC ≥ D + r - 2`) & ANF degree bound:** Precedent in **Boyar & Find (2018)**, *"Multiplicative Complexity of Vector Valued Boolean Functions"*, Theoretical Computer Science 720:36–46, §3.1 Theorem 5, together with Schnorr's classical ANF prefix-gate degree bound.
- **Compact rank witnesses:** Refereed 243-rotation `1 + X` witness for `P-521` and `256 × 256` left-inverse witness for `secp256k1` (durable archive `cave-math/geometry/product/rank_witnesses.json`, commit `7656288`; working snapshot `modmul_1baba66_ranks.json`), both independently certified from first principles inside the Lean 4.36 kernel.
- **Kernel-fast zero-parity `D`-vector recurrence:** Track 28 derived and formally proved the zero-parity, single-`D`-loop reciprocal reduction (`evalOddD`, `p521OddU`, `secpStripFast`) so that all `8,192` odd `P-521` `u`'s and all `1,280` `secp256k1` strip evaluations reduce inside the pure Lean 4.36 kernel via `rfl` without `native_decide` or `maxHeartbeats` overrides, staying under `< 1 GiB` peak RSS (`P521Cert.lean` peaked at `~711 MiB` under `MemoryMax=8G` with `set_option Elab.async false`).

---

## Module Architecture

| File | Lines | Public Thms/Lemmas | Role | Imports |
|---|---:|---:|---|---|
| [Track28/P521Cert.lean](Track28/P521Cert.lean) | 1,128 | 707 | Pure Core Lean 4 kernel certificate for NIST `P-521` (`r₀` across all `8,192` odd `u < 2^14`, half-face bit `0`, 243-rot `1 + X` witness, 31-candidate small-factor check) | Core Lean 4 only (`0` Mathlib, `0` `RhoFloor.*`) |
| [Track28/SecpCert.lean](Track28/SecpCert.lean) | 413 | 31 | Pure Core Lean 4 kernel certificate for Bitcoin `secp256k1` (`1,024` `w=255` + `256` `w=254` strips, `256` face rows, `256 × 256` `𝔽₂` left inverse) | Core Lean 4 only (`0` Mathlib, `0` `RhoFloor.*`) |
| [Track28.lean](Track28.lean) | 7,795 | 116 | Sections 1–5: circuit models, degree filtration, sharpness, soundness of `fsRaw` / strips / reciprocity / `D`-loop / `p521OddU` / `secpStripFast`, coprimality, `±`-pairing, full rank spans, flagship theorems & master capstone (104 plain + 12 `@[simp]` public lemmas at L66–95, L1378–1386, L1511) | Pure Mathlib4 + own `Track28.P521Cert` & `Track28.SecpCert` (`0` pre-existing `RhoFloor.*`) |
| **Total** | **9,336** | **854** | | |

---

## Selected / Headline Public Theorem Inventory (`RhoFloor.Frontier.Track28`, 59 of 116 Main-Module Declarations)

### Section 1 — Self-Contained Unrestricted Boolean Circuit Models, Degree Filtration & Sharpness
- `b2Circuit_to_mcCircuit_mcSize` ([L477](Track28.lean#L477)), `b2Circuit_to_mcCircuit_eval` ([L481](Track28.lean#L481)), `b2Circuit_to_mcCircuit_computesOn` ([L488](Track28.lean#L488)), `b2Circuit_to_mcCircuit_computes` ([L496](Track28.lean#L496))
- `mcProgram_wire_mem_polyLe` ([L723](Track28.lean#L723)), `mcProgram_gate_mem_polyLe` ([L751](Track28.lean#L751)) (Boyar–Find / Schnorr ANF degree bound `deg(gate_t) ≤ t + 2`)
- `faceSum_monom_eq_zero` ([L805](Track28.lean#L805)), `faceSum_eq_zero_of_mem_polyLe` ([L850](Track28.lean#L850)) (subcube face-functional annihilation)
- `mc_ge_of_face_rowSpan_finrank` ([L869](Track28.lean#L869)), `mc_ge_add_sub_two_of_face_rank` ([L977](Track28.lean#L977)), `mc_ge_of_face_full_span` ([L989](Track28.lean#L989)), `b2_nl_ge_of_face_full_span` ([L1002](Track28.lean#L1002)) (`MC ≥ D + r - 2` on promise domains `P`)
- `sharpness_degree_filtration_exact` ([L1110](Track28.lean#L1110)) (`∃ C, C.mcSize = D + r - 2 ∧ C.computes (sharpTarget D r)` and matching lower bound `∀ C, C.computes (sharpTarget D r) → D + r - 2 ≤ C.mcSize`)

### Section 2 — Shared Binary Arithmetic & Soundness of Euclidean / Strip / `D`-Loop Reductions
- `fsRaw_sound` ([L2070](Track28.lean#L2070)), `bit0_mod_odd_sum` ([L2195](Track28.lean#L2195)), `strip_partition_sum` ([L2246](Track28.lean#L2246)), `threshold_reciprocity` ([L2337](Track28.lean#L2337)), `quot_split` ([L2426](Track28.lean#L2426)), `quot_split_odd_mod2` ([L2443](Track28.lean#L2443))
- `rotMod_lt` ([L2465](Track28.lean#L2465)), `bitZ2_rotMod` ([L2476](Track28.lean#L2476)), `buildA_spec` ([L2495](Track28.lean#L2495)), `prefXorLoop_spec` ([L2598](Track28.lean#L2598)), `prefXor10_spec` ([L2665](Track28.lean#L2665)), `suffXorLoop_spec` ([L2708](Track28.lean#L2708)), `suffXorNo0_buildA_spec` ([L2750](Track28.lean#L2750)), `oddMaskRev_spec` ([L2894](Track28.lean#L2894)), `evalOddDLoop_spec` ([L3004](Track28.lean#L3004)), `evalOddD_sound` ([L3327](Track28.lean#L3327))

### Section 3 — Flagship Target 1: Literal NIST `P-521` Modular Multiplication (`MC ≥ 1,052`)
- `p521Mod_eq` ([L3415](Track28.lean#L3415)), `p521Mod_pos` ([L3419](Track28.lean#L3419)), `p521Mod_odd` ([L3425](Track28.lean#L3425)), `p521Mod_lt` ([L3431](Track28.lean#L3431)), `rotL521_lt` ([L3462](Track28.lean#L3462)), `bitZ2_rotL521` ([L3468](Track28.lean#L3468)), `rotL521_eq_mul_two_pow_mod` ([L3475](Track28.lean#L3475)), `bitZ2_mul_two_pow_mod_p521` ([L3562](Track28.lean#L3562))
- `p521OddU_sound` ([L4455](Track28.lean#L4455)): exact bit-for-bit soundness of `P521Cert.p521OddU u` for every odd `u < 16,384`
- `p521_quarter_faceRow_eq` ([L5160](Track28.lean#L5160)): exact 521-bit face-parity row `r₀ = P521Cert.p521QuarterVal` (Hamming weight `274`) on `x < 2^519, y < 2^14` (`D = 533`)
- `p521_coprime_of_lt_32768` ([L5484](Track28.lean#L5484)): `Nat.Coprime y (2^521 - 1)` for all `1 ≤ y < 32,768` (via `orderOf` / Mersenne prime divisor criterion `q ≡ 1 (mod 1042)` + 31-candidate kernel check)
- `mersenne_half_all_bits_eq` ([L5548](Track28.lean#L5548)) & `p521_half_faceRow_eq_ones` ([L5701](Track28.lean#L5701)): exact all-ones row `2^521 - 1` on `x < 2^520, 2^14 ≤ y < 2^15` (`D = 534`) via `±`-pairing + bit-0 kernel certificate
- `p521_faces_full_span` ([L5807](Track28.lean#L5807)): 521 circulant rotations (243-rotation `1 + X` witness spanning the 520-dim even subspace) + all-ones half-face row span all of `Fin 521 → ZMod 2` (`r = 521`)
- `p521_modMul_mc_ge_1052_on_valid` ([L5997](Track28.lean#L5997)), `p521_modMul_mc_ge_1052` ([L6006](Track28.lean#L6006)), `p521_modMul_b2_nl_ge_1052_on_valid` ([L6014](Track28.lean#L6014)), `p521_modMul_b2_nl_ge_1052` ([L6021](Track28.lean#L6021))

### Section 4 — Flagship Target 2: Literal Bitcoin `secp256k1` Modular Multiplication (`MC ≥ 515`)
- `secp256k1P_eq` ([L6043](Track28.lean#L6043)), `secp256k1P_pos` ([L6046](Track28.lean#L6046)), `secp256k1P_odd` ([L6047](Track28.lean#L6047)), `secp256k1P_lt` ([L6048](Track28.lean#L6048)), `secp256k1P_gt_half` ([L6049](Track28.lean#L6049))
- `secpStripFast_sound` ([L6889](Track28.lean#L6889)): exact bit-for-bit soundness of `SecpCert.secpStripFast y w` for all `w ∈ {254, 255}` and all `y < 1,024`
- `secp256k1_faces_full_span` ([L7697](Track28.lean#L7697)): `252` `w = 255` faces + `4` `w = 254` faces (all `D ≥ 261`, strictly inside canonical valid pairs `0 ≤ x, y < secp256k1P`) with kernel-verified `256 × 256` `𝔽₂` left inverse (`r = 256`)
- `secp256k1_modMul_mc_ge_515_on_valid` ([L7743](Track28.lean#L7743)), `secp256k1_modMul_mc_ge_515` ([L7751](Track28.lean#L7751)), `secp256k1_modMul_b2_nl_ge_515_on_valid` ([L7757](Track28.lean#L7757)), `secp256k1_modMul_b2_nl_ge_515` ([L7765](Track28.lean#L7765))

### Section 5 — Unified Master Capstone
- `track28_modmul_mc_master` ([L7781](Track28.lean#L7781))

---

## Verification & Hygiene Ledger (All Verified Exit 0)

All Lean commands executed under strict single-core/single-thread isolation (`taskset -c 5 env LEAN_NUM_THREADS=1`):

1. **Full Lake Build (`--wfail`):**
   - Command: `taskset -c 5 env LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track28`
   - Result: **PASS** (`Build completed successfully (6375 jobs).`, `59.5s` incremental / `~6m45s` cold including `P521Cert` `3m18.7s` + `SecpCert` `2m25.6s`, exit 0, zero warnings; peak RSS `< 1 GiB`, with `P521Cert.lean` peaking at `~711 MiB` under `MemoryMax=8G`).
2. **Strict Single-File Checks (`-DwarningAsError=true`):**
   - `taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track28.lean` → **PASS** (`52.9s`, exit 0, zero output).
   - `taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track28/SecpCert.lean` → **PASS** (`2m25.6s`, exit 0, zero output).
   - `RhoFloor/Frontier/Track28/P521Cert.lean` built via `lake build --wfail` → **PASS** (`3m18.7s`, exit 0, zero warnings).
3. **Axiom Audit (`#print axioms` on ALL 854 public theorems & lemmas across all 3 modules):**
   - Total audited: **854** (`116` in `Track28.lean`, `707` in `P521Cert.lean`, `31` in `SecpCert.lean`); **0** nonstandard axioms (`0` `Lean.ofReduceBool`).
   - Exact histogram:
     - `[]` (no axioms): **1**
     - `[propext]`: **740**
     - `[propext, Quot.sound]`: **7**
     - `[propext, Classical.choice, Quot.sound]`: **106**
   - Flagship axioms verified strictly `[propext, Classical.choice, Quot.sound]` for:
     - `p521_modMul_mc_ge_1052_on_valid`, `p521_modMul_mc_ge_1052`, `p521_modMul_b2_nl_ge_1052_on_valid`, `p521_modMul_b2_nl_ge_1052`
     - `secp256k1_modMul_mc_ge_515_on_valid`, `secp256k1_modMul_mc_ge_515`, `secp256k1_modMul_b2_nl_ge_515_on_valid`, `secp256k1_modMul_b2_nl_ge_515`
     - `sharpness_degree_filtration_exact`, `track28_modmul_mc_master`.
4. **Hygiene & Import Scan (across all 3 Lean files, comments and code):**
   - `sorry`: **0**
   - `admit`: **0**
   - custom `axiom`: **0**
   - `native_decide` / `Lean.ofReduceBool`: **0**
   - `unsafe` / `implemented_by` / `extern`: **0**
   - `maxHeartbeats` overrides: **0**
   - pre-existing `RhoFloor.*` imports: **0** (only pure Mathlib4 + own `Track28.P521Cert` & `Track28.SecpCert`)
   - **Transparent note on `set_option`:** All three Lean files use standard `autoImplicit false`, `relaxedAutoImplicit false`, and `set_option maxRecDepth 65536` (`Track28.lean:50`, `P521Cert.lean:18`, `SecpCert.lean:16`) so pure-kernel big-`Nat` reduction and Lean 4.36 term traversal/linters succeed without `native_decide`; `P521Cert.lean:19` additionally sets `Elab.async false` to keep peak RSS `< 1 GiB` (`~711 MiB` under `MemoryMax=8G`). Zero `maxHeartbeats` overrides appear anywhere.
5. **Independent Python Cross-Check:**
   - Command: `taskset -c 5 python3 -W error -B sketches/frontier_tracks/track28_modmul_mc_secp_p521/verify_track28.py`
   - Result: **PASS** (exit 0, zero warnings; verified small literal controls, `p521_odd_u_general` with explicit `n >= 4` precondition, exhaustive `MCCircuit` simulation & face-parity check for `sharpTarget(D, r)` with exact `D + r - 2` AND gates, `P-521` `r₀` wt=274 / 243-rot / half bit-0 / `≥ 1,052`, and `secp256k1` all 256 faces + `256 × 256` inverse / `≥ 515`).
