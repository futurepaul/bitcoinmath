# Track 25 Lean 4 Formalization Status — Upgrade B6: Unrestricted `MC(GF(2^n)) ≥ 2n + 1` (`n ≥ 5`)

## Executive Summary

- **Module:** `rhofloor/RhoFloor/Frontier/Track25.lean` (`8,158` lines, pure Mathlib4, zero `RhoFloor.*` imports).
- **Headline Theorems Proved (Unrestricted Arbitrary-Depth Boolean Circuits):**
  - **Abstract Sharing Theorem (`d + m + 1`):** `sharing_program_ge_d_add_m_add_1`, `sharing_mcCircuit_ge_d_add_m_add_1`, `sharing_b2Circuit_nl_ge_d_add_m_add_1` — for ALL `d ≥ 2`, `m ≥ 5`, every unrestricted arbitrary-depth AND/XOR/1 (`MCCircuit`) or full 16-gate `B₂` (`B2Circuit`) circuit computing `d` outputs whose span modulo affine functions has uniform Walsh bias `≤ 2^{-m}` requires at least `d + m + 1` nonlinear gates. **100% analytic — zero finite replay even at `m = 5`.**
  - **Equality-Slack Sharing Theorem (`d + m`):** `sharing_program_ge_d_add_m`, `sharing_mcCircuit_ge_d_add_m`, `sharing_b2Circuit_nl_ge_d_add_m` — for ALL `d ≥ 2`, `m ≥ 3` (removes the old `n ≤ 9` cap from `gf2n-aes-gcm-mc/Challenge.lean`).
  - **Universal Quadratic-Map Sharing Theorem:** `quadMap_mcCircuit_ge_d_add_m` (`m ≥ 3`), `quadMap_mcCircuit_ge_d_add_m_add_1` (`m ≥ 5`) — lifts polar rank `≥ 2m` directly to `MC ≥ d + m` / `d + m + 1` via the exact quadratic Walsh-square identity `isQuad_walsh_sum_sq_eq`.
  - **Unrestricted `GF(2^n)` Multiplication Floors (basis-independent, polynomial-modulus, and `GaloisField 2 n`; both `MCCircuit` and full 16-gate `B2Circuit`):**
    - `MC(GF(2^n)) ≥ 2n` for **ALL `n ≥ 3`** (`mc_fieldMulBool_ge_two_n`, `mc_gf2nMul_ge_two_n`, `mc_gf2nGaloisMul_ge_two_n`, `b2_nl_fieldMulBool_ge_two_n`).
    - `MC(GF(2^n)) ≥ 2n + 1` for **ALL `n ≥ 5`** (`mc_fieldMulBool_ge_two_n_add_1`, `mc_gf2nMul_ge_two_n_add_1`, `mc_gf2nGaloisMul_ge_two_n_add_1`, `b2_nl_fieldMulBool_ge_two_n_add_1`, `b2_nl_gf2nMul_ge_two_n_add_1`, `b2_nl_gf2nGaloisMul_ge_two_n_add_1`).
  - **Concrete Cryptographic Unrestricted Arbitrary-Depth Floors:**
    - `GF(2^5)` (`X^5 + X^2 + 1`): **`MC ≥ 11`** (`mc_gf2_5_ge_11`).
    - **AES `GF(2^8)`** (`X^8 + X^4 + X^3 + X + 1`, plus arbitrary basis): **`MC ≥ 17`** (up from `16`!), **`B₂` nonlinear gates `≥ 17`** (`mc_aes_gf2_8_ge_17`, `b2_nl_aes_gf2_8_ge_17`, `mc_aes_fieldMulBool_ge_17`).
    - **GCM `GF(2^{128})`**: **`MC ≥ 257`** (up from `255`!), **`B₂` nonlinear gates `≥ 257`** (`mc_gcm_gf2_128_ge_257`, `b2_nl_gcm_gf2_128_ge_257`, `mc_gcm_fieldMulBool_ge_257`, `mc_gcm_poly_ge_257`).
    - **NIST B-233 `GF(2^{233})`**: **`MC ≥ 467`** (up from `465`!), **`B₂` nonlinear gates `≥ 467`** (`mc_nist_b233_ge_467`, `b2_nl_nist_b233_ge_467`, `mc_nist_b233_fieldMulBool_ge_467`, `mc_nist_b233_poly_ge_467`).
    - **NIST B-283 `GF(2^{283})`**: **`MC ≥ 567`** (up from `565`!), **`B₂` nonlinear gates `≥ 567`** (`mc_nist_b283_ge_567`, `b2_nl_nist_b283_ge_567`, `mc_nist_b283_fieldMulBool_ge_567`, `mc_nist_b283_poly_ge_567`).
  - **Formal Threshold Sharpness Witnesses:**
    - `sharpness_m2_d2_three_ands`: explicit `3`-AND `MCCircuit 6 2` achieving exact bias `2^{-2}` (`3 = d + m - 1 < d + m`, proving `m ≥ 3` is sharp for `d + m`).
    - `sharpness_m4_d2_six_ands`: explicit `6`-AND `MCCircuit 12 2` achieving exact bias `2^{-4}` (`6 = d + m < d + m + 1`, proving `m ≥ 5` is sharp for `d + m + 1`).

## Verification & Hygiene Audit

| Check | Command / Result | Status |
|---|---|---|
| Clean build (`--wfail`) | `LEAN_NUM_THREADS=1 lake build --wfail RhoFloor.Frontier.Track25` → `Build completed successfully (6371 jobs).` | PASS |
| Strict warning-as-error | `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track25.lean` → exit `0`, zero output | PASS |
| Line count | `8,158` lines (`< 9,000`) | PASS |
| Imports | Pure Mathlib4 only (`0` `RhoFloor.*` imports) | PASS |
| Forbidden tokens (code) | `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `maxHeartbeats` | PASS |
| `#print axioms` audit | All `60/60` public `theorem`s verified strictly `⊆ [propext, Classical.choice, Quot.sound]` | PASS |
| Python computational audit | `python3 -W error -B rhofloor/sketches/frontier_tracks/track25_gf2n_mc_2n_plus_1/verify_track25.py` → exit `0` | PASS |
| Shipped package untouched | `gf2n-aes-gcm-mc/` untouched; Section 1 of `Track25.lean` matches `gf2n-aes-gcm-mc/ChallengeModel.lean` definitions verbatim | PASS |

## Attribution & Audit Tightenings

- **Primary Mathematical Source:** The helper/terminal extraction, modified backward expansion, Key Count formula, single-expression rank-`≤ 3` classification, and simultaneous-flip pairing proof are credited to the unrefereed `cave-math` notes (`stability/rank/README.md` and `stability/sharing/README.md`, read-only audit).
- **Two Tightenings Made During Adversarial Audit & Formalization:**
  1. **Unified handling of helpers appearing after terminal gate 1 (`a < h`):** In `TwoTargetData`, `c₁, uT₁, vT₁` vanish on helper indices `j ≥ a`, and `subTotal1_corr_le` proves via `usedMap_supp_lt` that expression 1's backward expansion touches only pre-terminal helpers `< a` (lying in `V`), while `missMask₁` on `Fin td.h` automatically forces coordinates `j ≥ a` to be `1` (missing). Thus `a ≤ h - 2` already fails `score₁ ≥ 1/2`, and `a = h - 1` falls automatically into `ExprClass.nonExcShort` (`missProb₁ 0 = 0`, deterministic `unitVec ⟨a, _⟩`), with ZERO hidden `a = h` assumption.
  2. **Strengthened `r = 3` short-support impossibility (`r3_short_not_two_singletons`):** Proved directly in Lean (and verified across all 84 `r = 3` short survivors at `h = 4` and all 336 at `h = 5`) that `|I| = 2` is impossible for `r = 3` with `0` reachable and no long mask; hence every `r = 3` short expression has `|I| = 3` and support size `≤ 3`.
  3. **Zero finite replay needed even at `m = 5`:** Unlike the auxiliary `replay.py` finite check in `cave-math/stability/sharing`, our formalization proves `m ≥ 5` (`td_helpers_ge_m_add_1`) 100% analytically across all 9 `(ExprClass 1, ExprClass 2)` combinations!

## Complete Public Theorem Index (60 Theorems)

All 60 public theorems below were checked via `LEAN_NUM_THREADS=1 lake env lean --stdin` (`#print axioms`) and depend strictly on `[propext, Classical.choice, Quot.sound]`:

### Section 1: Exact `ChallengeModel` Definitions, `B₂ → MC` Reduction & Pure-`ℕ` Irreducibility
- `L317`: `gf2nMul_eq_fieldMulBool`
- `L671`: `b2Circuit_to_mcCircuit_mcSize`
- `L675`: `b2Circuit_to_mcCircuit_computes`
- `L919`: `irreducible_bitToPoly_of_check`
- `L1030`: `polyGF32_irreducible` (`Irreducible polyGF32 ∧ polyGF32.natDegree = 5`)
- `L1034`: `polyAES_irreducible` (`Irreducible polyAES ∧ polyAES.natDegree = 8`)

### Section 2: Helper/Terminal Gate Scan & `MCCircuit → ProductProgram`
- `L1595`: `helper_terminal_extract`
- `L1800`: `mcCircuit_to_productProgram`

### Section 3: Master Modified Backward Expansion & Pair-Flip Identities
- `L2403`: `master_backward_expansion`
- `L2647`: `terminal_modified_expansion`
- `L2712`: `pair_modified_expansion`

### Section 4: Key Count Formula, Rank-`≤ 3` Budget & Single-Expression Classification
- `L2957`: `missMask_eq_iff`
- `L3041`: `missProb_eq`
- `L3691`: `rank_le_three_of_score`
- `L4263`: `single_expr_classify`

### Section 5: Two-Expression Pairing, Simultaneous-Flip Contradiction & Abstract Sharing Theorems
- `L7009`: `sharing_program_ge_d_add_m_sub_1` (`d + m - 1 ≤ G`, `d ≥ 2`)
- `L7022`: `sharing_program_ge_d_add_m` (`d + m ≤ G`, `d ≥ 2, m ≥ 3`)
- `L7036`: `sharing_program_ge_d_add_m_add_1` (`d + m + 1 ≤ G`, `d ≥ 2, m ≥ 5`)
- `L7049`: `sharing_mcCircuit_ge_d_add_m` (`d + m ≤ C.mcSize`, `d ≥ 2, m ≥ 3`)
- `L7064`: `sharing_mcCircuit_ge_d_add_m_add_1` (`d + m + 1 ≤ C.mcSize`, `d ≥ 2, m ≥ 5`)
- `L7079`: `sharing_b2Circuit_nl_ge_d_add_m` (`d + m ≤ C.nonlinearGateCount`, `d ≥ 2, m ≥ 3`)
- `L7091`: `sharing_b2Circuit_nl_ge_d_add_m_add_1` (`d + m + 1 ≤ C.nonlinearGateCount`, `d ≥ 2, m ≥ 5`)

### Section 6: Quadratic Polar-Rank Walsh-Bias Bridge & `GF(2^n)` Bent Equality
- `L7129`: `isQuad_walsh_sum_sq_eq`
- `L7175`: `isQuad_walsh_sum_sq_le`
- `L7189`: `isQuad_bias_le_of_quadRank`
- `L7279`: `quadMap_mcCircuit_ge_d_add_m`
- `L7325`: `quadMap_mcCircuit_ge_d_add_m_add_1`
- `L7371`: `fieldMulQuad_ker_eq_bot`
- `L7398`: `fieldMulQuad_quadRank_eq_two_n`
- `L7410`: `fieldMulQuad_walsh_exact`

### Section 7: Unrestricted `GF(2^n)` Multiplication Floors, Crypto Benchmarks & Sharpness Witnesses
- `L7492`: `fieldMulBool_walsh_exact`
- `L7573`: `mc_fieldMulBool_ge_two_n_sub_1` (`2n - 1`, `n ≥ 2`)
- `L7588`: `mc_fieldMulBool_ge_two_n` (`2n`, ALL `n ≥ 3`)
- `L7598`: `mc_fieldMulBool_ge_two_n_add_1` (`2n + 1`, ALL `n ≥ 5`)
- `L7607`: `mc_gf2nMul_ge_two_n` (`2n`, ALL `n ≥ 3`)
- `L7617`: `mc_gf2nMul_ge_two_n_add_1` (`2n + 1`, ALL `n ≥ 5`)
- `L7627`: `mc_gf2nGaloisMul_ge_two_n` (`2n`, ALL `n ≥ 3`)
- `L7633`: `mc_gf2nGaloisMul_ge_two_n_add_1` (`2n + 1`, ALL `n ≥ 5`)
- `L7639`: `b2_nl_fieldMulBool_ge_two_n` (`2n`, ALL `n ≥ 3`)
- `L7647`: `b2_nl_fieldMulBool_ge_two_n_add_1` (`2n + 1`, ALL `n ≥ 5`)
- `L7655`: `b2_nl_gf2nMul_ge_two_n_add_1` (`2n + 1`, ALL `n ≥ 5`)
- `L7663`: `b2_nl_gf2nGaloisMul_ge_two_n_add_1` (`2n + 1`, ALL `n ≥ 5`)
- `L7672`: `mc_gf2_5_ge_11` (`GF(2^5) ≥ 11`)
- `L7677`: `mc_aes_gf2_8_ge_17` (**AES `GF(2^8) ≥ 17`**)
- `L7682`: `b2_nl_aes_gf2_8_ge_17` (**AES `B₂ ≥ 17`**)
- `L7687`: `mc_aes_fieldMulBool_ge_17` (**AES basis-independent `≥ 17`**)
- `L7694`: `mc_gcm_gf2_128_ge_257` (**GCM `GF(2^{128}) ≥ 257`**)
- `L7700`: `b2_nl_gcm_gf2_128_ge_257` (**GCM `B₂ ≥ 257`**)
- `L7706`: `mc_gcm_fieldMulBool_ge_257` (**GCM basis-independent `≥ 257`**)
- `L7713`: `mc_gcm_poly_ge_257` (**GCM arbitrary irred deg-128 modulus `≥ 257`**)
- `L7720`: `mc_nist_b233_ge_467` (**NIST B-233 `≥ 467`**)
- `L7726`: `b2_nl_nist_b233_ge_467` (**NIST B-233 `B₂ ≥ 467`**)
- `L7732`: `mc_nist_b233_fieldMulBool_ge_467` (**NIST B-233 basis-independent `≥ 467`**)
- `L7739`: `mc_nist_b233_poly_ge_467` (**NIST B-233 arbitrary irred deg-233 modulus `≥ 467`**)
- `L7746`: `mc_nist_b283_ge_567` (**NIST B-283 `≥ 567`**)
- `L7752`: `b2_nl_nist_b283_ge_567` (**NIST B-283 `B₂ ≥ 567`**)
- `L7758`: `mc_nist_b283_fieldMulBool_ge_567` (**NIST B-283 basis-independent `≥ 567`**)
- `L7765`: `mc_nist_b283_poly_ge_567` (**NIST B-283 arbitrary irred deg-283 modulus `≥ 567`**)
- `L7943`: `sharpness_m2_d2_three_ands` (`m = 2, d = 2` hits `3 = d + m - 1`)
- `L8037`: `sharpness_m4_d2_six_ands` (`m = 4, d = 2` hits `6 = d + m`)
