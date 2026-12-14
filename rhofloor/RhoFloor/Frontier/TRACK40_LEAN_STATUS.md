# Track 40 Lean 4 Formalization Status

## Summary
All Track 40 theorems are **100% unconditionally proved inside the pure Lean 4 kernel** across three cleanly split modules (each strictly `< 6,000` lines), with:
- **ZERO** `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxRecDepth`, `maxHeartbeats`, or `linter.` overrides (verified case-insensitively across all `12,466` lines, including comments).
- **Exit 0, ZERO warnings** under `lake env lean -DwarningAsError=true` on all three modules (`Track40Core.lean`, `Track40DivAlg.lean`, `Track40.lean`) and clean `lake build RhoFloor.Frontier.Track40`.
- **`392 / 392` public declarations** programmatically audited via `#print axioms`: 100% depend strictly on a subset of the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
- **Independent pure-Python verifier** `rhofloor/sketches/frontier_tracks/track40_exact_mc_truncmul5_and_det3/verify_track40.py` passing all 7 non-vacuous checks (including exhaustive `0 / 16,384` `Type I × Type I` three-plane kill) under `taskset -c 6 python3 -W error -B` (exit `0`, zero warnings).

## Module Line Counts
| Module | Path | Lines | Limit (`< 6,000`) | Public Declarations Audited |
|---|---|---:|---:|---:|
| `RhoFloor.Frontier.Track40Core` | `rhofloor/RhoFloor/Frontier/Track40Core.lean` | `5,335` | PASS | `208` |
| `RhoFloor.Frontier.Track40DivAlg` | `rhofloor/RhoFloor/Frontier/Track40DivAlg.lean` | `4,927` | PASS | `115` |
| `RhoFloor.Frontier.Track40` | `rhofloor/RhoFloor/Frontier/Track40.lean` | `2,204` | PASS | `69` |
| **Total** | | **`12,466`** | **PASS** | **`392`** |

## Exact Headline Theorem Anchors

### `rhofloor/RhoFloor/Frontier/Track40Core.lean`
- `[L598]` `RhoFloor.Frontier.Track40Core.biasSum_sq_eq_sum_ker` — General Weyl-squaring identity for quadratic Boolean functions.
- `[L678]` `RhoFloor.Frontier.Track40Core.biasSum_sq_eq_of_full_quadRank` — Full polar rank `n` implies `(biasSum f)^2 = 2^n`.
- `[L943]` `RhoFloor.Frontier.Track40Core.b2Circuit_to_mcCircuit` — Exact nonlinear-gate-preserving translation from full 16-gate `B₂` circuits (`B2Circuit.nlCount`) to `MCCircuit.mcSize`.
- `[L1067]` `RhoFloor.Frontier.Track40Core.mcCircuit_to_b2Circuit` — Exact nonlinear-gate-preserving compilation (for `0 < n`) from `MCCircuit` to full 16-gate `B2Circuit` with `C'.nlCount = C.mcSize`.
- `[L1264]` `RhoFloor.Frontier.Track40Core.hasDepth1QMC_iff_polarMat_span` — Depth-1 `qMC` equivalence with rank-`≤ 2` wedge span of polar matrices.
- `[L1345]` `RhoFloor.Frontier.Track40Core.deg2_product_polar_rank_le_2` — Degree-`≤ 2` product closure: if `A, B, A * B` are quadratic, then `quadRank (A * B + a • A + b • B) ≤ 2` for some `a, b ∈ 𝔽₂`.
- `[L1372]` `RhoFloor.Frontier.Track40Core.nested_depth2_polar_rank_le_2` — Nested depth-2 polar collapse law (with linear correction terms `c₁•P₁ + c₂•Q₁ + c₃•P₂ + c₄•Q₂`).
- `[L1432]` `RhoFloor.Frontier.Track40Core.nested_depth2_all_variants` — All nested depth-2 Fourier-collapse variants.
- `[L1515]` `RhoFloor.Frontier.Track40Core.strict_bias_colliding_rank_le_2` — Strict-bias colliding-gate rank collapse.
- `[L2666]` `RhoFloor.Frontier.Track40Core.h4_m4_non_surviving_noTriangle` — Pure-kernel proof that 134 / 150 canonical `h = 4` helper topologies have zero `(t1, t2)`-triangles.
- `[L2684]` `RhoFloor.Frontier.Track40Core.h4_m4_dim2_allTriCosetsDepth1` — Pure-kernel proof that all 4 surviving dim-2 helper topologies force zero helper-input masks (`uT = vT = 0`) and pinned helper-output masks `cT` on every triangle-participating terminal.
- `[L3730]` `RhoFloor.Frontier.Track40Core.bent8_mc_ge_d_add_4` — Unrestricted arbitrary-depth lower bound `d + 4 ≤ C.mcSize` for any bent quadratic map `F : Fin d → BFun 8` (`d ≥ 3`).
- `[L5291]` `RhoFloor.Frontier.Track40Core.bent8_slack4_rigidity` — Slack-4 rigidity: any unrestricted `MCCircuit` of size `≤ d + 4` computing a bent map `F : Fin d → BFun 8` (`d ≥ 3`) collapses to `HasDepth1QMC F (d + 4)`.
- `[L5327]` `RhoFloor.Frontier.Track40Core.bent8_slack4_b2_rigidity` — Full 16-gate `B₂` slack-4 rigidity (`C.nlCount ≤ d + 4 → HasDepth1QMC F (d + 4)`).

### `rhofloor/RhoFloor/Frontier/Track40DivAlg.lean`
- `[L777]` `RhoFloor.Frontier.Track40DivAlg.code_8_4_4_equiv_H8` — Every `[8, 4, 4]` binary linear code is permutation-equivalent to the extended Hamming code `H₈`.
- `[L1062]` `RhoFloor.Frontier.Track40DivAlg.orth_H8_affine` — Orthogonality to `H₈` characterizes affine maps `𝔽₂³ → ZMod 2`.
- `[L1344]` `RhoFloor.Frontier.Track40DivAlg.klein_quadric_dichotomy` — Pure-algebraic **2-way** classification of nonzero affine wedge families `Vec 3 → {pf₄ = 0}`: either a 4-point affine 2-plane with a common nonzero kernel vector `w₀` (Type II), or an injective full-rank Type I family `x ↦ wedgeMat u* (w x)` with unique zero `zA` (identically zero families are handled separately via `rank1_H8_contradiction` inside `qmc_divAlg4_ge_9`).
- `[L2029]` `RhoFloor.Frontier.Track40DivAlg.rank1_H8_contradiction` — Elimination of rank-`≤ 1` cross-block families (including identically zero diagonal families) against `IsDivAlg4`.
- `[L2690]` `RhoFloor.Frontier.Track40DivAlg.type1_plane_lemma_std` — Analytic Type I plane lemma giving the determinant and parity constraints on full-rank 4-point `type1Block` sums.
- `[L3706]` `RhoFloor.Frontier.Track40DivAlg.type1_type1_H8_contradiction` — Analytic Type I × Type I contradiction on `H₈` (including the analytic three-plane kill over the 16,384-assignment distinct-zero parameter space).
- `[L4094]` `RhoFloor.Frontier.Track40DivAlg.qmc_divAlg4_ge_9` — No 4D binary division algebra has `HasDepth1QMC (bilinMap M) 8`.
- `[L4318]` `RhoFloor.Frontier.Track40DivAlg.mc_divAlg4_ge_9` — **Universal unrestricted lower bound `9 ≤ C.mcSize`** for EVERY 4D binary division algebra (`IsDivAlg4 M`).
- `[L4326]` `RhoFloor.Frontier.Track40DivAlg.b2_nl_divAlg4_ge_9` — **Universal full-`B₂` lower bound `9 ≤ C.nlCount`** for EVERY 4D binary division algebra.
- `[L4367]` `RhoFloor.Frontier.Track40DivAlg.isIrred4_isDivAlg4` — Every irreducible quartic modulus over `𝔽₂` satisfies `IsDivAlg4`.
- `[L4387]` `RhoFloor.Frontier.Track40DivAlg.mc_gf16_poly_ge_9` — Unrestricted `9 ≤ C.mcSize` for `GF(16)` under any irreducible quartic modulus.
- `[L4391]` `RhoFloor.Frontier.Track40DivAlg.b2_nl_gf16_poly_ge_9` — Full-`B₂` `9 ≤ C.nlCount` for `GF(16)` under any irreducible quartic modulus.
- `[L4395]` `RhoFloor.Frontier.Track40DivAlg.not_qmc_gf16_poly_8` — `¬ HasDepth1QMC (polyMul4 p) 8`.
- `[L4402]` `RhoFloor.Frontier.Track40DivAlg.mc_gf16_poly_le_9` — Explicit 9-AND depth-1 Karatsuba upper bound `HasDepth1QMC (polyMul4 p) 9`.
- `[L4475]` `RhoFloor.Frontier.Track40DivAlg.b2_nl_gf16_poly_le_9` — Matching 9-nonlinear-gate `B2Circuit` upper bound for `polyMul4 p`.
- `[L4487]` `RhoFloor.Frontier.Track40DivAlg.mc_gf16_x4_x_1_exact` — Exact `MC = qMC = B₂.nlCount = 9` for `𝔽₂[x]/(x⁴ + x + 1)`.
- `[L4495]` `RhoFloor.Frontier.Track40DivAlg.mc_gf16_x4_x3_1_exact` — Exact `MC = qMC = B₂.nlCount = 9` for `𝔽₂[x]/(x⁴ + x³ + 1)`.
- `[L4503]` `RhoFloor.Frontier.Track40DivAlg.mc_gf16_allOnes_exact` — Exact `MC = qMC = B₂.nlCount = 9` for `𝔽₂[x]/(x⁴ + x³ + x² + x + 1)`.
- `[L4725]` `RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_all_rk8` — All 15 nonzero linear combinations of `nonbilin_bent4` have polar rank `8`.
- `[L4734]` `RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_qmc_le_8` — `HasDepth1QMC nonbilin_bent4 8`.
- `[L4741]` `RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_mc_ge_8` — `8 ≤ C.mcSize`.
- `[L4745]` `RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_b2_nl_ge_8` — `8 ≤ C.nlCount`.
- `[L4751]` `RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_b2_nl_le_8` — Matching 8-nonlinear-gate `B2Circuit` upper bound (hence exact `MC = qMC = B₂.nlCount = 8`).
- `[L4842]` `RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_no_lagrangian` — Zero common 4D Lagrangian subspaces for `nonbilin_bent4`.

### `rhofloor/RhoFloor/Frontier/Track40.lean`
- `[L195]` `RhoFloor.Frontier.Track40.mc_linCompose_le` — Arbitrary input/output linear-map monotonicity for `MCCircuit.mcSize`.
- `[L212]` `RhoFloor.Frontier.Track40.qmc_linCompose_le` — Arbitrary input/output linear-map monotonicity for `HasDepth1QMC`.
- `[L484]` `RhoFloor.Frontier.Track40.mc_and_directSum_ge` — Unrestricted direct-sum `AND` splitting lower bound `MC((z₀ · z₁) ⊕ g) ≥ 1 + MC(g)`.
- `[L517]` `RhoFloor.Frontier.Track40.b2_nl_and_directSum_ge` — Full-`B₂` direct-sum `AND` splitting lower bound.
- `[L527]` `RhoFloor.Frontier.Track40.mc_and_directSum_le` — Matching `+1` direct-sum upper bound preserving depth-1.
- `[L582]` `RhoFloor.Frontier.Track40.qmc_and_directSum_le` — Depth-1 direct-sum `+1` upper bound.
- `[L1044]` `RhoFloor.Frontier.Track40.crt_forward_eq_andDirectSum` — Forward odd-`n` CRT ring isomorphism `CycMul_{2k+1} → AND ⊕ cycQuotMul_{2k}`.
- `[L1098]` `RhoFloor.Frontier.Track40.crt_backward_eq_cycMul` — Backward odd-`n` CRT ring isomorphism `AND ⊕ cycQuotMul_{2k} → CycMul_{2k+1}`.
- `[L1244]` `RhoFloor.Frontier.Track40.mc_cycMul_odd_ge` — General odd-`n` CRT lower bound for ALL `k : ℕ`.
- `[L1254]` `RhoFloor.Frontier.Track40.mc_cycMul_odd_le` — General odd-`n` CRT upper bound for ALL `k : ℕ`.
- `[L1263]` `RhoFloor.Frontier.Track40.qmc_cycMul_odd_le` — General odd-`n` depth-1 CRT upper bound for ALL `k : ℕ`.
- `[L1270]` `RhoFloor.Frontier.Track40.cycQuotMul_four_eq_polyMul4` — Identity `cycQuotMul 4 = polyMul4 ![1, 1, 1, 1]`.
- `[L1289]` `RhoFloor.Frontier.Track40.mc_cycMul5_ge_10` — **Exact unrestricted lower bound `10 ≤ C.mcSize` for `CycMul₅`**.
- `[L1296]` `RhoFloor.Frontier.Track40.b2_nl_cycMul5_ge_10` — **Exact full-`B₂` lower bound `10 ≤ C.nlCount` for `CycMul₅`**.
- `[L1302]` `RhoFloor.Frontier.Track40.not_qmc_cycMul5_9` — `¬ HasDepth1QMC (cycMul 5) 9`.
- `[L1307]` `RhoFloor.Frontier.Track40.mc_cycMul5_le_10` — **Matching 10-AND depth-1 upper bound `HasDepth1QMC (cycMul 5) 10`**.
- `[L1313]` `RhoFloor.Frontier.Track40.b2_nl_cycMul5_le_10` — **Matching 10-nonlinear-gate `B2Circuit` upper bound for `CycMul₅`**.
- `[L1362]` `RhoFloor.Frontier.Track40.mc_gf4_ge_3` — Exact unrestricted lower bound `3 ≤ C.mcSize` for `GF(4)` (`cycQuotMul 2`).
- `[L1449]` `RhoFloor.Frontier.Track40.mc_gf4_le_3` — Exact 3-AND depth-1 upper bound for `GF(4)`.
- `[L1467]` `RhoFloor.Frontier.Track40.b2_nl_gf4_ge_3` — Full-`B₂` lower bound `3 ≤ C.nlCount` for `GF(4)`.
- `[L1473]` `RhoFloor.Frontier.Track40.b2_nl_gf4_le_3` — Matching 3-nonlinear-gate `B2Circuit` upper bound for `GF(4)`.
- `[L1480]` `RhoFloor.Frontier.Track40.mc_cycMul3_ge_4` — **Exact unrestricted lower bound `4 ≤ C.mcSize` for `CycMul₃`**.
- `[L1486]` `RhoFloor.Frontier.Track40.b2_nl_cycMul3_ge_4` — **Exact full-`B₂` lower bound `4 ≤ C.nlCount` for `CycMul₃`**.
- `[L1492]` `RhoFloor.Frontier.Track40.mc_cycMul3_le_4` — **Matching 4-AND depth-1 upper bound `HasDepth1QMC (cycMul 3) 4`**.
- `[L1495]` `RhoFloor.Frontier.Track40.b2_nl_cycMul3_le_4` — **Matching 4-nonlinear-gate `B2Circuit` upper bound for `CycMul₃`**.
- `[L1602]` `RhoFloor.Frontier.Track40.pascalMat_sq_eq_one` — Binary Pascal involution `pascalMat k * pascalMat k = 1` for ALL `k : ℕ`.
- `[L1706]` `RhoFloor.Frontier.Track40.pascal_cycMul_eq_truncMul` — Ring isomorphism `CycMul_{2^k} → TruncMul_{2^k}` via `pascalMat k`.
- `[L1860]` `RhoFloor.Frontier.Track40.pascal_truncMul_eq_cycMul` — Inverse ring isomorphism `TruncMul_{2^k} → CycMul_{2^k}`.
- `[L1970]` `RhoFloor.Frontier.Track40.mc_cycMul_pow2_iff_truncMul` — **General `2^k` equivalence `MC(CycMul_{2^k}) = MC(TruncMul_{2^k})` for ALL `k : ℕ`**.
- `[L1983]` `RhoFloor.Frontier.Track40.qmc_cycMul_pow2_iff_truncMul` — **General `2^k` depth-1 equivalence `qMC(CycMul_{2^k}) = qMC(TruncMul_{2^k})` for ALL `k : ℕ`**.
- `[L2075]` `RhoFloor.Frontier.Track40.mc_det3_rk3_tr1_le_7` — Explicit 7-AND circuit for `det₃|_{tr=1}`.
- `[L2109]` `RhoFloor.Frontier.Track40.mc_det3_tr0_le_7` — Explicit 7-AND circuit for `det₃|_{tr=0}`.
- `[L2156]` `RhoFloor.Frontier.Track40.track40_master_summary` — Unified Track 40 headline summary theorem (matching every advertised conjunct 1-to-1).

## Verification Commands Executed
All Lean checks were run strictly under the single-core 8 GB memory-capped wrapper:
```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 \
  lake build RhoFloor.Frontier.Track40

systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 \
  lake env lean -DwarningAsError=true RhoFloor/Frontier/Track40Core.lean

systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 \
  lake env lean -DwarningAsError=true RhoFloor/Frontier/Track40DivAlg.lean

systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 \
  lake env lean -DwarningAsError=true RhoFloor/Frontier/Track40.lean
```
And the independent Python verification suite:
```bash
taskset -c 6 python3 -W error -B rhofloor/sketches/frontier_tracks/track40_exact_mc_truncmul5_and_det3/verify_track40.py
```

## Full Verbatim `#print axioms` Audit (All `392` Public Declarations)
Every public `theorem`, `lemma`, `def`, and `abbrev` across `Track40Core.lean` (`208`), `Track40DivAlg.lean` (`115`), and `Track40.lean` (`69`) was checked programmatically via `#print axioms`. Result: **`392 / 392` verified, 0 non-standard axioms, 0 errors.**

```text
'RhoFloor.Frontier.Track40Core.Vec' does not depend on any axioms
'RhoFloor.Frontier.Track40Core.BFun' does not depend on any axioms
'RhoFloor.Frontier.Track40Core.f2Deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.IsAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.IsQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.wedgeMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.quadRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.chi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.biasSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.linComb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.zmod2_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.zmod2_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.zmod2_eq_zero_or_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.zmod2_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.zmod2_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.vec_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bfun_add_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bfun_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.chi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.chi_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.chi_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.chi_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.abs_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.two_mul_chi_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_add_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_smul_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.matrix_rank_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.quadRank_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.quadRank_smul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_of_isAffine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isAffine_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isAffine_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isAffine_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isAffine_mul_isQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_aff_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_smul_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_smul_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.vec_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_sum_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_sum_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarForm_eq_dotProduct_polarMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.isAffine_iff_isQuad_polarMat_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.matrix_rank_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.wedgeMat_rank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.alternating_peel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.alternating_rank_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.quadRank_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.quadRank_le_two_of_lt_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.exists_aff_mul_of_quadRank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.sum_chi_dotProduct'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.biasSum_sq_eq_sum_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.biasSum_sq_mul_two_pow_quadRank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.biasSum_sq_eq_of_full_quadRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.biasSum_ne_zero_of_full_quadRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.abs_biasSum_le_of_quadRank_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.four_mul_abs_biasSum_le_of_quadRank_ge_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.sixteen_mul_abs_biasSum_le_of_quadRank_ge_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.allWires' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCCircuit.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCCircuit.computes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.IsDepth1Program' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.HasDepth1QMC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.B2Gate.isNonlinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.B2Program.nlCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.B2Program.allWires' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.B2Circuit.nlCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.B2Circuit.eval' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.B2Circuit.computes' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.MCAffine.liftCastSucc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.eval_liftCastSucc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.addConst' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.var' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.eval_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.eval_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.eval_addConst' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCAffine.eval_var' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.b2_op_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.b2Program_to_mcProgram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.b2Circuit_to_mcCircuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.mcCircuit_to_b2Circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.affineSubmodule' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.gateFun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.gateLhs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.gateRhs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.allWires_castAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.allWires_castSucc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.MCProgram.gateFun_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.wireSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.affine_eval_mem_wireSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.gateLhs_mem_wireSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.gateRhs_mem_wireSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.depth1ProgramOfWedges' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.depth1ProgramOfWedges_isDepth1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.depth1ProgramOfWedges_gateFun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.depth1Program_gateFun_polarMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.hasDepth1QMC_iff_polarMat_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.hasDepth1QMC_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.deg2_product_polar_rank_le_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.nested_depth2_polar_rank_le_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.nested_depth2_all_variants' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.strict_bias_colliding_rank_le_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.two_mul_card_affine_halfspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.exists_affine_strict_bias_on_halfspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.bent_product_strict_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpEval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpEval_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpEval_last_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.backward_dp_bias_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.single_terminal_dp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.pairDpSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.pair_terminal_dp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.vecToNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.natToVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.natToVec_vecToNat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.vecToNat_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.vecToNat_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.vecToNat_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpStepNat' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dp3Nat' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dp4Nat' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dpStepNat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpEval3_eq_dp3Nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpEval4_eq_dp4Nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.canonPair' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.canonPair_perm16' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.sum4_canonPair' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.dp3Nat_canon' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dp4Nat_canon' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpStepNat_canonPair_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpStepNat_canonPair_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.dpStepNat_canonPair_3' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.h3_m4_dp_classify' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.canonPair_1_mem' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.canonPair_2_mem' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.canonList3' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.canonPair_3_mem' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.dp3Fast' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dp3Fast_eq_dp3Nat' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dp4Arr' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dp4Arr_eq_dp4Nat' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.t1Ok' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.arrGet' does not depend on any axioms
'RhoFloor.Frontier.Track40Core.pairSumArr' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.subgroups4' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.t2Arr' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.survCosets' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.noTriangle' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.allTriCosetsDepth1' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.exists_subgroups4_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isSurvivingTopo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.h4_m4_non_surviving_noTriangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.h4_m4_dim2_allTriCosetsDepth1' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.pairSumArr_eq_t2Arr' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.mem_survCosets_of_t1Ok' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.not_triangle_of_noTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.depth1_of_allTriCosetsDepth1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.wireSpan_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.wireSpan_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.inf_sup_span_singleton_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.build_helper_terminal_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.exists_helper_terminal_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_mem_S_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_eq_wedgeMat_of_quadRank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.canonPair_eq_zero_iff16' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.vecToNat_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.canonPair_snd_zero16' depends on axioms: [propext]
'RhoFloor.Frontier.Track40Core.dim_le_one_of_canonPair_snd_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.mul_factor_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_before0_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_before_eq_3_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_before1_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_mc_ge_d_add_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.hasDepth1QMC_of_q_polarMat_span' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.isQuad_and_polarMat_mem_of_mem_prev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.span_wedge_snoc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.wedge_snoc_last_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.polarMat_mem_snoc_of_add_wedge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.flatten_terminals_all_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.flatten_terminals_single_nonquad_helper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.pairSumArr_comm' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40Core.three_wedges_of_other_helpers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.strict_bias_of_quad_mul_affine_nonquad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_slack4_rigidity_h4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_slack4_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40Core.bent8_slack4_b2_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.splitLeft' does not depend on any axioms
'RhoFloor.Frontier.Track40DivAlg.splitRight' does not depend on any axioms
'RhoFloor.Frontier.Track40DivAlg.outerMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.IsDivAlg4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_eq_full_iff_mulVec_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.dotProduct_mulVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mulVec_surj_of_rank_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_transpose_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_eq_full_iff_vecMul_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_mul_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_inv_of_rank_eq_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.outerMat_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.outerMat_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mul_outerMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.outerMat_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_outerMat_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mul_wedgeMat_mul_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.wedgeMat_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.wedgeMat_mulVec_eq_zero_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.vec3_plane_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.vec3_plane_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.vec3_sum_outer_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_colMat_of_li_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_colMat_of_li' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_invMat_map_vec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_invMat_map_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.vec3_exists_orth_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.vec3_exists_common_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.vec3_exists_common_plane_orth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_orth_vec_of_finrank_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.exists_sep_functional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinForm_isQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinMap_isQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinForm_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinForm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.bilinForm_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.linComb_bilinMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.polarMat_bilinForm_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.quadRank_bilinForm_eq_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.divAlg4_all_rk8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.hammingWt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rm13Basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.h8Point' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.h8Point_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.code_8_4_4_equiv_H8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.orth_H8_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.pf4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.pfBilin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.pf4_wedgeMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.pf4_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.singular_2x2_subspace_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.IsAffineVec3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.isAffineVec3_add_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.klein_quadric_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.rank1_H8_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.lift3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.proj3' depends on axioms: [propext]
'RhoFloor.Frontier.Track40DivAlg.blockDiag1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.blockDiag1_mulVec_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.blockDiag1_mulVec_lift3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.blockDiag1_rank_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.blockDiag1_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.type1Block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.crossBlock_eq_type1Block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.type1_plane_lemma_std' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.type1_type1_H8_contradiction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.qmc_divAlg4_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mc_divAlg4_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.b2_nl_divAlg4_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.polyShift4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.polyPow4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.polyMulMat4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.polyMul4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.IsIrred4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.isIrred4_isDivAlg4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mc_gf16_poly_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.b2_nl_gf16_poly_ge_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.not_qmc_gf16_poly_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mc_gf16_poly_le_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.b2_nl_gf16_poly_le_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.isIrred4_x4_x_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.isIrred4_x4_x3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.isIrred4_allOnes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mc_gf16_x4_x_1_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mc_gf16_x4_x3_1_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.mc_gf16_allOnes_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.maskToVec8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.maskToVec8_eq_natToVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilinU' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilinV' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilinH8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_isQuad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_polarMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilinMatRows' depends on axioms: [propext]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_polarMat_eq_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilinInvRows' depends on axioms: [propext]
'RhoFloor.Frontier.Track40DivAlg.bitDot8' depends on axioms: [propext]
'RhoFloor.Frontier.Track40DivAlg.dotProduct_maskToVec8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_mask_bit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_all_rk8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_qmc_le_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_mc_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_b2_nl_ge_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_b2_nl_le_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilinWitness' does not depend on any axioms
'RhoFloor.Frontier.Track40DivAlg.nonbilinFormBit' depends on axioms: [propext]
'RhoFloor.Frontier.Track40DivAlg.nonbilinFormBit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.checkNonbilinWitness' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.checkNonbilinWitness_all' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40DivAlg.nonbilin_bent4_no_lagrangian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track40.mcAffineSubstLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.fin_sum_add_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.eval_mcAffineSubstLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mcProgramSubstLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.allWires_mcProgramSubstLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.isDepth1_mcProgramSubstLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mcAffineLinComb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.eval_mcAffineLinComb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.linCompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_linCompose_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.qmc_linCompose_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.tail2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40.cons2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40.tail2_cons2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.cons2_zero' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40.cons2_one' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40.andDirectSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mcAffineCompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.eval_mcAffineCompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mcAffineDropFirst2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track40.eval_mcAffineDropFirst2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mcProgram_kill_first2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_and_directSum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_and_directSum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_and_directSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.qmc_and_directSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.cycMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.truncMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.cycQuotMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.crtLiftMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.crtProjOutMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.crtProjInMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.crtLiftOutMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.crt_forward_eq_andDirectSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.crt_backward_eq_cycMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul_odd_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul_odd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.qmc_cycMul_odd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.cycQuotMul_four_eq_polyMul4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul5_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_cycMul5_ge_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.not_qmc_cycMul5_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul5_le_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_cycMul5_le_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_gf4_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_gf4_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_gf4_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_gf4_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul3_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_cycMul3_ge_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul3_le_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.b2_nl_cycMul3_le_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.pascalMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.nat_choose_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.choose_two_pow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.choose_mod_two_pow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.pascalMat_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.pascalPairMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.pascal_cycMul_eq_truncMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.pascal_truncMul_eq_cycMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_cycMul_pow2_iff_truncMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.qmc_cycMul_pow2_iff_truncMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.det3_tr1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.det3_tr0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.det3Tr1Circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.det3Tr0Circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_det3_rk3_tr1_le_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.mc_det3_tr0_le_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track40.track40_master_summary' depends on axioms: [propext, Classical.choice, Quot.sound]
```
