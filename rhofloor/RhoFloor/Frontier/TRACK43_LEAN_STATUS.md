# Track 43 Lean 4 Formalization Status (Degree-Limit Mixed-Difference Bivector Engine, Pure-Blade `MC = B₂ NL = D`, Universal `s = 1` Exterior Dichotomy, Multi-Output `MC, B₂ NL ≥ D + m` Strictly Past Track 38, `GF(2^m)` Minimal-Shared-Variable Hodge Dual, and Sharpness Rim Walls 43A–43C)

**Formalization modules (`5` modular files, `8,496` total lines, `236` total declarations: `179` public — `32` public `theorem`s, `109` public `lemma`s, `37` public `def`s, `1` public `abbrev` — plus `57` private helpers):**
- [`RhoFloor/Frontier/Track43/MixedDiffEngine.lean`](Track43/MixedDiffEngine.lean) — `2,686` lines (`72` public: `3` theorems, `52` lemmas, `16` defs, `1` abbrev; `24` private)
- [`RhoFloor/Frontier/Track43/PureBladeFamilies.lean`](Track43/PureBladeFamilies.lean) — `1,402` lines (`41` public: `7` theorems, `23` lemmas, `11` defs; `3` private)
- [`RhoFloor/Frontier/Track43/SpareGateDichotomy.lean`](Track43/SpareGateDichotomy.lean) — `2,192` lines (`46` public: `12` theorems, `27` lemmas, `7` defs; `3` private)
- [`RhoFloor/Frontier/Track43/GaloisHodgeDet3.lean`](Track43/GaloisHodgeDet3.lean) — `1,772` lines (`15` public: `5` theorems, `7` lemmas, `3` defs; `18` private)
- [`RhoFloor/Frontier/Track43.lean`](Track43.lean) — `444` lines (`5` public: `5` theorems; `9` private)

**Verification commands & results:**
```bash
# Run from the repository root; each subshell is independently executable and fails fast on error.
(
  set -euo pipefail
  cd rhofloor
  for f in \
    RhoFloor/Frontier/Track43/MixedDiffEngine.lean \
    RhoFloor/Frontier/Track43/PureBladeFamilies.lean \
    RhoFloor/Frontier/Track43/SpareGateDichotomy.lean \
    RhoFloor/Frontier/Track43/GaloisHodgeDet3.lean \
    RhoFloor/Frontier/Track43.lean; do
    systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
      taskset -c 7 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true "$f"
  done
)
# Exit code: 0 for ALL 5 files (ZERO errors, ZERO warnings under -DwarningAsError=true)

(
  set -euo pipefail
  cd rhofloor
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
    taskset -c 7 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track43
)
# Exit code: 0 (Build completed successfully (6383 jobs))
```

**Integrity audit:**
- **Imports (zero heavy shards):** Pure Mathlib4 targeted imports (`module` + `public import`) + lightweight frontier module `RhoFloor.Frontier.Track38.BeyondDegreeCore` (and internal `Track43.*` modules). ZERO Era-1/2 shard imports and ZERO `WeilCharSumEngine` imports.
- **File size discipline:** Every file strictly `< 4,000` lines (`2,686`, `1,402`, `2,192`, `1,772`, `444`).
- **Forbidden-token audit (raw case-insensitive scan across ALL lines — code + comments + docstrings):** `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `maxHeartbeats`, `maxRecDepth`, or `linter.` across all five `.lean` files. `0` literal URI schemes across all Track 43 files.
- **Compiler hygiene:** Strict `set_option autoImplicit false` and `set_option relaxedAutoImplicit false` in all five files; strictly `0` warnings under `-DwarningAsError=true`; default `200000` heartbeats throughout.
- **Axiom audit:** All **179/179** public declarations (`32` public `theorem`s, `109` public `lemma`s, `37` public `def`s, `1` public `abbrev`) were independently verified via `#print axioms` on Core 7 (`systemd-run ... lake env lean`); every single declaration depends strictly on a subset of `[propext, Classical.choice, Quot.sound]` (`0` violations; full verbatim transcript in Section 3 below).
- **Companion Python verification:** [`sketches/frontier_tracks/track43_mixed_diff_s1_exterior_and_single_output_mc/verify_track43.py`](../../sketches/frontier_tracks/track43_mixed_diff_s1_exterior_and_single_output_mc/verify_track43.py) passed under `taskset -c 7 python3 -W error -B` with exit code `0` and zero warnings (full verbatim transcript in Section 4 below).

---

## 1. Master Inventory of All 179 Public Declarations (Exact Verified Line Anchors)

### Module 1 — `Track43/MixedDiffEngine.lean` (Flagship 1: Universal Degree-Limit Mixed-Difference & Bivector-Contraction Engine)

| Tag | Kind | Declaration Name(s) | Location(s) | Role / Statement Summary |
|---|---|---|---|---|
| `[DEF]` | `def` | `PolyLt` | [L48](Track43/MixedDiffEngine.lean#L48) | Subspace `span { monom S : \|S\| < d }` of strictly degree-`< d` Boolean functions (`PolyLt N 0 = ⊥`, `PolyLt N (d + 1) = PolyLe N d`). |
| `[INFRA]` | `lemma` | `mem_polyLt_zero_iff`, `mem_polyLt_succ_iff`, `polyLt_mono`, `polyLe_le_polyLt_succ`, `polyLt_mul_polyLe`, `polyLe_mul_polyLt`, `polyLt_subst_quad` | [L52](Track43/MixedDiffEngine.lean#L52), [L55](Track43/MixedDiffEngine.lean#L55), [L58](Track43/MixedDiffEngine.lean#L58), [L66](Track43/MixedDiffEngine.lean#L66), [L68](Track43/MixedDiffEngine.lean#L68), [L79](Track43/MixedDiffEngine.lean#L79), [L84](Track43/MixedDiffEngine.lean#L84) | Filtration monotonicity, product closure, and quadratic substitution closure for `PolyLt`. |
| `[DEF]` | `def` | `boolDiff` | [L97](Track43/MixedDiffEngine.lean#L97) | Boolean directional derivative `(boolDiff u f)(x) = f(x ⊕ u) + f(x)` over `𝔽₂`. |
| `[INFRA]` | `lemma` | `boolDiff_add`, `boolDiff_smul`, `boolDiff_zero_fun`, `boolDiff_sum`, `boolDiff_comm`, `boolDiff_self`, `boolDiff_mul`, `boolDiff_const`, `boolDiff_monom_mem_polyLt`, `boolDiff_mem_polyLt`, `boolDiff_polyLt_mem_polyLt`, `boolDiff_mem_polyLe` | [L100](Track43/MixedDiffEngine.lean#L100), [L104](Track43/MixedDiffEngine.lean#L104), [L108](Track43/MixedDiffEngine.lean#L108), [L111](Track43/MixedDiffEngine.lean#L111), [L115](Track43/MixedDiffEngine.lean#L115), [L123](Track43/MixedDiffEngine.lean#L123), [L134](Track43/MixedDiffEngine.lean#L134), [L146](Track43/MixedDiffEngine.lean#L146), [L150](Track43/MixedDiffEngine.lean#L150), [L179](Track43/MixedDiffEngine.lean#L179), [L188](Track43/MixedDiffEngine.lean#L188), [L192](Track43/MixedDiffEngine.lean#L192) | Linearity, commutativity, nilpotency (`Δ_u² = 0`), product rule, and degree-drop properties of `boolDiff`. |
| `[INFRA]` | `def`/`lemma` | `polyLe_restrict_last_false`, `polyLt_restrict_last_false`, `lastDir`, `boolDiff_lastDir_indep_last`, `boolDiff_lastDir_subst_mem_polyLt` | [L197](Track43/MixedDiffEngine.lean#L197), [L227](Track43/MixedDiffEngine.lean#L227), [L235](Track43/MixedDiffEngine.lean#L235), [L238](Track43/MixedDiffEngine.lean#L238), [L254](Track43/MixedDiffEngine.lean#L254) | Last-coordinate restriction and `lastDir` derivative behavior under quadratic first-gate substitution. |
| `[DEF]` | `def`/`lemma` | `evalLin`, `evalLin_mem_polyLe`, `evalLin_xor`, `boolDiff_evalLin`, `evalLin_add_form`, `evalLin_smul_form`, `linProdOn`, `linProdOn_univ`, `linProdOn_mem_polyLe`, `Annihilates`, `boolDiff_linProdOn_of_ann` | [L271](Track43/MixedDiffEngine.lean#L271), [L274](Track43/MixedDiffEngine.lean#L274), [L280](Track43/MixedDiffEngine.lean#L280), [L284](Track43/MixedDiffEngine.lean#L284), [L290](Track43/MixedDiffEngine.lean#L290), [L294](Track43/MixedDiffEngine.lean#L294), [L299](Track43/MixedDiffEngine.lean#L299), [L302](Track43/MixedDiffEngine.lean#L302), [L305](Track43/MixedDiffEngine.lean#L305), [L320](Track43/MixedDiffEngine.lean#L320), [L323](Track43/MixedDiffEngine.lean#L323) | Linear forms `evalLin`, subproducts `linProdOn`, annihilating directions `Annihilates L u`, and derivative vanishing on annihilated subproducts. |
| `[DEF]` | `def`/`abbrev`/`lemma` | `upperPairs`, `Biv`, `contractBiv2`, `contractBiv4`, `card_erase2`, `card_erase4`, `contractBiv2_mem_polyLt`, `contractBiv4_mem_polyLt`, `contractBiv2_zero_of_lt_two`, `contractBiv4_zero_of_lt_four`, `bivGet`, `bivGet_symm`, `bivGet_of_lt` | [L333](Track43/MixedDiffEngine.lean#L333), [L337](Track43/MixedDiffEngine.lean#L337), [L340](Track43/MixedDiffEngine.lean#L340), [L344](Track43/MixedDiffEngine.lean#L344), [L351](Track43/MixedDiffEngine.lean#L351), [L357](Track43/MixedDiffEngine.lean#L357), [L369](Track43/MixedDiffEngine.lean#L369), [L382](Track43/MixedDiffEngine.lean#L382), [L404](Track43/MixedDiffEngine.lean#L404), [L411](Track43/MixedDiffEngine.lean#L411), [L427](Track43/MixedDiffEngine.lean#L427), [L430](Track43/MixedDiffEngine.lean#L430), [L439](Track43/MixedDiffEngine.lean#L439) | Bivector type `Biv D := Fin D → Fin D → ZMod 2` (upper-triangular entries `i < j` read by `contractBiv2`/`contractBiv4` and symmetric accessor `bivGet`). |
| `[ENGINE]` | `def`/`lemma` | `rowAdd1`, `bivRowAdd1`, `bivRowAdd1_add`, `bivRowAdd1_smul`, `bivRowAdd1_linear`, `annihilates_rowAdd1`, `linProdOn_rowAdd1_mem`, `linProdOn_rowAdd1_eq_of_notMem_t`, `linProdOn_rowAdd1_split_r0`, `linProd_rowAdd1_diff`, `erase2_eq_comm`, `erase2_insert_swap`, `contractBiv2_rowAdd1`, `contractBiv4_rowAdd1`, `exists_rowReduce_biv` | [L443](Track43/MixedDiffEngine.lean#L443), [L448](Track43/MixedDiffEngine.lean#L448), [L456](Track43/MixedDiffEngine.lean#L456), [L462](Track43/MixedDiffEngine.lean#L462), [L468](Track43/MixedDiffEngine.lean#L468), [L473](Track43/MixedDiffEngine.lean#L473), [L493](Track43/MixedDiffEngine.lean#L493), [L538](Track43/MixedDiffEngine.lean#L538), [L546](Track43/MixedDiffEngine.lean#L546), [L562](Track43/MixedDiffEngine.lean#L562), [L567](Track43/MixedDiffEngine.lean#L567), [L571](Track43/MixedDiffEngine.lean#L571), [L585](Track43/MixedDiffEngine.lean#L585), [L1213](Track43/MixedDiffEngine.lean#L1213), [L1326](Track43/MixedDiffEngine.lean#L1326) | Elementary row-addition equivariance for `linProd`, `Annihilates`, `contractBiv2`, and `contractBiv4`, culminating in pivot row-reduction `exists_rowReduce_biv`. |
| `[ENGINE]` | `def`/`lemma` | `liftBiv`, `liftBivLin`, `basisBivLast`, `liftBiv_eq_add` | [L1491](Track43/MixedDiffEngine.lean#L1491), [L1505](Track43/MixedDiffEngine.lean#L1505), [L1523](Track43/MixedDiffEngine.lean#L1523), [L1526](Track43/MixedDiffEngine.lean#L1526) | First-gate peeling bivector lift `β(u) = liftBivLin (γ ũ) + δ(u) • basisBivLast` preserving the `+1` span-dimension budget per inductive gate. |
| `[FLAGSHIP]` | `theorem` | `mcProgram_mixed_diff_bivector` | [MixedDiffEngine.lean:L2248](Track43/MixedDiffEngine.lean#L2248) | **Flagship 1 Core (`MCProgram`):** Degree-limit `(g)`-AND circuit reaching degree `g + 1` satisfies pure-blade top part, `Δ_u H ≡ contractBiv2 L (β u) (mod PolyLt N (g - 1))`, `Δ_u Δ_v H ≡ contractBiv4 L (β u) (β v) (mod PolyLt N (g - 3))`, and finite spanning-set cap `∃ S, S.card ≤ g - 1` (`g ≥ 2`). |
| `[FLAGSHIP]` | `theorem` | `mcCircuit_mixed_diff_bivector`, `b2Circuit_mixed_diff_bivector` | [L2638](Track43/MixedDiffEngine.lean#L2638), [L2666](Track43/MixedDiffEngine.lean#L2666) | **Flagship 1 (`MCCircuit` & `B2Circuit`):** Direct circuit interfaces (`C.mcSize ≤ D - 1`, `B.nonlinearGateCount ≤ D - 1`) with finite spanning-set cap `∃ S, S.card ≤ D - 2` (`D ≥ 3`). |

---

### Module 2 — `Track43/PureBladeFamilies.lean` (Gaussian Reduction to `I_D`, Flagship 2, and Flagship 3)

| Tag | Kind | Declaration Name(s) | Location(s) | Role / Statement Summary |
|---|---|---|---|---|
| `[INFRA]` | `def`/`lemma` | `zeroFace`, `faceSum_zeroFace_monom_self`, `faceSum_zeroFace_monom_eq_zero_of_not_subset`, `unitDir`, `restrictFirst`, `embedFinset`, `evalLin_unitDir`, `restrictFirst_add`, `restrictFirst_smul`, `restrictFirst_monom`, `boolDiff_unitDir_monom`, `restrictFirst_mem_polyLe`, `restrictFirst_mem_polyLt`, `restrictFirst_linProdOn`, `restrictFirst_contractBiv2`, `restrictFirst_contractBiv4` | [L49](Track43/PureBladeFamilies.lean#L49), [L52](Track43/PureBladeFamilies.lean#L52), [L56](Track43/PureBladeFamilies.lean#L56), [L61](Track43/PureBladeFamilies.lean#L61), [L65](Track43/PureBladeFamilies.lean#L65), [L69](Track43/PureBladeFamilies.lean#L69), [L72](Track43/PureBladeFamilies.lean#L72), [L80](Track43/PureBladeFamilies.lean#L80), [L83](Track43/PureBladeFamilies.lean#L83), [L86](Track43/PureBladeFamilies.lean#L86), [L112](Track43/PureBladeFamilies.lean#L112), [L135](Track43/PureBladeFamilies.lean#L135), [L151](Track43/PureBladeFamilies.lean#L151), [L159](Track43/PureBladeFamilies.lean#L159), [L171](Track43/PureBladeFamilies.lean#L171), [L180](Track43/PureBladeFamilies.lean#L180) | Zero-face Möbius extraction, unit direction `unitDir`, and restriction of `D + K` functions onto the first `D` coordinates. |
| `[ENGINE]` | `lemma` | `annihilates_extra_and_det_one` | [PureBladeFamilies.lean:L195](Track43/PureBladeFamilies.lean#L195) | Pure `D`-blade `monom {0,…,D-1}` forces left `D × D` block `det(A) = 1` and extra `K` columns identically zero (`Annihilates L (unitDir (D + j))`). |
| `[ENGINE]` | `def`/`lemma`/`theorem` | `rowSwap`, `bivRowSwap`, `bivRowSwap_linear`, `linProd_rowSwap`, `linProdOn_rowSwap`, `contractBiv2_rowSwap`, `contractBiv4_rowSwap`, `idMat`, `evalLin_idMat`, `linProdOn_idMat`, `exists_biv_to_identity`, `faceSum_contractBiv2_idMat`, `singleBiv`, `biv_eq_singleBiv_of_contractBiv2_idMat` | [L307](Track43/PureBladeFamilies.lean#L307), [L311](Track43/PureBladeFamilies.lean#L311), [L314](Track43/PureBladeFamilies.lean#L314), [L322](Track43/PureBladeFamilies.lean#L322), [L328](Track43/PureBladeFamilies.lean#L328), [L334](Track43/PureBladeFamilies.lean#L334), [L385](Track43/PureBladeFamilies.lean#L385), [L463](Track43/PureBladeFamilies.lean#L463), [L466](Track43/PureBladeFamilies.lean#L466), [L474](Track43/PureBladeFamilies.lean#L474), [L482](Track43/PureBladeFamilies.lean#L482), [L631](Track43/PureBladeFamilies.lean#L631), [L660](Track43/PureBladeFamilies.lean#L660), [L663](Track43/PureBladeFamilies.lean#L663) | Row-swap equivariance, full `𝔽₂` Gaussian reduction `exists_biv_to_identity` (`L ↦ [I_D \| 0]` with `𝔽₂`-linear transform `T`), and unique upper-triangular (`i < j`) bivector recovery on `idMat`. |
| `[FLAGSHIP]` | `def`/`lemma`/`theorem` | `pureBladeTarget`, `pureBladeTarget_z2`, `pureBladeTarget_mc_ge`, `pureBladeTarget_b2_nl_ge`, `pureBladeTarget_mc_le` | [L710](Track43/PureBladeFamilies.lean#L710), [L717](Track43/PureBladeFamilies.lean#L717), [L728](Track43/PureBladeFamilies.lean#L728), [L925](Track43/PureBladeFamilies.lean#L925), [L991](Track43/PureBladeFamilies.lean#L991) | **Flagship 2 (`∀ D ≥ 4`, `N = D + 2`):** Explicit pure-`D`-blade single-output family with `MC, B₂ NL ≥ D` via `contractBiv4` contradiction + explicit `D`-AND witness (matching `B₂` witness in `Track43.lean`). |
| `[FLAGSHIP]` | `def`/`lemma`/`theorem` | `bivDimTarget`, `bivDimTarget_z2`, `bivDimTarget_mc_ge`, `bivDimTarget_b2_nl_ge`, `bivDimTarget3_mc_le` | [L1152](Track43/PureBladeFamilies.lean#L1152), [L1161](Track43/PureBladeFamilies.lean#L1161), [L1174](Track43/PureBladeFamilies.lean#L1174), [L1321](Track43/PureBladeFamilies.lean#L1321), [L1332](Track43/PureBladeFamilies.lean#L1332) | **Flagship 3 (`∀ D ≥ 3`, `N = 2D - 1`):** Pure-`D`-blade family with **`MC, B₂ NL ≥ D`** via projected upper-triangular dimension contradiction against Flagship 1's `≤ D - 2` spanning-set cap, and exact `3`-AND witness at `D = 3, N = 5` (matching `B₂` witness in `Track43.lean`). |

---

### Module 3 — `Track43/SpareGateDichotomy.lean` (Flagships 4, 5, 6, and 7: Universal `s = 1` Exterior Dichotomy & `MC, B₂ NL ≥ D + m`)

| Tag | Kind | Declaration Name(s) | Location(s) | Role / Statement Summary |
|---|---|---|---|---|
| `[INFRA]` | `lemma` | `evalLin_add_eq`, `evalLin_smul_eq`, `evalLin_sum_eq`, `evalLin_mul_self_pair`, `gateQuad_decomp`, `gateQuad_mem_polyLe`, `evalLin_mul_gateQuad_mem_polyLe`, `evalLin_mul_linProdOn_of_comb`, `eval_snoc_decomp`, `eval_snoc_false_mem_polyLe`, `subst_polyLe_of_deg1`, `subst_polyLe_of_deg2`, `mcAffine_castLen_eval_eq` | [L61](Track43/SpareGateDichotomy.lean#L61), [L65](Track43/SpareGateDichotomy.lean#L65), [L69](Track43/SpareGateDichotomy.lean#L69), [L77](Track43/SpareGateDichotomy.lean#L77), [L86](Track43/SpareGateDichotomy.lean#L86), [L99](Track43/SpareGateDichotomy.lean#L99), [L107](Track43/SpareGateDichotomy.lean#L107), [L132](Track43/SpareGateDichotomy.lean#L132), [L143](Track43/SpareGateDichotomy.lean#L143), [L162](Track43/SpareGateDichotomy.lean#L162), [L194](Track43/SpareGateDichotomy.lean#L194), [L217](Track43/SpareGateDichotomy.lean#L217), [L375](Track43/SpareGateDichotomy.lean#L375) | Characteristic-2 quadratic-gate identities (`(q_0 + q_1) q_0 q_1 = 0`), linear-divisor stabilization on quadratic gates, substitution degree bounds, and wire-length casting. |
| `[ENGINE]` | `theorem` | `exists_row_linDep_of_linProd_mem_polyLe` | [SpareGateDichotomy.lean:L242](Track43/SpareGateDichotomy.lean#L242) | If a `(d + 1)`-fold product of linear forms lies in `PolyLe N d`, the `d + 1` rows are linearly dependent over `𝔽₂`. |
| `[FLAGSHIP]` | `theorem` | `mcCircuit_s1_exterior_dichotomy`, `b2Circuit_s1_exterior_dichotomy` | [L394](Track43/SpareGateDichotomy.lean#L394), [L913](Track43/SpareGateDichotomy.lean#L913) | **Flagship 4 (`∀ N ≥ 1, D ≥ 2`):** Every `D`-AND (`B₂` `≤ D` nonlinear-gate) circuit computing `H ∈ PolyLe N D` has EITHER a nonzero linear divisor (`evalLin ℓ * H ∈ PolyLe N D`) OR essential dimension `≤ D + 2` (`∃ W, N ≤ finrank W + (D + 2) ∧ ∀ u ∈ W, boolDiff u H ∈ PolyLe N (D - 2)`). |
| `[FLAGSHIP]` | `theorem` | `mc_ge_add_of_s1_obstruction`, `b2_nl_ge_add_of_s1_obstruction` | [L939](Track43/SpareGateDichotomy.lean#L939), [L1039](Track43/SpareGateDichotomy.lean#L1039) | **Flagship 5 (Universal Multi-Output `D + m`):** Any `m`-output degree-`≤ D` function whose nonzero combinations avoid both `s = 1` dichotomy branches requires **`MC, B₂ NL ≥ D + m`** (`+2` past Boyar–Find, `+1` past Track 38). |
| `[INFRA]` | `lemma` | `faceSum_zeroFace_monom_eq_ite`, `faceSum_zeroFace_evalLin_mul_monom`, `faceSum_zeroFace_evalLin_mul_compl3`, `faceSum_zeroFace_boolDiff_monom`, `faceSum_zeroFace_boolDiff_compl3` | [L1063](Track43/SpareGateDichotomy.lean#L1063), [L1079](Track43/SpareGateDichotomy.lean#L1079), [L1107](Track43/SpareGateDichotomy.lean#L1107), [L1146](Track43/SpareGateDichotomy.lean#L1146), [L1207](Track43/SpareGateDichotomy.lean#L1207) | Exact Möbius extraction formulas for `evalLin ℓ * monom (univ \ T)` and `boolDiff u (monom (univ \ T))` on codimension-3 complements. |
| `[FLAGSHIP]` | `def`/`lemma`/`theorem` | `s1Triple0`, `s1Triple1`, `s1TripleStep`, `s1Triple0_card`, `s1Triple1_card`, `s1TripleStep_card`, `s1SingleTarget`, `s1SinglePoly`, `s1SingleTarget_z2`, `s1SinglePoly_mem_polyLe`, `s1SinglePoly_no_divisor`, `s1SinglePoly_full_ess`, `s1SingleTarget_mc_ge`, `s1SingleTarget_b2_nl_ge`, `s1SingleTarget3_mc_le` | [L1251](Track43/SpareGateDichotomy.lean#L1251), [L1254](Track43/SpareGateDichotomy.lean#L1254), [L1257](Track43/SpareGateDichotomy.lean#L1257), [L1260](Track43/SpareGateDichotomy.lean#L1260), [L1265](Track43/SpareGateDichotomy.lean#L1265), [L1270](Track43/SpareGateDichotomy.lean#L1270), [L1280](Track43/SpareGateDichotomy.lean#L1280), [L1287](Track43/SpareGateDichotomy.lean#L1287), [L1292](Track43/SpareGateDichotomy.lean#L1292), [L1297](Track43/SpareGateDichotomy.lean#L1297), [L1324](Track43/SpareGateDichotomy.lean#L1324), [L1520](Track43/SpareGateDichotomy.lean#L1520), [L1624](Track43/SpareGateDichotomy.lean#L1624), [L1660](Track43/SpareGateDichotomy.lean#L1660), [L1671](Track43/SpareGateDichotomy.lean#L1671) | **Flagship 6 (`∀ D ≥ 3`, `N = D + 3`):** Explicit single-output degree-`D` family on minimal `D + 3` variables forcing **`MC, B₂ NL ≥ D + 1`** (`+2` past Schnorr's `D - 1`), with exact `4`-AND witness at `D = 3, N = 6`. |
| `[FLAGSHIP]` | `def`/`lemma`/`theorem` | `blockIdx`, `blockIdx_div`, `blockIdx_mod`, `blockIdx_injective`, `blockIdx_inj_right`, `s1MultiDisjointTarget`, `s1MultiDisjointTarget_mc_ge`, `s1MultiDisjointTarget_b2_nl_ge` | [L1744](Track43/SpareGateDichotomy.lean#L1744), [L1749](Track43/SpareGateDichotomy.lean#L1749), [L1754](Track43/SpareGateDichotomy.lean#L1754), [L1759](Track43/SpareGateDichotomy.lean#L1759), [L1769](Track43/SpareGateDichotomy.lean#L1769), [L1777](Track43/SpareGateDichotomy.lean#L1777), [L1834](Track43/SpareGateDichotomy.lean#L1834), [L2183](Track43/SpareGateDichotomy.lean#L2183) | **Flagship 7 (`∀ D ≥ 3, r ≥ 1`, `N = r(D + 3)`):** Explicit `r`-output degree-`D` family forcing **`MC, B₂ NL ≥ D + r`**. |

---

### Module 4 — `Track43/GaloisHodgeDet3.lean` (Flagship 8: Minimal-Shared-Variable `GF(2^m)` Hodge Dual & Rim Walls 43A–43C)

| Tag | Kind | Declaration Name(s) | Location(s) | Role / Statement Summary |
|---|---|---|---|---|
| `[INFRA]` | `def`/`lemma` | `gIdx`, `gIdx_div`, `gIdx_mod`, `gIdx_injective`, `gIdx_eq_iff`, `gIdx_ne_of_slot_ne`, `gIdx_triple_card` | [L58](Track43/GaloisHodgeDet3.lean#L58), [L63](Track43/GaloisHodgeDet3.lean#L63), [L68](Track43/GaloisHodgeDet3.lean#L68), [L73](Track43/GaloisHodgeDet3.lean#L73), [L81](Track43/GaloisHodgeDet3.lean#L81), [L87](Track43/GaloisHodgeDet3.lean#L87), [L91](Track43/GaloisHodgeDet3.lean#L91) | 3-slot coordinate indexing `Fin 3 × Fin m ↪ Fin (3m)` and disjoint-slot triple cardinality. |
| `[FLAGSHIP]` | `def`/`lemma`/`theorem` | `galoisHodgeDet3Poly`, `galoisHodgeDet3Target`, `galoisHodgeDet3Target_z2`, `galoisHodgeDet3Target_mc_ge`, `galoisHodgeDet3Target_b2_nl_ge` | [L108](Track43/GaloisHodgeDet3.lean#L108), [L118](Track43/GaloisHodgeDet3.lean#L118), [L121](Track43/GaloisHodgeDet3.lean#L121), [L937](Track43/GaloisHodgeDet3.lean#L937), [L1083](Track43/GaloisHodgeDet3.lean#L1083) | **Flagship 8 (`∀ m ≥ 2`, `N = 3m = D + 3`):** `m`-output degree-`(3m - 3)` Hodge dual of `GF(2^m)` 3-fold multiplication on minimal shared `N = 3m` variables forcing **`MC, B₂ NL ≥ 4m - 3 = D + m`**. |
| `[WALL]` | `theorem` | `rimWall43A_lambda_N_sub_2_full_rank` | [GaloisHodgeDet3.lean:L1230](Track43/GaloisHodgeDet3.lean#L1230) | **Rim Wall 43A (`∀ k ≥ 2`):** Explicit `(2k - 2)`-AND (`s = 1`) circuit on `2k` vars achieving degree `≤ 2k - 2` and FULL symplectic rank `2k` in `Λ^{N-2}` (proves `N ≥ D + 3` is sharp for `s = 1`). |
| `[WALL]` | `theorem` | `rimWall43B_deg_n_top3_layers_full_rank` | [GaloisHodgeDet3.lean:L1494](Track43/GaloisHodgeDet3.lean#L1494) | **Rim Wall 43B (`∀ k ≥ 1`):** Explicit `(2k - 1)`-AND (`n - 1`) circuit on `2k` vars achieving `top_{2k} = x_0⋯x_{2k-1}`, `top_{2k-1} = 0`, and FULL symplectic rank `2k` at degree `2k - 2` (proves degree-`n` attacks on `MC(f_n) ≥ n` must reach degree `≤ n - 3`). |
| `[WALL]` | `theorem` | `rimWall43C_bivector_dim_3_at_D5` | [GaloisHodgeDet3.lean:L1651](Track43/GaloisHodgeDet3.lean#L1651) | **Rim Wall 43C (`D = 5, N = 8`):** Explicit `4`-AND non-tree circuit achieving pure `5`-blade `x_0⋯x_4` and `3 × 3` identity matrix of annihilated derivatives (`dim ℬ = 3 = D - 2 > ⌊5/2⌋ = 2`, proving `dim ℬ ≤ D - 2` is tight). |

---

### Module 5 — `Track43.lean` (Reverse Compilation `MC → B₂`, Exact `B₂` Witnesses, & Zero-Hypothesis Master Capstone)

| Tag | Kind | Declaration Name(s) | Location(s) | Role / Statement Summary |
|---|---|---|---|---|
| `[BRIDGE]` | `theorem` | `mcCircuit_to_b2Circuit` | [Track43.lean:L258](Track43.lean#L258) | Reverse compilation (`0 < n`): every `{AND, XOR, 1}` circuit compiles into a full 16-gate `B₂` circuit with identical `nonlinearGateCount = mcSize`. |
| `[WITNESS]` | `theorem` | `pureBladeTarget_b2_nl_le`, `bivDimTarget3_b2_nl_le`, `s1SingleTarget3_b2_nl_le` | [L272](Track43.lean#L272), [L279](Track43.lean#L279), [L287](Track43.lean#L287) | Formal matching `B₂` nonlinear-gate upper bounds completing exact `MC = B₂ NL = D` (Flagship 2), `= 3` (Flagship 3, `D = 3`), and `= 4` (Flagship 6, `D = 3`). |
| `[CAPSTONE]` | `theorem` | `track43_master_capstone` | [Track43.lean:L304](Track43.lean#L304) | Zero-hypothesis umbrella capstone bundling ALL 8 Flagships (1–8, both `MCCircuit` and full-`B₂` `nonlinearGateCount`, plus matching `MC` and `B₂` upper-bound witnesses) and Sharpness Rim Walls 43A–43C. |

---

## 2. Honest Scope Matrix & Non-Claims

| Front / Result | Exact Proved Scope | Explicit Boundaries & Open Gaps |
|---|---|---|
| **Front A (Mixed-Diff Bivector Engine, Flagships 1–3)** | Universal `(D - 1)`-AND / `B₂` mixed-difference & double-contraction theorem (`∃ S, S.card ≤ D - 2` for `D ≥ 3`) for ALL `D ≥ 1`; exact single-output pure-blade `MC = B₂ NL = D` at `N = D + 2` (`∀ D ≥ 4`, with formal `MC` & `B₂` witnesses); pure-blade projected-dimension `MC, B₂ NL ≥ D` at `N = 2D - 1` (`∀ D ≥ 3`, exact `MC = B₂ NL = 3` at `D = 3`); tightness Rim Wall 43C (`3 × 3` identity derivative block at `D = 5`). | Applies at degree limit `MC ≤ D - 1` (`s = 0` spare gates). At `N = D + 2`, `MC = D = N - 2` remains strictly below the single-output `n - 1` barrier. |
| **Front B (`s = 1` Exterior Dichotomy & Multi-Output `D + m`, Flagships 4–8)** | Universal `s = 1` dichotomy for ALL `N ≥ 1, D ≥ 2` (`MC, B₂ NL ≤ D` ⇒ linear divisor OR essential dimension `≤ D + 2`); universal multi-output `MC, B₂ NL ≥ D + m` (`+2` past the `D + m - 2` Boyar–Find filtration generalization, `+1` past Track 38); single-output `N = D + 3` family (`MC, B₂ NL ≥ D + 1`, exact `MC = B₂ NL = 4` at `D = 3, N = 6`); multi-output disjoint family (`N = r(D + 3)`, `MC, B₂ NL ≥ D + r`); shared-variable `GF(2^m)` Hodge-dual family (`N = 3m = D + 3`, `MC, B₂ NL ≥ 4m - 3 = D + m`, `∀ m ≥ 2`). | **Does NOT break the single-output `MC(f_n) ≥ n` barrier** for an infinite family of single-output functions (`s1SingleTarget` gives `D + 1 = N - 2` at `N = D + 3`; note Çalık–Turan–Peralta §4.3 achieves `MC = 6` at `D = 4, N = 6 = D + 2` via non-dichotomy mechanisms). Flagship 5 requires full-domain degree `≤ D`, so it does NOT apply directly at `D = N - 3` to total extensions of concrete modular multiplication (`p = 253, 509`, whose `(N - 2)`-face XORs are already nonzero — `0xec` and `0x1f2` when bit 2 of both operands is fixed to `0` — forcing degree `≥ N - 2`). |
| **Front C (Sharpness Rim Walls 43A–43C)** | Constructs explicit circuits showing (A) in every even dimension `N = 2k` (`k ≥ 2`), an `(N - 2)`-AND (`s = 1`) circuit realizes the full-rank symplectic form `∑ e_{2j} ∧ e_{2j+1}` in `Λ^{N-2}`, (B) in every even dimension `N = 2k` (`k ≥ 1`), an `(N - 1)`-AND circuit realizes `(top_{2k} = monom univ, top_{2k-1} = 0, full-rank-2k symplectic form at deg 2k - 2)`, and (C) at `D = 5, N = 8`, a `4`-AND circuit realizes pure `5`-blade `x_0⋯x_4` and a `3 × 3` identity derivative block. | Rim Walls 43A and 43B prove constructive achievability of those specific canonical full-rank symplectic patterns in even dimensions; universal exclusions across arbitrary non-canonical forms or odd dimensions would require additional normal-form and odd-dimensional arguments, and Rim Wall 43B does not rule out degree-`≤ n - 3` or `s ≥ 2` attacks. |

---

## 3. Complete Verbatim `#print axioms` Verification Output (All 179/179 Public Declarations)

Verified via `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 7 env LEAN_NUM_THREADS=1 lake env lean` (exit code `0`). Every single one of the **179/179** public declarations depends strictly on a subset of `[propext, Classical.choice, Quot.sound]`:

```text
'RhoFloor.Frontier.Track43.PolyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mem_polyLt_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mem_polyLt_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLt_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLe_le_polyLt_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLt_mul_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLe_mul_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLt_subst_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_zero_fun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_monom_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_polyLt_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLe_restrict_last_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.polyLt_restrict_last_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.lastDir' does not depend on any axioms
'RhoFloor.Frontier.Track43.boolDiff_lastDir_indep_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_lastDir_subst_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_evalLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_add_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_smul_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.Annihilates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_linProdOn_of_ann' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.upperPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.Biv' does not depend on any axioms
'RhoFloor.Frontier.Track43.contractBiv2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.card_erase2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.card_erase4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv2_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv4_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv2_zero_of_lt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv4_zero_of_lt_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivGet' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivGet_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivGet_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.rowAdd1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivRowAdd1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivRowAdd1_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivRowAdd1_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivRowAdd1_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.annihilates_rowAdd1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_rowAdd1_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_rowAdd1_eq_of_notMem_t' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_rowAdd1_split_r0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProd_rowAdd1_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.erase2_eq_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.erase2_insert_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv2_rowAdd1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv4_rowAdd1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.exists_rowReduce_biv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.liftBiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.liftBivLin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.basisBivLast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.liftBiv_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mcProgram_mixed_diff_bivector' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mcCircuit_mixed_diff_bivector' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.b2Circuit_mixed_diff_bivector' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.zeroFace' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_monom_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_monom_eq_zero_of_not_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.unitDir' does not depend on any axioms
'RhoFloor.Frontier.Track43.restrictFirst' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track43.embedFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_unitDir' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_monom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.boolDiff_unitDir_monom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_mem_polyLt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_linProdOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_contractBiv2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.restrictFirst_contractBiv4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.annihilates_extra_and_det_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.rowSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivRowSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivRowSwap_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProd_rowSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_rowSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv2_rowSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.contractBiv4_rowSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.idMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_idMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.linProdOn_idMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.exists_biv_to_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_contractBiv2_idMat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.singleBiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.biv_eq_singleBiv_of_contractBiv2_idMat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.pureBladeTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.pureBladeTarget_z2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.pureBladeTarget_mc_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.pureBladeTarget_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.pureBladeTarget_mc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivDimTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivDimTarget_z2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivDimTarget_mc_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivDimTarget_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivDimTarget3_mc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_smul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_mul_self_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gateQuad_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gateQuad_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_mul_gateQuad_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.evalLin_mul_linProdOn_of_comb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.eval_snoc_decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.eval_snoc_false_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.subst_polyLe_of_deg1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.subst_polyLe_of_deg2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.exists_row_linDep_of_linProd_mem_polyLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.mcAffine_castLen_eval_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mcCircuit_s1_exterior_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.b2Circuit_s1_exterior_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mc_ge_add_of_s1_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.b2_nl_ge_add_of_s1_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_monom_eq_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_evalLin_mul_monom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_evalLin_mul_compl3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_boolDiff_monom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.faceSum_zeroFace_boolDiff_compl3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1Triple0' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track43.s1Triple1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track43.s1TripleStep' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track43.s1Triple0_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1Triple1_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1TripleStep_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SingleTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SinglePoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SingleTarget_z2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SinglePoly_mem_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SinglePoly_no_divisor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SinglePoly_full_ess' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SingleTarget_mc_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SingleTarget_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SingleTarget3_mc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.blockIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.blockIdx_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.blockIdx_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.blockIdx_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.blockIdx_inj_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1MultiDisjointTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1MultiDisjointTarget_mc_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1MultiDisjointTarget_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx_ne_of_slot_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.gIdx_triple_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.galoisHodgeDet3Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.galoisHodgeDet3Target' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.galoisHodgeDet3Target_z2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.galoisHodgeDet3Target_mc_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.galoisHodgeDet3Target_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.rimWall43A_lambda_N_sub_2_full_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.rimWall43B_deg_n_top3_layers_full_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track43.rimWall43C_bivector_dim_3_at_D5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.mcCircuit_to_b2Circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.pureBladeTarget_b2_nl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.bivDimTarget3_b2_nl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.s1SingleTarget3_b2_nl_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track43.track43_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 4. Verbatim Independent Python Verifier Transcript (`verify_track43.py`)

Command: `taskset -c 7 python3 -W error -B rhofloor/sketches/frontier_tracks/track43_mixed_diff_s1_exterior_and_single_output_mc/verify_track43.py` (exit code `0`, zero warnings):

```text
[PASS] Flagship 1: Verified adapted contractBiv2/contractBiv4 & dim(B) <= D-2 on 45 (N=D+2) + 16 (N=2D-1) degree-D (D-1)-AND circuits (18 circuits with 846 nonzero ordered-pair double contractions; pureBladeTarget D=4,5 rejected).
[PASS] Flagship 2: Verified pureBladeTarget D (D=4,5,6): pure D-blade, Delta_{y0}Delta_{y1}=0, exact D-AND witness.
[PASS] Flagship 3: Verified bivDimTarget D (D=3,4,5): exact e_0^e_{j+1} bivectors, all wedges & double diffs zero (non-shared negative control caught), dim(B)=D-1>D-2, exact 3-AND at D=3.
[PASS] Flagship 4: Verified s=1 dichotomy on 80 degree-D D-AND circuits (D=3,4, N=D+3; Branch1=80, Branch2=80, Branch2-only div=0 ess=6, Branch1-only D=5 N=8 div=2 ess=8, violations=0).
[PASS] Flagship 5: Verified direct prefix extraction & s=1 dichotomy on 45 (D+m-1)-AND multi-output circuits (15 with exact extracted degree D).
[PASS] Flagships 6 & 7: Verified s1SingleTarget D (D=3..7, exact 4-AND at D=3) & s1MultiDisjointTarget (D=3, r=2).
[PASS] Flagship 8: Verified galoisHodgeDet3Target m (m=2,3,4; N=6,9,12; MC >= 5,9,13) for ALL nonzero c.
[PASS] Rim Walls 43A (k=2..4), 43B (k=1..4), 43C (D=5, dim B=3), & negative controls verified 100%.
ALL TRACK 43 INDEPENDENT VERIFICATION CHECKS PASSED (0 FAILURES).
```
