# Track 51 · Lean status

Lean 4.36.0 and Mathlib v4.36.0. The following runs used the `rhofloor` directory of the dedicated Track 51 worktree. All six Track 51 submodules and the umbrella were rebuilt after moving their compiled objects aside. The command also names the two requested dependency targets. No unrelated project target was requested.

## Source inventory

The seven files total 5,932 lines and declare 173 public names in source. This counts 37 theorems, 67 lemmas, 65 definitions and four structures. The 32 capstone conjuncts are stated in full. The other four component theorems are intermediate reduction and kernel bounds.

| File | Lines | Public | Private | SHA-256 |
|---|---:|---:|---:|---|
| AllSExterior.lean | 1526 | 26 | 91 | efeb4e88003e645af4e2064c7c47b6cd177ccdfc47b6462cd1605b1076697fa2 |
| CubicPowerAndMoore5.lean | 1744 | 80 | 65 | 6385edd9ceeb3389580b166f659fcfd3f0966c8e263aae961cf79a6d0ed49620 |
| HyperbolicDim2kSub1.lean | 772 | 19 | 24 | e2c08c9f39a557a4b61ab2b619dd47ad87c6e2d037f8a8992f56b097faf46f3e |
| Q5Window6To9.lean | 798 | 14 | 36 | 98c58881ef9bd1d9e11a5976ea16c43af79113cb6253d5ec1f134d0bbf2e8f84 |
| RectBlockInverseCore.lean | 247 | 10 | 1 | 7b15971ed19c625746762436988c91e39edc6020b14b0e8e6e8d99a6190f4244 |
| RimWalls.lean | 583 | 23 | 41 | ea19645de8736e8c555b8372e68ee09ef38a12b24016f7d3e044a237a628bc72 |
| Track51.lean | 262 | 1 | 0 | 991e8acb4d950a40d9bd802e3af569c722f4405282b65a049a2d35934433a25b |

All names below are relative to `RhoFloor.Frontier.Track51`. The inventory counts declarations written in source. The separate environment pass includes generated projections, recursors and equation lemmas.

### AllSExterior.lean

- def `AllSExterior.lean:24 bits`
- def `AllSExterior.lean:25 asBool`
- def `AllSExterior.lean:26 pull`
- lemma `AllSExterior.lean:28 bits_asBool`
- lemma `AllSExterior.lean:31 asBool_bits`
- lemma `AllSExterior.lean:34 bits_pull`
- lemma `AllSExterior.lean:37 bits_xor`
- lemma `AllSExterior.lean:40 pull_diff`
- lemma `AllSExterior.lean:48 dual_eval`
- lemma `AllSExterior.lean:52 poly_pull`
- lemma `AllSExterior.lean:112 compile_affine`
- lemma `AllSExterior.lean:119 peel_circuit`
- lemma `AllSExterior.lean:137 ker_chart`
- theorem `AllSExterior.lean:176 restrict_spare_gates`
- lemma `AllSExterior.lean:269 lift_drop`
- theorem `AllSExterior.lean:304 mcCircuit_all_s_exterior_dichotomy`
- theorem `AllSExterior.lean:369 prefix_lower_bound`
- lemma `AllSExterior.lean:452 output_degree`
- theorem `AllSExterior.lean:460 mc_and_b2_nl_ge_add_s_of_exterior_obstruction`
- theorem `AllSExterior.lean:492 rimWall51C`
- def `AllSExterior.lean:513 blade2`
- def `AllSExterior.lean:516 smallEss`
- lemma `AllSExterior.lean:520 pair_li`
- lemma `AllSExterior.lean:529 extend_pair`
- theorem `AllSExterior.lean:1476 mcCircuit_s2_exterior_dichotomy`
- theorem `AllSExterior.lean:1510 mc_and_b2_nl_ge_add_one_of_s2_obstruction`

### CubicPowerAndMoore5.lean

- def `CubicPowerAndMoore5.lean:25 sqMap`
- def `CubicPowerAndMoore5.lean:32 shear`
- def `CubicPowerAndMoore5.lean:68 moorePair`
- def `CubicPowerAndMoore5.lean:70 pairing`
- theorem `CubicPowerAndMoore5.lean:104 moorePair_kernel_le_two`
- lemma `CubicPowerAndMoore5.lean:117 moorePair_dimension`
- def `CubicPowerAndMoore5.lean:148 cubic`
- lemma `CubicPowerAndMoore5.lean:150 cubic_degree`
- lemma `CubicPowerAndMoore5.lean:171 cubic_polar`
- lemma `CubicPowerAndMoore5.lean:185 cubic_contraction_bound`
- lemma `CubicPowerAndMoore5.lean:201 drop_on_chart`
- theorem `CubicPowerAndMoore5.lean:253 cubic_mc_lower`
- def `CubicPowerAndMoore5.lean:267 basisFunctional`
- lemma `CubicPowerAndMoore5.lean:271 basisFunctional_ne`
- theorem `CubicPowerAndMoore5.lean:284 gf2_x7_mc_and_b2_nl_ge`
- def `CubicPowerAndMoore5.lean:301 tracePower`
- theorem `CubicPowerAndMoore5.lean:304 gf2_tr_x7_mc_and_b2_nl_ge`
- theorem `CubicPowerAndMoore5.lean:321 gf2_x7_subfield_wall`
- def `CubicPowerAndMoore5.lean:345 moore`
- def `CubicPowerAndMoore5.lean:411 basisVec`
- def `CubicPowerAndMoore5.lean:434 dualANF`
- lemma `CubicPowerAndMoore5.lean:437 dualANF_degree`
- def `CubicPowerAndMoore5.lean:479 mooreANF`
- def `CubicPowerAndMoore5.lean:677 moore5HodgeFunc`
- theorem `CubicPowerAndMoore5.lean:691 gf2_moore5_hodge_mc_and_b2_nl_ge`
- def `CubicPowerAndMoore5.lean:707 single`
- lemma `CubicPowerAndMoore5.lean:709 single_bound`
- theorem `CubicPowerAndMoore5.lean:725 gf2_moore5_single_mc_and_b2_nl_ge`
- theorem `CubicPowerAndMoore5.lean:734 five_partite_blade`
- structure `CubicPowerAndMoore5.lean:769 Five`
- def `CubicPowerAndMoore5.lean:780 Five.plus`
- def `CubicPowerAndMoore5.lean:787 Five.val`
- def `CubicPowerAndMoore5.lean:846 Five.table`
- def `CubicPowerAndMoore5.lean:847 Five.poly`
- lemma `CubicPowerAndMoore5.lean:849 Five.poly_degree`
- lemma `CubicPowerAndMoore5.lean:894 Five.no_blade`
- lemma `CubicPowerAndMoore5.lean:902 Five.full`
- structure `CubicPowerAndMoore5.lean:916 Skew`
- def `CubicPowerAndMoore5.lean:926 Skew.pf`
- def `CubicPowerAndMoore5.lean:928 Skew.pole`
- lemma `CubicPowerAndMoore5.lean:936 Skew.add_right`
- lemma `CubicPowerAndMoore5.lean:939 Skew.zero_left`
- lemma `CubicPowerAndMoore5.lean:943 Skew.pole_at`
- lemma `CubicPowerAndMoore5.lean:949 Skew.away`
- def `CubicPowerAndMoore5.lean:957 minor2`
- def `CubicPowerAndMoore5.lean:959 pureSkew`
- structure `CubicPowerAndMoore5.lean:965 Blocks`
- def `CubicPowerAndMoore5.lean:976 Blocks.form`
- def `CubicPowerAndMoore5.lean:984 Blocks.outside`
- def `CubicPowerAndMoore5.lean:986 Blocks.within`
- lemma `CubicPowerAndMoore5.lean:988 Blocks.oo`
- lemma `CubicPowerAndMoore5.lean:991 Blocks.ee`
- lemma `CubicPowerAndMoore5.lean:994 Blocks.oe`
- lemma `CubicPowerAndMoore5.lean:997 Blocks.eo`
- lemma `CubicPowerAndMoore5.lean:1000 Blocks.left`
- lemma `CubicPowerAndMoore5.lean:1004 Blocks.right`
- lemma `CubicPowerAndMoore5.lean:1008 Blocks.radical`
- lemma `CubicPowerAndMoore5.lean:1012 Blocks.mate`
- lemma `CubicPowerAndMoore5.lean:1018 Blocks.pf_pair`
- lemma `CubicPowerAndMoore5.lean:1023 Blocks.pf_mixed`
- lemma `CubicPowerAndMoore5.lean:1027 Blocks.pf_left`
- lemma `CubicPowerAndMoore5.lean:1031 Blocks.pf_right`
- lemma `CubicPowerAndMoore5.lean:1036 Blocks.col_reduce`
- lemma `CubicPowerAndMoore5.lean:1096 Blocks.pf_three`
- lemma `CubicPowerAndMoore5.lean:1101 Blocks.pf_contract`
- lemma `CubicPowerAndMoore5.lean:1252 Blocks.basis_out`
- def `CubicPowerAndMoore5.lean:1262 oddFive`
- structure `CubicPowerAndMoore5.lean:1324 Lace`
- def `CubicPowerAndMoore5.lean:1352 Lace.extra`
- def `CubicPowerAndMoore5.lean:1353 Lace.target`
- def `CubicPowerAndMoore5.lean:1595 consecutive`
- lemma `CubicPowerAndMoore5.lean:1602 consecutive_within`
- def `CubicPowerAndMoore5.lean:1609 stagger`
- def `CubicPowerAndMoore5.lean:1616 weave`
- def `CubicPowerAndMoore5.lean:1661 sparseFive`
- theorem `CubicPowerAndMoore5.lean:1666 sparse_exterior`
- def `CubicPowerAndMoore5.lean:1681 s2SingleTarget`
- theorem `CubicPowerAndMoore5.lean:1684 s2SingleTarget_mc_and_b2_nl_ge`
- def `CubicPowerAndMoore5.lean:1695 s2MultiDisjointTarget`
- theorem `CubicPowerAndMoore5.lean:1707 s2MultiDisjointTarget_mc_and_b2_nl_ge`

### HyperbolicDim2kSub1.lean

- lemma `HyperbolicDim2kSub1.lean:22 add_twice`
- lemma `HyperbolicDim2kSub1.lean:26 two_cases`
- lemma `HyperbolicDim2kSub1.lean:31 sat_value`
- lemma `HyperbolicDim2kSub1.lean:38 freq_lt_outside`
- lemma `HyperbolicDim2kSub1.lean:46 sat_translate`
- theorem `HyperbolicDim2kSub1.lean:74 f2_odd_cover_vs_coset_rigidity`
- lemma `HyperbolicDim2kSub1.lean:92 lagrangian_inf_perp`
- lemma `HyperbolicDim2kSub1.lean:102 flat_size`
- lemma `HyperbolicDim2kSub1.lean:106 incidence_sum`
- lemma `HyperbolicDim2kSub1.lean:112 sheet_recenter`
- lemma `HyperbolicDim2kSub1.lean:118 sheet_at_point`
- lemma `HyperbolicDim2kSub1.lean:124 sheet_phase_on`
- lemma `HyperbolicDim2kSub1.lean:131 shift_equiv`
- lemma `HyperbolicDim2kSub1.lean:171 overlap_at`
- def `HyperbolicDim2kSub1.lean:458 parityGroup`
- def `HyperbolicDim2kSub1.lean:461 fiberGroup`
- theorem `HyperbolicDim2kSub1.lean:525 f2_odd_cover_dim_2k_zero_slack_and_caps`
- theorem `HyperbolicDim2kSub1.lean:725 f2_odd_cover_satSpace_finrank_le_2k_sub_1`
- theorem `HyperbolicDim2kSub1.lean:766 q5_19_satSpace_finrank_le_3`

### Q5Window6To9.lean

- def `Q5Window6To9.lean:22 originSheets`
- def `Q5Window6To9.lean:25 ell`
- def `Q5Window6To9.lean:28 half`
- def `Q5Window6To9.lean:31 equator`
- def `Q5Window6To9.lean:33 shiftMap`
- def `Q5Window6To9.lean:38 shifted`
- lemma `Q5Window6To9.lean:123 shifted_geom`
- lemma `Q5Window6To9.lean:134 shifted_inter`
- lemma `Q5Window6To9.lean:145 ell_le_freq`
- def `Q5Window6To9.lean:148 side`
- theorem `Q5Window6To9.lean:155 f2_odd_cover_same_ruling_hits`
- theorem `Q5Window6To9.lean:186 f2_odd_cover_half_split_bomb`
- theorem `Q5Window6To9.lean:725 ip_f2_b5_affine19_mult_le_9`
- theorem `Q5Window6To9.lean:790 ip_f2_b5_affine19_window_6_9`

### RectBlockInverseCore.lean

- def `RectBlockInverseCore.lean:16 cornerIndex`
- def `RectBlockInverseCore.lean:22 blockInverseUnit`
- theorem `RectBlockInverseCore.lean:26 blockInverseUnit_mul_inv`
- theorem `RectBlockInverseCore.lean:32 blockInverseUnit_corner`
- theorem `RectBlockInverseCore.lean:41 blockInverseUnit_surjective`
- theorem `RectBlockInverseCore.lean:52 ab_3plus1_transvection_wall`
- theorem `RectBlockInverseCore.lean:88 ab_3plus1_solved`
- theorem `RectBlockInverseCore.lean:113 exists_quad_matrix_shift`
- theorem `RectBlockInverseCore.lean:143 exists_li_quad_shift_li`
- theorem `RectBlockInverseCore.lean:171 matmul_mm_codim4_avoids_rank_m_sub_2`

### RimWalls.lean

- def `RimWalls.lean:23 evenIdx`
- def `RimWalls.lean:24 oddIdx`
- def `RimWalls.lean:26 pairSum`
- theorem `RimWalls.lean:182 rimWall51A`
- def `RimWalls.lean:209 coord`
- def `RimWalls.lean:211 aux0`
- def `RimWalls.lean:212 aux1`
- def `RimWalls.lean:213 q0`
- def `RimWalls.lean:214 q1`
- def `RimWalls.lean:215 q2`
- def `RimWalls.lean:216 q3`
- def `RimWalls.lean:218 hEight`
- def `RimWalls.lean:220 program8`
- def `RimWalls.lean:234 hEightCircuit`
- lemma `RimWalls.lean:245 hEight_eval`
- lemma `RimWalls.lean:352 hEight_degree`
- lemma `RimWalls.lean:452 hEight_no_linear`
- def `RimWalls.lean:470 yShift`
- lemma `RimWalls.lean:528 hEight_kernel`
- def `RimWalls.lean:538 hEightLeft`
- def `RimWalls.lean:539 hEightRight`
- lemma `RimWalls.lean:541 hEight_blade`
- theorem `RimWalls.lean:561 rimWall51B`

### Track51.lean

- theorem `Track51.lean:25 track51_master_capstone`

## Build transcript

```text
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 7 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track43 RhoFloor.Frontier.Track46 RhoFloor.Frontier.Track51.AllSExterior RhoFloor.Frontier.Track51.RimWalls RhoFloor.Frontier.Track51.CubicPowerAndMoore5 RhoFloor.Frontier.Track51.HyperbolicDim2kSub1 RhoFloor.Frontier.Track51.Q5Window6To9 RhoFloor.Frontier.Track51.RectBlockInverseCore RhoFloor.Frontier.Track51
Running as unit: run-p3164777-i19984623.scope; invocation ID: 07fbcabd15134ff7ad966d76badc02f5
✔ [6392/6415] Built RhoFloor.Frontier.Track51.AllSExterior (12s)
✔ [6402/6419] Built RhoFloor.Frontier.Track51.RimWalls (14s)
✔ [6406/6419] Built RhoFloor.Frontier.Track51.CubicPowerAndMoore5 (8.2s)
✔ [6410/6419] Built RhoFloor.Frontier.Track51.RectBlockInverseCore (1.8s)
✔ [6414/6419] Built RhoFloor.Frontier.Track51.HyperbolicDim2kSub1 (7.4s)
✔ [6416/6419] Built RhoFloor.Frontier.Track51.Q5Window6To9 (4.0s)
✔ [6418/6419] Built RhoFloor.Frontier.Track51 (1.2s)
Build completed successfully (6419 jobs).
```

## Dependency audit

The environment returned 307 non-internal names in the Track 51 namespace. All 173 public source declarations are included. The standalone check used `#print axioms` on 305 names, including every public declaration written in source. For the two compiler-generated pattern matchers it called `Lean.collectAxioms` directly, avoiding the compiler warning for referring to an unstable matcher by identifier. The full audit has no warnings. All dependencies are subsets of the standard three. Each of the 32 component statements in the capstone and the capstone itself uses precisely `[propext, Classical.choice, Quot.sound]`. Of the 307 names, 237 use the full triple, 13 use only `propext` and `Quot.sound`, three use only `propext` and 54 use none.

### Reproduction

Create `.lake/Names51.lean` with the following contents.

```lean
import RhoFloor.Frontier.Track51
open Lean
run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc n _ =>
    if (`RhoFloor.Frontier.Track51).isPrefixOf n && !n.isInternal then acc.push n else acc
  for n in names.qsort Name.quickLt do
    IO.println s!"{n}"
```

Generate the standalone file in bytewise name order. The first output line of the enumeration command is the scope identifier. Filtering keeps only names.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 7 env LEAN_NUM_THREADS=1 lake env lean .lake/Names51.lean >.lake/names51.log 2>&1
{
  echo 'import RhoFloor.Frontier.Track51'
  grep '^RhoFloor' .lake/names51.log | LC_ALL=C sort | grep -v 'match_1$' | sed 's/^/#print axioms /'
  cat <<'LEAN'
open Lean in
run_cmd do
  for n in [`RhoFloor.Frontier.Track51.Five.val.match_1, `RhoFloor.Frontier.Track51.moore.match_1] do
    let ax ← collectAxioms n
    IO.println s!"'{n}' depends on axioms: {ax.toList}"
LEAN
} >.lake/Track51Audit.lean
```

### Exact transcript

<!-- dependencies -->
```text
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 7 env LEAN_NUM_THREADS=1 lake env lean .lake/Track51Audit.lean
Running as unit: run-p3175385-i19989456.scope; invocation ID: 36d87e5635f74e08823b2c4b116cbfa6
'RhoFloor.Frontier.Track51.Blocks' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.basis_out' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.col_reduce' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.e' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.ee' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.ei' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.eo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.mate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.mk' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.mk.congr_simp' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.mk.inj' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.mk.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track51.Blocks.mk.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.ne' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.o' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.oe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.oi' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.oo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.outside' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.outside.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.pf_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.pf_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.pf_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.pf_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.pf_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.pf_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.radical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.rec' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track51.Blocks.right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Blocks.within' does not depend on any axioms
'RhoFloor.Frontier.Track51.Five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.cycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.no_blade' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.plus.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.poly.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.poly_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.table' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.val' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Lace' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.B' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.Bq' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.Bt' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.C' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.Cp' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.Cq' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.a' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.ab' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.ac' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.al' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.b' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.bc' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.bl' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.c' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.coverB' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.coverC' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.ea' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.eb' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.extra' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Lace.extra.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Lace.l' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.mk' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.mk.inj' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.mk.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track51.Lace.mk.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.oa' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.ob' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.q' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.rec' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track51.Lace.target' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Lace.target.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.alt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.away' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.mk.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.pf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.pf.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.pole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.pole.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.pole_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.s' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.sym' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Skew.zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ab_3plus1_solved' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ab_3plus1_transvection_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.add_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.asBool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.asBool.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.asBool_bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.aux0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.aux0.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.aux1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.aux1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.basisFunctional' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.basisFunctional_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.basisVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.basisVec.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.bits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.bits.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.bits_asBool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.bits_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.bits_xor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.blade2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.blockInverseUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.blockInverseUnit.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.blockInverseUnit_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.blockInverseUnit_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.blockInverseUnit_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.compile_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.consecutive.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.consecutive.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.consecutive_within' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.coord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.coord.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.cornerIndex' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.cornerIndex.congr_simp' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.cornerIndex.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.cubic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.cubic_contraction_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.cubic_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.cubic_mc_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.cubic_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.drop_on_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.dualANF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.dualANF.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.dualANF_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.dual_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ell' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ell.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ell_le_freq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.equator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.evenIdx' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.evenIdx.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.exists_li_quad_shift_li' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.exists_quad_matrix_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.extend_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.f2_odd_cover_dim_2k_zero_slack_and_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.f2_odd_cover_half_split_bomb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.f2_odd_cover_same_ruling_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.f2_odd_cover_satSpace_finrank_le_2k_sub_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.f2_odd_cover_vs_coset_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.fiberGroup' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.fiberGroup.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.five_partite_blade' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.flat_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.freq_lt_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.gf2_moore5_hodge_mc_and_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.gf2_moore5_single_mc_and_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.gf2_tr_x7_mc_and_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.gf2_x7_mc_and_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.gf2_x7_subfield_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEightCircuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEightLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEightRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight_blade' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.hEight_no_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.incidence_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ip_f2_b5_affine19_mult_le_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ip_f2_b5_affine19_window_6_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.ker_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.lagrangian_inf_perp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.lift_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.matmul_mm_codim4_avoids_rank_m_sub_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.mcCircuit_all_s_exterior_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.mcCircuit_s2_exterior_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.mc_and_b2_nl_ge_add_one_of_s2_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.mc_and_b2_nl_ge_add_s_of_exterior_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.minor2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.minor2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moore' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moore.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moore.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moore.eq_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moore5HodgeFunc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moore5HodgeFunc.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.mooreANF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.mooreANF.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moorePair' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.moorePair.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.moorePair_dimension' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.moorePair_kernel_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.oddFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.oddFive.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.oddIdx' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.oddIdx.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.originSheets' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.output_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.overlap_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pairSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pairSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pair_li' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pairing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.parityGroup' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.parityGroup.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track51.peel_circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.poly_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.prefix_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.program8' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.program8.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pull.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pull_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pureSkew' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.pureSkew.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.q0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.q1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.q2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.q3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.q5_19_satSpace_finrank_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.restrict_spare_gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.rimWall51A' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.rimWall51B' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.rimWall51C' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.s2MultiDisjointTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.s2MultiDisjointTarget.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.s2MultiDisjointTarget_mc_and_b2_nl_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track51.s2SingleTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.s2SingleTarget.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.s2SingleTarget_mc_and_b2_nl_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sat_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sat_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shear.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sheet_at_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sheet_phase_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sheet_recenter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shiftMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shiftMap.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shift_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shifted_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.shifted_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.side' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.single' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.single.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.single_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.smallEss' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sparseFive' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sparseFive.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sparse_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.sqMap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.stagger' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.stagger.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.tracePower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.tracePower.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.track51_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.two_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.weave' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.weave.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.yShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.yShift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track51.Five.val.match_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track51.moore.match_1' depends on axioms: []
```
<!-- end dependencies -->

## Independent verification

The standard-library checker computes its own examples. It does not import or execute the Stage 1 probe. Its finite checks are regression tests for the universally quantified Lean proofs. It also validates the immutable SHA-256 digests, module lengths, public inventory, dependency allowlist, capstone names, raw hygiene and every named source anchor in the three Stage 2 documents.

```text
$ taskset -c 7 python3 -W error -B sketches/frontier_tracks/track51_neon_s2_dichotomy_and_q5_rect68/verify_track51.py
A1/A2  277 direct tests (blade hits=1) and [142, 118, 100, 110] orig-deg<=D restriction tests (hi-ess=[1, 1, 1, 1]) for s=1..4
A4a/b  n=6..12, all shears and pairing kernels, even subfields, cubic n>=7, Moore-5 n=11,12
A4c    N=8..16, all first masks, r=1..4, all output masks and partite control
51A-C  all s-spaces for s=1..3, h8 truth table (ess 13, div1 0), blade and ceiling controls
B1/B2  504 inverse pairs, both pencil orientations, all binary 4x4 shifts, square and (6,8) controls
H1/H4  b=3, verified 6 sheets on 36 zeros, dim V_s=3, coset checks=0
H1/H4  b=3, verified 7 sheets on 36 zeros, dim V_s=2, coset checks=36
H1/H4  b=5, verified 31 sheets on 528 zeros, dim V_s=5, coset checks=0
H2/H3  exact partition and strict margins for 65534 pairs, k=2..16
H5     k_lin=10..17 closed, four Fano cases checked, k_lin=9 survives the first bound
Audit  7 Lean files, 173 public source declarations, 307 names, 32 conjuncts, 337 exact anchors
Audit  three pristine Stage 1 digests, zero forbidden matches or local URLs
Track 51 verification passed.
```
