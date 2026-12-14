# Track 55 • Lean verification record

The source baseline is commit `32b92beca8f9ac0b8480852d8b780cc8adbc11fb` on `track55/neon-leapA-connected-flags-and-gct`. The three Stage 1 files retain these SHA-256 values.

| File | SHA-256 |
| --- | --- |
| SKETCH.md | 577af18384b9ea7d5cee0f0a149b611eec3ddb264566e9e2604795a580105837 |
| WISH_PROOFS.md | a1dbefdcf5c1e54a0967368944535fb13c22112fb64bc0233c5780ee46a0d23f |
| probe_track55.py | 42bae98fb5de14b9dc1ea2b1b8e02bdd0192415dca5abcb2e9c4d4e7daaef29f |

## Lean 4.36.0 inventory

| File | Lines | Explicit declarations | Additional non-private constants | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Track55.lean | 135 | 1 | 0 | c89c4e56ca79cad00496af3223acaf19c1e9e8ab8e926f553817a5f7251583f0 |
| Track55CommutatorKoszulAndAbsF.lean | 961 | 115 | 41 | ef1e881b2286ca456d62f0c22feafe0af2bd340aa25d2ddf8c2626c07d2d076e |
| Track55DegDAnalyticRank.lean | 1184 | 124 | 90 | fc9636fd2364aab245ba542bf1dd855f2b82d254141160557873a52b0ba72271 |
| Track55GCTMultiplicityGaps.lean | 1167 | 247 | 111 | e000f3dd086d7f412d61872bb268931482873a405b6ccb0668d7c098e17290b5 |

The inventory contains 3,447 source lines and 487 declarations. The 242 additional names include projections, recursors, equation lemmas and auxiliary proof declarations. Enumeration uses the module of origin, including `Fin.consEquiv.eq_1` and `Module.finBasis.congr_simp`. The full audit covers all 729 non-private constants. Of these, 61 use no axioms, 73 use only `propext`, 7 only `Quot.sound`, 69 both of those, and 519 use those two plus `Classical.choice`.

## Build

Run from the rhofloor directory with the prebuilt Mathlib cache. Each module was compiled with warning promotion. The combined log lists its latest successful compilation in dependency order, followed by the four-target Lake build. The last pass rebuilt all four modules cleanly. Identifiers and elapsed times are specific to this run.

<!-- commands -->
```bash
set -e
for name in Track55DegDAnalyticRank Track55CommutatorKoszulAndAbsF Track55GCTMultiplicityGaps Track55; do
  echo "-- $name"
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "RhoFloor/Frontier/$name.lean" -o ".lake/build/lib/lean/RhoFloor/Frontier/$name.olean"
  echo "exit 0"
done
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track55DegDAnalyticRank RhoFloor.Frontier.Track55CommutatorKoszulAndAbsF RhoFloor.Frontier.Track55GCTMultiplicityGaps RhoFloor.Frontier.Track55
echo "exit 0"
```

<!-- build -->
```text
-- Track55DegDAnalyticRank
Running as unit: run-p3765556-i20514497.scope; invocation ID: da1c0ec873a746dcaeb1e0189cb36a3e
exit 0
-- Track55CommutatorKoszulAndAbsF
Running as unit: run-p3766609-i20514508.scope; invocation ID: 86a72b02faa0492ba4127a27a4b809e1
exit 0
-- Track55GCTMultiplicityGaps
Running as unit: run-p3768077-i20514558.scope; invocation ID: 09226af705a84fd6935b07a517f8f2a4
exit 0
-- Track55
Running as unit: run-p3788830-i20567207.scope; invocation ID: 49bfd856b8fc435a98e9c69840911945
exit 0
Running as unit: run-p3789024-i20576750.scope; invocation ID: 66b324ee675248539f363f24957b8a80
✔ [3916/3923] Built RhoFloor.Frontier.Track55DegDAnalyticRank (5.9s)
✔ [3918/3923] Built RhoFloor.Frontier.Track55CommutatorKoszulAndAbsF (15s)
✔ [3920/3923] Built RhoFloor.Frontier.Track55GCTMultiplicityGaps (158s)
✔ [3922/3923] Built RhoFloor.Frontier.Track55 (659ms)
Build completed successfully (3923 jobs).
exit 0
```

## Reproduction

The verifier checks the recorded build commands, build output, dependency log and comparison log against their digests. It also regenerates the standalone Lean inputs. The following replay uses temporary files and writes no project source.

```bash
set -e
v=sketches/frontier_tracks/track55_leapA_connected_flags_and_gct/verify_track55.py
tmp=$(mktemp -d)
for mode in alignment audit; do
  taskset -c 0 python3 -W error -B "$v" --emit-$mode > "$tmp/$mode.lean"
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true "$tmp/$mode.lean" > "$tmp/$mode.out"
done
taskset -c 0 python3 -W error -B "$v"
```

## Conjunction check

Each entry below passed `isDefEq` against the declaration type in the imported environment. The check splits the right spine of `track55_master_capstone` in proof order, comparing the final remainder as one proposition. This preserves all internal conjunctions and implicit binders.

<!-- alignment -->
```text
1 RhoFloor.Frontier.Track55.gowersSum_step_sq_le
2 RhoFloor.Frontier.Track55.gowersG_eq_tensorBias_of_deg_le
3 RhoFloor.Frontier.Track55.rm_product_coset_bias_ge
4 RhoFloor.Frontier.Track55.fourierCoeff_sliceBias_nonneg
5 RhoFloor.Frontier.Track55.multilin_tensorBias_mul_le_add
6 RhoFloor.Frontier.Track55.tensorBias_floor
7 RhoFloor.Frontier.Track55.isDegDProgram_arbitrary_depth_bias_prefix_lb
8 RhoFloor.Frontier.Track55.monomial_det
9 RhoFloor.Frontier.Track55.block_bias
10 RhoFloor.Frontier.Track55.block_bias_bound
11 RhoFloor.Frontier.Track55.restrict_bias
12 RhoFloor.Frontier.Track55.block_product
13 RhoFloor.Frontier.Track55.code_lifted_floor
14 RhoFloor.Frontier.Track55.disjoint_block_floor
15 RhoFloor.Frontier.Track55.repeated_gt_inputs
16 RhoFloor.Frontier.Track55.packet_distance
17 RhoFloor.Frontier.Track55.linear_excess
18 RhoFloor.Frontier.Track55.mobius_ten_term
19 RhoFloor.Frontier.Track55.mobius_phi4_e4_partRank_le_seven
20 RhoFloor.Frontier.Track55.quartic_product_sliceRank_blowup
21 RhoFloor.Frontier.Track55.GCT.hwv_pure
22 RhoFloor.Frontier.Track55.GCT.hwvEval_gl3_equivariant
23 RhoFloor.Frontier.Track55.GCT.perm_cov
24 RhoFloor.Frontier.Track55.GCT.weights_5
25 RhoFloor.Frontier.Track55.GCT.weights_67
26 RhoFloor.Frontier.Track55.GCT.gct_gap_G1_3x3x3_e5_exact_Z_vanish
27 RhoFloor.Frontier.Track55.GCT.cramer
28 RhoFloor.Frontier.Track55.GCT.gct_gap_G2_mm2_e6_cramer_vanish
29 RhoFloor.Frontier.Track55.GCT.hwv_map
30 RhoFloor.Frontier.Track55.GCT.borderTensorRank_mm2_ge_five
31 RhoFloor.Frontier.Track55.GCT.gap_G1
32 RhoFloor.Frontier.Track55.GCT.gap_G2
33 RhoFloor.Frontier.Track55.GCT.row_length_pigeonhole
34 RhoFloor.Frontier.Track55.GCT.gct_gap_G3_mm2_e7_det4_nonzero
35 RhoFloor.Frontier.Track55.GCT.G3_occurs
36 RhoFloor.Frontier.Track55.GCT.jacobian_full_rank
37 RhoFloor.Frontier.Track55.adj3_commutator_kernel_universal
38 RhoFloor.Frontier.Track55.deep_chain
39 RhoFloor.Frontier.Track55.parameter_count
40 RhoFloor.Frontier.Track55.skewSymm_rank_even
41 RhoFloor.Frontier.Track55.rank_K2_rank1_le_6
42 RhoFloor.Frontier.Track55.mm3_decompose
43 RhoFloor.Frontier.Track55.core_inverse
44 RhoFloor.Frontier.Track55.core_nonzero
45 RhoFloor.Frontier.Track55.koszul_K2_mm3_rank_90_lb_15
46 RhoFloor.Frontier.Track55.polar_det
47 RhoFloor.Frontier.Track55.symK1_det3_rank_le_24
48 RhoFloor.Frontier.Track55.perm_inverse
49 RhoFloor.Frontier.Track55.perm_minor
50 RhoFloor.Frontier.Track55.symK1_perm3_witness_rank_26
51 RhoFloor.Frontier.Track55.orbitClosure_rank
52 RhoFloor.Frontier.Track55.perm3_notin_orbitClosure_det3
53 RhoFloor.Frontier.Track55.last_gate
54 RhoFloor.Frontier.Track55.minimal_mcCircuit_absF_ge_two
55 RhoFloor.Frontier.Track55.B3_inflation_kill
```

## Declaration index

The links point to each declaration's first source line. The dependency log follows this inventory in order, then lists generated names in lexicographic order.

### Track55.lean

- theorem [track55_master_capstone](../../../RhoFloor/Frontier/Track55.lean#L13)

### Track55CommutatorKoszulAndAbsF.lean

- abbrev [Mat](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L18)
- def [adj3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L19)
- def [comm](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L21)
- def [partner](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L22)
- lemma [trace_comm](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L24)
- lemma [trace_left_comm](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L27)
- lemma [trace_right_comm](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L31)
- lemma [trace_partner](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L34)
- lemma [adj3_one](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L38)
- lemma [adj3_cross](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L45)
- theorem [adj3_commutator_kernel_universal](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L63)
- theorem [deep_chain](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L73)
- def [parameterBits](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L76)
- theorem [parameter_count](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L78)
- lemma [rank_factor](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L85)
- theorem [skewSymm_rank_even](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L99)
- abbrev [Five](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L124)
- abbrev [TenIdx](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L125)
- abbrev [Three](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L126)
- abbrev [Nine](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L127)
- abbrev [Block](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L128)
- abbrev [Full](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L129)
- abbrev [Coords](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L130)
- abbrev [Tensor](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L131)
- def [pairs](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L133)
- def [triples](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L135)
- def [faces](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L137)
- def [wedge](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L140)
- def [wedgeOne](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L145)
- lemma [wedge_zero](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L149)
- lemma [wedge_rank](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L159)
- def [rankOne](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L190)
- def [K2](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L193)
- lemma [wedge_scale](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L196)
- theorem [rank_K2_rank1_le_6](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L200)
- def [mm3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L213)
- def [P5](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L216)
- def [core30](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L221)
- lemma [mm3_decompose](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L225)
- def [TensorSize](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L233)
- def [BorderTensor](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L237)
- def [borderTensorRank](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L239)
- lemma [K2_subadd](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L242)
- lemma [K2_bound](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L252)
- def [flat30](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L267)
- def [inverse30](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L268)
- theorem [core_inverse](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L300)
- theorem [core_nonzero](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L305)
- lemma [K2_mm3_nonzero](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L320)
- lemma [K2_eval](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L324)
- theorem [koszul_K2_mm3_rank_90_lb_15](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L332)
- abbrev [M](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L351)
- def [det3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L352)
- lemma [polar_det](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L353)
- abbrev [Idx](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L359)
- abbrev [Frame](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L360)
- def [unitFrame](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L362)
- def [crossMat](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L370)
- def [makeK](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L373)
- lemma [makeK_skew](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L376)
- def [unitVec](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L381)
- def [detH](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L383)
- lemma [det_swap](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L386)
- lemma [det_scale](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L390)
- lemma [det_sum](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L394)
- def [pack](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L407)
- lemma [det_kernel](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L409)
- lemma [two_kernel](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L420)
- def [kernelPartner](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L444)
- lemma [kernelPartner_eq](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L447)
- lemma [det_generic](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L454)
- lemma [makeK_eval](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L491)
- lemma [rank_transport](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L496)
- def [triple](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L536)
- def [denseTest](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L538)
- lemma [denseTest_open](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L541)
- lemma [det_open_bound](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L565)
- lemma [det_rotate](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L589)
- theorem [symK1_det3_rank_le_24](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L593)
- def [P_wit](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L617)
- def [remaining](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L620)
- abbrev [HCubic](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L623)
- def [permH](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L625)
- def [perm3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L628)
- def [permK](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L629)
- def [sel](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L631)
- def [inverse26](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L633)
- theorem [perm_inverse](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L660)
- lemma [perm_minor](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L663)
- def [symK1](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L680)
- lemma [perm_symmetric](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L682)
- theorem [symK1_perm3_witness_rank_26](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L687)
- def [detOrbit](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L697)
- def [orbitClosureDet3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L700)
- theorem [orbitClosure_rank](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L704)
- theorem [perm3_notin_orbitClosure_det3](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L724)
- def [WW](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L735)
- lemma [prod_mem](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L738)
- abbrev [absorbed](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L741)
- def [absF](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L744)
- lemma [sub_log](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L747)
- lemma [sup_point](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L749)
- lemma [absorb_lower](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L752)
- lemma [boolean_sq](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L761)
- lemma [last_gate](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L764)
- theorem [minimal_mcCircuit_absF_ge_two](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L821)
- abbrev [SixBits](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L833)
- def [inflated](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L836)
- def [killTarget](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L847)
- def [faceSum](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L849)
- lemma [mixed_constant](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L852)
- lemma [fibre_zero](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L870)
- lemma [kill_not_WW](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L889)
- lemma [inflated_absorbed](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L894)
- theorem [B3_inflation_kill](../../../RhoFloor/Frontier/Track55CommutatorKoszulAndAbsF.lean#L924)

### Track55DegDAnalyticRank.lean

- abbrev [F](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L18)
- abbrev [V](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L19)
- abbrev [Args](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L20)
- abbrev [Ten](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L21)
- lemma [bit](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L23)
- lemma [twice](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L24)
- def [sign](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L26)
- lemma [sign_zero](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L27)
- lemma [sign_add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L28)
- def [diff](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L33)
- def [derivs](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L35)
- def [phiD](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L39)
- def [Deg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L41)
- lemma [derivs_add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L43)
- lemma [phi_add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L49)
- lemma [Deg.add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L52)
- lemma [derivs_diff](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L56)
- def [Multi](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L65)
- lemma [derivs_cons](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L70)
- lemma [Deg.multi](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L74)
- def [cube](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L96)
- def [gowers](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L102)
- def [gowersG](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L103)
- def [tensorBias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L104)
- lemma [splitAvg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L107)
- lemma [shiftAvg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L112)
- lemma [gowers_step](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L115)
- theorem [gowersSum_step_sq_le](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L126)
- theorem [gowersG_eq_tensorBias_of_deg_le](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L129)
- lemma [bias_of_mean](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L138)
- lemma [derivs_zero](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L150)
- lemma [killed](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L156)
- lemma [deg_of_killed](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L163)
- lemma [four_signs](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L167)
- theorem [rm_product_coset_bias_ge](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L171)
- lemma [char_avg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L189)
- lemma [Multi.plus](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L200)
- lemma [fourierCoeff_sliceBias_nonneg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L209)
- lemma [bias_nonneg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L215)
- lemma [correlate](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L221)
- lemma [bias_pair](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L229)
- lemma [bias_zero](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L255)
- lemma [multi_zero](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L258)
- theorem [multilin_tensorBias_mul_le_add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L263)
- theorem [tensorBias_floor](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L275)
- lemma [cancel_bit](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L290)
- def [affineSpace](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L292)
- def [extend](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L302)
- inductive [Gates](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L319)
- structure [Circuit](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L324)
- def [IsDegDProgram](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L328)
- def [combine](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L330)
- lemma [combine_add](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L333)
- lemma [prefix_bias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L339)
- lemma [suffix_collision](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L378)
- theorem [isDegDProgram_arbitrary_depth_bias_prefix_lb](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L407)
- def [monomial](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L445)
- lemma [monomial_indicator](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L447)
- lemma [derivs_expand](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L453)
- theorem [monomial_det](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L464)
- lemma [det_count](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L495)
- lemma [det_density](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L506)
- theorem [block_bias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L521)
- theorem [block_bias_bound](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L539)
- lemma [restrict_bias](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L565)
- lemma [derivs_comp](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L593)
- lemma [on_block](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L600)
- lemma [derivs_sum](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L612)
- def [blocks](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L618)
- lemma [block_product](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L620)
- def [liftCode](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L643)
- lemma [combine_blocks](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L647)
- theorem [code_lifted_floor](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L654)
- theorem [disjoint_block_floor](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L681)
- def [pick](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L703)
- def [isolate](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L708)
- def [patterns](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L713)
- lemma [pattern_deg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L715)
- lemma [pattern_extract](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L726)
- def [repeated](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L739)
- theorem [repeated_gt_inputs](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L743)
- abbrev [Packet](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L770)
- def [mix](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L772)
- lemma [uniform_mean](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L774)
- lemma [mix_uniform](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L785)
- def [cost](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L798)
- lemma [cost_mean](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L800)
- lemma [cost_leads](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L811)
- theorem [packet_distance](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L822)
- def [coded](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L852)
- lemma [combine_coded](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L855)
- theorem [linear_excess](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L863)
- def [supportF](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L898)
- def [elementary](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L901)
- def [entries](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L903)
- lemma [elementary_entries](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L906)
- abbrev [QuadArray](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L954)
- def [diag](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L955)
- def [mobius](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L956)
- def [phi4e4](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L960)
- lemma [four_distinct](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L962)
- lemma [mobius_ten_term](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L973)
- inductive [PartPiece](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L979)
- def [HasPartRank](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L992)
- theorem [mobius_phi4_e4_partRank_le_seven](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L995)
- lemma [deg_succ_iff](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1023)
- lemma [Deg.mul](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1030)
- abbrev [PairIdx](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1062)
- abbrev [Half](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1063)
- abbrev [Both](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1064)
- def [quad](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1065)
- def [qLeft](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1066)
- def [qRight](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1067)
- lemma [quad_deg](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1069)
- def [swapH](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1080)
- lemma [polar_quad](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1083)
- lemma [polar_nonzero](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1093)
- lemma [separated_deriv](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1129)
- def [KilledOn](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1137)
- def [sliceRank](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1140)
- def [exteriorPart](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1142)
- def [partRank](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1146)
- lemma [no_slice](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1148)
- theorem [quartic_product_sliceRank_blowup](../../../RhoFloor/Frontier/Track55DegDAnalyticRank.lean#L1161)

### Track55GCTMultiplicityGaps.lean

- abbrev [Word](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L14)
- abbrev [Form](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L15)
- abbrev [Vec](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L16)
- abbrev [Rows](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L17)
- abbrev [Cube](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L18)
- def [weigh](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L20)
- def [bracket](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L23)
- def [hwvEval](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L25)
- lemma [weigh_sum](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L28)
- lemma [weigh_factor](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L36)
- def [sumTensor](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L44)
- lemma [bracket_expand](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L47)
- lemma [hwv_pure](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L54)
- def [transform](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L69)
- def [covariant](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L70)
- theorem [hwvEval_gl3_equivariant](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L73)
- def [d2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L84)
- def [d3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L85)
- def [d4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L87)
- def [permForm](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L91)
- lemma [bracket_perm](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L94)
- def [A5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L104)
- def [fA5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L107)
- lemma [bracket_A5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L108)
- def [C5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L112)
- def [fC5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L117)
- lemma [bracket_C5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L118)
- def [A6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L122)
- def [fA6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L127)
- lemma [bracket_A6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L128)
- def [B6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L132)
- def [fB6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L141)
- lemma [bracket_B6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L142)
- def [A7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L146)
- def [fA7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L163)
- lemma [bracket_A7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L164)
- def [p50](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L168)
- def [q50](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L169)
- def [p51](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L170)
- def [q51](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L171)
- def [p60](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L172)
- def [q60](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L173)
- def [p61](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L174)
- def [q61](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L175)
- def [p70](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L176)
- def [q70](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L177)
- def [p71](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L178)
- def [q71](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L179)
- def [p72](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L180)
- def [q72](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L181)
- def [p73](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L182)
- def [q73](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L183)
- def [H5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L184)
- def [fast5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L186)
- lemma [H5_fast](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L188)
- def [H6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L191)
- def [fast6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L193)
- lemma [H6_fast](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L195)
- def [H7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L198)
- def [fast7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L200)
- lemma [H7_fast](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L202)
- lemma [d4_det](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L206)
- lemma [three_det](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L212)
- def [lower](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L216)
- lemma [cov_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L218)
- lemma [cov_4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L223)
- lemma [cov_3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L231)
- lemma [cov_2_three](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L237)
- lemma [cov_2_four](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L243)
- lemma [cov_3_four](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L249)
- lemma [perm_cov](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L256)
- theorem [weights_5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L261)
- theorem [weights_67](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L269)
- def [skip7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L278)
- lemma [skip7_eq](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L280)
- lemma [dup301](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L285)
- lemma [dup302](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L289)
- lemma [dup312](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L293)
- def [order50](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L297)
- def [order51](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L302)
- lemma [dup401](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L307)
- lemma [dup402](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L311)
- lemma [dup403](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L315)
- lemma [dup412](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L319)
- lemma [dup413](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L323)
- lemma [dup423](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L327)
- def [order60](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L331)
- def [order61](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L336)
- lemma [split3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L342)
- lemma [rot3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L350)
- lemma [flip3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L352)
- def [term50](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L355)
- def [term51](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L360)
- lemma [cancel5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L365)
- theorem [gct_gap_G1_3x3x3_e5_exact_Z_vanish](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L377)
- lemma [split4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L391)
- lemma [rot4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L397)
- lemma [mid4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L400)
- lemma [end4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L403)
- lemma [dup32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L406)
- def [term60](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L409)
- def [term61](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L414)
- def [common](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L419)
- def [pairSum](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L423)
- lemma [reduce6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L426)
- lemma [cramer](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L440)
- lemma [cancel6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L444)
- theorem [gct_gap_G2_mm2_e6_cramer_vanish](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L455)
- structure [Change](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L477)
- def [good](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L481)
- def [unitSum](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L483)
- def [edges3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L484)
- def [edges4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L486)
- def [edgeSum](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L488)
- def [g30](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L491)
- lemma [good30](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L494)
- def [pt30](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L497)
- lemma [pt30_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L498)
- lemma [v30_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L500)
- lemma [v30_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L502)
- def [g31](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L504)
- lemma [good31](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L507)
- def [pt31](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L510)
- lemma [pt31_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L511)
- lemma [v31_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L513)
- lemma [v31_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L515)
- def [g32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L517)
- lemma [good32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L520)
- def [pt32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L523)
- lemma [pt32_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L524)
- lemma [v32_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L526)
- lemma [v32_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L528)
- def [g40](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L530)
- lemma [good40](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L533)
- def [pt40](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L536)
- lemma [pt40_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L537)
- lemma [v40_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L539)
- lemma [v40_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L541)
- def [g42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L543)
- lemma [good42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L546)
- def [pt42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L549)
- lemma [pt42_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L550)
- lemma [v42_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L552)
- lemma [v42_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L554)
- def [g43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L556)
- lemma [good43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L559)
- def [pt43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L562)
- lemma [pt43_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L563)
- def [g44](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L565)
- lemma [good44](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L568)
- def [pt44](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L571)
- lemma [pt44_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L572)
- def [g45](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L574)
- lemma [good45](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L577)
- def [pt45](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L580)
- lemma [pt45_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L581)
- lemma [v45_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L583)
- lemma [v45_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L585)
- lemma [weigh_map](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L589)
- lemma [hwv_map](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L594)
- def [act](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L598)
- def [changeVec](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L601)
- lemma [act_sum](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L603)
- def [standard](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L621)
- def [onEdges](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L622)
- lemma [act_edges](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L626)
- lemma [to_sum4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L635)
- def [T_MM2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L653)
- def [obstruction](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L655)
- lemma [obstruction_map](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L658)
- theorem [borderTensorRank_mm2_ge_five](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L664)
- def [restricted](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L681)
- def [evalRank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L684)
- def [minor](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L687)
- lemma [full_evalRank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L690)
- lemma [pair_rank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L703)
- def [pair5](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L721)
- def [pair6](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L722)
- def [four7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L723)
- def [hard3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L724)
- def [hard4](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L725)
- lemma [det_pair](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L727)
- lemma [pair_rank'](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L731)
- theorem [gap_G1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L735)
- theorem [gap_G2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L755)
- def [rows7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L775)
- lemma [goodRows7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L777)
- def [values7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L784)
- lemma [values7_det](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L785)
- def [alternate](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L792)
- theorem [row_length_pigeonhole](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L796)
- lemma [values7_rank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L818)
- lemma [assemble7](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L824)
- lemma [w0_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L862)
- lemma [w0_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L864)
- lemma [w0_2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L866)
- lemma [w0_3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L868)
- lemma [w2_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L870)
- lemma [w2_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L872)
- lemma [w2_2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L874)
- lemma [w2_3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L876)
- lemma [w3_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L878)
- lemma [w3_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L880)
- lemma [w3_2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L882)
- lemma [w3_3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L884)
- lemma [w4_0](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L886)
- lemma [w4_1](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L888)
- lemma [w4_2](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L890)
- lemma [w4_3](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L892)
- theorem [gct_gap_G3_mm2_e7_det4_nonzero](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L895)
- def [unit40](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L916)
- lemma [unit40_value](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L917)
- lemma [unit40_eval](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L920)
- theorem [G3_occurs](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L923)
- def [jacSample](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L931)
- lemma [jac_full](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L938)
- def [pencil32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L948)
- def [inputs32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L953)
- def [directions32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L958)
- def [jac32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L960)
- def [inv32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L961)
- lemma [cert32](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L966)
- def [pencil33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L973)
- def [inputs33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L980)
- def [directions33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L991)
- def [jac33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L993)
- def [inv33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L994)
- lemma [cert33](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1005)
- def [pencil34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1012)
- def [inputs34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1021)
- def [directions34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1042)
- def [jac34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1044)
- def [inv34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1045)
- lemma [cert34](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1066)
- def [pencil42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1073)
- def [inputs42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1080)
- def [directions42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1086)
- def [jac42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1088)
- def [inv42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1089)
- lemma [cert42](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1095)
- def [pencil43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1102)
- def [inputs43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1112)
- def [directions43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1128)
- def [jac43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1130)
- def [inv43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1131)
- lemma [cert43](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1147)
- theorem [jacobian_full_rank](../../../RhoFloor/Frontier/Track55GCTMultiplicityGaps.lean#L1154)

## Standalone dependency transcript

The audit issues `#print axioms` for each source name and then generates the same command for every other non-private declaration in the four imported modules. Synthetic identifiers for automatically generated names avoid unstable-name diagnostics. The following block is verbatim standard output.

<!-- audit -->
```text
'RhoFloor.Frontier.Track55.track55_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Mat' does not depend on any axioms
'RhoFloor.Frontier.Track55.adj3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.partner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.trace_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.trace_left_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.trace_right_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.trace_partner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.adj3_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.adj3_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.adj3_commutator_kernel_universal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.deep_chain' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.parameterBits' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.parameter_count' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.rank_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.skewSymm_rank_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Five' does not depend on any axioms
'RhoFloor.Frontier.Track55.TenIdx' does not depend on any axioms
'RhoFloor.Frontier.Track55.Three' does not depend on any axioms
'RhoFloor.Frontier.Track55.Nine' does not depend on any axioms
'RhoFloor.Frontier.Track55.Block' does not depend on any axioms
'RhoFloor.Frontier.Track55.Full' does not depend on any axioms
'RhoFloor.Frontier.Track55.Coords' does not depend on any axioms
'RhoFloor.Frontier.Track55.Tensor' does not depend on any axioms
'RhoFloor.Frontier.Track55.pairs' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.triples' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.faces' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.wedge' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.wedgeOne' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.wedge_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.wedge_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.rankOne' does not depend on any axioms
'RhoFloor.Frontier.Track55.K2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.wedge_scale' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.rank_K2_rank1_le_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mm3' does not depend on any axioms
'RhoFloor.Frontier.Track55.P5' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.core30' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.mm3_decompose' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.TensorSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.BorderTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.borderTensorRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.K2_subadd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.K2_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.flat30' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.inverse30' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.core_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.core_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.K2_mm3_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.K2_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.koszul_K2_mm3_rank_90_lb_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.M' does not depend on any axioms
'RhoFloor.Frontier.Track55.det3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.polar_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Idx' does not depend on any axioms
'RhoFloor.Frontier.Track55.Frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.unitFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.crossMat' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.makeK' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.makeK_skew' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.unitVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.detH' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.two_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.kernelPartner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.kernelPartner_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.makeK_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.rank_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.triple' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.denseTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.denseTest_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_open_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.symK1_det3_rank_le_24' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.P_wit' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.remaining' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.HCubic' does not depend on any axioms
'RhoFloor.Frontier.Track55.permH' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.perm3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.permK' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.sel' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.inverse26' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.perm_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.perm_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.symK1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.perm_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.symK1_perm3_witness_rank_26' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.detOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.orbitClosureDet3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.orbitClosure_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.perm3_notin_orbitClosure_det3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.WW' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.prod_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.absorbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.absF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.sub_log' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.sup_point' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.absorb_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.boolean_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.last_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.minimal_mcCircuit_absF_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.SixBits' does not depend on any axioms
'RhoFloor.Frontier.Track55.inflated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.killTarget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.faceSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mixed_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.fibre_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.kill_not_WW' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.inflated_absorbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.B3_inflation_kill' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.F' does not depend on any axioms
'RhoFloor.Frontier.Track55.V' does not depend on any axioms
'RhoFloor.Frontier.Track55.Args' does not depend on any axioms
'RhoFloor.Frontier.Track55.Ten' does not depend on any axioms
'RhoFloor.Frontier.Track55.bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.twice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.sign_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.sign_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.phiD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.phi_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Deg.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Multi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Deg.multi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.gowers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.gowersG' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.tensorBias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.splitAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.shiftAvg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.gowers_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.gowersSum_step_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.gowersG_eq_tensorBias_of_deg_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.bias_of_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.killed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.deg_of_killed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.four_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.rm_product_coset_bias_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.char_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Multi.plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.fourierCoeff_sliceBias_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.bias_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.correlate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.bias_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.bias_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.multi_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.multilin_tensorBias_mul_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.tensorBias_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cancel_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.affineSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.IsDegDProgram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.combine_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.prefix_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.suffix_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.isDegDProgram_arbitrary_depth_bias_prefix_lb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track55.monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.monomial_indicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.monomial_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.det_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.block_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.block_bias_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.restrict_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.on_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.block_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.liftCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.combine_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.code_lifted_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.disjoint_block_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pick' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.patterns' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pattern_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pattern_extract' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.repeated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.repeated_gt_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Packet' does not depend on any axioms
'RhoFloor.Frontier.Track55.mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.uniform_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mix_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cost_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cost_leads' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.packet_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.coded' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.combine_coded' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.linear_excess' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.supportF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.entries' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.elementary_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.QuadArray' does not depend on any axioms
'RhoFloor.Frontier.Track55.diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mobius' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.phi4e4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.four_distinct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mobius_ten_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.HasPartRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mobius_phi4_e4_partRank_le_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.deg_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Deg.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PairIdx' does not depend on any axioms
'RhoFloor.Frontier.Track55.Half' does not depend on any axioms
'RhoFloor.Frontier.Track55.Both' does not depend on any axioms
'RhoFloor.Frontier.Track55.quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.qLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.qRight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.quad_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.swapH' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.polar_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.polar_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.separated_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.KilledOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.sliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.exteriorPart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.partRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.no_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.quartic_product_sliceRank_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.Word' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Form' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Vec' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Rows' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Cube' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.weigh' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hwvEval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.weigh_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.weigh_factor' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.sumTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.bracket_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hwv_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.transform' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.covariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hwvEval_gl3_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.d2' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.d3' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.d4' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.permForm' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.GCT.bracket_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.A5' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA5' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.bracket_A5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.C5' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fC5' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.bracket_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.A6' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA6' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.bracket_A6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.B6' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fB6' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.bracket_B6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.A7' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA7' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.bracket_A7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p50' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q50' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p51' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q51' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p60' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q60' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p61' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q61' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p70' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q70' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p71' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q71' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p72' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q72' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p73' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q73' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.fast5' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H5_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.fast6' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H6_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.fast7' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H7_fast' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.d4_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.three_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.lower' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.cov_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cov_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cov_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cov_2_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cov_2_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cov_3_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.perm_cov' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.weights_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.weights_67' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.skip7' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.skip7_eq' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup301' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup302' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup312' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order50' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order51' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup401' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup402' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup403' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup412' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup413' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup423' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order60' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order61' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.split3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.rot3' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.flip3' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.term50' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.term51' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.cancel5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.gct_gap_G1_3x3x3_e5_exact_Z_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track55.GCT.split4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.rot4' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.mid4' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.end4' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.dup32' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.term60' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.term61' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.common' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pairSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.reduce6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cramer' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cancel6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.gct_gap_G2_mm2_e6_cramer_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track55.GCT.Change' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.good' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.unitSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.edges3' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.edges4' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.edgeSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g30' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good30' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt30' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt30_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v30_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v30_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g31' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good31' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt31' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt31_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v31_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v31_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g32' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good32' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt32' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt32_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v32_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v32_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g40' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good40' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt40' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt40_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v40_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v40_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g42' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good42' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt42' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt42_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v42_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v42_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g43' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good43' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt43' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt43_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g44' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good44' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt44' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt44_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.g45' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.good45' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pt45' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.pt45_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v45_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.v45_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.weigh_map' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hwv_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.act' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.changeVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.act_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.standard' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.onEdges' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.act_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.to_sum4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.T_MM2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.obstruction_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.borderTensorRank_mm2_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.restricted' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.evalRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.minor' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.GCT.full_evalRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pair_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pair5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pair6' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.four7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hard3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hard4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.det_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pair_rank'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.gap_G1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.gap_G2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.rows7' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.goodRows7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.values7' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.values7_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.alternate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.row_length_pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.values7_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.assemble7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w0_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w0_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w0_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w0_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w2_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w2_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w2_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w3_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w3_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w4_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.w4_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.gct_gap_G3_mm2_e7_det4_nonzero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track55.GCT.unit40' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.unit40_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.unit40_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.G3_occurs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.jacSample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.jac_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pencil32' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inputs32' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.directions32' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.jac32' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inv32' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cert32' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pencil33' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inputs33' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.directions33' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.jac33' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inv33' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cert33' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pencil34' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inputs34' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.directions34' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.jac34' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inv34' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cert34' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pencil42' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inputs42' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.directions42' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.jac42' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inv42' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cert42' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pencil43' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inputs43' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.directions43' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.jac43' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.inv43' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.cert43' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.jacobian_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'Fin.consEquiv.eq_1' depends on axioms: [propext, Quot.sound]
'Module.finBasis.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mcSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Circuit.wires' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.A5._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.A5.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.A6.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.A7.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.B6.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.C5.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.Change._sizeOf_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change._sizeOf_inst' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.a' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.b' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.c' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.mk' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.mk._flat_ctor' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.mk.inj' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.mk.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.Change.mk.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.rec' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.Change.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.H5.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H6.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.H7.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.T_MM2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.act.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.bracket.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.changeVec.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.common.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.d2.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.d3.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.d4._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.d4.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.directions32._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.evalRank.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.fA5._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA5.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA6._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA6.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA7._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fA7.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fB6.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fC5.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.fast5.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.fast6.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.fast7.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.hwvEval.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.obstruction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.onEdges.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order50._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order50._proof_2' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.order50.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order51._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order51._proof_2' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.order51.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order60._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order60._proof_2' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.order61._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.order61._proof_2' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.p50._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p50._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p50.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p51._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p51._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p51.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p60._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p60._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p60.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p61._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p61._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p61.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p70._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p70._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p71._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p71._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p72._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p72._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p73._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.p73._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.pairSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.permForm.eq_1' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q50._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q50._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q50.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q51._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q51._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q51.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q60._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q60._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q60.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q61._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q61._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q61.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q70._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q70._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q71._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q71._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q72._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q72._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q73._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.q73._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.standard.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.GCT.sumTensor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.term50.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.term51.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.term60.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.term61.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.GCT.transform.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.GCT.weigh.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.Gates.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.below.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.below.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Gates.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.K2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Multi._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Multi._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Multi._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.Multi.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.P5._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.P5.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.P_wit.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.ab' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.ac' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.ae' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.first' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.fourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.second' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.PartPiece.third' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.absF._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.adj3.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.affineSpace._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.affineSpace._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.affineSpace._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.blocks.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.coded.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.combine.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.comm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.core30.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.crossMat._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.crossMat.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.cube._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cube._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cube._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cube.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cube.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.cube.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.denseTest.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.derivs._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.derivs.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.det3.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.detH.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.diag.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.diff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.elementary.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.entries.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.extend._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.extend._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.extend._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.faceSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.faces._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.flat30._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.gowers.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.gowersG._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.inflated._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.inflated._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.inflated._proof_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.isolate._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.isolate._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.isolate.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.kernelPartner.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.killTarget.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.liftCode.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.makeK.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.mix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.mm3.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.mm3.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.mobius.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.monomial.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pack.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pairs._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track55.partner.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.patterns.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.perm3.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.permH.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.permK.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.phi4e4.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.phiD.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pick._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pick._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.pick.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.qLeft.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.qRight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.quad.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.rankOne.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track55.remaining._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.sign.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.swapH.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.symK1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.tensorBias.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.triple.eq_1' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.unitFrame._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.unitFrame._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.unitFrame._proof_3' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.unitFrame._proof_4' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track55.unitVec.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track55.wedge.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track55.wedgeOne.eq_1' depends on axioms: [propext, Quot.sound]
```

## Independent verifier

Run `taskset -c 0 python3 -W error -B sketches/frontier_tracks/track55_leapA_connected_flags_and_gct/verify_track55.py` from rhofloor. The verifier reads the frozen inputs for hashing only. It extracts witness data from the pinned modules and constructs the tested objects independently. The finite checks supplement the Lean proofs.

<!-- verifier -->
```text
A1 | 256 gates, 256 bias pairs, d=2..4, [9,2,6], 101 > 100, 161 > 160
A2 | e4 arrays n=4..7, k=2 survives every hyperplane, d=1 control
A3/A4 | 6561 ideal tests, 102/184, two final gates, three B3 kills
B1 | symbolic G1/G2, unit -16/-6, minors 576/-64/-35389440, weights
B1 | (unit,ambient,MM2) ceilings (1,2,-) (1,2,2) (1,8,4), control (0,1,1)
B2 | symmetric column test, exact Jacobian ranks 4,10,20,5,15
B3a | trace and commutator identities s=3..6, changed partner rejected
B3b | 11 entries, determinant <= 24, permanent 26, inverse26 verified
B4 | 16 entries, inverse30 verified, rank 90, rank-one cost 6, border >= 15
Integrity | 7 pins, 601 anchors, 487 source, 729 audited, 55 conjuncts, 0 unused helpers
PASS Track 55
```
