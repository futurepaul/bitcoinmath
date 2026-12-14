# Track 53 · Lean verification record

Lean 4.36.0 with Mathlib v4.36.0. The Stage 1 reference is `07bd47ee32550035226bd461ad590ec3203a9401`. The verifier pins the SHA-256 digests of the three original files. All paths in the commands are relative to `rhofloor` in the dedicated Track 53 worktree.

## Source inventory

The four sources have **2,311 lines, 100 public declarations and 70 private declarations**. The public total includes 36 theorems. The umbrella combines all 35 non-umbrella theorems. Counts cover explicit source declarations, excluding automatically generated equations and recursors. Each link points to the first line of its declaration.

| Module | Lines | Public | Private | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| Track53.lean | 161 | 1 | 0 | 200cc69e5d0a9abba8c319d58424b320bdd27fb326ddc1ad1427a801d5d97261 |
| Track53BorderPartRank.lean | 773 | 29 | 29 | 736057f9c9151a175f638c0969669c2e2fc2b6078dba23a5fd61527c4327d380 |
| Track53Deg3AndAvoidWalls.lean | 957 | 31 | 28 | a966208e5a42617b5d0adaf6e558d93edd9dc9186eef8f527907632276fdea1b |
| Track53HypercubeGersten.lean | 420 | 39 | 13 | 84b73900aac0ccd4abd709b5ed26adfe60c79788fc8971284a7c444d21122d3f |

### Track53.lean

**public theorem (1)**

[`track53_master_capstone`](../../../RhoFloor/Frontier/Track53.lean#L17)

### Track53BorderPartRank.lean

**public theorem (10)**

[`dvr_poly_subspace_eval0_dim`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L76) · [`dvr_independent_rows`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L105) · [`borderSliceRank_eq_sliceRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L154) · [`mod2_borderSliceRank_rigidity`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L174) · [`slice_decomposition_iff`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L329) · [`polynomial_slice_iff_border`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L332) · [`plucker_sep_tensor_partRank_eq_4`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L702) · [`plucker_sep_tensor_border_partRank_eq_3`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L727) · [`part_le_slice`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L750) · [`plucker_slice_exact`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L768)

**public def (16)**

[`evalSpace`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L24) · [`HasSliceRankLe`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L116) · [`HasBorderSliceRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L122) · [`SliceDecomposition`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L226) · [`PolynomialSliceDegeneration`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L232) · [`wedge`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L360) · [`eye`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L364) · [`T_m`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L367) · [`remainder`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L372) · [`Z_m`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L375) · [`entries`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L378) · [`sl`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L385) · [`pr`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L387) · [`Profile`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L391) · [`HasPartRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L397) · [`HasBorderPartRank`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L400)

**public abbrev (3)**

[`Four`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L358) · [`Cut`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L380) · [`Split`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L382)

**private theorem (25)**

[`pivot`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L35) · [`rise`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L70) · [`extend_slice`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L126) · [`decompose`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L204) · [`single_zero`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L236) · [`slice_of_sum`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L264) · [`sum_of_slice`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L282) · [`rank_add`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L404) · [`thin`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L412) · [`big`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L419) · [`primId`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L436) · [`primEval`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L442) · [`swap12`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L467) · [`swap23`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L478) · [`pairswap`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L489) · [`low`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L505) · [`cover`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L563) · [`unique_profile`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L580) · [`lower_two`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L618) · [`four_cross`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L625) · [`final_pair`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L638) · [`four_upper`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L672) · [`slice_four`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L682) · [`plucker`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L712) · [`deform`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L718)

**private def (4)**

[`unitAt`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L202) · [`hi`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L417) · [`Primitive`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L433) · [`Block`](../../../RhoFloor/Frontier/Track53BorderPartRank.lean#L501)

### Track53Deg3AndAvoidWalls.lean

**public theorem (14)**

[`quarter_weight_sliceRank_le_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L361) · [`rm3_product_coset_sliceRank_le_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L396) · [`isDeg3Program_arbitrary_depth_sliceRank_prefix_lb`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L511) · [`galois_det3`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L638) · [`avoid_isRigidityGen_min_deg_ge`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L748) · [`valiant_min_degree`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L765) · [`sylvester_hadamard_f2_rank_eq_log`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L774) · [`gate_ai_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L831) · [`goldreich_ai_two`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L840) · [`maj5_ai_three`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L870) · [`ai_ge_three_submodular_threshold`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L895) · [`frobenius_mod_boolean`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L906) · [`frobenius_sq_formal_grad_zero`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L923) · [`mod3_adder_3and_deg2`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L940)

**public def (14)**

[`circuitOutput`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L422) · [`combine`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L425) · [`detOutput`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L634) · [`f2Degree`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L692) · [`sparsity`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L718) · [`RigidityImage`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L720) · [`sylvester`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L771) · [`HasAI`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L792) · [`gatePredicate`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L796) · [`goldreich4`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L797) · [`maj5`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L798) · [`booleanIdeal`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L903) · [`mod3Adder`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L930) · [`adderComponent`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L936)

**public abbrev (3)**

[`IsDeg3Program`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L420) · [`Row`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L632) · [`Square`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L690)

**private theorem (12)**

[`avoidFiber`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L189) · [`enlarge`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L240) · [`flat_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L296) · [`affine_prefix`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L427) · [`affine_combination_prefix`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L469) · [`row_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L540) · [`on_subspace`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L579) · [`flag_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L590) · [`ball`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L667) · [`degree_spec`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L694) · [`atom_bound`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L725) · [`majBall`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L849)

**private lemma (12)**

[`twice`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L20) · [`minimum`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L24) · [`overlap`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L38) · [`light`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L57) · [`Light.symm`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L91) · [`Light.alt`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L95) · [`Light.detect`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L101) · [`shared`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L131) · [`common`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L169) · [`light_plane`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L201) · [`quadratic_ai`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L800) · [`coord`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L828)

**private def (3)**

[`Light`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L53) · [`ZeroFlat`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L238) · [`atom`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L723)

**private abbrev (1)**

[`Polar`](../../../RhoFloor/Frontier/Track53Deg3AndAvoidWalls.lean#L51)

### Track53HypercubeGersten.lean

**public theorem (11)**

[`hypercubeFillK_boundary_eq_alt`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L107) · [`hypercubeFillK_support`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L125) · [`hypercubeFillK_vertex`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L141) · [`hypercubeFillK_exact_usage_pow`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L206) · [`hypercube_k_skeleton_congestion_eq_one`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L240) · [`superleg_usage_ceiling`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L271) · [`superleg_block_cancellation_ceiling`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L285) · [`superleg_exact_certificates`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L327) · [`heisenberg_coboundary`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L374) · [`heisenberg_loop`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L385) · [`heisenberg_gersten_cochain_cubic_area`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L406)

**public def (22)**

[`cellDim`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L17) · [`dropBit`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L21) · [`skip`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L23) · [`test`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L26) · [`flipBit`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L27) · [`hypercubeFillK`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L31) · [`cubicalBoundary`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L44) · [`cubeUsage`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L160) · [`blockWalk`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L298) · [`LadderCert`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L301) · [`shiftLoad`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L314) · [`CubeCert`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L319) · [`translate`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L343) · [`finishRun`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L348) · [`integrateRun`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L351) · [`pathEnd`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L355) · [`integral`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L359) · [`beta`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L363) · [`relator`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L365) · [`loopWord`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L370) · [`L1Area`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L399) · [`Fills`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L402)

**public abbrev (6)**

[`Vertex`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L13) · [`Cell`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L14) · [`Point`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L339) · [`Cochain`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L340) · [`Run`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L341) · [`Face`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L397)

**private theorem (12)**

[`boundary_mul`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L50) · [`boundary_vertex`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L58) · [`test_add`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L67) · [`flip_add`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L70) · [`fix_step`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L73) · [`free_step`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L88) · [`splitVertex`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L163) · [`countFixed`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L177) · [`countBits`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L182) · [`countFree`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L189) · [`ladderOne`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L305) · [`shiftCert`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L323)

**private def (1)**

[`splitBits`](../../../RhoFloor/Frontier/Track53HypercubeGersten.lean#L170)

## Reproduction

The fresh build regenerated the traces for the four targets below. All jobs used the prescribed CPU and memory wrapper. The standalone file contains one import and one print command per explicit public declaration in filename and source order. The output below includes the systemd scope messages. Fresh invocations have different unit identifiers and timings.

~~~bash
F=RhoFloor/Frontier
mkdir -p .lake/t53
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track53BorderPartRank RhoFloor.Frontier.Track53HypercubeGersten RhoFloor.Frontier.Track53Deg3AndAvoidWalls RhoFloor.Frontier.Track53
{ echo 'import RhoFloor.Frontier.Track53'; awk '/^(theorem|abbrev|def) / { print "#print axioms RhoFloor.Frontier.Track53." $2 }' $F/Track53*.lean; } > .lake/t53/Audit.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean .lake/t53/Audit.lean
taskset -c 5 python3 -W error -B sketches/frontier_tracks/track53_neon_moonshot_path1_stairstep/verify_track53.py
~~~

## Build output

~~~text
Running as unit: run-p2953094-i19668467.scope; invocation ID: 68eefeb5d65f40738d326386e965cf02
✔ [3821/3925] Built RhoFloor.Frontier.Track53BorderPartRank (8.3s)
✔ [5608/6378] Built RhoFloor.Frontier.Track53HypercubeGersten (2.5s)
✔ [6863/6866] Built RhoFloor.Frontier.Track53Deg3AndAvoidWalls (7.2s)
✔ [6865/6866] Built RhoFloor.Frontier.Track53 (814ms)
Build completed successfully (6866 jobs).
~~~

## Dependency summary

Every public theorem uses exactly `[propext, Classical.choice, Quot.sound]`. Across all 100 public declarations, 74 use that full set, 11 use only `propext`, one uses `propext` and `Quot.sound`, and 14 use none. No extra assumption occurs. The transcript preserves Lean's original line wrapping.

## Standalone audit output

~~~text
Running as unit: run-p2955902-i19656653.scope; invocation ID: a2998fd864f34fe5979d801efd531099
'RhoFloor.Frontier.Track53.track53_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.evalSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.dvr_poly_subspace_eval0_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.dvr_independent_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.HasSliceRankLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.HasBorderSliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.borderSliceRank_eq_sliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.mod2_borderSliceRank_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.SliceDecomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.PolynomialSliceDegeneration' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.slice_decomposition_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.polynomial_slice_iff_border' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Four' does not depend on any axioms
'RhoFloor.Frontier.Track53.wedge' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.eye' does not depend on any axioms
'RhoFloor.Frontier.Track53.T_m' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.remainder' does not depend on any axioms
'RhoFloor.Frontier.Track53.Z_m' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.entries' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.Cut' does not depend on any axioms
'RhoFloor.Frontier.Track53.Split' does not depend on any axioms
'RhoFloor.Frontier.Track53.sl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.pr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Profile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.HasPartRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.HasBorderPartRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.plucker_sep_tensor_partRank_eq_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.plucker_sep_tensor_border_partRank_eq_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track53.part_le_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.plucker_slice_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.quarter_weight_sliceRank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.rm3_product_coset_sliceRank_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track53.IsDeg3Program' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.circuitOutput' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.isDeg3Program_arbitrary_depth_sliceRank_prefix_lb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track53.Row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.detOutput' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.galois_det3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Square' does not depend on any axioms
'RhoFloor.Frontier.Track53.f2Degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.sparsity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.RigidityImage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.avoid_isRigidityGen_min_deg_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.valiant_min_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.sylvester' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.sylvester_hadamard_f2_rank_eq_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.HasAI' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.gatePredicate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.goldreich4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.maj5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.gate_ai_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.goldreich_ai_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.maj5_ai_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.ai_ge_three_submodular_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.booleanIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.frobenius_mod_boolean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.frobenius_sq_formal_grad_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.mod3Adder' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.adderComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.mod3_adder_3and_deg2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Vertex' does not depend on any axioms
'RhoFloor.Frontier.Track53.Cell' does not depend on any axioms
'RhoFloor.Frontier.Track53.cellDim' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.dropBit' does not depend on any axioms
'RhoFloor.Frontier.Track53.skip' does not depend on any axioms
'RhoFloor.Frontier.Track53.test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.flipBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.hypercubeFillK' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.cubicalBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.hypercubeFillK_boundary_eq_alt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.hypercubeFillK_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.hypercubeFillK_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.cubeUsage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.hypercubeFillK_exact_usage_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.hypercube_k_skeleton_congestion_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track53.superleg_usage_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.superleg_block_cancellation_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track53.blockWalk' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track53.LadderCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.shiftLoad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.CubeCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.superleg_exact_certificates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Point' does not depend on any axioms
'RhoFloor.Frontier.Track53.Cochain' does not depend on any axioms
'RhoFloor.Frontier.Track53.Run' does not depend on any axioms
'RhoFloor.Frontier.Track53.translate' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.finishRun' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.integrateRun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.pathEnd' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.integral' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.beta' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.relator' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.loopWord' depends on axioms: [propext]
'RhoFloor.Frontier.Track53.heisenberg_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.heisenberg_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Face' does not depend on any axioms
'RhoFloor.Frontier.Track53.L1Area' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.Fills' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track53.heisenberg_gersten_cochain_cubic_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
~~~

## Independent verification

The standard-library script checks finite instances and negative controls separately from the Lean proofs. It also checks source digests, declaration inventory, exact documentation links, capstone references and the audit output. The finite experiments are regression tests. The universal statements depend on the kernel-checked proofs.

## Verifier output

~~~text
PASS A1/A2d 512 formal squares, 9 valid sums, two quadratic outputs, missing product rejected
PASS A3 50 pivot descents, raw span counterexample, 6561 signed two-mode lifts
PASS A4 all 6561 entries at m=7, 120 profiles, unique pair profile, rank-four control
PASS B1 all tuples, deletions, weighted stars and cell loads through Q3 including vertices
PASS B2 Mobius-16 and shifted Q4 coefficients 2 and 1 for block sizes 1, 2, 4
PASS B3 1029 translated faces, loops r=0..32, signed area and incorrect cochain control
PASS C1a 595 pairs of cubic monomials, 2667 codimension-two flats, non-vacuous tau product-coset witness
PASS C1b 5053 output masks, 200 determinant contractions over GF(2) and GF(4)
PASS C2 both fibers have the required evaluation ranks, AI 2/2/3, threshold fails at 2
PASS C3 all 18 proper images at N=2,3, sharp s=0, Sylvester rank and orthogonality k=0..8
PASS sources 3 unchanged Stage 1 digests, 4 Lean files, zero forbidden tokens or local URLs
PASS inventory 100 public, 70 private, 35 capstone conjuncts, 300 exact links
PASS build and audit transcripts cover all modules and public declarations, 36 theorems use only the approved three
~~~
