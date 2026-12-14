# Track 50 Lean status

Lean 4.36.0 on Linux, branch `track50/neon-rigidity-avoid-discrepancy`, starting point `4981e8da0849701f283884d28db44d8c3535dc56`. The [brief](../../sketches/frontier_tracks/track50_neon_rigidity_avoid_discrepancy/BRIEF.md) explains the corrected rank range, sample budget and tile threshold. The [proof draft](../../sketches/frontier_tracks/track50_neon_rigidity_avoid_discrepancy/PROOF_DRAFT.md) follows the actual arguments.

## Source inventory

| Module | Lines | Public theorems | Public defs | Abbrev | Public total | Private theorems | Private defs | Written declarations |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Track50CodeRigidity](Track50CodeRigidity.lean) | 680 | 19 | 14 | 0 | 33 | 14 | 1 | 48 |
| [Track50SpectralSSS](Track50SpectralSSS.lean) | 325 | 7 | 7 | 0 | 14 | 10 | 0 | 24 |
| [Track50AlgebraicWalls](Track50AlgebraicWalls.lean) | 582 | 16 | 6 | 1 | 23 | 17 | 4 | 44 |
| [Track50](Track50.lean) | 229 | 1 | 0 | 0 | 1 | 0 | 0 | 1 |
| **Total** | 1816 | 43 | 27 | 1 | 71 | 41 | 5 | 117 |

[`track50_master_capstone`](Track50.lean#L20) is a closed conjunction of the 42 public component theorems. The live verifier walks its imported type and checks definitional equality with each full theorem type, including the nested conjunctions in the finite avoidance example and the affine counterexample. It enumerates the constant names stored in all four imported modules, excluding only private and internal declarations. This includes generated equations in other namespaces. The axiom audit below includes 71 source names and 21 generated names, for 92 queries. Every dependency is in the set `propext`, `Classical.choice`, `Quot.sound`. Private helper declarations are listed for proof navigation.

## Reproduction

The umbrella target and all four warning-as-error checks exited zero. No Track 50 file changes the heartbeat or recursion limit. The three preserved Stage 1 files match their original SHA-256 digests. The direct project imports outside the track are `RangeAvoidanceDeepFloor`, `MetaComplexityOWFFloor` and `Degree2RigidityAvoidFloor`. Only the umbrella and the algebraic module need the last dependency.

The supplied cache lacked the degree-two module. Its existing transitive certificate workers exceeded the memory limit with asynchronous elaboration. After a memory-limit failure, the remaining prerequisites were built serially with a temporary copy of the package configuration setting `weakLeanArgs = ["-DElab.async=false"]`. Some single certificate computations still needed more storage. For the four `Push8CertPair3W` workers and `ConcreteCircuitPush7`, a temporary GMP allocator stored large integer buffers in a file-backed mapping, reclaiming empty regions on disk. This was confined to those prerequisite builds. The 8 GiB memory limit, zero swap, core 3, single Lean thread, original sources and kernel checks stayed in effect. The temporary files are unnecessary for the checks below against the populated cache. The umbrella build, all four file checks and the live audit use the normal configuration and standard allocator. Run from `rhofloor`.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track50
for module in Track50CodeRigidity Track50SpectralSSS Track50AlgebraicWalls Track50; do
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true "RhoFloor/Frontier/$module.lean"
done
V=sketches/frontier_tracks/track50_neon_rigidity_avoid_discrepancy/verify_track50.py
taskset -c 3 python3 -W error -B "$V"
taskset -c 3 python3 -W error -B "$V" --lean
git diff --check 4981e8d..HEAD
```

The default verifier is independent of Lean. The additional live mode uses the same resource wrapper for both Lean subprocesses and compares the entire transcript byte for byte.

## Anchored declarations

### Track50CodeRigidity

| Line | Visibility | Kind | Declaration |
| ---: | --- | --- | --- |
| 24 | public | def | [`rectSparsity`](Track50CodeRigidity.lean#L24) |
| 27 | public | def | [`vecWeight`](Track50CodeRigidity.lean#L27) |
| 30 | public | def | [`HasRowCodeDist`](Track50CodeRigidity.lean#L30) |
| 33 | public | def | [`HasRectRankLe`](Track50CodeRigidity.lean#L33) |
| 36 | public | theorem | [`vecWeight_sum`](Track50CodeRigidity.lean#L36) |
| 40 | public | theorem | [`rectSparsity_rows`](Track50CodeRigidity.lean#L40) |
| 46 | public | theorem | [`binary_ball_card`](Track50CodeRigidity.lean#L46) |
| 50 | public | theorem | [`selectRows`](Track50CodeRigidity.lean#L50) |
| 56 | public | theorem | [`lightRows`](Track50CodeRigidity.lean#L56) |
| 75 | private | theorem | [`weight_combination`](Track50CodeRigidity.lean#L75) |
| 97 | private | theorem | [`code_collision`](Track50CodeRigidity.lean#L97) |
| 134 | public | theorem | [`code_rigidity_rankNullity_f2`](Track50CodeRigidity.lean#L134) |
| 144 | public | theorem | [`code_rigidity_hammingBall_f2`](Track50CodeRigidity.lean#L144) |
| 166 | public | def | [`stackedCodeMatrix`](Track50CodeRigidity.lean#L166) |
| 170 | public | theorem | [`stackedCodeMatrix_isRigidMatrix`](Track50CodeRigidity.lean#L170) |
| 207 | public | def | [`IsExactRigidityGen`](Track50CodeRigidity.lean#L207) |
| 211 | public | theorem | [`isRigidMatrix_avoids_exactRigidityGen`](Track50CodeRigidity.lean#L211) |
| 220 | private | theorem | [`realizeOutputs`](Track50CodeRigidity.lean#L220) |
| 233 | public | theorem | [`exists_exactRigidityGen`](Track50CodeRigidity.lean#L233) |
| 254 | public | theorem | [`justesen_ball_bound`](Track50CodeRigidity.lean#L254) |
| 283 | public | def | [`coefficients`](Track50CodeRigidity.lean#L283) |
| 287 | public | def | [`outerValue`](Track50CodeRigidity.lean#L287) |
| 291 | public | def | [`innerWord`](Track50CodeRigidity.lean#L291) |
| 296 | private | theorem | [`recoverPair`](Track50CodeRigidity.lean#L296) |
| 308 | public | def | [`justesenEncoder`](Track50CodeRigidity.lean#L308) |
| 327 | private | theorem | [`fewRoots`](Track50CodeRigidity.lean#L327) |
| 355 | private | def | [`joinHalves`](Track50CodeRigidity.lean#L355) |
| 359 | private | theorem | [`halves_eq`](Track50CodeRigidity.lean#L359) |
| 367 | private | theorem | [`halves_weight`](Track50CodeRigidity.lean#L367) |
| 374 | private | theorem | [`punctured_bound`](Track50CodeRigidity.lean#L374) |
| 406 | private | theorem | [`manyHeavy`](Track50CodeRigidity.lean#L406) |
| 440 | public | def | [`justesenDistance`](Track50CodeRigidity.lean#L440) |
| 444 | private | theorem | [`encoderDist`](Track50CodeRigidity.lean#L444) |
| 470 | public | def | [`binaryBasis`](Track50CodeRigidity.lean#L470) |
| 473 | public | def | [`fieldPoints`](Track50CodeRigidity.lean#L473) |
| 478 | public | def | [`justesenGenMatrix`](Track50CodeRigidity.lean#L478) |
| 484 | public | theorem | [`justesen_min_dist`](Track50CodeRigidity.lean#L484) |
| 491 | public | theorem | [`justesen_min_dist_ge_div64`](Track50CodeRigidity.lean#L491) |
| 520 | public | theorem | [`justesen_dim_pos`](Track50CodeRigidity.lean#L520) |
| 524 | public | theorem | [`explicit_justesen_isRigidMatrix`](Track50CodeRigidity.lean#L524) |
| 536 | private | theorem | [`ball_groups`](Track50CodeRigidity.lean#L536) |
| 556 | public | theorem | [`justesen_log_floor`](Track50CodeRigidity.lean#L556) |
| 593 | public | theorem | [`justesen_log2_rigidity`](Track50CodeRigidity.lean#L593) |
| 610 | public | theorem | [`exists_exactRigidityGen_short`](Track50CodeRigidity.lean#L610) |
| 641 | private | theorem | [`sample_radius`](Track50CodeRigidity.lean#L641) |
| 651 | private | theorem | [`sample_distance`](Track50CodeRigidity.lean#L651) |
| 657 | private | theorem | [`sample_ratio`](Track50CodeRigidity.lean#L657) |
| 662 | public | theorem | [`justesen_avoidance_sample`](Track50CodeRigidity.lean#L662) |

### Track50SpectralSSS

| Line | Visibility | Kind | Declaration |
| ---: | --- | --- | --- |
| 19 | public | def | [`f2Sign`](Track50SpectralSSS.lean#L19) |
| 21 | public | def | [`signMatrix`](Track50SpectralSSS.lean#L21) |
| 24 | private | theorem | [`sign_sq`](Track50SpectralSSS.lean#L24) |
| 28 | private | theorem | [`correlation`](Track50SpectralSSS.lean#L28) |
| 39 | public | def | [`RowSumBound`](Track50SpectralSSS.lean#L39) |
| 42 | private | theorem | [`gram_sum`](Track50SpectralSSS.lean#L42) |
| 51 | public | theorem | [`spectral_f2_rigidity_sq_le`](Track50SpectralSSS.lean#L51) |
| 94 | public | theorem | [`hadamard_f2_rigidity_sq_le`](Track50SpectralSSS.lean#L94) |
| 103 | public | def | [`wordEquiv`](Track50SpectralSSS.lean#L103) |
| 106 | public | def | [`sylvesterIPMatrix`](Track50SpectralSSS.lean#L106) |
| 110 | public | theorem | [`sylvesterIP_hasRankLe`](Track50SpectralSSS.lean#L110) |
| 114 | private | theorem | [`walsh_cancel`](Track50SpectralSSS.lean#L114) |
| 129 | public | theorem | [`sylvester_tight`](Track50SpectralSSS.lean#L129) |
| 153 | public | def | [`AllSubmatricesFullRank`](Track50SpectralSSS.lean#L153) |
| 156 | private | theorem | [`chooseColumn`](Track50SpectralSSS.lean#L156) |
| 181 | private | theorem | [`cleanRectangle`](Track50SpectralSSS.lean#L181) |
| 206 | private | theorem | [`lightHalf`](Track50SpectralSSS.lean#L206) |
| 217 | private | theorem | [`survivor_bound`](Track50SpectralSSS.lean#L217) |
| 235 | private | theorem | [`sss_arithmetic`](Track50SpectralSSS.lean#L235) |
| 247 | public | theorem | [`sss_totally_nonsingular_rigidity_nat`](Track50SpectralSSS.lean#L247) |
| 260 | private | theorem | [`cauchy_kernel`](Track50SpectralSSS.lean#L260) |
| 300 | public | def | [`cauchyMatrix`](Track50SpectralSSS.lean#L300) |
| 303 | public | theorem | [`cauchy_allSubmatricesFullRank`](Track50SpectralSSS.lean#L303) |
| 316 | public | theorem | [`finiteField_cauchy_witness`](Track50SpectralSSS.lean#L316) |

### Track50AlgebraicWalls

| Line | Visibility | Kind | Declaration |
| ---: | --- | --- | --- |
| 24 | public | def | [`regLift`](Track50AlgebraicWalls.lean#L24) |
| 31 | private | theorem | [`lift_entry`](Track50AlgebraicWalls.lean#L31) |
| 37 | public | theorem | [`regLift_mul`](Track50AlgebraicWalls.lean#L37) |
| 47 | private | theorem | [`lift_add`](Track50AlgebraicWalls.lean#L47) |
| 52 | private | def | [`slice`](Track50AlgebraicWalls.lean#L52) |
| 56 | private | theorem | [`sparsity_slices`](Track50AlgebraicWalls.lean#L56) |
| 70 | private | def | [`recover`](Track50AlgebraicWalls.lean#L70) |
| 74 | private | theorem | [`recover_lift`](Track50AlgebraicWalls.lean#L74) |
| 80 | private | theorem | [`recover_add`](Track50AlgebraicWalls.lean#L80) |
| 86 | private | theorem | [`recover_rank`](Track50AlgebraicWalls.lean#L86) |
| 103 | private | theorem | [`recover_sparse`](Track50AlgebraicWalls.lean#L103) |
| 117 | public | theorem | [`fieldExtension_rigidity_lower`](Track50AlgebraicWalls.lean#L117) |
| 135 | public | theorem | [`fieldExtension_rigidity_upper`](Track50AlgebraicWalls.lean#L135) |
| 148 | public | theorem | [`f4_sandwich`](Track50AlgebraicWalls.lean#L148) |
| 164 | public | abbrev | [`OrderedPair`](Track50AlgebraicWalls.lean#L164) |
| 166 | public | theorem | [`orderedPair_card`](Track50AlgebraicWalls.lean#L166) |
| 171 | public | def | [`compound2`](Track50AlgebraicWalls.lean#L171) |
| 175 | private | theorem | [`pair_sum`](Track50AlgebraicWalls.lean#L175) |
| 193 | private | theorem | [`bilinear_minor`](Track50AlgebraicWalls.lean#L193) |
| 209 | public | theorem | [`compound2_mul`](Track50AlgebraicWalls.lean#L209) |
| 217 | public | theorem | [`compound2_one`](Track50AlgebraicWalls.lean#L217) |
| 229 | private | theorem | [`sandwich`](Track50AlgebraicWalls.lean#L229) |
| 243 | private | theorem | [`compound_block_bound`](Track50AlgebraicWalls.lean#L243) |
| 270 | public | def | [`indexWords`](Track50AlgebraicWalls.lean#L270) |
| 273 | public | def | [`kroneckerPow`](Track50AlgebraicWalls.lean#L273) |
| 277 | public | theorem | [`kroneckerPow_f2_collapse`](Track50AlgebraicWalls.lean#L277) |
| 312 | public | def | [`additivePower`](Track50AlgebraicWalls.lean#L312) |
| 316 | public | theorem | [`additivePower_rank`](Track50AlgebraicWalls.lean#L316) |
| 328 | public | def | [`disjMatrix`](Track50AlgebraicWalls.lean#L328) |
| 331 | public | theorem | [`disjMatrix_full_rank`](Track50AlgebraicWalls.lean#L331) |
| 359 | private | def | [`shell`](Track50AlgebraicWalls.lean#L359) |
| 363 | private | theorem | [`gapWeight`](Track50AlgebraicWalls.lean#L363) |
| 371 | private | theorem | [`shell_sparse`](Track50AlgebraicWalls.lean#L371) |
| 396 | private | theorem | [`mask_rank`](Track50AlgebraicWalls.lean#L396) |
| 404 | public | theorem | [`disjMatrix_alman_williams_sharp`](Track50AlgebraicWalls.lean#L404) |
| 419 | public | theorem | [`disjMatrix_alman_williams_decomp`](Track50AlgebraicWalls.lean#L419) |
| 430 | public | theorem | [`identity_isTileRankOneRigidMatrix`](Track50AlgebraicWalls.lean#L430) |
| 464 | private | theorem | [`packing_failure`](Track50AlgebraicWalls.lean#L464) |
| 501 | private | def | [`affinePoint`](Track50AlgebraicWalls.lean#L501) |
| 506 | private | theorem | [`affine_unique`](Track50AlgebraicWalls.lean#L506) |
| 525 | public | theorem | [`affine_identity_failure`](Track50AlgebraicWalls.lean#L525) |
| 542 | public | theorem | [`tile_cutoff_counterexample`](Track50AlgebraicWalls.lean#L542) |
| 552 | private | theorem | [`tilePack_surjective`](Track50AlgebraicWalls.lean#L552) |
| 564 | public | theorem | [`identity_avoids_tileRigidQuadPrinter`](Track50AlgebraicWalls.lean#L564) |

### Track50

| Line | Visibility | Kind | Declaration |
| ---: | --- | --- | --- |
| 20 | public | theorem | [`track50_master_capstone`](Track50.lean#L20) |

## Axiom transcript

```text
'RhoFloor.Compression.hammingDist.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.AllSubmatricesFullRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.HasRectRankLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.HasRowCodeDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.HasRowCodeDist.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.IsExactRigidityGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.OrderedPair' does not depend on any axioms
'RhoFloor.ExplicitRigidityFloor.RowSumBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.additivePower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.additivePower.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.additivePower_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.affine_identity_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.binaryBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.binaryBasis.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.binary_ball_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.cauchyMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.cauchy_allSubmatricesFullRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.code_rigidity_hammingBall_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.code_rigidity_rankNullity_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.coefficients.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.compound2' depends on axioms: [Quot.sound]
'RhoFloor.ExplicitRigidityFloor.compound2.eq_1' depends on axioms: [Quot.sound]
'RhoFloor.ExplicitRigidityFloor.compound2_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.compound2_one' depends on axioms: [propext, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.disjMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.disjMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.disjMatrix_alman_williams_decomp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.disjMatrix_alman_williams_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.disjMatrix_full_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.exists_exactRigidityGen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.exists_exactRigidityGen_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.explicit_justesen_isRigidMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.f2Sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.f4_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.fieldExtension_rigidity_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.fieldExtension_rigidity_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.fieldPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.fieldPoints.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.finiteField_cauchy_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.hadamard_f2_rigidity_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.identity_avoids_tileRigidQuadPrinter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.identity_isTileRankOneRigidMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.indexWords' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.innerWord' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.innerWord.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.isRigidMatrix_avoids_exactRigidityGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesenDistance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesenEncoder' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesenEncoder.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesenGenMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_avoidance_sample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_ball_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_dim_pos' depends on axioms: [propext, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_log2_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_log_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_min_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.justesen_min_dist_ge_div64' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.kroneckerPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.kroneckerPow.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.kroneckerPow_f2_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.lightRows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.orderedPair_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.outerValue' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.outerValue.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.rectSparsity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.rectSparsity.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.rectSparsity.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.rectSparsity_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.regLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.regLift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.regLift_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.selectRows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.signMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.signMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.spectral_f2_rigidity_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.sss_totally_nonsingular_rigidity_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.stackedCodeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.stackedCodeMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.stackedCodeMatrix_isRigidMatrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.ExplicitRigidityFloor.sylvesterIPMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.sylvesterIPMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.sylvesterIP_hasRankLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.sylvester_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.tile_cutoff_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.track50_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.vecWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.vecWeight.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.vecWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.vecWeight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.ExplicitRigidityFloor.wordEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.RangeAvoidanceDeepFloor.matrixHammingDist.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Verifier transcript

```text
T1a-b   binary row spaces in dimension 5, exact stacked distances [8, 4, 0], inclusions OK
T2a/6b  all 65536 binary competitors at N=4, Sylvester Gram, rank and equality n=0..7 OK
T1c     GF(256) evaluation, 126 roots, linearity, ell=8..128 and log floors OK
        ell=16 N=2097120 r=1448 t=116 d>=126724 strict budget s=572742227
        exact image with 14299686091 seed bits, 4397912294400 output bits OK
T3      all minors over F7 and F11, exact rank-one distance 3 at N=3, SSS obstruction OK
T4      exact distances for all 256 matrices over F4, all 6 bases, both bounds OK
T5      4096 integral compound products, 651 binary row planes, b=3 equality OK
        affine b=8 shortcut refuted at k=56, r=49
T6      16 binary bases through power 4, DISJ full rank and every shell n=0..8 OK
Hygiene 4 Lean files, 71 public and 46 private declarations, all anchors and Stage 1 hashes OK
Audit   42 capstone components and 92 dependency records OK
PASS
```

## Live verifier transcript

```text
T1a-b   binary row spaces in dimension 5, exact stacked distances [8, 4, 0], inclusions OK
T2a/6b  all 65536 binary competitors at N=4, Sylvester Gram, rank and equality n=0..7 OK
T1c     GF(256) evaluation, 126 roots, linearity, ell=8..128 and log floors OK
        ell=16 N=2097120 r=1448 t=116 d>=126724 strict budget s=572742227
        exact image with 14299686091 seed bits, 4397912294400 output bits OK
T3      all minors over F7 and F11, exact rank-one distance 3 at N=3, SSS obstruction OK
T4      exact distances for all 256 matrices over F4, all 6 bases, both bounds OK
T5      4096 integral compound products, 651 binary row planes, b=3 equality OK
        affine b=8 shortcut refuted at k=56, r=49
T6      16 binary bases through power 4, DISJ full rank and every shell n=0..8 OK
Hygiene 4 Lean files, 71 public and 46 private declarations, all anchors and Stage 1 hashes OK
Audit   42 capstone components and 92 dependency records OK
Lean    imported types match every conjunct, live axiom transcript identical
PASS
```
