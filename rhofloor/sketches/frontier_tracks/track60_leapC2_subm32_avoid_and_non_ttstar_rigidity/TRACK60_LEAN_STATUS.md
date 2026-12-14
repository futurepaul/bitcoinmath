# Track 60 · Lean verification record

Stage 2 on `track60/neon-leapC2-subm32-avoid-and-non-ttstar-rigidity` uses Lean 4.36.0 and Mathlib 4.36.0. All paths below are relative to this directory. The [brief](BRIEF.md) and [proof draft](PROOF_DRAFT.md) explain the scope.

## Inventory

| Module | Lines | Public theorems | Public definitions and abbreviations | Private declarations | SHA-256 |
|---|---:|---:|---:|---:|---|
| Track60Depth2DyadicAndSubspaceWalls | 851 | 16 | 14 | 31 | `32da244939d74854b72b84b52a33cec7dbfb2bf54423b8963afb0299d269204a` |
| Track60NC03LinearAndTraceAvoid | 1076 | 14 | 26 | 34 | `8c39859e81aae5301648174f59486864ed1c60288dc08d6819ddb8f599d98522` |
| Track60TiledCosetAvoidAndGBHardness | 268 | 7 | 10 | 7 | `022c34a05627799b6379ae44a630375a783fb8b8e2812e900c8d1c2fb240f621` |
| Track60 | 87 | 1 | 0 | 0 | `0217072611a574e277653ca5d25c49808341d839d3cadd328cac41244a702edf` |

The four sources contain 2,282 lines and 160 named declarations. There are 38 public theorems including the capstone, 50 public definitions or abbreviations and 72 private declarations. The independent driver also discovers all 34 additional constants emitted under the public namespace by Lean. The total of 122 audited names splits into 16 with no dependencies, 4 using only propext, 6 using propext and Quot.sound, and 96 using those two and Classical.choice. The generated driver checks the entire right-associated capstone against the types of the 37 source theorems in order using `Lean.Meta.isDefEq`.

## Immutable inputs

The reference commit is `8da4726a460b7dee0b3caca4b05acf19a69f5182`.

| Stage 1 source | SHA-256 |
|---|---|
| [SKETCH.md](SKETCH.md) | `43fb56c95a8f2a9eee7ac864e9aea79f7a0e8f192a2768b472ca69c21441878a` |
| [WISH_PROOFS.md](WISH_PROOFS.md) | `e6fcfb7ec5a7cbb556b9e07d973ba27cdbd6f91227af0a6acdcbbb8f1e93c8e6` |
| [probe_track60.py](probe_track60.py) | `d9171ea973139d2dad143e66b9ae79660d6e653c650f3b89618049836f98d29d` |

## Declaration index

Each entry points at the declaration itself. Private declarations are included for proof navigation.


### Track60Depth2DyadicAndSubspaceWalls

- [colCost](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L16)
- [rowCost](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L18)
- [split_cost](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L21)
- [reserve](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L55)
- [reserve_bounds](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L57)
- [pay_gate](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L69)
- [budget](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L80)
- [pay_scale](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L83)
- [scale_lb](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L102)
- [budget_bounds](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L122)
- [dyadic_rigidity_to_depth2_wire_lb](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L154)
- [scale_room](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L201)
- [legendre_transfer](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L222)
- [legendreHankelF2_depth2_wire_lb_logSq](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L270)
- [circulantLegendreToeplitzF2_depth2_wire_lb_logSq](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L275)
- [Probes](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L285)
- [wt](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L286)
- [rowLaw](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L288)
- [chi2](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L291)
- [weightEnum](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L294)
- [productLaw](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L297)
- [wt_prod](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L299)
- [rowLaw_walsh](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L304)
- [ortho](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L321)
- [parseval](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L332)
- [enum_total](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L343)
- [subspace_noise_chi2_eq_weightEnum](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L348)
- [binary_sum](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L360)
- [systematic](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L365)
- [subspace_systematic_basis_bounds](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L394)
- [DisjointWeight](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L411)
- [disjoint_enumerator](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L413)
- [Rows](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L421)
- [rowChar](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L422)
- [rowSpectrum](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L423)
- [ShiftPSD](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L425)
- [rowChar_add](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L428)
- [row_inv](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L435)
- [row_pos](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L452)
- [row_diag](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L462)
- [noiseMean](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L496)
- [bias](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L499)
- [mean_formula](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L502)
- [bias_energy](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L515)
- [enum_nn](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L521)
- [half_bias](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L524)
- [mean_bound](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L541)
- [small_pow](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L581)
- [averaged_bound](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L593)
- [mTuple_shiftInvariant_chi2_welch_ceiling](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L618)
- [decay](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L630)
- [overlapping_light_word](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L641)
- [disjoint_mTuple_ceiling](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L667)
- [odd_triple_obstruction](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L717)
- [even_convolution_collapse](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L745)
- [feature_shiftPSD](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L757)
- [SupportTuple](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L775)
- [probeMatrix](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L777)
- [disjoint_support_weight](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L780)
- [disjoint_sparse_rank_bound](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L808)
- [convolution_collision](../../../RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean#L832)

### Track60NC03LinearAndTraceAvoid

- [Dial](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L16)
- [Printer](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L17)
- [Printer.Avoids](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L18)
- [Fits](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L19)
- [AffineGate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L22)
- [EasyGate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L25)
- [card_le_three_subset_proper_affine_hyperplane](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L29)
- [small_fiber](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L55)
- [easy_cut](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L79)
- [peel](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L120)
- [affineHull_peeling_200_nc03_avoid](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L135)
- [Lit](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L140)
- [lit](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L141)
- [maj](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L142)
- [mux](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L143)
- [SignedGate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L144)
- [FixedOn](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L149)
- [flip_ne](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L152)
- [agrees](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L154)
- [single_gate_coordinate_forcing](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L159)
- [MinimalDense](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L229)
- [dense_extract](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L233)
- [minimalDenseSubhypergraph_avalanche_kill](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L264)
- [overlap](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L304)
- [avalanche](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L339)
- [maj3_mux_linear_2m_avoid](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L355)
- [mixed_232_linear_3m_avoid](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L360)
- [residual](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L374)
- [repeated_triple](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L377)
- [greedy_sharpness](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L392)
- [AndXor](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L417)
- [linearizedGate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L420)
- [CherryStep](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L433)
- [CherryReachable](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L444)
- [cherryReachable_inv](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L450)
- [cherry_forced_linearization](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L497)
- [cherry_matching_reachable_of_disjoint](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L576)
- [dot_sq](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L596)
- [dot_nn](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L600)
- [gram_dot](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L604)
- [gram_trace](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L609)
- [gram_power](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L616)
- [moment_ratio](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L628)
- [moment_power](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L646)
- [andXor_pureZ_trace_soundness](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L657)
- [partitionsGE2](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L705)
- [blocks_le](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L708)
- [first](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L723)
- [first_spec](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L726)
- [same_first](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L730)
- [pattern_ok](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L735)
- [walk](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L741)
- [walk_succ](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L745)
- [walk_cons](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L749)
- [walk_congr](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L759)
- [word_count](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L770)
- [walkMatrix](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L807)
- [walkWeight](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L810)
- [expand_walk](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L814)
- [SingletonCancellation](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L845)
- [independent_centered_cancellation](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L850)
- [weight_le](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L861)
- [diagonal_bound](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L869)
- [dilation](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L926)
- [dilation_even](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L929)
- [matching_walk_trace_expectation_le](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L947)
- [pairedMatrix](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L980)
- [pairVec](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L985)
- [single_bilinear](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L987)
- [paired_identity](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L992)
- [traceMargin](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L1007)
- [local_cost](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L1011)
- [pair_size](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L1034)
- [andXor_trace_certificate](../../../RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean#L1042)

### Track60TiledCosetAvoidAndGBHardness

- [extractBlock](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L14)
- [tile](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L17)
- [tile_block](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L21)
- [blockRankCertifier](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L27)
- [blockRankCertifier_sound](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L30)
- [RankSeparated](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L54)
- [tiled_gabidulin_space](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L57)
- [badTiles](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L66)
- [blockTiling_doubleCounting_difference_cancellation](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L70)
- [mixedRigidityGen_sPos_tiled_coset_avoid](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L105)
- [gabidulin_tiled_avoid](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L150)
- [Twice](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L172)
- [X_M](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L174)
- [switching](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L177)
- [polarity](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L180)
- [galeBerlekamp](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L182)
- [bitZ](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L186)
- [diff](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L187)
- [four_cost](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L189)
- [rect_cost](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L196)
- [round_bit](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L211)
- [corners](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L216)
- [factor_rect](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L231)
- [galeBerlekamp_eq_rank1_f2_rigidity](../../../RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean#L241)

### Track60

- [track60_master_capstone](../../../RhoFloor/Frontier/Track60.lean#L11)

## Reproduction

Run from the `rhofloor` directory on Linux. The [verifier](verify_track60.py) uses only the Python standard library. Its default mode checks pinned sources, anchor alignment, inventories, the stored transcript and the independent examples. Use `--replay` for a fresh wrapped Lake build, four separate strict Lean compilations, and an independent Lean import that prints dependencies and checks all conjuncts. Both modes have the same successful output.

```bash
taskset -c 5 python3 -W error -B sketches/frontier_tracks/track60_leapC2_subm32_avoid_and_non_ttstar_rigidity/verify_track60.py
taskset -c 5 python3 -W error -B sketches/frontier_tracks/track60_leapC2_subm32_avoid_and_non_ttstar_rigidity/verify_track60.py --replay
```

The build record shows the command lines, Lake's final status and the exit codes for silent strict compilations. The temporary output directory is written as `$TMP`. Per-run systemd unit identifiers and Lake progress durations are omitted. The kernel block preserves the driver's stdout verbatim, including Lean line wrapping. The audit process uses the same resource wrapper and strict flags.

## Build

```text
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track60Depth2DyadicAndSubspaceWalls RhoFloor.Frontier.Track60NC03LinearAndTraceAvoid RhoFloor.Frontier.Track60TiledCosetAvoidAndGBHardness RhoFloor.Frontier.Track60
Build completed successfully (7328 jobs).
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o $TMP/Track60Depth2DyadicAndSubspaceWalls.olean RhoFloor/Frontier/Track60Depth2DyadicAndSubspaceWalls.lean
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o $TMP/Track60NC03LinearAndTraceAvoid.olean RhoFloor/Frontier/Track60NC03LinearAndTraceAvoid.lean
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o $TMP/Track60TiledCosetAvoidAndGBHardness.olean RhoFloor/Frontier/Track60TiledCosetAvoidAndGBHardness.lean
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o $TMP/Track60.olean RhoFloor/Frontier/Track60.lean
exit 0
```

## Kernel audit

```text
'RhoFloor.Track60.dyadic_rigidity_to_depth2_wire_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.legendreHankelF2_depth2_wire_lb_logSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.circulantLegendreToeplitzF2_depth2_wire_lb_logSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track60.Probes' does not depend on any axioms
'RhoFloor.Track60.wt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.rowLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.chi2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.weightEnum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.productLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.rowLaw_walsh' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.subspace_noise_chi2_eq_weightEnum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.subspace_systematic_basis_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.DisjointWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.disjoint_enumerator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.Rows' does not depend on any axioms
'RhoFloor.Track60.rowChar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.rowSpectrum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.ShiftPSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.noiseMean' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.mTuple_shiftInvariant_chi2_welch_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.overlapping_light_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.disjoint_mTuple_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.odd_triple_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.even_convolution_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.feature_shiftPSD' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.SupportTuple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.probeMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.disjoint_support_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.disjoint_sparse_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.convolution_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.Dial' does not depend on any axioms
'RhoFloor.Track60.Printer' does not depend on any axioms
'RhoFloor.Track60.Printer.Avoids' does not depend on any axioms
'RhoFloor.Track60.Fits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.AffineGate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.EasyGate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.card_le_three_subset_proper_affine_hyperplane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track60.affineHull_peeling_200_nc03_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.Lit' does not depend on any axioms
'RhoFloor.Track60.lit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.maj' does not depend on any axioms
'RhoFloor.Track60.mux' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.SignedGate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.FixedOn' does not depend on any axioms
'RhoFloor.Track60.single_gate_coordinate_forcing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.MinimalDense' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.minimalDenseSubhypergraph_avalanche_kill' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.maj3_mux_linear_2m_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.mixed_232_linear_3m_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.residual' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track60.greedy_sharpness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.AndXor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.CherryStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.CherryReachable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.cherry_forced_linearization' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.cherry_matching_reachable_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.andXor_pureZ_trace_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.partitionsGE2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.walk' does not depend on any axioms
'RhoFloor.Track60.walkMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.walkWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.SingletonCancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.independent_centered_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.dilation' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track60.matching_walk_trace_expectation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.pairedMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.pairVec' does not depend on any axioms
'RhoFloor.Track60.paired_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.traceMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.andXor_trace_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.extractBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.tile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.tile_block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.blockRankCertifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.blockRankCertifier_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.RankSeparated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.tiled_gabidulin_space' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.badTiles' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.blockTiling_doubleCounting_difference_cancellation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track60.mixedRigidityGen_sPos_tiled_coset_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.gabidulin_tiled_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.Twice' does not depend on any axioms
'RhoFloor.Track60.X_M' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.switching' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.polarity' does not depend on any axioms
'RhoFloor.Track60.galeBerlekamp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.galeBerlekamp_eq_rank1_f2_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.track60_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.residual._proof_1' depends on axioms: [propext]
'RhoFloor.Track60.walk.eq_1' does not depend on any axioms
'RhoFloor.Track60.switching.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.rowChar.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.dilation.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track60.rowSpectrum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.FixedOn.eq_1' does not depend on any axioms
'RhoFloor.Track60.gabidulin_tiled_avoid._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.walkMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.tiled_gabidulin_space._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track60.extractBlock.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.CherryReachable._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.wt.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.chi2.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.galeBerlekamp._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.EasyGate._proof_1' depends on axioms: [propext]
'RhoFloor.Track60.productLaw.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.CherryReachable._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.polarity.eq_1' does not depend on any axioms
'RhoFloor.Track60.pairVec.eq_1' does not depend on any axioms
'RhoFloor.Track60.weightEnum._proof_1' depends on axioms: [propext]
'RhoFloor.Track60.residual.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track60.walkWeight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.weightEnum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.tile.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.walkMatrix.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.CherryReachable.match_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track60.CherryReachable._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.lit.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.mux.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.pairedMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.AndXor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.probeMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track60.rowLaw._proof_1' depends on axioms: [propext]
Confirmed 37 conjuncts by definitional equality.
```

## Finite verifier

```text
A1  3841 bit budgets, both column orders, 5780 gate charges and three nonzero circuits
A2  four exact laws, tensor powers, Walsh moments, 175616 odd triples and convolution collisions
B1  200 + 32 + 24 truth tables, m+1, 2m, 3m, and all 31 residual subsets
B2  both cherry exits, 512 signs, mean trace 558, positive margin 1536, and induced matchings
B3  256 Gabidulin words, tight bad-tile counts, fifth candidate, 151552 affine range checks
B4  all 530 sign matrices of orders one through three and an unbalanced control
Sources  3 provenance and 4 Lean digests, 160 anchors, no unused helpers
Kernel  88 authored, 34 generated, 37 exact conjuncts
PASS  Track 60
```
