# Track 56 · Lean verification

The baseline is `1382d13501f57242fdc06720dd7652e4082b9bc4` on `track56/neon-leapB-semantic-slp-gersten-dehn`. The three Stage 1 inputs are byte-pinned in [the checker](verify_track56.py). All imports in the four mathematics files are Mathlib or another Track 56 file.

## Inventory

Source counts include named declarations and instances written at top level, with private helpers included in the first count. The theorem column counts public theorem statements. The audit independently enumerates nonprivate, noninternal names in the five loaded module tables. It includes constructors, projections, instances, auxiliary equations, recursors and generated names, even those outside the Track 56 namespace.

| Module | Lines | Source | Public source | Theorems | Audited | SHA-256 |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Track56SlpDehnRetraction | 909 | 118 | 78 | 35 | 178 | `a0b9cf674781669926fca18e9e45d564cc7b23ab6085b2db74a8f8d04c4055bb` |
| Track56HydraTowerSlpDehn | 741 | 100 | 66 | 24 | 114 | `490f4f51c1ad3d53199bb67139c5eb9db4a583fd7314db408f5e258cb0366179` |
| Track56SemanticHolonomyHypercube | 290 | 55 | 46 | 12 | 100 | `aa6468a96adfa6499b25449eb60061f1bfa2e48cf76bec45326c5b90058ffe87` |
| Track56CircuitCurvatureAndRimWall | 540 | 85 | 56 | 16 | 91 | `f7e727952b6aed7d543294d76b4fd3c4151f8e5894d9139f6a1b3e68ac554433` |
| Track56 | 190 | 1 | 1 | 1 | 1 | `b55059ba16862a0bbf56146e9edb365cda03ec697bd3990c6dc5927fafa2cfb2` |

The five files have 2,670 lines, 359 source declarations and 247 public source declarations. Of the 88 public source theorems, 87 occur exactly once in the umbrella. A separate metaprogram compares each conjunct against the corresponding constant type using definitional equality. The full signature includes all implicit binders. The exported conjunction follows the same order as the index below.

## Reproduction

From `rhofloor` run `taskset -c 1 python3 -W error -B sketches/frontier_tracks/track56_leapB_semantic_slp_gersten_dehn/verify_track56.py`. Add `--kernel` to rebuild and replay the environment scan, five strict elaborations, type comparisons and standalone audit. Replay requires the project toolchain, systemd user scopes and CPU 1. The normal finite checker needs only the standard library and the checked-in files.

The build transcript records a Lake build after compiling each target and then five fresh direct runs with warnings treated as errors. Scope IDs identify the recorded executions. The checker pins these bytes and verifies the ordered commands, exit codes and output. Replay compares the complete audit output byte for byte. The checker creates temporary Lean drivers outside the project and runs every Lean and Lake process from `rhofloor` in the same resource limits.

## Public theorem index

### Track56SlpDehnRetraction

- [`Run.weaken`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L28)
- [`Run.join`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L33)
- [`AreaLE.mono`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L84)
- [`AreaLE.rel`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L88)
- [`AreaLE.mul`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L91)
- [`AreaLE.inv`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L97)
- [`AreaLE.shift`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L106)
- [`proofDag_vanKampen_area_le_two_pow_mulDepth`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L136)
- [`retract_inl`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L199)
- [`retract_def`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L205)
- [`Has.mono`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L241)
- [`slpDehn_ext_retraction_invariance`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L276)
- [`retractProof_sound`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L299)
- [`retractProof_size_le`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L302)
- [`wordSize_retract`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L305)
- [`dx_zero`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L312)
- [`dx_next`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L313)
- [`dx_add`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L315)
- [`heisenberg_loop_log_slp_dehn`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L526)
- [`proofDag_complete`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L594)
- [`extension_proof_exists`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L605)
- [`Move.one_act`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L641)
- [`Move.one_fee`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L642)
- [`Move.mul_act`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L643)
- [`Move.mul_fee`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L644)
- [`Move.inv_fee`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L646)
- [`Move.cancel`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L648)
- [`Move.cancel'`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L649)
- [`AreaLE.hom`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L668)
- [`gersten_bound`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L679)
- [`moveDifference`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L739)
- [`moveComm`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L743)
- [`heisenberg_homological_floor`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L769)
- [`bs12_two_adic_gersten_cochain`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L854)
- [`bs12_homological_area_exact`](../../../RhoFloor/Frontier/Track56SlpDehnRetraction.lean#L887)

### Track56HydraTowerSlpDehn

- [`thetaOf`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L23)
- [`tiOf`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L24)
- [`hydraTheta_inverse`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L34)
- [`hydra_theta_inv_exact_prefix`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L210)
- [`hydra_bucket_disjoint`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L241)
- [`hydra_subgroup_free_ping_pong`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L287)
- [`hydra3_exact_recurrence`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L313)
- [`hydraPath_length`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L346)
- [`hydraPath_travel`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L395)
- [`hydra_conjugate`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L404)
- [`hydra3_identity`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L437)
- [`dist_eval`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L532)
- [`hydra_metric`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L536)
- [`dist_lipschitz`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L546)
- [`phiHa`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L573)
- [`phiT`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L574)
- [`phiS`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L575)
- [`hydra_cells_bounded`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L606)
- [`hydra_phi_target`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L615)
- [`double_commutator_cochain_area_lb`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L622)
- [`hydra3_slp_dehn_tower_lb_with_extensions`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L630)
- [`gamma_subgroup_free`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L658)
- [`hydra_proof_exists`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L684)
- [`hydra_word_length`](../../../RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean#L712)

### Track56SemanticHolonomyHypercube

- [`SemanticHolonomyGraph.sound_spokes`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L41)
- [`SemanticHolonomyGraph.sound_walk`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L45)
- [`semantic_cone_sound_iff_flat`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L55)
- [`twisted_c4_no_cone`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L79)
- [`cup_square`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L129)
- [`semantic_hypercube_cocycle_vanishes_on_comm`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L142)
- [`cup_geo`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L157)
- [`cup_triangle`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L173)
- [`silent_count`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L194)
- [`disjoint_pair_count`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L240)
- [`semantic_disjoint_pairs`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L260)
- [`semantic_hypercube_canonical_triangle_arf1_and_three_eighths`](../../../RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean#L277)

### Track56CircuitCurvatureAndRimWall

- [`cnot_row`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L27)
- [`cnot_self`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L34)
- [`cnot_steinberg_heisenberg_commutator`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L40)
- [`toffoli_self`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L66)
- [`toffoli_commutator_eq_cccx`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L71)
- [`cnot1D_cutRank_potential_step_le_one`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L164)
- [`cutRank_id`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L176)
- [`cutRank_bound`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L184)
- [`antiTriangular_det`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L202)
- [`antiTriangular_cut`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L240)
- [`antiTriangular_cutRank`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L265)
- [`antiTriangular_cnot1D_lb_ge_half_sq`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L270)
- [`mobiusKantor16_girth_eq_six`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L332)
- [`encoded_triangle`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L412)
- [`k4_fillable_single`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L464)
- [`k4xk4_b1_congestion_eq_three_over_32`](../../../RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean#L529)

### Track56

- [`track56_master_capstone`](../../../RhoFloor/Frontier/Track56.lean#L14)

## Build transcript

```text
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean --version
Running as unit: run-p3423761-i20211908.scope; invocation ID: fefdff9da92a4a719daaec1ce57953d0
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track56SlpDehnRetraction RhoFloor.Frontier.Track56HydraTowerSlpDehn RhoFloor.Frontier.Track56SemanticHolonomyHypercube RhoFloor.Frontier.Track56CircuitCurvatureAndRimWall RhoFloor.Frontier.Track56
Running as unit: run-p3423863-i20211909.scope; invocation ID: fd978acfd6c94c35a5830b35851b3127
Build completed successfully (3819 jobs).
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track56SlpDehnRetraction.lean
Running as unit: run-p3423974-i20211910.scope; invocation ID: ba335fb8b7e04356a0626f2603be7aea
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track56HydraTowerSlpDehn.lean
Running as unit: run-p3424525-i20211912.scope; invocation ID: 9d1ec2a2abef4dd4b0acfa3f87ed8117
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track56SemanticHolonomyHypercube.lean
Running as unit: run-p3424955-i20211925.scope; invocation ID: e288f275300440daae1d250215e2ebb2
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track56CircuitCurvatureAndRimWall.lean
Running as unit: run-p3425194-i20211927.scope; invocation ID: 402d7263c26d4a5a82754d840b35cf3a
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track56.lean
Running as unit: run-p3425941-i20211965.scope; invocation ID: a09318f6598c4755844702cfe8ceef2f
exit 0
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true /tmp/Track56Alignment.lean
Running as unit: run-p3426075-i20218854.scope; invocation ID: fa8451e78aa64f2e821db216934b051d
capstone alignment: 87/87 definitionally equal
exit 0
```

## Standalone declaration audit

The enumeration in `ENUM` queries the loaded module tables. The driver imports the umbrella and Lean, then emits one `#print axioms` command per sorted name. For seven generated pattern matchers, the driver constructs the identifier from the enumerated name with `mkIdent`. The command and dependency collection are the same for all entries. Standard output follows verbatim, including continuation lines. The command was `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 1 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true /tmp/Track56Audit.lean` and exited zero.

Across 484 reports, 114 have no dependencies, 64 use only `propext`, 156 use `propext` and `Quot.sound`, and 150 use those two and `Classical.choice`. No report uses another principle.

```text
'RhoFloor.Track56.track56_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'Matrix.row.eq_1' does not depend on any axioms
'RhoFloor.Track56.BinaryMatrix' does not depend on any axioms
'RhoFloor.Track56.Bits' does not depend on any axioms
'RhoFloor.Track56.Circuit1D' does not depend on any axioms
'RhoFloor.Track56.FTwo' does not depend on any axioms
'RhoFloor.Track56.Gate1D' does not depend on any axioms
'RhoFloor.Track56.K' does not depend on any axioms
'RhoFloor.Track56.KBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.below.empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.below.face' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.below.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.face' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KBoundary.sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.KChain' does not depend on any axioms
'RhoFloor.Track56.KEdge' does not depend on any axioms
'RhoFloor.Track56.KFee' does not depend on any axioms
'RhoFloor.Track56.KTriple' does not depend on any axioms
'RhoFloor.Track56.KUsers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.MK' does not depend on any axioms
'RhoFloor.Track56.adjacent' does not depend on any axioms
'RhoFloor.Track56.antiTriangular' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.antiTriangular.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.antiTriangular_cnot1D_lb_ge_half_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.antiTriangular_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.antiTriangular_cutRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.antiTriangular_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cccx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cccx.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cnot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cnot.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cnot1DSize' does not depend on any axioms
'RhoFloor.Track56.cnot1DSize.eq_1' does not depend on any axioms
'RhoFloor.Track56.cnot1D_cutRank_potential_step_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cnot_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cnot_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cnot_steinberg_heisenberg_commutator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.corner' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.corner.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cut.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cutRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cutRank.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cutRank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cutRank_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.encodeK' does not depend on any axioms
'RhoFloor.Track56.encodeK.eq_1' does not depend on any axioms
'RhoFloor.Track56.encoded_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.endpoint' does not depend on any axioms
'RhoFloor.Track56.endpoint.eq_1' does not depend on any axioms
'RhoFloor.Track56.instDecidableUses' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.k4_fillable_single' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.k4xk4_b1_congestion_eq_three_over_32' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.kTriangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.kTriangle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.localPart' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.localPart.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.mkColor' does not depend on any axioms
'RhoFloor.Track56.mkCycle' depends on axioms: [propext]
'RhoFloor.Track56.mkNbr' depends on axioms: [propext]
'RhoFloor.Track56.mobiusKantor16_girth_eq_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.offBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.offBlock.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.offBlock.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.partK' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.partK.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.probeK' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.probeK.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.rect.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.repeatsK' does not depend on any axioms
'RhoFloor.Track56.repeatsK.eq_1' does not depend on any axioms
'RhoFloor.Track56.rotK' does not depend on any axioms
'RhoFloor.Track56.run1D' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.run1D.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.side' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.side.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.squareUsage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.squareUsage.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.toffoli' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.toffoli.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.toffoli_commutator_eq_cccx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.toffoli_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.uses' depends on axioms: [propext, Classical.choice, Quot.sound]
'FreeGroup.norm.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.GammaAction' does not depend on any axioms
'RhoFloor.Track56.GammaTilde3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.HF' does not depend on any axioms
'RhoFloor.Track56.HWord' does not depend on any axioms
'RhoFloor.Track56.HydraGen' does not depend on any axioms
'RhoFloor.Track56.HydraRules' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.casesOn' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.fixed0' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.fixed1' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.mk' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.rec' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.recOn' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.second' depends on axioms: [propext]
'RhoFloor.Track56.HydraRules.third' depends on axioms: [propext]
'RhoFloor.Track56.Letter' does not depend on any axioms
'RhoFloor.Track56.Phi_f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.bareNeg' does not depend on any axioms
'RhoFloor.Track56.bareNeg.eq_1' does not depend on any axioms
'RhoFloor.Track56.bucket' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.bucket.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.dist_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.dist_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.double_commutator_cochain_area_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.evalH' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.evalH.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.exitTime' depends on axioms: [propext]
'RhoFloor.Track56.exitTime.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.firstH' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.firstH.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.gammaH' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.gammaH.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.gamma_subgroup_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hDist' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hDist.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hGate' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hGate.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hLetter' depends on axioms: [propext]
'RhoFloor.Track56.hLetter.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.ha' does not depend on any axioms
'RhoFloor.Track56.ha.eq_1' does not depend on any axioms
'RhoFloor.Track56.hs' does not depend on any axioms
'RhoFloor.Track56.hs.eq_1' does not depend on any axioms
'RhoFloor.Track56.ht' does not depend on any axioms
'RhoFloor.Track56.ht.eq_1' does not depend on any axioms
'RhoFloor.Track56.hydra3ExtRelators' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydra3Relators' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydra3Seq' depends on axioms: [propext]
'RhoFloor.Track56.hydra3Seq.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.hydra3Seq.eq_2' depends on axioms: [propext]
'RhoFloor.Track56.hydra3Seq.match_1' does not depend on any axioms
'RhoFloor.Track56.hydra3TargetWord' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydra3TargetWord.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydra3_exact_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra3_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra3_slp_dehn_tower_lb_with_extensions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydraBase' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydraBase.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydraMiddle' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydraMiddle.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydraPath' depends on axioms: [propext]
'RhoFloor.Track56.hydraPath.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.hydraPath.eq_2' depends on axioms: [propext]
'RhoFloor.Track56.hydraPath_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydraPath_travel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydraTheta' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydraThetaInv' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydraTheta_inverse' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hydra_bucket_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_cells_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_metric' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_phi_target' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_proof_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_subgroup_free_ping_pong' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_theta_inv_exact_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hydra_word_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.invGen' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.invGen.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.invGen.eq_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.invGen.eq_3' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.invGen.match_1' does not depend on any axioms
'RhoFloor.Track56.leftH' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.letters' depends on axioms: [propext]
'RhoFloor.Track56.letters.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.phiHa' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.phiS' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.phiT' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.plain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.positiveH' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.positiveH.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.predict' does not depend on any axioms
'RhoFloor.Track56.predict.eq_1' does not depend on any axioms
'RhoFloor.Track56.predict.eq_2' does not depend on any axioms
'RhoFloor.Track56.predict.eq_3' does not depend on any axioms
'RhoFloor.Track56.predict.match_1' does not depend on any axioms
'RhoFloor.Track56.spoke' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.stair' does not depend on any axioms
'RhoFloor.Track56.stair.eq_1' does not depend on any axioms
'RhoFloor.Track56.stair.eq_2' does not depend on any axioms
'RhoFloor.Track56.stair.match_1' does not depend on any axioms
'RhoFloor.Track56.strip2' depends on axioms: [propext]
'RhoFloor.Track56.strip2.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.strip3' depends on axioms: [propext]
'RhoFloor.Track56.strip3.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.strip3.eq_2' depends on axioms: [propext]
'RhoFloor.Track56.thetaGen' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.thetaGen.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.thetaOf' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.thetaPerm' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.tiOf' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.towerTwo' depends on axioms: [propext]
'RhoFloor.Track56.towerTwo.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.towerTwo.eq_2' depends on axioms: [propext]
'RhoFloor.Track56.Bit' does not depend on any axioms
'RhoFloor.Track56.Chain' does not depend on any axioms
'RhoFloor.Track56.Column' does not depend on any axioms
'RhoFloor.Track56.Cube' does not depend on any axioms
'RhoFloor.Track56.EdgeFee' does not depend on any axioms
'RhoFloor.Track56.Fillable' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.add' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.below' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.below.add' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.below.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.below.cell' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.below.empty' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.below.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.brecOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.cell' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.empty' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Fillable.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Missing' does not depend on any axioms
'RhoFloor.Track56.Pairs' does not depend on any axioms
'RhoFloor.Track56.SThree' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.Flat' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Sound' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Sound.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below.casesOn' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below.join' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below.nil' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below.rec' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below.reverse' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.below.step' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.brecOn' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.casesOn' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.join' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.nil' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.rec' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.recOn' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.reverse' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.Walk.step' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.casesOn' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.component' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.component.match_1' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.ctorIdx' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.edge' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.mk' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.mk.inj' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track56.SemanticHolonomyGraph.mk.noConfusion' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.noConfusion' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.noConfusionType' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.rec' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.recOn' does not depend on any axioms
'RhoFloor.Track56.SemanticHolonomyGraph.sound_spokes' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.SemanticHolonomyGraph.sound_walk' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Triple' does not depend on any axioms
'RhoFloor.Track56.bit' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.bit.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.cup_geo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cup_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.cup_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.detected' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.detected.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.disjoint_pair_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.edgeAt' does not depend on any axioms
'RhoFloor.Track56.edgeAt.eq_1' does not depend on any axioms
'RhoFloor.Track56.flipAxis' does not depend on any axioms
'RhoFloor.Track56.flipAxis.eq_1' does not depend on any axioms
'RhoFloor.Track56.fromCols' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.fromCols.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.geo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hypercubeCupCocycle' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.hypercubeCupCocycle.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.instDecidableMisses' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.instDecidableSilent' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.midway' does not depend on any axioms
'RhoFloor.Track56.midway.eq_1' does not depend on any axioms
'RhoFloor.Track56.misses' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.misses.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.quad' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.semantic_cone_sound_iff_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.semantic_disjoint_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.semantic_hypercube_canonical_triangle_arf1_and_three_eighths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track56.semantic_hypercube_cocycle_vanishes_on_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track56.silent' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.silent_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.singlePair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.singlePair.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.square' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.square.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.triangle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.twistA' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.twistB' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.twistedCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.twistedCycle.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.twisted_c4_no_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.AreaLE' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.AreaLE.hom' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.AreaLE.inv' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.AreaLE.mono' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.AreaLE.mul' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.AreaLE.rel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.AreaLE.shift' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.BSState' does not depend on any axioms
'RhoFloor.Track56.Bank' does not depend on any axioms
'RhoFloor.Track56.Cell' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Closed' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Definitions' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.HState' does not depend on any axioms
'RhoFloor.Track56.Has' does not depend on any axioms
'RhoFloor.Track56.Has.mono' does not depend on any axioms
'RhoFloor.Track56.HomFill' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move' does not depend on any axioms
'RhoFloor.Track56.Move.act' does not depend on any axioms
'RhoFloor.Track56.Move.cancel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.cancel'' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.casesOn' does not depend on any axioms
'RhoFloor.Track56.Move.ctorIdx' does not depend on any axioms
'RhoFloor.Track56.Move.ext' does not depend on any axioms
'RhoFloor.Track56.Move.ext_iff' does not depend on any axioms
'RhoFloor.Track56.Move.fee' does not depend on any axioms
'RhoFloor.Track56.Move.inv_fee' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.mk' does not depend on any axioms
'RhoFloor.Track56.Move.mk.inj' does not depend on any axioms
'RhoFloor.Track56.Move.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track56.Move.mk.noConfusion' does not depend on any axioms
'RhoFloor.Track56.Move.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track56.Move.mul_act' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.mul_fee' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.noConfusion' does not depend on any axioms
'RhoFloor.Track56.Move.noConfusionType' does not depend on any axioms
'RhoFloor.Track56.Move.one_act' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.one_fee' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Move.rec' does not depend on any axioms
'RhoFloor.Track56.Move.recOn' does not depend on any axioms
'RhoFloor.Track56.PR' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.ctorIdx' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.evalProof' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.mk' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.mk.inj' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.mk.injEq' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.mk.noConfusion' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.mk.sizeOf_spec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.mulDepth' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.noConfusion' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.noConfusionType' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.output' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.proofCode' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.proofSize' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.proofs' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.wordCode' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.wordSize' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofDag.words' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp.inv' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp.mul' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.ProofOp.rel' does not depend on any axioms
'RhoFloor.Track56.ProofOp.shift' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.Run' does not depend on any axioms
'RhoFloor.Track56.Run.below' does not depend on any axioms
'RhoFloor.Track56.Run.below.casesOn' does not depend on any axioms
'RhoFloor.Track56.Run.below.nil' does not depend on any axioms
'RhoFloor.Track56.Run.below.rec' does not depend on any axioms
'RhoFloor.Track56.Run.below.snoc' does not depend on any axioms
'RhoFloor.Track56.Run.brecOn' does not depend on any axioms
'RhoFloor.Track56.Run.casesOn' does not depend on any axioms
'RhoFloor.Track56.Run.join' does not depend on any axioms
'RhoFloor.Track56.Run.nil' does not depend on any axioms
'RhoFloor.Track56.Run.rec' does not depend on any axioms
'RhoFloor.Track56.Run.recOn' does not depend on any axioms
'RhoFloor.Track56.Run.snoc' does not depend on any axioms
'RhoFloor.Track56.Run.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.WordDag' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.build' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.ctorIdx' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.evalWord' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.mk' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.mk.inj' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.mk.injEq' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.mk.noConfusion' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.mk.sizeOf_spec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.noConfusion' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.noConfusionType' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.output' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.wordSize' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordDag.words' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp.cat' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp.gen' does not depend on any axioms
'RhoFloor.Track56.WordOp.inv' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp.neg' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.WordOp.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.baMove' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.baMove.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.baMove.match_1' does not depend on any axioms
'RhoFloor.Track56.bbMove' depends on axioms: [propext]
'RhoFloor.Track56.bbMove.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.bs12_homological_area_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.bs12_two_adic_gersten_cochain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.bsAction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.bsAction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.bsLoop' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.bsLoop.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.bsRel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.bsRel.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.commW' depends on axioms: [propext]
'RhoFloor.Track56.commW.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.conjW' depends on axioms: [propext]
'RhoFloor.Track56.conjW.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.defCost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.defCost.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.defRel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.defRel.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.defect' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.defect.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.dx' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.dx.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.dx_add' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.dx_next' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.dx_zero' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.earlier' does not depend on any axioms
'RhoFloor.Track56.evenShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.expand' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.expand.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.expand.eq_def' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.extDefSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.extRelators' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.extension_proof_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.gamma_both' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.gamma_both.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.gersten_bound' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisAction' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisAction.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisLoop' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisLoop.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisR' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisR.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.heisenberg_homological_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.heisenberg_loop_log_slp_dehn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.hxMove' depends on axioms: [propext]
'RhoFloor.Track56.hxMove.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.hxMove.match_1' does not depend on any axioms
'RhoFloor.Track56.hyMove' depends on axioms: [propext]
'RhoFloor.Track56.hyMove.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.hzMove' depends on axioms: [propext]
'RhoFloor.Track56.hzMove.eq_1' depends on axioms: [propext]
'RhoFloor.Track56.instGroupMove' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.moveComm' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.moveDifference' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.paritySign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.paritySign.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.proofDag_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.proofDag_vanKampen_area_le_two_pow_mulDepth' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.retractHom' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.retractHom.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.retractProof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.retractProof_size_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.retractProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.retract_def' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.retract_inl' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track56.slpDehn_ext_retraction_invariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track56.wordSize_retract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Verifier standard output

```text
Track 56 independent verification
PASS  3 provenance hashes, 5 module hashes, sizes, source inventory and anchor targets
PASS  87 capstone types and terms, 484 public declaration reports, allowed dependencies only
PASS  wrapped build, alignment, full audit and verifier transcripts
PASS  Heisenberg programs m=1..7, area doubling, cubic cochain, two sheets in BS(1,2) n=0..9
PASS  depth-11 retraction, signed cells, register sharing and deletion
PASS  193260 reduced prefix cases, 3200 ping-pong words, 8 relators, Hydra lengths and costs
PASS  1296 spoke assignments per cycle, five cube complexes including 2496/4096
PASS  adjacent cuts through N=20, all binary 3x3 matrices, gate commutators and controls
PASS  36 squares used 24 times each, GP(8,3) girth 6, GP(8,1) girth 4
PASS  negative controls, forbidden text, URL scan, no unused top-level helpers
```
