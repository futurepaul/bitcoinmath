# Track 47 Lean status

The [capstone](Track47.lean) has 33 conjuncts. Their order and hypotheses are listed in the [scope brief](../../sketches/frontier_tracks/track47_neon_mod2_ips_goldreich4/BRIEF.md). The [proof draft](../../sketches/frontier_tracks/track47_neon_mod2_ips_goldreich4/PROOF_DRAFT.md) follows the Lean arguments.

## Build and integrity

All five files pass Lean 4.36.0 with warnings treated as errors. The build target is only `RhoFloor.Frontier.Track47`. The following invocation from `rhofloor` reproduces the build, strict checks, audit and exact computations.

```bash
taskset -c 4 python3 -W error -B sketches/frontier_tracks/track47_neon_mod2_ips_goldreich4/verify_track47.py
```

The verifier runs every Lake and Lean command under the same resource limits. For example, the umbrella check is

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/Track47.lean
```

There are 2,512 Lean lines. The 94 public top-level declarations comprise 51 theorems, 35 definitions, one abbreviation, five inductive types and two structures. The separate audit of 21 constructors and five structure fields brings the total to 120 checks. Source locations refer to the first line of each declaration. A structure constructor shares the structure’s line. Compiler-generated recursors and equation lemmas are outside the source declaration count.

```text
Track47ExtRoABP.lean | 651 lines | 36 public
Track47Mod2SliceRank.lean | 398 lines | 16 public
Track47Mod3Ext.lean | 227 lines | 11 public
Track47Maj5PC.lean | 972 lines | 30 public
Track47.lean | 264 lines | 1 public
```

The raw case-insensitive token scan includes all comments. The URL scan covers all nine new deliverables and all added lines in tracked Lean, Markdown and Python files relative to the Stage 1 commit `88c0540e3e2f77179b47e85f8a57aa75214fdee1`. There were already 78 tracked files containing local file URLs at that commit. All remain unchanged. The three Stage 1 files are compared byte for byte to their Git blobs. No pre-existing Lean file was edited.

## Public declarations

| Kind | Name | Source |
|---|---|---|
| `abbrev` | `Exps` | [L25](Track47ExtRoABP.lean#L25) |
| `def` | `weights` | [L27](Track47ExtRoABP.lean#L27) |
| `def` | `Mixed` | [L30](Track47ExtRoABP.lean#L30) |
| `def` | `Cross` | [L33](Track47ExtRoABP.lean#L33) |
| `def` | `ExtCut` | [L87](Track47ExtRoABP.lean#L87) |
| `theorem` | `quadExt_hasFactorRank_mul_bound` | [L125](Track47ExtRoABP.lean#L125) |
| `theorem` | `crossExt_hasFactorRank_mul_bound` | [L131](Track47ExtRoABP.lean#L131) |
| `theorem` | `multilinear_quadExt_bound` | [L137](Track47ExtRoABP.lean#L137) |
| `def` | `ExtOrder` | [L145](Track47ExtRoABP.lean#L145) |
| `theorem` | `extOrder_compile` | [L151](Track47ExtRoABP.lean#L151) |
| `theorem` | `extIPS_specialize` | [L156](Track47ExtRoABP.lean#L156) |
| `theorem` | `secp256k1_S3_ext_roABP_IPS_lb` | [L163](Track47ExtRoABP.lean#L163) |
| `theorem` | `p521_S3_ext_roABP_IPS_lb` | [L176](Track47ExtRoABP.lean#L176) |
| `theorem` | `secp256k1_S4_ext_roABP_IPS_lb` | [L190](Track47ExtRoABP.lean#L190) |
| `theorem` | `p521_S4_ext_roABP_IPS_lb` | [L209](Track47ExtRoABP.lean#L209) |
| `theorem` | `S5_ext_roABP_IPS_lb` | [L228](Track47ExtRoABP.lean#L228) |
| `theorem` | `secp256k1_S5_ext_roABP_IPS_lb` | [L242](Track47ExtRoABP.lean#L242) |
| `theorem` | `p521_S5_ext_roABP_IPS_lb` | [L262](Track47ExtRoABP.lean#L262) |
| `theorem` | `chainedQuadExt_rectangle_freeze` | [L296](Track47ExtRoABP.lean#L296) |
| `theorem` | `affine_cut_trap` | [L326](Track47ExtRoABP.lean#L326) |
| `inductive` | `Low` | [L343](Track47ExtRoABP.lean#L343) |
| `def` | `QuadDepth` | [L351](Track47ExtRoABP.lean#L351) |
| `theorem` | `low_map` | [L355](Track47ExtRoABP.lean#L355) |
| `theorem` | `quadDepth_degree` | [L365](Track47ExtRoABP.lean#L365) |
| `inductive` | `Dyn` | [L373](Track47ExtRoABP.lean#L373) |
| `theorem` | `depthDelta_quadExt_PC_deg_lb` | [L394](Track47ExtRoABP.lean#L394) |
| `inductive` | `Static` | [L415](Track47ExtRoABP.lean#L415) |
| `theorem` | `depthDelta_quadExt_NS_deg_lb` | [L420](Track47ExtRoABP.lean#L420) |
| `def` | `boxVars` | [L513](Track47ExtRoABP.lean#L513) |
| `theorem` | `dyn_box_compile` | [L561](Track47ExtRoABP.lean#L561) |
| `def` | `BoxExtRefutation` | [L578](Track47ExtRoABP.lean#L578) |
| `theorem` | `box_ext_floor` | [L584](Track47ExtRoABP.lean#L584) |
| `theorem` | `secp256k1_S3_ext_PC_lb` | [L593](Track47ExtRoABP.lean#L593) |
| `theorem` | `secp256k1_S4_ext_PC_lb` | [L607](Track47ExtRoABP.lean#L607) |
| `theorem` | `p521_S3_ext_PC_lb` | [L622](Track47ExtRoABP.lean#L622) |
| `theorem` | `p521_S4_ext_PC_lb` | [L636](Track47ExtRoABP.lean#L636) |
| `def` | `modSpace` | [L24](Track47Mod2SliceRank.lean#L24) |
| `theorem` | `z2_localized_subspace_mod2_dim` | [L78](Track47Mod2SliceRank.lean#L78) |
| `theorem` | `mod2_cutRank_rigidity` | [L113](Track47Mod2SliceRank.lean#L113) |
| `def` | `SliceWitness` | [L140](Track47Mod2SliceRank.lean#L140) |
| `def` | `sliceRank` | [L144](Track47Mod2SliceRank.lean#L144) |
| `def` | `pairing` | [L147](Track47Mod2SliceRank.lean#L147) |
| `def` | `liftTensor` | [L151](Track47Mod2SliceRank.lean#L151) |
| `theorem` | `mod2_sliceRank_rigidity` | [L176](Track47Mod2SliceRank.lean#L176) |
| `def` | `ghost` | [L280](Track47Mod2SliceRank.lean#L280) |
| `def` | `littleCW` | [L283](Track47Mod2SliceRank.lean#L283) |
| `theorem` | `diagonal_ghost_lower` | [L295](Track47Mod2SliceRank.lean#L295) |
| `theorem` | `littleCW_upper` | [L308](Track47Mod2SliceRank.lean#L308) |
| `theorem` | `mod2_diagonal_ghost_separates_cw` | [L322](Track47Mod2SliceRank.lean#L322) |
| `def` | `parityEntry` | [L330](Track47Mod2SliceRank.lean#L330) |
| `def` | `parityCP` | [L333](Track47Mod2SliceRank.lean#L333) |
| `theorem` | `odd_parity_CP_counterexample` | [L374](Track47Mod2SliceRank.lean#L374) |
| `theorem` | `odd_card_hyperplane_split` | [L16](Track47Mod3Ext.lean#L16) |
| `theorem` | `odd_pin_family` | [L24](Track47Mod3Ext.lean#L24) |
| `def` | `Chained` | [L64](Track47Mod3Ext.lean#L64) |
| `theorem` | `chained_constant` | [L67](Track47Mod3Ext.lean#L67) |
| `def` | `GateLift` | [L117](Track47Mod3Ext.lean#L117) |
| `theorem` | `sparseExt_transfer` | [L123](Track47Mod3Ext.lean#L123) |
| `theorem` | `mod3Tseitin_chained_sparseExt_syzygy_deg_lower` | [L139](Track47Mod3Ext.lean#L139) |
| `theorem` | `lastGate_transfer` | [L190](Track47Mod3Ext.lean#L190) |
| `inductive` | `QuadChain` | [L204](Track47Mod3Ext.lean#L204) |
| `theorem` | `quadChain_transfer` | [L210](Track47Mod3Ext.lean#L210) |
| `theorem` | `mod3Tseitin_quadChain_lower` | [L219](Track47Mod3Ext.lean#L219) |
| `structure` | `Maj5Spec` | [L18](Track47Maj5PC.lean#L18) |
| `def` | `nbrs` | [L24](Track47Maj5PC.lean#L24) |
| `def` | `IsMaj5BoundaryExpander` | [L26](Track47Maj5PC.lean#L26) |
| `def` | `potential` | [L29](Track47Maj5PC.lean#L29) |
| `theorem` | `maj5Minimizer` | [L32](Track47Maj5PC.lean#L32) |
| `def` | `closure` | [L46](Track47Maj5PC.lean#L46) |
| `def` | `footprint` | [L48](Track47Maj5PC.lean#L48) |
| `theorem` | `maj5_submodular_closure_mono` | [L102](Track47Maj5PC.lean#L102) |
| `def` | `majority` | [L178](Track47Maj5PC.lean#L178) |
| `def` | `Solves` | [L183](Track47Maj5PC.lean#L183) |
| `def` | `grade` | [L210](Track47Maj5PC.lean#L210) |
| `def` | `Leading` | [L229](Track47Maj5PC.lean#L229) |
| `theorem` | `maj5_graded_groebner_LM_stability` | [L286](Track47Maj5PC.lean#L286) |
| `def` | `Normal` | [L319](Track47Maj5PC.lean#L319) |
| `theorem` | `normal_exists` | [L340](Track47Maj5PC.lean#L340) |
| `def` | `remMon` | [L380](Track47Maj5PC.lean#L380) |
| `def` | `reduceMaj` | [L383](Track47Maj5PC.lean#L383) |
| `def` | `elementary` | [L484](Track47Maj5PC.lean#L484) |
| `def` | `majPin` | [L508](Track47Maj5PC.lean#L508) |
| `theorem` | `majPin_eval` | [L511](Track47Maj5PC.lean#L511) |
| `theorem` | `maj5_shift_zero` | [L537](Track47Maj5PC.lean#L537) |
| `inductive` | `MajPC` | [L558](Track47Maj5PC.lean#L558) |
| `structure` | `MajSyzygyDegDCert` | [L566](Track47Maj5PC.lean#L566) |
| `theorem` | `maj5_zmod2_syzygy_and_pc_omega_m` | [L571](Track47Maj5PC.lean#L571) |
| `def` | `majScale` | [L730](Track47Maj5PC.lean#L730) |
| `theorem` | `exists_expanding_maj5_spec` | [L833](Track47Maj5PC.lean#L833) |
| `theorem` | `stretching_maj5_lower` | [L879](Track47Maj5PC.lean#L879) |
| `theorem` | `four_bit_immunity_ceiling` | [L899](Track47Maj5PC.lean#L899) |
| `def` | `gold4` | [L920](Track47Maj5PC.lean#L920) |
| `theorem` | `gold4_immunity_two` | [L933](Track47Maj5PC.lean#L933) |
| `theorem` | `track47_master_capstone` | [L22](Track47.lean#L22) |

## Constructors and structure fields

| Kind | Name | Source |
|---|---|---|
| `constructor` | `Low.scalar` | [L344](Track47ExtRoABP.lean#L344) |
| `constructor` | `Low.var` | [L345](Track47ExtRoABP.lean#L345) |
| `constructor` | `Low.add` | [L346](Track47ExtRoABP.lean#L346) |
| `constructor` | `Low.mul` | [L347](Track47ExtRoABP.lean#L347) |
| `constructor` | `Low.up` | [L348](Track47ExtRoABP.lean#L348) |
| `constructor` | `Dyn.start` | [L374](Track47ExtRoABP.lean#L374) |
| `constructor` | `Dyn.zero` | [L375](Track47ExtRoABP.lean#L375) |
| `constructor` | `Dyn.add` | [L376](Track47ExtRoABP.lean#L376) |
| `constructor` | `Dyn.scale` | [L377](Track47ExtRoABP.lean#L377) |
| `constructor` | `Dyn.step` | [L378](Track47ExtRoABP.lean#L378) |
| `constructor` | `Static.term` | [L416](Track47ExtRoABP.lean#L416) |
| `constructor` | `Static.zero` | [L417](Track47ExtRoABP.lean#L417) |
| `constructor` | `Static.add` | [L418](Track47ExtRoABP.lean#L418) |
| `constructor` | `QuadChain.base` | [L205](Track47Mod3Ext.lean#L205) |
| `constructor` | `QuadChain.gate` | [L206](Track47Mod3Ext.lean#L206) |
| `constructor` | `Maj5Spec.mk` | [L18](Track47Maj5PC.lean#L18) |
| `field` | `Maj5Spec.vars` | [L19](Track47Maj5PC.lean#L19) |
| `field` | `Maj5Spec.five` | [L20](Track47Maj5PC.lean#L20) |
| `constructor` | `MajPC.pin` | [L559](Track47Maj5PC.lean#L559) |
| `constructor` | `MajPC.zero` | [L560](Track47Maj5PC.lean#L560) |
| `constructor` | `MajPC.add` | [L561](Track47Maj5PC.lean#L561) |
| `constructor` | `MajPC.step` | [L562](Track47Maj5PC.lean#L562) |
| `constructor` | `MajSyzygyDegDCert.mk` | [L566](Track47Maj5PC.lean#L566) |
| `field` | `MajSyzygyDegDCert.q` | [L567](Track47Maj5PC.lean#L567) |
| `field` | `MajSyzygyDegDCert.hDeg` | [L568](Track47Maj5PC.lean#L568) |
| `field` | `MajSyzygyDegDCert.hSum` | [L569](Track47Maj5PC.lean#L569) |

## Transitive imports

The following inventory lists the complete project closure, including the five Track 47 modules themselves, followed by module counts for every package root. The digest covers the complete environment imported by the audit including external modules, sorted lexicographically with one UTF-8 module name and newline per entry. The verifier reads Lean’s module header and compares the full digest and inventory. There are no Era-2 heavy shards.

```text
RhoFloor.AC0ECBridge
RhoFloor.AC0Floor
RhoFloor.AC0ModFloor
RhoFloor.AlgebraicFloor
RhoFloor.AlgebraicGroupModel
RhoFloor.AvoidPercolationFloor
RhoFloor.BeamAvoidFloor
RhoFloor.BitcoinPQShrincsVsP521Floor
RhoFloor.CircuitDefs
RhoFloor.CircuitEdge
RhoFloor.CircuitFloor2
RhoFloor.CommunicationFloor
RhoFloor.ComplexityBridge
RhoFloor.Compression
RhoFloor.ConcreteCircuitPush
RhoFloor.CuttingPlanesFloor
RhoFloor.Depth5ArithFloor
RhoFloor.DerandomizationBPPFloor
RhoFloor.ECPP
RhoFloor.EFCookDagSeparation
RhoFloor.ExpanderSpectralFloor
RhoFloor.FormulaHittingFloor
RhoFloor.ForsterSignRankFloor
RhoFloor.Frontier.Track47
RhoFloor.Frontier.Track47ExtRoABP
RhoFloor.Frontier.Track47Maj5PC
RhoFloor.Frontier.Track47Mod2SliceRank
RhoFloor.Frontier.Track47Mod3Ext
RhoFloor.GateElimFloor
RhoFloor.GateElimSharp
RhoFloor.GoldreichLevin
RhoFloor.HardnessRandomnessFloor
RhoFloor.HasseEdge
RhoFloor.HasseProof
RhoFloor.InnerProdAlgFloor
RhoFloor.MAJ3SlabPush
RhoFloor.MAJ3SpectralPush
RhoFloor.MetaComplexityOWFFloor
RhoFloor.MonotoneCircuitFloor
RhoFloor.NaturalProofs
RhoFloor.PTFBit1AndDepth2
RhoFloor.PTFDepth2AndDeg3
RhoFloor.PTFFloor
RhoFloor.PTFSensitivityFloor
RhoFloor.Primality
RhoFloor.ProofComplexityFloor
RhoFloor.ProtocolBIP340
RhoFloor.RandomSelfRed
RhoFloor.RandomSelfRedCircuit
RhoFloor.RangeAvoidance
RhoFloor.RangeAvoidanceDeepFloor
RhoFloor.RationalBitFloor
RhoFloor.RationalFloor
RhoFloor.RationalHalfFloor
RhoFloor.RazborovPichUnprovabilityFloor
RhoFloor.ResKAndFregeFloor
RhoFloor.ResolutionProofFloor
RhoFloor.Secp256k1
RhoFloor.SemaevAdvancedIPSAndS5Floor
RhoFloor.SemaevConstDepthLSTFloor
RhoFloor.SemaevPCGroebnerFloor
RhoFloor.SemaevRoABPIPSAndSplitFloor
RhoFloor.SemaevS3S4Identities
RhoFloor.SemaevTensorIPSBridge
RhoFloor.SemaevVNPAndRepoBridge
RhoFloor.SmallBiasExtractorFloor
RhoFloor.SubexpCountingBridge
RhoFloor.SubmodularEntropyFloor
RhoFloor.SyzygyAvoidFloor
RhoFloor.WeakCurveEdge
RhoFloor.WilliamsAlgorithmicFloor
RhoFloor.XedniLiftingAndERHRigidity
RhoFloor.ZeroKnowledgeSigmaFloor

Aesop 132
Batteries 75
Cslib 15
ImportGraph 38
Init 668
Lake 5
Lean 833
LeanSearchClient 4
Mathlib 2961
Plausible 13
ProofWidgets 13
Qq 14
RhoFloor 73
Std 215
Total 5059
SHA256 68db4db302221e13a4be6f3ffe93a084310215864036dfdcface29ff3c68c2ac
```

## Verbatim axiom transcript

The audit imports the umbrella and runs `#print axioms` on each fully qualified public name in the two tables, in order. Among the 94 top-level names, five need no axioms, four use only propositional extensionality, seven also use quotient soundness, and 78 use the full allowed triple. Across all 120 checks the corresponding counts are 19, 4, 11 and 86.

```text
'RhoFloor.Frontier.Track47.Exps' does not depend on any axioms
'RhoFloor.Frontier.Track47.weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Mixed' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.Cross' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.ExtCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.quadExt_hasFactorRank_mul_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.crossExt_hasFactorRank_mul_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.multilinear_quadExt_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.ExtOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.extOrder_compile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.extIPS_specialize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.secp256k1_S3_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.p521_S3_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.secp256k1_S4_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.p521_S4_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.S5_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.secp256k1_S5_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.p521_S5_ext_roABP_IPS_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.chainedQuadExt_rectangle_freeze' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.affine_cut_trap' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.Low' does not depend on any axioms
'RhoFloor.Frontier.Track47.QuadDepth' does not depend on any axioms
'RhoFloor.Frontier.Track47.low_map' depends on axioms: [propext]
'RhoFloor.Frontier.Track47.quadDepth_degree' depends on axioms: [propext]
'RhoFloor.Frontier.Track47.Dyn' does not depend on any axioms
'RhoFloor.Frontier.Track47.depthDelta_quadExt_PC_deg_lb' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.Static' does not depend on any axioms
'RhoFloor.Frontier.Track47.depthDelta_quadExt_NS_deg_lb' depends on axioms: [propext]
'RhoFloor.Frontier.Track47.boxVars' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.dyn_box_compile' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.BoxExtRefutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.box_ext_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.secp256k1_S3_ext_PC_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.secp256k1_S4_ext_PC_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.p521_S3_ext_PC_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.p521_S4_ext_PC_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.modSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.z2_localized_subspace_mod2_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.mod2_cutRank_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.SliceWitness' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.sliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.liftTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.mod2_sliceRank_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.ghost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.littleCW' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.diagonal_ghost_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.littleCW_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.mod2_diagonal_ghost_separates_cw' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.parityEntry' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.parityCP' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.odd_parity_CP_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.odd_card_hyperplane_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.odd_pin_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Chained' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.chained_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.GateLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.sparseExt_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.mod3Tseitin_chained_sparseExt_syzygy_deg_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track47.lastGate_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.QuadChain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.quadChain_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.mod3Tseitin_quadChain_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Maj5Spec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.nbrs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.IsMaj5BoundaryExpander' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.potential' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.maj5Minimizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.footprint' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.maj5_submodular_closure_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.majority' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Solves' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.grade' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Leading' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.maj5_graded_groebner_LM_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Normal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.normal_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.remMon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.reduceMaj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.majPin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.majPin_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.maj5_shift_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajPC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajSyzygyDegDCert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.maj5_zmod2_syzygy_and_pc_omega_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.majScale' depends on axioms: [propext]
'RhoFloor.Frontier.Track47.exists_expanding_maj5_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.stretching_maj5_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.four_bit_immunity_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.gold4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.gold4_immunity_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.track47_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Low.scalar' does not depend on any axioms
'RhoFloor.Frontier.Track47.Low.var' does not depend on any axioms
'RhoFloor.Frontier.Track47.Low.add' does not depend on any axioms
'RhoFloor.Frontier.Track47.Low.mul' does not depend on any axioms
'RhoFloor.Frontier.Track47.Low.up' does not depend on any axioms
'RhoFloor.Frontier.Track47.Dyn.start' does not depend on any axioms
'RhoFloor.Frontier.Track47.Dyn.zero' does not depend on any axioms
'RhoFloor.Frontier.Track47.Dyn.add' does not depend on any axioms
'RhoFloor.Frontier.Track47.Dyn.scale' does not depend on any axioms
'RhoFloor.Frontier.Track47.Dyn.step' does not depend on any axioms
'RhoFloor.Frontier.Track47.Static.term' does not depend on any axioms
'RhoFloor.Frontier.Track47.Static.zero' does not depend on any axioms
'RhoFloor.Frontier.Track47.Static.add' does not depend on any axioms
'RhoFloor.Frontier.Track47.QuadChain.base' does not depend on any axioms
'RhoFloor.Frontier.Track47.QuadChain.gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.Maj5Spec.mk' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.Maj5Spec.vars' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.Maj5Spec.five' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.MajPC.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajPC.zero' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track47.MajPC.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajPC.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajSyzygyDegDCert.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajSyzygyDegDCert.q' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajSyzygyDegDCert.hDeg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track47.MajSyzygyDegDCert.hSum' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Verbatim verifier output

```text
Track 47 | core 4 | five strict compilations | unchanged Stage 1 | clean patch
Track47ExtRoABP.lean | 651 lines | 36 public
Track47Mod2SliceRank.lean | 398 lines | 16 public
Track47Mod3Ext.lean | 227 lines | 11 public
Track47Maj5PC.lean | 972 lines | 30 public
Track47.lean | 264 lines | 1 public
Capstone 33 conjuncts | 94 public declarations + 26 members
Imports 5059 pinned | exact anchors and live axiom transcript verified
Cuts | sharp ranks 4,16,64 and 2,4,8 | affine fiber 1/16 | rectangle area control 2/9 | F3 summand rank 10>9
Tensors | CP 2 vs 3 | d=4 diagonal 7396 subspace triples | odd ghost contractions
Tseitin | K4 defect fiber 27->15->9->7->5->3 | odd adaptive pinning (1,1,1) | three-gate ANF degree
Majority | all 12870 balanced four-bit fibers (rank 7:30, 8:12840; explicit kernels) | AI 2 and 3 | 18432 multiplication and 4096 pin checks
PASS
```
