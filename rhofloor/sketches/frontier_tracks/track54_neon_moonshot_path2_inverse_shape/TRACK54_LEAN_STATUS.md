# Track 54 · Lean 4.36.0 / Mathlib v4.36.0

[Executive brief](BRIEF.md) · [Proofs](PROOF_DRAFT.md) · [Verifier](verify_track54.py)

The build and independent dependency audit passed with zero warnings. The source scan counts explicitly named definitions, abbreviations, structures, inductives, lemmas and theorems. The environment count includes generated public constants such as projections, constructors and equation lemmas. It also includes three equation lemmas emitted here in the Cslib and Fin namespaces. All 263 public source names occur in the audit. The ten private helpers are listed in the inventory.

| Module | Lines | Named | Public named | Public in environment | SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| Track54TopDownShapeGlue.lean | 549 | 59 | 54 | 158 | 06679bfc14a3aef8f9df16c38111ba785c6d366e9caf59a8a1931abee493a95e |
| Track54WireKernelAndAnnihilator.lean | 716 | 69 | 69 | 125 | 794de954cb688bcf5ad8e532eb4b2e388f90213084af534a78884e93489465b7 |
| Track54DehnRetractionAndBS12.lean | 261 | 37 | 37 | 70 | 6d3e42fe654ea138f2de9c7da40302ebf24a3d1144a9dcc08b8a1842b95097e7 |
| Track54BorderPerm3AndKoszulMM2.lean | 871 | 107 | 102 | 159 | 4c9531e9a7874a5f9c0392788c467c2dbbd58e66407b38c7b991adadf754bb11 |
| Track54.lean | 131 | 1 | 1 | 1 | 488745fb7002dea5f5bc3eb760ff19b85c27336be8e64fcbfc3ba129a5ac45ba |
| **Total** | **2528** | **273** | **263** | **513** | |

The 45 conclusions are combined in [track54_master_capstone](../../../RhoFloor/Frontier/Track54.lean#L14). The imports outside these five files are Mathlib, RhoFloor.NaturalProofs, RhoFloor.ComplexityBridge and RhoFloor.Cat0TrivalentTransfers. The MC masks are local. Importing BeyondDegreeMCFloor directly would pull in LayerSliceMCFloor, ConcreteCircuitPush9 and several certificate modules. The family and natural property results target the repository predicates directly.

The three Stage 1 files match commit 1df6bfbe9ac75db7de3be7ed92e6d0e21150ab0b. Their SHA-256 values are pinned in the verifier. The verifier separately checks all source digests above, relative declaration anchors in all three documents, the 45 proof components, allowed dependencies and the finite examples. The dependency transcript is a record of a standalone Lean run. Repeating that run checks the compiled declarations afresh.

## Named declaration inventory

### Track54TopDownShapeGlue.lean

- L14 abbrev [F](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L14)
- L15 abbrev [Vec](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L15)
- L16 abbrev [BFun](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L16)
- L17 abbrev [Space](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L17)
- L20 structure [MCAffine](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L20)
- L26 def [MCAffine.eval](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L26)
- L28 structure [MCGate](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L28)
- L32 inductive [MCProgram](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L32)
- L36 structure [MCCircuit](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L36)
- L41 def [MCProgram.allWires](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L41)
- L47 def [MCCircuit.eval](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L47)
- L50 def [MCCircuit.computes1](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L50)
- L52 def [wireSpace](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L52)
- L67 def [affineSubspace](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L67)
- L69 def [extend](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L69)
- L71 lemma [extend_mem](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L71)
- L74 private lemma [eval_snoc](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L74)
- L82 theorem [wireSpace_gate](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L82)
- L101 structure [StratifiedCircuitObstruction](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L101)
- L114 theorem [stratified_obstruction_mc_lb](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L114)
- L129 def [flagClosure](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L129)
- L144 theorem [stratified_obstruction_universal_exact](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L144)
- L169 theorem [flagClosure_separates_and](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L169)
- L182 def [bit](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L182)
- L184 def [liftBool](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L184)
- L187 private lemma [affine_one](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L187)
- L190 private lemma [affine_input](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L190)
- L196 private lemma [bool_step](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L196)
- L230 theorem [bool_program_flag](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L230)
- L258 theorem [stratified_obstruction_superpoly_not_ppoly](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L258)
- L276 def [diamond](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L276)
- L282 theorem [diamond_formula_ceiling](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L282)
- L308 theorem [vector_space_functor_cap](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L308)
- L321 theorem [vector_space_single_cap](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L321)
- L326 theorem [universal_affine_partition_le_two_pow_pred](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L326)
- L349 abbrev [Poly](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L349)
- L352 abbrev [GateSeq](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L352)
- L354 def [earlier](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L354)
- L356 def [gateRhs](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L356)
- L359 def [gateIdeal](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L359)
- L362 def [expanded](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L362)
- L367 def [incl](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L367)
- L369 def [shift](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L369)
- L372 lemma [shift_incl](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L372)
- L380 lemma [shift_cancel](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L380)
- L391 def [sigmaC](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L391)
- L395 def [varIdeal](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L395)
- L399 private theorem [shifted_test](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L399)
- L420 theorem [gateIdeal_triangular_automorphism_eq_vars](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L420)
- L438 def [dropGates](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L438)
- L441 theorem [dropGates_ker](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L441)
- L462 def [gateIdeal_quotient_equiv](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L462)
- L477 def [gateCheck](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L477)
- L482 theorem [gateCheck_iff](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L482)
- L494 def [quadLift](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L494)
- L497 theorem [quadLift_collapse_of_bijection](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L497)
- L509 theorem [quadLift_reads_inverse](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L509)
- L523 abbrev [GF32](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L523)
- L525 theorem [gf32_inverse_quadLift](../../../RhoFloor/Frontier/Track54TopDownShapeGlue.lean#L525)

### Track54WireKernelAndAnnihilator.lean

- L12 lemma [idem](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L12)
- L17 def [reduced](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L17)
- L19 def [wireBlade](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L19)
- L33 def [wireMulModW](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L33)
- L35 abbrev [nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L35)
- L37 theorem [wire_range](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L37)
- L57 lemma [rank_restrict](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L57)
- L65 theorem [nullity_identity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L65)
- L84 def [absorb](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L84)
- L87 lemma [product_growth](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L87)
- L122 lemma [absorption_three](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L122)
- L145 theorem [wire_extension_nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L145)
- L154 inductive [QuadraticFlag](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L154)
- L159 theorem [wire_algebra_mul_kernel_ge_three_mul_s](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L159)
- L171 def [Nonredundant](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L171)
- L176 lemma [flag_of_program](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L176)
- L185 theorem [wire_kernel_mcCircuit](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L185)
- L190 abbrev [Mask](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L190)
- L191 abbrev [Family](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L191)
- L192 def [mono](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L192)
- L194 theorem [mono_mul](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L194)
- L199 theorem [mono_independent](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L199)
- L215 def [monSpace](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L215)
- L217 theorem [mon_dim](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L217)
- L224 def [unions](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L224)
- L226 theorem [mon_square](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L226)
- L238 lemma [mon_one](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L238)
- L241 lemma [mon_nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L241)
- L247 lemma [mon_new](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L247)
- L250 lemma [mon_insert](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L250)
- L255 lemma [laminar_step](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L255)
- L319 def [singles](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L319)
- L321 lemma [mem_singles](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L321)
- L324 lemma [singles_affine](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L324)
- L349 lemma [singles_filter](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L349)
- L364 lemma [singles_nullity](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L364)
- L384 def [stages](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L384)
- L386 lemma [stages_succ](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L386)
- L390 lemma [stages_step](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L390)
- L413 theorem [wire_kernel_disjoint_exact](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L413)
- L436 theorem [wire_kernel_chain_exact](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L436)
- L482 def [b3Masks](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L482)
- L485 def [f1Tail](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L485)
- L487 def [f1](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L487)
- L489 theorem [wire_kernel_b3_inflation_counterexample](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L489)
- L527 inductive [BoolPoly](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L527)
- L533 def [evalPoly](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L533)
- L537 def [weight](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L537)
- L539 lemma [weight_split](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L539)
- L548 theorem [reed_muller_min_weight](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L548)
- L575 def [andGate](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L575)
- L578 def [xorGate](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L578)
- L583 def [polyCircuit](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L583)
- L589 theorem [polyCircuit_eval](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L589)
- L605 def [polyEvalCircuitSize](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L605)
- L607 theorem [polyCircuit_size](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L607)
- L622 theorem [annihilator_of_circuit_range_is_natural_proof](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L622)
- L649 abbrev [Byte3](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L649)
- L650 def [P3_anf](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L650)
- L662 abbrev [Row](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L662)
- L666 def [twoGates](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L666)
- L671 def [fits](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L671)
- L675 lemma [fits_iff](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L675)
- L692 def [pairRow](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L692)
- L694 def [rowSplits](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L694)
- L699 def [B2Size3Le2](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L699)
- L701 def [fits3](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L701)
- L706 theorem [exact_deg3_hypersurface_b2_size_le_2_n3](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L706)
- L712 theorem [P3_exact_weight](../../../RhoFloor/Frontier/Track54WireKernelAndAnnihilator.lean#L712)

### Track54DehnRetractionAndBS12.lean

- L13 abbrev [Definitions](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L13)
- L15 def [prior](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L15)
- L17 def [expandWord](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L17)
- L22 def [psi](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L22)
- L25 def [old](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L25)
- L27 def [extRelators](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L27)
- L30 theorem [psi_old](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L30)
- L36 theorem [psi_kills](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L36)
- L46 abbrev [Cell](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L46)
- L48 def [cellWord](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L48)
- L52 theorem [freeGroup_ext_retraction_preserves_relator_area](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L52)
- L87 abbrev [Triples](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L87)
- L89 def [usage](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L89)
- L92 theorem [superlinear_dehn_2d_congestion_lb](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L92)
- L110 def [gridBoundary](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L110)
- L113 theorem [grid_triangles_fill](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L113)
- L124 theorem [cone_fills_loop](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L124)
- L130 theorem [free_cone_grid_collapse](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L130)
- L145 theorem [grid_unit_triangle_weights](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L145)
- L150 def [gridEdges](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L150)
- L154 theorem [grid_cone_fill](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L154)
- L168 abbrev [Word](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L168)
- L169 def [a](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L169)
- L170 def [b](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L170)
- L171 def [tower](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L171)
- L172 def [commWord](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L172)
- L173 abbrev [Eqn](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L173)
- L176 inductive [BS12DagProof](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L176)
- L184 theorem [BS12DagProof.sound](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L184)
- L207 def [translate](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L207)
- L209 def [dilate](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L209)
- L211 def [affQ](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L211)
- L214 theorem [bs12_sound_affQ](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L214)
- L223 def [squareLine](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L223)
- L224 def [expLine](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L224)
- L226 theorem [bs12_shared_lines](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L226)
- L251 theorem [bs12_commutator_linear_dag_proof](../../../RhoFloor/Frontier/Track54DehnRetractionAndBS12.lean#L251)

### Track54BorderPerm3AndKoszulMM2.lean

- L13 def [Hess](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L13)
- L16 def [hessian](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L16)
- L19 def [pencil](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L19)
- L23 def [plane](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L23)
- L26 private lemma [plane_deriv](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L26)
- L39 private lemma [plane_zero](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L39)
- L60 private lemma [isotropic_bound](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L60)
- L89 private lemma [eval_pencil](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L89)
- L96 private lemma [plane_pencil](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L96)
- L108 theorem [det_s_singular_hessian_rank_le_two_mul_s](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L108)
- L140 structure [Place](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L140)
- L154 def [BorderDet](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L154)
- L161 def [borderDetComplexity](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L161)
- L164 def [hessDet](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L164)
- L167 lemma [transport](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L167)
- L176 lemma [map_hessDet](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L176)
- L183 theorem [singular_radical](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L183)
- L215 abbrev [Nine](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L215)
- L216 def [perm3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L216)
- L220 def [tiny](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L220)
- L221 def [unitPoint](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L221)
- L222 def [across](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L222)
- L226 lemma [across_map](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L226)
- L232 lemma [across_zero](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L232)
- L238 lemma [across_one](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L238)
- L241 lemma [perm3_tiny_zero](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L241)
- L245 theorem [border_specialization](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L245)
- L277 def [H9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L277)
- L288 def [L9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L288)
- L299 def [U9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L299)
- L310 def [swap9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L310)
- L312 theorem [H9_det](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L312)
- L325 def [hessPerm3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L325)
- L327 theorem [perm3_tiny_hessian](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L327)
- L336 theorem [perm3_tiny_witness_hessian_det_eq_128](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L336)
- L350 theorem [perm3_hessian_full_rank_9](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L350)
- L356 theorem [borderDetComplexity_perm3_ge_five](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L356)
- L370 def [bordered](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L370)
- L373 theorem [euler_padding_hessian_rank_invariant](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L373)
- L403 abbrev [Four](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L403)
- L404 abbrev [Coord](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L404)
- L405 abbrev [Tensor](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L405)
- L407 def [wedgePair](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L407)
- L410 def [whichPair](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L410)
- L411 def [axis](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L411)
- L412 def [blade](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L412)
- L414 def [K1](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L414)
- L420 def [rankOne](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L420)
- L422 def [T_MM2](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L422)
- L425 theorem [koszul_flattening_K1_rank1_le_3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L425)
- L452 def [minorRow](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L452)
- L453 def [minorCol](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L453)
- L455 def [minor16](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L455)
- L457 theorem [mm2_minor_integer](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L457)
- L464 lemma [map_minor16](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L464)
- L471 theorem [mm2_minor_det](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L471)
- L475 theorem [koszul_flattening_K1_mm2_rank_16](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L475)
- L480 def [TensorSize](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L480)
- L484 def [BorderTensor](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L484)
- L487 def [borderTensorRank](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L487)
- L489 lemma [K1_size](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L489)
- L510 theorem [borderTensorRank_mm2_ge_six](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L510)
- L529 theorem [borderTensorRank_le_sixty_four](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L529)
- L555 def [stabilizer](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L555)
- L557 theorem [stabilizer_kernel_plus_one](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L557)
- L571 def [jacAction](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L571)
- L576 theorem [lie_stabilizer_dim_eq_jacobian_betti_add_one](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L576)
- L586 abbrev [Code](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L586)
- L587 abbrev [Sparse](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L587)
- L589 def [atCode](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L589)
- L593 def [readVec](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L593)
- L595 def [pivot](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L595)
- L597 lemma [pivot_none](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L597)
- L615 def [scaled](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L615)
- L616 def [clearAt](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L616)
- L619 lemma [read_append](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L619)
- L625 lemma [read_scaled](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L625)
- L636 lemma [clear_formula](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L636)
- L641 def [colsSpace](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L641)
- L644 lemma [cols_le](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L644)
- L649 lemma [cols_cons](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L649)
- L655 lemma [pivot_step](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L655)
- L694 def [sparseRank](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L694)
- L701 theorem [sparseRank_correct](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L701)
- L721 abbrev [Term3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L721)
- L723 def [code3](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L723)
- L727 def [cubic](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L727)
- L730 def [derivativeColumn](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L730)
- L736 def [jacMatrix](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L736)
- L739 def [orderedColumns](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L739)
- L742 lemma [jac_rank](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L742)
- L756 lemma [jac_euler](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L756)
- L778 def [signedCubic](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L778)
- L781 def [fermatCubic](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L781)
- L783 def [symDims](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L783)
- L787 lemma [symDims_result](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L787)
- L799 theorem [det3_stabilizer_17_16](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L799)
- L802 theorem [perm3_stabilizer_5_4](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L802)
- L805 theorem [generic_cubic_witness_1_0](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L805)
- L811 abbrev [Idx7](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L811)
- L813 def [seven](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L813)
- L820 theorem [seven_det](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L820)
- L832 def [simpleEntry](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L832)
- L834 theorem [seven_simple](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L834)
- L839 lemma [simple_pencil](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L839)
- L846 theorem [perm3_determinant_size_seven](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L846)
- L858 theorem [borderDetComplexity_perm3_le_seven](../../../RhoFloor/Frontier/Track54BorderPerm3AndKoszulMM2.lean#L858)

### Track54.lean

- L14 theorem [track54_master_capstone](../../../RhoFloor/Frontier/Track54.lean#L14)

## Build transcript

Run from the worktree's rhofloor directory. All five module outputs were rebuilt. The Lake job count includes the cached dependencies.

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track54 RhoFloor.Frontier.Track54TopDownShapeGlue RhoFloor.Frontier.Track54WireKernelAndAnnihilator RhoFloor.Frontier.Track54DehnRetractionAndBS12 RhoFloor.Frontier.Track54BorderPerm3AndKoszulMM2
~~~

~~~text
Running as unit: run-p2837834-i19633802.scope; invocation ID: 6d62803ef27a45ea88d4ea05700183c8
✔ [18302/18322] Built RhoFloor.Frontier.Track54BorderPerm3AndKoszulMM2 (17s)
✔ [18304/18322] Built RhoFloor.Frontier.Track54TopDownShapeGlue (4.1s)
✔ [18309/18322] Built RhoFloor.Frontier.Track54WireKernelAndAnnihilator (8.0s)
✔ [18319/18322] Built RhoFloor.Frontier.Track54DehnRetractionAndBS12 (3.1s)
✔ [18321/18322] Built RhoFloor.Frontier.Track54 (1.7s)
Build completed successfully (18322 jobs).
~~~

## Dependency audit procedure

Save the following standalone Lean file as .lake/Check54.lean. It enumerates the imported module data and elaborates a separate dependency query for each visible nonprivate, noninternal name, including compiler-generated match functions. The identifiers come from the environment to avoid relying on written references to unstable auxiliary names.

~~~lean
module
import RhoFloor.Frontier.Track54
open Lean
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    if mod.toString.startsWith "RhoFloor.Frontier.Track54" then
      let some idx := env.getModuleIdx? mod | throwError "Unknown module"
      for nm in env.header.moduleData[idx]!.constNames do
        if !isPrivateName nm && !nm.isInternal && (env.find? nm).isSome then
          Elab.Command.elabCommand (← `(#print axioms $(mkIdent nm)))
~~~

~~~bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 6 env LEAN_NUM_THREADS=1 lake env lean .lake/Check54.lean
~~~

The 513 distinct results consist of 123 with no dependencies on axioms, 51 with propext only, 84 with propext and Quot.sound, and 255 with propext, Classical.choice and Quot.sound. The last group includes the master theorem. No declaration uses any other axiom.

## Public dependency transcript

~~~text
Running as unit: run-p2847320-i19508796.scope; invocation ID: 0ac1e935e88c439eb8bc08cf93e8f18e
'RhoFloor.Frontier.Track54.MCProgram.empty.elim' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCGate.mk.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.stratified_obstruction_superpoly_not_ppoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.expanded.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.computes1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine.const' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCGate' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.step_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.diamond' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.mk.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.mk' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.rec' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.gate.elim' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine.mk.inj' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.ctorElim' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.ctorIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.stratified_obstruction_mc_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.phi' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.dropGates_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.lhs' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCGate.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track54.diamond.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.mk.sizeOf_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.mk.inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.mk.injEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.diamond.match_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.gate.inj' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCGate.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.wireSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.rec' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine' does not depend on any axioms
'RhoFloor.Frontier.Track54.expanded.eq_def' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.gate.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.extend_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.diamond.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.stratified_obstruction_universal_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.varIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Vec' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.empty.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.gateIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.rec' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.empty' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.brecOn.go' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.phiTgt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.below' does not depend on any axioms
'RhoFloor.Frontier.Track54.gateIdeal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.expanded' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.brecOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCGate.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCGate.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.wireSpace_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.mask' does not depend on any axioms
'RhoFloor.Frontier.Track54.diamond_formula_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.quadLift_reads_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.vector_space_functor_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Cslib.Circuits.Wire.elim.eq_2' does not depend on any axioms
'RhoFloor.Frontier.Track54.dropGates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.gateCheck.match_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.rec' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.step_infl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.gateCheck_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.baseBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Fin.consEquiv.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.casesOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.ctorElimType' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.F' does not depend on any axioms
'RhoFloor.Frontier.Track54.bool_program_flag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.gateIdeal_quotient_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.allWires' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.flagClosure' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.gate.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.outputs' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.allWires.match_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.MCProgram.allWires.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.gate' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.mcSize' does not depend on any axioms
'RhoFloor.Frontier.Track54.earlier' does not depend on any axioms
'RhoFloor.Frontier.Track54.sigmaC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.incl.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.shift.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.mk.inj' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track54.BFun' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.recOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.GateSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.shift_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.mk.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.GF32' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.rhs' does not depend on any axioms
'Cslib.Circuits.Wire.elim.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.tgt_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.varIdeal.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCAffine.mk.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.gateCheck.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.gate.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.gf32_inverse_quadLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.quadLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.mk.noConfusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.eval.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.extend.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.mk.inj' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.program' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.gate_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.diamond.match_3' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCProgram.brecOn.eq' does not depend on any axioms
'RhoFloor.Frontier.Track54.gateCheck.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track54.incl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.base_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.MCCircuit.mk.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.MCAffine.mk.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.MCProgram' does not depend on any axioms
'RhoFloor.Frontier.Track54.universal_affine_partition_le_two_pow_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.MCGate.mk' does not depend on any axioms
'RhoFloor.Frontier.Track54.quadLift_collapse_of_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.dropGates.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.vector_space_single_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.mk' does not depend on any axioms
'RhoFloor.Frontier.Track54.gateCheck' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.extend' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCAffine.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track54.StratifiedCircuitObstruction.noConfusionType' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.shift_incl' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.flagClosure_separates_and' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.liftBool.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track54.Space' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.liftBool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCCircuit.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.MCProgram.allWires.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.affineSubspace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.gateIdeal_triangular_automorphism_eq_vars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.gateRhs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.polyCircuit_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.evalPoly.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.singles_nullity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.andGate' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.BoolPoly' does not depend on any axioms
'RhoFloor.Frontier.Track54.Nonredundant.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.mon_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.unions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.split.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.polyCircuit.eq_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.P3_exact_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wireBlade' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.const.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.mon_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.polyCircuit.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.evalPoly' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.Row' does not depend on any axioms
'RhoFloor.Frontier.Track54.fits3.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.QuadraticFlag.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.ctorElim' does not depend on any axioms
'RhoFloor.Frontier.Track54.wire_kernel_mcCircuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.f1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.singles_filter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.xorGate' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.mono.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.fits.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.ctorElimType' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.brecOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.casesOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.Mask' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.wire_kernel_disjoint_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.monSpace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.mon_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.stages' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wireMulModW' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.weight_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.evalPoly.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.mon_new' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.stages_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.polyCircuit_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.reed_muller_min_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.B2Size3Le2' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.BoolPoly.split.elim' does not depend on any axioms
'RhoFloor.Frontier.Track54.mono_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Byte3' does not depend on any axioms
'RhoFloor.Frontier.Track54.wireMulModW.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.weight.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.below' does not depend on any axioms
'RhoFloor.Frontier.Track54.polyEvalCircuitSize' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.mono_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wire_algebra_mul_kernel_ge_three_mul_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.QuadraticFlag.below.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.QuadraticFlag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.const.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.fits3' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.annihilator_of_circuit_range_is_natural_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.split' does not depend on any axioms
'RhoFloor.Frontier.Track54.fits' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.const.elim' does not depend on any axioms
'RhoFloor.Frontier.Track54.b3Masks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.pairRow' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.BoolPoly.ctorIdx' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.split.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.singles_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.QuadraticFlag.base' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.f1Tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wire_extension_nullity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.stages_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.recOn' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.const.inj' does not depend on any axioms
'RhoFloor.Frontier.Track54.singles.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.split.sizeOf_spec' does not depend on any axioms
'RhoFloor.Frontier.Track54.QuadraticFlag.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.split.inj' does not depend on any axioms
'RhoFloor.Frontier.Track54.exact_deg3_hypersurface_b2_size_le_2_n3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.rec' does not depend on any axioms
'RhoFloor.Frontier.Track54.mon_nullity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.laminar_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.singles' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.polyCircuit' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.rowSplits' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.Nonredundant.match_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wire_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.brecOn.eq' does not depend on any axioms
'RhoFloor.Frontier.Track54.absorb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.noConfusionType' does not depend on any axioms
'RhoFloor.Frontier.Track54.P3_anf' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.BoolPoly.noConfusion' does not depend on any axioms
'RhoFloor.Frontier.Track54.BoolPoly.const.injEq' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.absorb.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.absorption_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.nullity_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.QuadraticFlag.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.twoGates' does not depend on any axioms
'RhoFloor.Frontier.Track54.QuadraticFlag.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.monSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.evalPoly.eq_2' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.QuadraticFlag.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.mon_square' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Family' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.polyCircuit.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.rowSplits.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.QuadraticFlag.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wire_kernel_b3_inflation_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.f1.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.QuadraticFlag.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.brecOn.go' does not depend on any axioms
'RhoFloor.Frontier.Track54.flag_of_program' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BoolPoly.const' does not depend on any axioms
'RhoFloor.Frontier.Track54.Nonredundant.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.QuadraticFlag.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.product_growth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.B2Size3Le2.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.QuadraticFlag.below.base' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.mem_singles' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Nonredundant' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.wire_kernel_chain_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.rank_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.nullity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.stages.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.square' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.superlinear_dehn_2d_congestion_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.finish' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Cell' does not depend on any axioms
'RhoFloor.Frontier.Track54.dilate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.sound' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.b.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.psi' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.psi_kills' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.old' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.expandWord' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.gridBoundary.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.rel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.gridBoundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.conj' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.rel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Definitions' does not depend on any axioms
'RhoFloor.Frontier.Track54.commWord.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.squareLine' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.squareLine.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.psi.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.affQ.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Eqn' does not depend on any axioms
'RhoFloor.Frontier.Track54.affQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.trans' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.free_cone_grid_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.nil' does not depend on any axioms
'RhoFloor.Frontier.Track54.cellWord' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.BS12DagProof.brecOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.extRelators' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.a' does not depend on any axioms
'RhoFloor.Frontier.Track54.bs12_shared_lines' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.finish' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.expandWord.eq_def' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.cone_fills_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.grid_cone_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.trans' does not depend on any axioms
'RhoFloor.Frontier.Track54.grid_triangles_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Triples' does not depend on any axioms
'RhoFloor.Frontier.Track54.gridEdges' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.expLine.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.commWord' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.conj' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.tower' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.bs12_sound_affQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.square' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.expLine' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.b' does not depend on any axioms
'RhoFloor.Frontier.Track54.cellWord.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.usage' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BS12DagProof.below.nil' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.tower.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.prior' does not depend on any axioms
'RhoFloor.Frontier.Track54.bs12_commutator_linear_dag_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.old.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Word' does not depend on any axioms
'RhoFloor.Frontier.Track54.grid_unit_triangle_weights' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.a.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.gridEdges.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.psi_old' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.expandWord.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.freeGroup_ext_retraction_preserves_relator_area' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.translate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.border_specialization' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.hessPerm3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BorderDet' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.mm2_minor_integer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.borderDetComplexity_perm3_le_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.rankOne' does not depend on any axioms
'RhoFloor.Frontier.Track54.hessDet.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.simpleEntry.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Idx7' does not depend on any axioms
'RhoFloor.Frontier.Track54.sparseRank.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.atCode.eq_2' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.tiny.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.cols_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.T_MM2' does not depend on any axioms
'RhoFloor.Frontier.Track54.seven_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.cubic.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.minor16.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.swap9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.H9_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.det3_stabilizer_17_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Tensor' does not depend on any axioms
'RhoFloor.Frontier.Track54.atCode.match_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.Place' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.koszul_flattening_K1_rank1_le_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.bordered.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.blade' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.hessian.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.perm3_stabilizer_5_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Four' does not depend on any axioms
'RhoFloor.Frontier.Track54.atCode' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.minorCol' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.atCode.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.code3' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.det_s_singular_hessian_rank_le_two_mul_s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.K1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.sparseRank.match_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.symDims' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.K1.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.ctorIdx' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.signedCubic' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.L9' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.readVec.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.unitPoint' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.orderedColumns' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.mk.sizeOf_spec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.jacAction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.minor16' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.seven_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.borderTensorRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.borderDetComplexity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.unitPoint.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.fermatCubic' does not depend on any axioms
'RhoFloor.Frontier.Track54.cubic' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.euler_padding_hessian_rank_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.simpleEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Hess.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.TensorSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.koszul_flattening_K1_mm2_rank_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.O' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Coord' does not depend on any axioms
'RhoFloor.Frontier.Track54.hessPerm3.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.noConfusionType' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.cubic.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.mk.injEq' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.wedgePair' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.jacMatrix' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Sparse' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.across_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.perm3.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.across' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.lie_stabilizer_dim_eq_jacobian_betti_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.Place.noConfusion' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.sparseRank.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.pivot_none' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Nine' does not depend on any axioms
'RhoFloor.Frontier.Track54.tiny' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.scaled.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.Place.localMap' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.reduce' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.K1_size' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.jacAction.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.perm3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.sparseRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.cols_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.generic_cubic_witness_1_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.sparseRank.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.embed' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.perm3_determinant_size_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.BorderTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.map_hessDet' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.read_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.ring' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.gcd' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Hess' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.symDims_result' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.colsSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.mk' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.jacMatrix.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.stabilizer.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.simple_pencil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.minorRow' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.sparseRank.match_3' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.hessDet' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.jac_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.perm3_tiny_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.borderTensorRank_mm2_ge_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.seven.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.dom' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.across_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.clear_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.plane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.swap9.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.pencil.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.T_MM2.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.across.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.bordered' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.derivativeColumn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.pencil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.perm3_hessian_full_rank_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.U9' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.Place.field' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.H9' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.borderTensorRank_le_sixty_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.borderDetComplexity_perm3_ge_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.rankOne.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.T_MM2.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track54.stabilizer_kernel_plus_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.mk.inj' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.readVec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.colsSpace.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.sparseRank_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.jac_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.singular_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.clearAt.eq_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.scaled' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.read_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Code' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.across_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.pivot_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.derivativeColumn.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.Place.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.clearAt' depends on axioms: [propext]
'RhoFloor.Frontier.Track54.perm3_tiny_hessian' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Place.E' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.mm2_minor_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.map_minor16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.Term3' does not depend on any axioms
'RhoFloor.Frontier.Track54.whichPair' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.perm3_tiny_witness_hessian_det_eq_128' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track54.Place.mk.noConfusion' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.plane.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track54.axis' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track54.track54_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## Independent verification

~~~bash
taskset -c 6 python3 -W error -B sketches/frontier_tracks/track54_neon_moonshot_path2_inverse_shape/verify_track54.py
~~~

~~~text
T54.0-4  AND, diamond 64/12, triangular substitution mod 2,4,101 OK
Extra    four homogeneous Hilbert checks mod 101, degree-two colon quotients 0,0,1,3 OK
T54.5    GF(32) unique inverses 32/32, polar identity 1024/1024, degrees 2,3 OK
T54.2,6  22 x 32 lines, disjoint/chain, 50 DAGs, e4/e5/trace 12/14/21, B3,B3+f1,B3+f2 21,25,22 OK
T54.7    RM and evaluator through N=3, raw B2 sizes 38/152, P3 256/256, weight 104, cubic nullity 1 OK
T54.8    depth 6, four old cells, incidence, grid and cone through L=512 OK
T54.9    exact Aff(Q) all lines n=1..12, lengths 2..35 OK
T54.10a  exact Jacobian ranks 65,77,81 and stabilizer/kernel 17/16,5/4,1/0 OK
T54.10b  singular determinant Hessians s=1..5 and nonsingular controls OK
T54.10bc perm3=0, Hessian rank/det 9/128, LU, size 7, Euler, char 2 and ell=0 controls OK
T54.11   K1 24x16 rank 16, minor +1, rank-one 3, size five deficient, lower bound 6 OK
Sources  3/3 Stage 1 hashes, five modules, 273 declarations (263 public), 45 conjuncts, anchors and hygiene OK
Audit    513 distinct public names, dependency subsets OK
~~~
