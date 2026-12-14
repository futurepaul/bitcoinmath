# Track 62 · Lean status and reproducibility record

Stage 2 builds as `RhoFloor.Frontier.Track62`. The nine Track 62 modules contain 3,125 lines and 232 named source declarations. Of these, 102 are public and 130 private. The 64 public theorems comprise 63 component results and their capstone. The largest module has 854 lines. The root import list is unchanged.

The two Track 56 bounds apply `Track56.slpDehn_ext_retraction_invariance` before simulating the base proof in Track 59. For Gold cubing, the translated Track 38 circuit, the degree bound and the polar matrix identity supply the hypotheses of `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank`. Its original proof and the preceding algebraic results now live in [Symplectic.lean](../../../RhoFloor/BeyondDegreeMCFloor/Symplectic.lean), which [BeyondDegreeMCFloor.lean](../../../RhoFloor/BeyondDegreeMCFloor.lean) re-exports. This keeps the unrelated curve certificates out of the Track 62 build. The shared dependency is pinned separately and excluded from the nine-module counts.

[Results](BRIEF.md) and [proof notes](PROOF_DRAFT.md) state the hypotheses. The profile is a real-valued relaxation. The superlinear growth theorem assumes matrix deletion certificates. The three-coordinate formula gives no separate Toffoli bound for the inverse seventh power. The exponential-Dehn examples and SBR, Lohrey and Žák consequences are Stage 1 material. **WL62-B1 and WL62-B2 remain open.**

## Replay

Run these commands from this directory on the Linux build host.

```sh
taskset -c 2 python3 -W error -B verify_track62.py
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 python3 -W error -B verify_track62.py --replay
```

The first command uses only the Python standard library and the checked-in files. It checks the hashes, declaration index, all Markdown source locations, capstone references, recorded outputs and AST helper use. It also independently computes the finite examples and negative controls. The second command builds the umbrella, re-elaborates each module with warnings as errors, runs both Lean drivers and compares their output byte for byte. The verifier wraps each Lean invocation separately. The Build block records command lines with temporary paths normalized to `<tmp>`, Lake's success line and the nine silent strict checks. The Audit, Alignment and Verifier blocks reproduce stdout exactly. Dynamic systemd unit identifiers go to stderr.

The Brooks tests check inverse antisymmetry and cancellation of doubled words. The unsigned control gives defect four. For the spike family the worst column budget is one below the scale. The caterpillar budget is five below the stated block size. Two-by-two determinants test strict inequality and singularity at equality. Other controls include a broken overlapping code, reduction of the Sanov generators modulo two, a singular Moore matrix, a wrong dual entry, even-dimensional cubing collisions, a non-annihilating derivative, a transposition, cascading and repeated CNOTs, and a zero cutoff. The small primes test pivoting and circuit semantics. The general large-prime bounds come from Lean. The verifier never imports the Stage 1 probe.

## Provenance and module inventory

The original Stage 1 commit is `6212121b7644bc7fe78466603d9a47ac52ec0090`. The first three files have identical bytes at that commit, the branch's Stage 1 commit `8135f71351e16509b0cc5d927d47ed0722d05a43` and the Review #1 target `285780f629764bfbaf2c948a0783ad1e1857fa7a`.

| Artifact | SHA-256 |
|---|---|
| [SKETCH.md](SKETCH.md) | baafd07e9f26df7c9dc60d18edf68dbde08cdd1cca39efd3de3e95bb70a3710b |
| [WISH_PROOFS.md](WISH_PROOFS.md) | 8304a696be29c2d0015aee6e52dc4654bd9b05db20fb45290507f6d28963a23e |
| [probe_track62.py](probe_track62.py) | 04a6ae4a57a6acefa18dd20e76bbfc2089abf7d1357deddd5eaa1e485e1a0f8e |
| [BRIEF.md](BRIEF.md) | b68866c7111e7b1861cbb2c1b6951324716286d65a9b298ed8392c6dd34a20ba |
| [PROOF_DRAFT.md](PROOF_DRAFT.md) | 02b2bd8bf39170c4c4dd89e0c38b59f91e9f3de26f04ee62a30f8a8cacb4d5de |
| [verify_track62.py](verify_track62.py) | 1ef2ff5522f67134eca622ffefb783fb405cf6a9dd4dd8a7398c03023afc68f2 |
| [Symplectic.lean](../../../RhoFloor/BeyondDegreeMCFloor/Symplectic.lean) | 85ae7ee9a7654849012f2e937d9511939dc7eebad4e46c5705dc63de555422ab |

| Lean module | Lines | Public | Public theorems | Private | SHA-256 |
|---|---:|---:|---:|---:|---|
| Track62L1VectorBrooksAndSanov | 854 | 23 | 15 | 40 | 4b3fecbef3eddc80260e83dcc557494a355da0a4c41d41257a355444b616fca1 |
| Track62WordDag | 289 | 8 | 8 | 11 | c93a463a8f3e81cda26c0ae9e4e382a44365be62c8690472d98ae99a4f6ceb0e |
| Track62Moore | 211 | 8 | 5 | 6 | ec36be7e1a5d480d5fea41777762930325737ed32b2f4f599a5d1091db383bb4 |
| Track62Gold | 317 | 14 | 8 | 11 | 8fa93ce4fff41fc0e4df6474f915d95c4a3f01f32349773a04e59fdd568820d4 |
| Track62Parity | 205 | 3 | 2 | 16 | 5f6e71698b543802c2073640fe545971368eaeeaa67179fcaf50386cd5f25ee6 |
| Track62ToffoliMooreJacobiAndParity | 262 | 11 | 6 | 9 | e6f8389a5b48d69d690c4a9aff4cf2dfb243e956e8cee4f072f9746be2c2269b |
| Track62AncillaFree | 482 | 7 | 6 | 30 | 1816b3c9d07704296a89a4f84c302902e13931c2aa1b820eda4b675a37e55262 |
| Track62TwoSweepCnotAndDepth3Wall | 366 | 27 | 13 | 7 | 9dc1f4e0a1fe5cfcce33208ecc1329267bd25c0303f31ce4b4414f6f3d65c161 |
| Track62 | 139 | 1 | 1 | 0 | 615846a772b7cecc79df746262daf3e47e73d5942cbfa1a93f0e1c72582d14aa |

## Audit method

The driver checks that the two Track 56 proof terms directly reference the retraction theorem and that `gold_half_rank` directly references the half-rank theorem. It enumerates constants by **defining module** after importing the capstone. It checks all 102 public source names, 137 additional nonprivate constants and 433 private constants, including generated declarations and equations outside the Track 62 namespace. For each of the 672 constants, `Lean.collectAxioms` checks transitive dependencies against the allowlist of `propext`, `Classical.choice` and `Quot.sound`. All passed. The transcript lists the 239 nonprivate results individually and ends with counts for each module. Of the individual rows, 76 have no such dependencies and 163 use a subset of the three. The alignment driver walks the right-associated conjunction and checks each component theorem with `Lean.Meta.isDefEq` at fresh universe levels.

## Source index

The symbols follow inventory order. The module table counts named declarations in the source. The audit also includes generated constants.

### Track62L1VectorBrooksAndSanov

- [occ_mono](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L15) · private theorem
- [occ_nn](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L24) · private theorem
- [front](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L29) · private def
- [back](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L30) · private def
- [occ_cross](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L32) · private theorem
- [sign_exclusion](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L69) · private theorem
- [sep_a](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L74) · private theorem
- [sep_b](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L79) · private theorem
- [clean_code](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L85) · private theorem
- [code_prefix](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L94) · private theorem
- [pos_red](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L106) · private theorem
- [occ_neg](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L117) · private theorem
- [crossCount](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L132) · def
- [cross_nn](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L134) · private theorem
- [unique_start](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L137) · private theorem
- [bifixWord_singleBoundary_exclusive](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L146) · theorem
- [cost](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L181) · private def
- [cross_sum](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L183) · private theorem
- [cost_bound](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L195) · private theorem
- [brooksCount_l1_defect_le_two](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L205) · theorem
- [neg_prefix](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L229) · private theorem
- [brooksCount_l1_defect_eq_two_witness](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L244) · theorem
- [columnGershgorin_l1_rank_full_rat](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L299) · theorem
- [counts](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L319) · private def
- [approx](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L320) · private def
- [product_error](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L323) · private theorem
- [model](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L353) · private def
- [coeffs](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L356) · private def
- [model_eval](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L359) · private theorem
- [brooks_support_sharp](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L364) · theorem
- [f2xF2_proofDag_l1Brooks_lb_2n_sub_3](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L387) · theorem
- [f2xF2_homSlp_l1Brooks_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L394) · theorem
- [catPrefix](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L399) · def
- [catCells](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L402) · def
- [caterpillar](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L405) · def
- [cat_count](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L407) · private theorem
- [cat_places](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L436) · private theorem
- [blocks](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L496) · private def
- [block_eval](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L500) · private theorem
- [block_error](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L508) · private theorem
- [cat_support](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L539) · private theorem
- [f2xF2_caterpillar_m1_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L570) · theorem
- [f2xF2_caterpillar_homSlp_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L577) · theorem
- [f2xF2BaseRelators](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L613) · def
- [f2xF2EmptyDefs](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L615) · def
- [simulate_track56_run](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L617) · private theorem
- [track56_proofDag_to_track59_of_ne_one](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L655) · theorem
- [targetWord_ne_one](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L664) · private theorem
- [caterpillar_ne_one](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L670) · private theorem
- [f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L685) · theorem
- [f2xF2_track56_caterpillar_m1_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L699) · theorem
- [variation](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L712) · def
- [variation_dist](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L715) · private theorem
- [totalVariation_piecewiseConst_rank_ceiling](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L727) · theorem
- [sanovHom](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L773) · def
- [shear](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L777) · private def
- [smat](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L781) · private def
- [smat_cons](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L783) · private theorem
- [zone](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L797) · private def
- [ping](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L803) · private theorem
- [ping_word](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L810) · private theorem
- [sanovHom_injective](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L822) · theorem
- [sanovHom_entry_bound](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L838) · theorem

### Track62WordDag

- [Runs](../../../RhoFloor/Frontier/Track62WordDag.lean#L11) · private abbrev
- [Cost](../../../RhoFloor/Frontier/Track62WordDag.lean#L15) · private def
- [Cost.mono](../../../RhoFloor/Frontier/Track62WordDag.lean#L18) · private theorem
- [Cost.mul](../../../RhoFloor/Frontier/Track62WordDag.lean#L23) · private theorem
- [Cost.inv](../../../RhoFloor/Frontier/Track62WordDag.lean#L30) · private theorem
- [cost_one](../../../RhoFloor/Frontier/Track62WordDag.lean#L35) · private theorem
- [cost_mk](../../../RhoFloor/Frontier/Track62WordDag.lean#L38) · private theorem
- [binary_power](../../../RhoFloor/Frontier/Track62WordDag.lean#L51) · private theorem
- [cost_prod](../../../RhoFloor/Frontier/Track62WordDag.lean#L70) · private theorem
- [f2xF2_target_compressed](../../../RhoFloor/Frontier/Track62WordDag.lean#L78) · theorem
- [caterpillar_area_eq](../../../RhoFloor/Frontier/Track62WordDag.lean#L108) · theorem
- [spine](../../../RhoFloor/Frontier/Track62WordDag.lean#L127) · private def
- [train](../../../RhoFloor/Frontier/Track62WordDag.lean#L129) · private def
- [caterpillar_length](../../../RhoFloor/Frontier/Track62WordDag.lean#L132) · theorem
- [positive_fill_reachable](../../../RhoFloor/Frontier/Track62WordDag.lean#L168) · theorem
- [positive_fill_chain_reachable](../../../RhoFloor/Frontier/Track62WordDag.lean#L201) · theorem
- [sharp_separation](../../../RhoFloor/Frontier/Track62WordDag.lean#L236) · theorem
- [caterpillar_reachable](../../../RhoFloor/Frontier/Track62WordDag.lean#L249) · theorem
- [separation_in_input_lengths](../../../RhoFloor/Frontier/Track62WordDag.lean#L256) · theorem

### Track62Moore

- [decode](../../../RhoFloor/Frontier/Track62Moore.lean#L15) · def
- [powerPermBool](../../../RhoFloor/Frontier/Track62Moore.lean#L18) · def
- [mooreMatrix](../../../RhoFloor/Frontier/Track62Moore.lean#L21) · def
- [mooreMatrix_mul_dual_eq_one](../../../RhoFloor/Frontier/Track62Moore.lean#L24) · theorem
- [cast_sign_one](../../../RhoFloor/Frontier/Track62Moore.lean#L33) · private theorem
- [mooreMatrix_det_eq_one_charTwo](../../../RhoFloor/Frontier/Track62Moore.lean#L36) · theorem
- [jacobi_blocks](../../../RhoFloor/Frontier/Track62Moore.lean#L62) · private theorem
- [jacobi_reindex](../../../RhoFloor/Frontier/Track62Moore.lean#L77) · private theorem
- [face_det](../../../RhoFloor/Frontier/Track62Moore.lean#L92) · private theorem
- [decode_pow](../../../RhoFloor/Frontier/Track62Moore.lean#L151) · private theorem
- [high_pow_sum](../../../RhoFloor/Frontier/Track62Moore.lean#L159) · private theorem
- [gf2n_invPow_topCoeffs_eq_dualMinors](../../../RhoFloor/Frontier/Track62Moore.lean#L172) · theorem
- [trace_coordinates](../../../RhoFloor/Frontier/Track62Moore.lean#L198) · theorem
- [trace_output](../../../RhoFloor/Frontier/Track62Moore.lean#L203) · theorem

### Track62Gold

- [mersenne_mod_three](../../../RhoFloor/Frontier/Track62Gold.lean#L18) · theorem
- [gold](../../../RhoFloor/Frontier/Track62Gold.lean#L26) · def
- [gold_apply](../../../RhoFloor/Frontier/Track62Gold.lean#L41) · theorem
- [trace_sq](../../../RhoFloor/Frontier/Track62Gold.lean#L44) · private theorem
- [radical_iff](../../../RhoFloor/Frontier/Track62Gold.lean#L48) · private theorem
- [cube_equiv](../../../RhoFloor/Frontier/Track62Gold.lean#L74) · private theorem
- [gold_radical](../../../RhoFloor/Frontier/Track62Gold.lean#L82) · theorem
- [goldMatrix](../../../RhoFloor/Frontier/Track62Gold.lean#L100) · def
- [gold_ker](../../../RhoFloor/Frontier/Track62Gold.lean#L104) · private theorem
- [gf2n_gold_symplectic_rank_eq_pred](../../../RhoFloor/Frontier/Track62Gold.lean#L117) · theorem
- [layer_boolToZ2](../../../RhoFloor/Frontier/Track62Gold.lean#L140) · private theorem
- [track38AffineToLayer](../../../RhoFloor/Frontier/Track62Gold.lean#L144) · def
- [track38AffineToLayer_eval](../../../RhoFloor/Frontier/Track62Gold.lean#L148) · private theorem
- [track38ProgToLayer](../../../RhoFloor/Frontier/Track62Gold.lean#L156) · def
- [track38ProgToLayer_evalWires](../../../RhoFloor/Frontier/Track62Gold.lean#L163) · private theorem
- [track38CircuitToLayer](../../../RhoFloor/Frontier/Track62Gold.lean#L174) · def
- [track38CircuitToLayer_eval](../../../RhoFloor/Frontier/Track62Gold.lean#L178) · theorem
- [goldBool](../../../RhoFloor/Frontier/Track62Gold.lean#L188) · def
- [decode_z2VecToBool](../../../RhoFloor/Frontier/Track62Gold.lean#L194) · private theorem
- [trace_cube_diff](../../../RhoFloor/Frontier/Track62Gold.lean#L201) · private theorem
- [goldBool_bilinearDeriv](../../../RhoFloor/Frontier/Track62Gold.lean#L211) · private theorem
- [goldBool_symplecticMatrix_eq](../../../RhoFloor/Frontier/Track62Gold.lean#L222) · theorem
- [decode_update_add](../../../RhoFloor/Frontier/Track62Gold.lean#L235) · private theorem
- [goldBool_f2Degree_le_two](../../../RhoFloor/Frontier/Track62Gold.lean#L245) · theorem
- [gold_half_rank](../../../RhoFloor/Frontier/Track62Gold.lean#L303) · theorem

### Track62Parity

- [Pairs](../../../RhoFloor/Frontier/Track62Parity.lean#L15) · private abbrev
- [exponent](../../../RhoFloor/Frontier/Track62Parity.lean#L16) · private def
- [points](../../../RhoFloor/Frontier/Track62Parity.lean#L19) · private def
- [pairs_equiv](../../../RhoFloor/Frontier/Track62Parity.lean#L23) · private theorem
- [paired](../../../RhoFloor/Frontier/Track62Parity.lean#L51) · private def
- [paired_sign](../../../RhoFloor/Frontier/Track62Parity.lean#L55) · private theorem
- [powers](../../../RhoFloor/Frontier/Track62Parity.lean#L61) · private theorem
- [inversion](../../../RhoFloor/Frontier/Track62Parity.lean#L69) · private theorem
- [triple](../../../RhoFloor/Frontier/Track62Parity.lean#L85) · private def
- [triplePerm](../../../RhoFloor/Frontier/Track62Parity.lean#L90) · private def
- [turn](../../../RhoFloor/Frontier/Track62Parity.lean#L100) · private def
- [turns_odd](../../../RhoFloor/Frontier/Track62Parity.lean#L103) · private theorem
- [triple_image](../../../RhoFloor/Frontier/Track62Parity.lean#L119) · private theorem
- [cubing](../../../RhoFloor/Frontier/Track62Parity.lean#L143) · private theorem
- [PowerSign](../../../RhoFloor/Frontier/Track62Parity.lean#L156) · def
- [mersenne_four](../../../RhoFloor/Frontier/Track62Parity.lean#L159) · private theorem
- [neg_pow](../../../RhoFloor/Frontier/Track62Parity.lean#L166) · private theorem
- [gf2n_inversion_sign](../../../RhoFloor/Frontier/Track62Parity.lean#L175) · theorem
- [gf2n_powerPerm_sign_jacobi](../../../RhoFloor/Frontier/Track62Parity.lean#L187) · theorem

### Track62ToffoliMooreJacobiAndParity

- [ToffoliAncCircuit](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L17) · inductive
- [ToffoliAncCircuit.toffoliCount](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L24) · def
- [ToffoliAncCircuit.wires](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L29) · def
- [ToffoliAncCircuit.computes](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L36) · def
- [ToffoliAncCircuit.mcAffConst_eval](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L40) · private lemma
- [ToffoliAncCircuit.mcAffVar_eval](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L44) · private lemma
- [ToffoliAncCircuit.mcAffNot_eval](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L53) · private lemma
- [ToffoliAncCircuit.mcAffAdd_eval](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L58) · private lemma
- [ToffoliAncCircuit.mcAffCastSucc_eval](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L68) · private lemma
- [ToffoliAncCircuit.compileAll](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L73) · theorem
- [toffoliAncCircuit_to_mcCircuit](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L104) · theorem
- [tracePrefix](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L114) · private theorem
- [face_trace](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L130) · private theorem
- [gf2n_x_inv_toffoli_ge_2N_sub_3](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L137) · theorem
- [rank_two](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L158) · private theorem
- [pair_face](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L168) · private theorem
- [gf2n_x_m4_toffoli_ge_2N_sub_3](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L188) · theorem
- [gf2n_x3_toffoli_ge_three_halves](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L216) · theorem
- [topPred](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L227) · def
- [deg_pred_top_annihilator_diff_drop](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L231) · theorem

### Track62AncillaFree

- [observe](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L17) · def
- [Can](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L21) · private def
- [gates](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L24) · private def
- [generated](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L33) · private def
- [toggle](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L41) · private def
- [toggle_twice](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L44) · private theorem
- [active](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L47) · private def
- [activeDecidable](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L49) · private instance
- [active_toggle](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L52) · private theorem
- [ctrl](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L56) · private def
- [ctrl_invol](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L59) · private theorem
- [can_flip](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L64) · private theorem
- [can_single](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L71) · private theorem
- [can_pair](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L78) · private theorem
- [borrow](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L87) · private theorem
- [can_control](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L101) · private theorem
- [oneBits](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L116) · private def
- [flip_mem](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L118) · private theorem
- [clear_step](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L122) · private theorem
- [send_to_one](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L132) · private theorem
- [send_to_neighbor](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L151) · private theorem
- [normalize](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L179) · private theorem
- [commutator_cycle](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L210) · private theorem
- [local_flip](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L245) · private theorem
- [star](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L260) · private theorem
- [even_permutation_ancillaFree](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L285) · theorem
- [ctrl_even](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L307) · private theorem
- [ancillaFree_even](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L331) · theorem
- [restrictOne](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L365) · private def
- [restrict_eq](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L371) · private theorem
- [permutation_oneAncilla](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L388) · theorem
- [bitEquiv](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L409) · private def
- [power_reachable](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L424) · private theorem
- [gf2n_inv_and_cube_reachable](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L434) · theorem
- [odd_impossible](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L443) · private theorem
- [gf2n_inv_and_cube_no_ancillaFree](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L458) · theorem
- [gf2n_x_m4_ancillaFree](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L466) · theorem

### Track62TwoSweepCnotAndDepth3Wall

- [Bin](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L16) · abbrev
- [NonCascadingCnotLayer](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L19) · structure
- [NonCascadingCnotLayer.length](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L24) · def
- [cnotStep](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L26) · def
- [evalCnotLayer](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L29) · def
- [step_nnz](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L31) · private theorem
- [sweep_nnz](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L46) · private theorem
- [nonCascadingCnotLayer_nnz_le](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L61) · theorem
- [matrixRigidity_perm_invariant](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L68) · theorem
- [nnz_reindex](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L75) · private theorem
- [PaleyTarget](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L82) · def
- [optimalPivot_PLU_legendreHankel_fillIn_gt_logSq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L87) · theorem
- [twoSweepCnot_legendreHankel_gt_logSq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L112) · theorem
- [MatchingLayer](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L126) · structure
- [matchingEval](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L131) · def
- [rowSupport](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L136) · def
- [matching_weight](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L138) · theorem
- [residue_card](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L156) · private theorem
- [parallelMatching_depth](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L175) · theorem
- [bucket](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L194) · def
- [depth3_geometricProfile_wireMass_eq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L196) · theorem
- [rankTail](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L203) · def
- [rankCut](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L204) · def
- [pathCut](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L205) · def
- [rankTail_eq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L208) · private theorem
- [depth3_geometricProfile_cuts](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L217) · theorem
- [quadratic_minorant](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L231) · private theorem
- [profile_growth](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L244) · private theorem
- [depth3_geometricProfile_beats_t57_and_sss](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L267) · theorem
- [depth_deletion_threshold](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L305) · theorem
- [depth3_threshold](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L319) · theorem
- [DeletionBound](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L331) · def
- [rigidity_deletion_threshold](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L336) · theorem
- [depth3_superlinear_of_rigidity](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L348) · theorem

### Track62

- [track62_master_capstone](../../../RhoFloor/Frontier/Track62.lean#L11) · theorem

## Build

```text
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track62
Build completed successfully (8658 jobs).
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62L1VectorBrooksAndSanov.olean RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62WordDag.olean RhoFloor/Frontier/Track62WordDag.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62Moore.olean RhoFloor/Frontier/Track62Moore.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62Gold.olean RhoFloor/Frontier/Track62Gold.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62Parity.olean RhoFloor/Frontier/Track62Parity.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62ToffoliMooreJacobiAndParity.olean RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62AncillaFree.olean RhoFloor/Frontier/Track62AncillaFree.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62TwoSweepCnotAndDepth3Wall.olean RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 2 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o <tmp>/Track62.olean RhoFloor/Frontier/Track62.lean
```

## Audit

```text
RhoFloor.Track62.crossCount | Quot.sound, propext.
RhoFloor.Track62.bifixWord_singleBoundary_exclusive | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.brooksCount_l1_defect_le_two | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.brooksCount_l1_defect_eq_two_witness | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.columnGershgorin_l1_rank_full_rat | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.brooks_support_sharp | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.f2xF2_proofDag_l1Brooks_lb_2n_sub_3 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.f2xF2_homSlp_l1Brooks_lb | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.catPrefix | .
RhoFloor.Track62.catCells | Quot.sound, propext.
RhoFloor.Track62.caterpillar | Quot.sound, propext.
RhoFloor.Track62.f2xF2_caterpillar_m1_lb | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.f2xF2_caterpillar_homSlp_lb | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.f2xF2BaseRelators | Quot.sound, propext.
RhoFloor.Track62.f2xF2EmptyDefs | Quot.sound, propext.
RhoFloor.Track62.track56_proofDag_to_track59_of_ne_one | Quot.sound, propext.
RhoFloor.Track62.f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.f2xF2_track56_caterpillar_m1_lb | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.variation | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.totalVariation_piecewiseConst_rank_ceiling | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.sanovHom | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.sanovHom_injective | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.sanovHom_entry_bound | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.f2xF2_target_compressed | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.caterpillar_area_eq | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.caterpillar_length | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.positive_fill_reachable | Quot.sound, propext.
RhoFloor.Track62.positive_fill_chain_reachable | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.sharp_separation | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.caterpillar_reachable | Quot.sound, propext.
RhoFloor.Track62.separation_in_input_lengths | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.decode | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.powerPermBool | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.mooreMatrix | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.mooreMatrix_mul_dual_eq_one | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.mooreMatrix_det_eq_one_charTwo | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_invPow_topCoeffs_eq_dualMinors | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.trace_coordinates | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.trace_output | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.mersenne_mod_three | Quot.sound, propext.
RhoFloor.Track62.gold | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gold_apply | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gold_radical | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.goldMatrix | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_gold_symplectic_rank_eq_pred | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.track38AffineToLayer | .
RhoFloor.Track62.track38ProgToLayer | propext.
RhoFloor.Track62.track38CircuitToLayer | propext.
RhoFloor.Track62.track38CircuitToLayer_eval | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.goldBool | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.goldBool_symplecticMatrix_eq | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.goldBool_f2Degree_le_two | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gold_half_rank | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.PowerSign | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_inversion_sign | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_powerPerm_sign_jacobi | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit | .
RhoFloor.Track62.ToffoliAncCircuit.toffoliCount | .
RhoFloor.Track62.ToffoliAncCircuit.wires | .
RhoFloor.Track62.ToffoliAncCircuit.computes | .
RhoFloor.Track62.ToffoliAncCircuit.compileAll | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.toffoliAncCircuit_to_mcCircuit | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_x_inv_toffoli_ge_2N_sub_3 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_x_m4_toffoli_ge_2N_sub_3 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_x3_toffoli_ge_three_halves | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.topPred | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.deg_pred_top_annihilator_diff_drop | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.observe | .
RhoFloor.Track62.even_permutation_ancillaFree | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ancillaFree_even | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.permutation_oneAncilla | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_inv_and_cube_reachable | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_inv_and_cube_no_ancillaFree | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gf2n_x_m4_ancillaFree | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.Bin | .
RhoFloor.Track62.NonCascadingCnotLayer | .
RhoFloor.Track62.NonCascadingCnotLayer.length | .
RhoFloor.Track62.cnotStep | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.evalCnotLayer | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.nonCascadingCnotLayer_nnz_le | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.matrixRigidity_perm_invariant | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.PaleyTarget | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.optimalPivot_PLU_legendreHankel_fillIn_gt_logSq | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.twoSweepCnot_legendreHankel_gt_logSq | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.MatchingLayer | Quot.sound.
RhoFloor.Track62.matchingEval | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.rowSupport | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.matching_weight | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.parallelMatching_depth | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.bucket | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.depth3_geometricProfile_wireMass_eq | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.rankTail | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.rankCut | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.pathCut | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.depth3_geometricProfile_cuts | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.depth3_geometricProfile_beats_t57_and_sss | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.depth_deletion_threshold | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.depth3_threshold | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.DeletionBound | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.rigidity_deletion_threshold | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.depth3_superlinear_of_rigidity | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.track62_master_capstone | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.NonCascadingCnotLayer.order | .
RhoFloor.Track62.MatchingLayer.rec | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.toffoliCount.match_1 | .
RhoFloor.Track62.ToffoliAncCircuit.casesOn | .
RhoFloor.Track62.ToffoliAncCircuit.flip.noConfusion | .
RhoFloor.Track62.ToffoliAncCircuit.cnot.sizeOf_spec | .
RhoFloor.Track62.NonCascadingCnotLayer.proper | .
RhoFloor.Track62.MatchingLayer.mk | Quot.sound.
RhoFloor.Track62.decode.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gold._proof_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.MatchingLayer.noConfusion | Quot.sound.
RhoFloor.Track62.sanovHom.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.start.sizeOf_spec | .
RhoFloor.Track62.NonCascadingCnotLayer.mk | .
RhoFloor.Track62.track38ProgToLayer.match_1 | propext.
RhoFloor.Track62.track38ProgToLayer._sunfold | propext.
RhoFloor.Track62.ToffoliAncCircuit.cnot.congr_simp | .
RhoFloor.Track62.evalCnotLayer.congr_simp | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.matchingEval._f | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.bucket._proof_2 | propext.
RhoFloor.Track62.bucket._proof_1 | propext.
RhoFloor.Track62.ToffoliAncCircuit.toffoliCount._unsafe_rec | .
RhoFloor.Track62.ToffoliAncCircuit.tof.inj | .
RhoFloor.Track62.ToffoliAncCircuit.cnot.elim | .
RhoFloor.Track62.MatchingLayer.recOn | Quot.sound.
RhoFloor.Track62.mooreMatrix.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.flip.inj | .
RhoFloor.Track62.ToffoliAncCircuit.wires.eq_1 | .
RhoFloor.Track62.ToffoliAncCircuit.tof.sizeOf_spec | .
RhoFloor.Track62.ToffoliAncCircuit.start | .
RhoFloor.Track62.NonCascadingCnotLayer._sizeOf_inst | .
RhoFloor.Track59.translate.eq_1 | propext.
RhoFloor.Track62.MatchingLayer.mk.injEq | Quot.sound, propext.
RhoFloor.Track62.ToffoliAncCircuit.cnot | .
RhoFloor.Track62.track38CircuitToLayer.eq_1 | propext.
RhoFloor.Track62.ToffoliAncCircuit.ctorIdx._impl | .
RhoFloor.Track62.ToffoliAncCircuit.cnot.noConfusion | .
RhoFloor.Track62.ToffoliAncCircuit.tof.congr_simp | .
RhoFloor.Track62.NonCascadingCnotLayer.mk.sizeOf_spec | .
RhoFloor.Track62.crossCount.eq_1 | Quot.sound, propext.
RhoFloor.Track62.ToffoliAncCircuit.noConfusion | .
RhoFloor.Track62.decode._proof_2 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.bucket.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.gold._proof_5 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.matchingEval.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.recOn | .
RhoFloor.Track62.rowSupport.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.rankTail._proof_1 | propext.
RhoFloor.Track62.gold._proof_3 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.goldMatrix._proof_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.ctorElim | .
RhoFloor.Track62.NonCascadingCnotLayer.mk._flat_ctor | .
RhoFloor.Track62.ToffoliAncCircuit.toffoliCount._sunfold | .
RhoFloor.Track62.ToffoliAncCircuit.cnot.injEq | propext.
RhoFloor.Track62.goldBool.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.MatchingLayer.noConfusionType | Quot.sound.
RhoFloor.Track62.MatchingLayer.mk.inj | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.wires.eq_4 | .
RhoFloor.Track62.MatchingLayer._sizeOf_1 | Quot.sound.
RhoFloor.Track62.NonCascadingCnotLayer.ctorIdx | .
RhoFloor.Track62.NonCascadingCnotLayer.mk.noConfusion | .
RhoFloor.Track62.ToffoliAncCircuit.rec | .
Matrix.toBlocks₂₂.eq_1 | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.tof | .
RhoFloor.Track62.NonCascadingCnotLayer.rec | .
RhoFloor.Track62.ToffoliAncCircuit.tof.injEq | propext.
RhoFloor.Track62.ToffoliAncCircuit.ctorElimType | .
RhoFloor.Track62.catPrefix.eq_1 | .
RhoFloor.Track62.matchingEval.eq_2 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.cnotStep.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit._sizeOf_1 | .
RhoFloor.Track62.powerPermBool.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.ctorIdx | .
Matrix.toBlocks₁₁.eq_1 | Quot.sound.
RhoFloor.Track62.gold._proof_4 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.tof.elim | .
RhoFloor.Track62.matchingEval.congr_simp | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.MatchingLayer.ctorIdx | Quot.sound.
RhoFloor.Track62.NonCascadingCnotLayer.mk.injEq | propext.
RhoFloor.Track62.ToffoliAncCircuit.brecOn.go | .
RhoFloor.Track62.NonCascadingCnotLayer.casesOn | .
Module.Basis.traceDual.congr_simp | Quot.sound, Classical.choice, propext.
RhoFloor.BeyondDegreeMCFloor.symplecticMatrix.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.wires._f | .
RhoFloor.Track62.ToffoliAncCircuit.toffoliCount._f | .
RhoFloor.Track62.goldMatrix.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.below | .
RhoFloor.Track62.caterpillar.eq_1 | Quot.sound, propext.
RhoFloor.Track62.ToffoliAncCircuit.noConfusionType | .
RhoFloor.Track62.MatchingLayer._sizeOf_inst | Quot.sound.
RhoFloor.Track62.sanovHom._proof_2 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.MatchingLayer.casesOn | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.tof.noConfusion | .
RhoFloor.Track62.matchingEval.match_1 | Quot.sound.
RhoFloor.Track62.MatchingLayer.target | Quot.sound.
RhoFloor.Track62.observe.eq_1 | .
RhoFloor.Track62.matchingEval._sunfold | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.rankCut.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.cnotStep.congr_simp | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.track38AffineToLayer.eq_1 | .
RhoFloor.Track62.NonCascadingCnotLayer.recOn | .
RhoFloor.Track62.MatchingLayer.mk.sizeOf_spec | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.wires.match_1 | .
RhoFloor.Track62.NonCascadingCnotLayer._sizeOf_1 | .
RhoFloor.Track62.sanovHom._proof_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.flip.injEq | propext.
RhoFloor.Track62.variation.eq_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.start.elim | .
RhoFloor.Track62.track38ProgToLayer._f | propext.
RhoFloor.Track62.NonCascadingCnotLayer.noConfusion | .
RhoFloor.Track62.matchingEval._unsafe_rec | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.ToffoliAncCircuit.wires.eq_3 | .
RhoFloor.Track62.MatchingLayer.mk._flat_ctor | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.brecOn.eq | .
RhoFloor.Track62.ToffoliAncCircuit.cnot.inj | .
RhoFloor.Track62.ToffoliAncCircuit.brecOn | .
RhoFloor.Track62.ToffoliAncCircuit.flip | .
RhoFloor.Track62.track38ProgToLayer._unsafe_rec | propext.
RhoFloor.Track62.ToffoliAncCircuit.flip.sizeOf_spec | .
RhoFloor.Track62.MatchingLayer.mk.noConfusion | Quot.sound.
RhoFloor.Track62.ToffoliAncCircuit.wires.eq_2 | .
RhoFloor.Track62.NonCascadingCnotLayer.gates | .
RhoFloor.Track62.ToffoliAncCircuit._sizeOf_inst | .
RhoFloor.Track59.Cell.loop.eq_1 | Quot.sound, propext.
RhoFloor.Track62.ToffoliAncCircuit.flip.elim | .
RhoFloor.Track62.MatchingLayer.disjoint | Quot.sound.
RhoFloor.Track62.decode._proof_1 | Quot.sound, Classical.choice, propext.
RhoFloor.Track62.NonCascadingCnotLayer.mk.inj | .
RhoFloor.Track62.track38ProgToLayer.eq_1 | propext.
RhoFloor.Track62.ToffoliAncCircuit.wires._sunfold | .
RhoFloor.Track62.track38ProgToLayer.eq_2 | propext.
RhoFloor.Track62.MatchingLayer.control | Quot.sound.
RhoFloor.Track62.gold._proof_2 | Quot.sound, Classical.choice, propext.
RhoFloor.Track59.places.eq_1 | Quot.sound, propext.
RhoFloor.Track62.catCells.eq_1 | Quot.sound, propext.
RhoFloor.Track62.NonCascadingCnotLayer.noConfusionType | .
RhoFloor.Track62.ToffoliAncCircuit.wires._unsafe_rec | .
RhoFloor.Frontier.Track62L1VectorBrooksAndSanov checked 31 public and 129 private.
RhoFloor.Frontier.Track62WordDag checked 11 public and 40 private.
RhoFloor.Frontier.Track62Moore checked 16 public and 20 private.
RhoFloor.Frontier.Track62Gold checked 31 public and 26 private.
RhoFloor.Frontier.Track62Parity checked 3 public and 76 private.
RhoFloor.Frontier.Track62ToffoliMooreJacobiAndParity checked 59 public and 34 private.
RhoFloor.Frontier.Track62AncillaFree checked 10 public and 82 private.
RhoFloor.Frontier.Track62TwoSweepCnotAndDepth3Wall checked 77 public and 26 private.
RhoFloor.Frontier.Track62 checked 1 public and 0 private.
```

## Alignment

```text
isDefEq checked all 63 theorem types in order.
```

## Verifier

```text
Brooks    15 sharp witnesses, 135 inverses, 15 doubled cancellations, 7225 joins, 15 targets, 3 walks
Gershgorin 199 spike thresholds, 49 block bounds, 200 strict/equality pairs
Sanov     1457 distinct integral images, collapse modulo 2, 8 variation partitions
Fields    GF(2^3)..GF(2^7), 3267 affine faces, 165 nonzero Gold forms, permutation signs
Circuits  16 all-wire simulations, 32 borrowed-bit inputs, a three-cycle, 5 derivative tests
Linear    36 rigidity reindexings, 10 pivoted products, 20 sweeps, 4 tight matching layers
Profile   6147 exact 2D cuts, 3960 in the small-rank range, 20 balanced cutoffs
Record    13 source hashes, 232 anchors, 102 public declarations, 672 dependency checks, 63 conjuncts
Track 62 checks passed.
```
