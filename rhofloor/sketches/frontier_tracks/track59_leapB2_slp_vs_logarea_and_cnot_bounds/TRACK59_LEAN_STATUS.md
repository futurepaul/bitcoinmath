# Track 59 Lean verification record

Stage 2 on `track59/neon-leapB2-slp-vs-logarea-and-cnot-bounds`. The base is `595295890ddaebd5d7353acc97f9a6b4b91cfaa1`. The four files use Lean 4.36.0. The depth-two module imports Track 57 directly. No existing Lean module changed.

## Source inventory

Public counts include hand-written structures, inductives, named instances, abbreviations, definitions and theorems. The theorem column is a subset. The 43 private helpers are indexed separately from the 203 public declarations. Lines count terminating newlines.

| Module | Lines | Public | Public theorems | Private | SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| Track59SlpVsLogAreaF2xF2 | 1455 | 121 | 50 | 26 | 021caaa829e1eaffcf2f6d400e12c121136dbdc05a1bfa3cb25196cc3c8c3334 |
| Track59Depth2LinearViaWeil | 348 | 21 | 9 | 10 | 0fa98e8d05dc3d682c75a23456c4ad6f1b0bd38dae2fac4a6a37f378f0e2164d |
| Track59TopologyCnotAndToffoli | 639 | 60 | 23 | 7 | ad12e69205a0a644e207aa955bb2a9dda128db5b97b137f13a4a16f764083715 |
| Track59 | 177 | 1 | 1 | 0 | 5c8caf9d1c84a402120411622256bd4dad5b35a04e5eda7127c84c7f35207a76 |

| Stage 1 file | SHA-256 |
| --- | --- |
| [SKETCH.md](SKETCH.md) | f71c266a562db758eed1bf490a95d5e0790035d4284c0cbedabd7f7e374380e6 |
| [WISH_PROOFS.md](WISH_PROOFS.md) | 9dab9c24a2641dc9022ce8f6026dcce92a33a8f910fcc75aba8f3a6eb1d80e8b |
| [probe_track59.py](probe_track59.py) | de852575dc5d81f179eb18aa7c5518ddcd0d243bbf61ed415558908f93607b1f |

## Reproduction

Run `taskset -c 4 python3 -W error -B verify_track59.py` in this directory. Add `--replay` to rebuild on core 4, re-elaborate each module into a temporary directory with warnings fatal, generate both Lean drivers, and compare their complete output to this record. The default run uses only the Python standard library and local artifacts. It checks the build and audit hashes, finite tests, helper usage, source inventory, all declaration links in the three Stage 2 documents, umbrella order and its own output. The build record preserves the commands, Lake output and exit codes. Systemd's run-specific scope identifiers on stderr are omitted.

The standalone audit starts with public declarations in file order. It then enumerates every additional constant in the imported namespace, including constructors, projections, recursion machinery and equation lemmas. Lean generates some internal recursion names containing a reserved word. The source exclusion check applies to all four Lean files, including comments. Each of the 561 results below is a distinct declaration. The only dependencies are `propext`, `Classical.choice` and `Quot.sound`. The separate alignment driver reads each theorem type from the imported environment. It decomposes the outer conjunction in order and compares each element using `Lean.Meta.isDefEq`, including the entire last theorem type.

## Declaration index

### Track59SlpVsLogAreaF2xF2

| Source | Kind | Visibility |
| --- | --- | --- |
| [red_split](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L16) | theorem | public |
| [F₂](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L51) | abbrev | public |
| [Letters](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L52) | abbrev | public |
| [a](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L53) | abbrev | public |
| [b](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L54) | abbrev | public |
| [occ](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L56) | def | public |
| [Positive](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L60) | def | public |
| [Separated](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L61) | def | public |
| [BifixFree](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L62) | def | public |
| [occ_mono](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L64) | theorem | private |
| [occ_nn](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L73) | theorem | private |
| [front](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L78) | def | private |
| [back](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L79) | def | private |
| [occ_cross](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L81) | theorem | private |
| [brooksCount](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L118) | def | public |
| [sign_exclusion](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L120) | theorem | private |
| [brooksCount_defect_le_one](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L125) | theorem | public |
| [code](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L148) | def | public |
| [bifixWord](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L152) | def | public |
| [bifixWord_spec](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L154) | theorem | public |
| [sep_a](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L165) | theorem | private |
| [sep_b](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L170) | theorem | private |
| [clean_code](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L176) | theorem | private |
| [bifixWord_no_self_overlap](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L185) | theorem | public |
| [code_prefix](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L188) | theorem | private |
| [pos_red](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L200) | theorem | private |
| [occ_neg](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L211) | theorem | private |
| [spike](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L226) | def | public |
| [brooksCount_orthogonal](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L228) | theorem | public |
| [orderedProd](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L253) | def | public |
| [Steps](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L261) | inductive | public |
| [Dag](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L273) | structure | public |
| [Dag.shift_lt](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L283) | theorem | public |
| [covered](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L295) | def | public |
| [cover_lift](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L297) | theorem | private |
| [supportProduct](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L304) | theorem | public |
| [translate](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L345) | def | public |
| [ChainSlp](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L346) | abbrev | public |
| [f2xF2_supportProduct_subset](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L349) | theorem | public |
| [gershgorin_rowDiagDom_rank_full_rat](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L361) | theorem | public |
| [count_product](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L382) | theorem | private |
| [brooks_support_lower_bound](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L401) | theorem | public |
| [trace_rank_bound](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L432) | theorem | public |
| [trace_sharpening](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L447) | theorem | public |
| [brooks_support_trace](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L495) | theorem | public |
| [Travel](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L516) | structure | public |
| [Travel.instOne](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L522) | instance | public |
| [Travel.instMul](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L523) | instance | public |
| [Travel.instInv](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L524) | instance | public |
| [Travel.pos_mul](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L526) | theorem | public |
| [Travel.pos_inv](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L527) | theorem | public |
| [Travel.pos_one](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L528) | theorem | public |
| [Travel.fee_mul](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L529) | theorem | public |
| [Travel.fee_inv](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L531) | theorem | public |
| [Travel.fee_one](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L532) | theorem | public |
| [Travel.instGroup](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L534) | instance | public |
| [Travel.dest](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L540) | def | public |
| [Travel.conj_fee](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L542) | theorem | public |
| [F2xF2Gen](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L547) | abbrev | public |
| [F₄](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L548) | abbrev | public |
| [Base](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L549) | abbrev | public |
| [Cochain](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L550) | abbrev | public |
| [edge](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L552) | def | public |
| [path](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L556) | def | public |
| [dest](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L557) | def | public |
| [path_pos](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L559) | theorem | public |
| [square](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L565) | def | public |
| [square_dest](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L568) | theorem | public |
| [treeEdge](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L572) | def | public |
| [treeCut](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L575) | def | public |
| [treeCut_step](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L577) | theorem | public |
| [gamma](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L587) | def | public |
| [f2xF2_treeCutDeltaCochain](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L591) | theorem | public |
| [WordDag](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L596) | abbrev | public |
| [WordDag.eval](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L598) | def | public |
| [Definitions](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L600) | abbrev | public |
| [expand](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L604) | def | public |
| [retract](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L608) | def | public |
| [defRel](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L611) | def | public |
| [retract_map](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L616) | theorem | public |
| [retract_defRel](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L623) | theorem | public |
| [ProofDag](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L633) | abbrev | public |
| [f2xF2ExtRelators](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L636) | def | public |
| [Cell](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L639) | structure | public |
| [Cell.loop](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L645) | def | public |
| [fill](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L648) | def | public |
| [HomFills](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L650) | def | public |
| [vanKampenArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L653) | def | public |
| [homArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L654) | def | public |
| [places](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L656) | def | public |
| [targetCells](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L658) | def | public |
| [f2xF2TargetWord](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L661) | def | public |
| [dest_inl](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L663) | theorem | public |
| [fill_fee](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L668) | theorem | public |
| [cell_fee](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L679) | theorem | public |
| [height](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L685) | def | public |
| [totalCut](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L686) | def | public |
| [totalCut_cell](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L690) | theorem | public |
| [f2xF2TargetWord_area_eq](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L697) | theorem | public |
| [target_length](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L715) | theorem | public |
| [target_hit](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L749) | theorem | public |
| [coefficient](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L757) | def | public |
| [chain_places](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L759) | theorem | public |
| [proof_places](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L778) | theorem | public |
| [f2xF2_homSlp_exp_sep_from_logArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L821) | theorem | public |
| [f2xF2_proofDag_exp_sep_from_logArea](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L827) | theorem | public |
| [f2xF2_homSlp_trace](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L834) | theorem | public |
| [f2xF2_proofDag_trace](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L841) | theorem | public |
| [target_coefficient](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L849) | theorem | public |
| [signedSupport_forced](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L862) | theorem | public |
| [Alphabet](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L870) | abbrev | public |
| [windows](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L872) | def | public |
| [both](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L875) | def | public |
| [prefix_windows](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L877) | theorem | private |
| [suffix_windows](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L885) | theorem | private |
| [extra](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L893) | theorem | private |
| [freeRed_subword_card_mul_le](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L917) | theorem | public |
| [SlpDehn](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L933) | inductive | public |
| [slpDehn_subword_complexity_lb](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L940) | theorem | public |
| [slpDehn_extended_lb](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L983) | theorem | public |
| [binaryBlock](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1029) | def | public |
| [deBruijn_loop_lb](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1031) | theorem | public |
| [seen](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1053) | def | public |
| [outgoing](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1054) | def | public |
| [incoming](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1055) | def | public |
| [TrailState](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1057) | structure | public |
| [seen_step](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1069) | theorem | private |
| [split_end](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1076) | theorem | private |
| [trail_step](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1083) | theorem | private |
| [all_blocks](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1128) | theorem | private |
| [binary_range](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1158) | theorem | private |
| [preferA_deBruijn](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1169) | theorem | public |
| [torusRel](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1208) | def | public |
| [Tiles](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1211) | inductive | public |
| [commute_cost](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1218) | theorem | private |
| [sorted](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1228) | def | public |
| [sorted_mk](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1230) | theorem | private |
| [sorting_cost](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1237) | theorem | private |
| [torusLoop](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1264) | def | public |
| [deBruijn_separation](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1266) | theorem | public |
| [bit](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1319) | def | public |
| [binaryMatrix](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1321) | def | public |
| [hadamardMax](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1324) | def | public |
| [supportCube](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1327) | theorem | public |
| [maximal_columns](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1344) | theorem | private |
| [hadamard_cramer_gap](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1385) | theorem | public |
| [supportCube_gap](../../../RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean#L1443) | theorem | public |

### Track59Depth2LinearViaWeil

| Source | Kind | Visibility |
| --- | --- | --- |
| [residueBit](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L15) | def | public |
| [twice_zero](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L17) | theorem | private |
| [row_weight](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L19) | theorem | private |
| [paley_pair](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L37) | theorem | private |
| [legendreHankelF2_sq_eq_one_of_mod_eight_eq_three](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L61) | theorem | public |
| [paley_determinants](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L94) | theorem | public |
| [Depth2LinearCircuit](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L106) | structure | public |
| [Depth2LinearCircuit.eval](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L115) | def | public |
| [Depth2LinearCircuit.wireSize](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L116) | def | public |
| [Depth2LinearCircuit.fanOut](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L117) | def | public |
| [Depth2LinearCircuit.fanIn](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L118) | def | public |
| [Depth2LinearCircuit.degree](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L119) | def | public |
| [Depth2LinearCircuit.heavy](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L120) | def | public |
| [Depth2LinearCircuit.light](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L121) | def | public |
| [Depth2LinearCircuit.budget](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L122) | def | public |
| [Depth2LinearCircuit.charge](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L123) | def | public |
| [Depth2LinearCircuit.wire_eq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L125) | theorem | public |
| [Depth2LinearCircuit.sparse](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L132) | theorem | private |
| [Depth2LinearCircuit.piece](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L141) | def | public |
| [Depth2LinearCircuit.cost](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L144) | theorem | private |
| [Depth2LinearCircuit.split_rigidity](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L157) | theorem | public |
| [high_geometric](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L177) | theorem | private |
| [low_geometric](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L189) | theorem | private |
| [node_charge](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L209) | theorem | private |
| [depth2_dyadic_bucketing_telescoping](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L223) | theorem | public |
| [scale_aux](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L257) | theorem | private |
| [dyadic_probe](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L263) | theorem | public |
| [cost_of_probe](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L284) | theorem | private |
| [depth2_wireSize_gt_logSq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L309) | theorem | public |
| [legendreHankelF2_depth2_wireSize_gt_logSq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L337) | theorem | public |
| [circulantLegendreToeplitzF2_depth2_wireSize_gt_logSq](../../../RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean#L342) | theorem | public |

### Track59TopologyCnotAndToffoli

| Source | Kind | Visibility |
| --- | --- | --- |
| [Binary](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L13) | abbrev | public |
| [Graph](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L14) | abbrev | public |
| [Adj](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L16) | def | public |
| [Circuit](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L17) | abbrev | public |
| [cnotGraphSize](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L18) | def | public |
| [rowAdd](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L20) | def | public |
| [runCnot](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L23) | def | public |
| [block](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L27) | def | public |
| [pairRank](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L29) | def | public |
| [rank_plus](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L31) | theorem | private |
| [block_step](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L38) | theorem | private |
| [WeightedCutFamily](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L65) | structure | public |
| [cutRankPotential](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L74) | def | public |
| [crossing](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L76) | def | public |
| [load](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L77) | def | public |
| [maxEdgeCongestion](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L79) | def | public |
| [load_le](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L83) | theorem | public |
| [cutRank_step](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L96) | theorem | public |
| [cnotGraph_dualCutRank_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L113) | theorem | public |
| [pairRank_le](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L129) | theorem | public |
| [boundary](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L141) | def | public |
| [cutRankPotential_le_edgeExpansion_ceiling](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L143) | theorem | public |
| [Route](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L164) | inductive | public |
| [route_load](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L169) | theorem | public |
| [pair_sum](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L186) | theorem | private |
| [averageDistance](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L207) | def | public |
| [cutRankPotential_le_averageDistance_ceiling](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L210) | theorem | public |
| [unitCuts](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L233) | def | public |
| [disjointCuts_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L236) | theorem | public |
| [tree_full_block_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L255) | theorem | public |
| [permMatrix](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L262) | def | public |
| [permutation_block_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L264) | theorem | public |
| [tree_cnot_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L276) | theorem | public |
| [Grid](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L298) | abbrev | public |
| [dGridGraph](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L300) | def | public |
| [reverseGrid](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L303) | def | public |
| [slice](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L305) | def | public |
| [grid_pairRank](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L308) | theorem | public |
| [triangle_sum](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L334) | theorem | private |
| [dGrid_rev_cnot_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L348) | theorem | public |
| [Bit](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L375) | abbrev | public |
| [Input](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L376) | abbrev | public |
| [BFun](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L377) | abbrev | public |
| [monomial](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L381) | def | public |
| [vector](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L382) | def | public |
| [anfCoeff](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L383) | def | public |
| [anfDegree](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L384) | def | public |
| [bit_cases](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L387) | theorem | private |
| [mono_value](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L389) | theorem | private |
| [anfCoeff_monomial](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L398) | theorem | public |
| [Poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L432) | inductive | public |
| [Poly.raise](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L439) | theorem | public |
| [Poly.times](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L445) | theorem | public |
| [Poly.bound](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L466) | theorem | public |
| [proj_poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L478) | theorem | public |
| [LogicGate](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L482) | inductive | public |
| [gateEval](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L489) | def | public |
| [runLogic](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L494) | def | public |
| [toffoliCount](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L498) | def | public |
| [xor_poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L503) | theorem | private |
| [logic_poly](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L509) | theorem | public |
| [toffoli_anf_degree_le_succ](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L546) | theorem | public |
| [controlledX_toffoli_lb](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L550) | theorem | public |
| [controlledX](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L567) | def | public |
| [cascade_step](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L571) | theorem | public |
| [cubeEquiv](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L606) | def | public |
| [bijection_anf_degree_lt_N](../../../RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean#L615) | theorem | public |

### Track59

| Source | Kind | Visibility |
| --- | --- | --- |
| [track59_master_capstone](../../../RhoFloor/Frontier/Track59.lean#L11) | theorem | public |

## Build

```text
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track59SlpVsLogAreaF2xF2 RhoFloor.Frontier.Track59Depth2LinearViaWeil RhoFloor.Frontier.Track59TopologyCnotAndToffoli RhoFloor.Frontier.Track59
✔ [6741/6903] Built RhoFloor.Frontier.Track59SlpVsLogAreaF2xF2 (7.1s)
✔ [7681/7686] Built RhoFloor.Frontier.Track59TopologyCnotAndToffoli (3.5s)
✔ [7683/7686] Built RhoFloor.Frontier.Track59Depth2LinearViaWeil (4.2s)
✔ [7685/7686] Built RhoFloor.Frontier.Track59 (683ms)
Build completed successfully (7686 jobs).
[exit 0]
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o /tmp/t59/Track59SlpVsLogAreaF2xF2.olean RhoFloor/Frontier/Track59SlpVsLogAreaF2xF2.lean
[exit 0]
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o /tmp/t59/Track59Depth2LinearViaWeil.olean RhoFloor/Frontier/Track59Depth2LinearViaWeil.lean
[exit 0]
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o /tmp/t59/Track59TopologyCnotAndToffoli.olean RhoFloor/Frontier/Track59TopologyCnotAndToffoli.lean
[exit 0]
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o /tmp/t59/Track59.olean RhoFloor/Frontier/Track59.lean
[exit 0]
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true /tmp/t59/Audit.lean
[stdout in Audit]
[exit 0]
$ systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true /tmp/t59/Alignment.lean
[stdout in Alignment]
[exit 0]
```

## Audit

```text
'RhoFloor.Track59.red_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.F₂' does not depend on any axioms
'RhoFloor.Track59.Letters' does not depend on any axioms
'RhoFloor.Track59.a' does not depend on any axioms
'RhoFloor.Track59.b' does not depend on any axioms
'RhoFloor.Track59.occ' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Positive' does not depend on any axioms
'RhoFloor.Track59.Separated' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.BifixFree' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.brooksCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.brooksCount_defect_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.code' does not depend on any axioms
'RhoFloor.Track59.bifixWord' does not depend on any axioms
'RhoFloor.Track59.bifixWord_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.bifixWord_no_self_overlap' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.spike' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.brooksCount_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.orderedProd' depends on axioms: [propext]
'RhoFloor.Track59.Steps' does not depend on any axioms
'RhoFloor.Track59.Dag' does not depend on any axioms
'RhoFloor.Track59.Dag.shift_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.covered' depends on axioms: [propext]
'RhoFloor.Track59.supportProduct' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.translate' depends on axioms: [propext]
'RhoFloor.Track59.ChainSlp' depends on axioms: [propext]
'RhoFloor.Track59.f2xF2_supportProduct_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.gershgorin_rowDiagDom_rank_full_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.brooks_support_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.trace_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.trace_sharpening' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.brooks_support_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel' does not depend on any axioms
'RhoFloor.Track59.Travel.instOne' depends on axioms: [propext]
'RhoFloor.Track59.Travel.instMul' does not depend on any axioms
'RhoFloor.Track59.Travel.instInv' depends on axioms: [propext]
'RhoFloor.Track59.Travel.pos_mul' does not depend on any axioms
'RhoFloor.Track59.Travel.pos_inv' depends on axioms: [propext]
'RhoFloor.Track59.Travel.pos_one' depends on axioms: [propext]
'RhoFloor.Track59.Travel.fee_mul' does not depend on any axioms
'RhoFloor.Track59.Travel.fee_inv' depends on axioms: [propext]
'RhoFloor.Track59.Travel.fee_one' depends on axioms: [propext]
'RhoFloor.Track59.Travel.instGroup' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Travel.dest' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Travel.conj_fee' depends on axioms: [propext]
'RhoFloor.Track59.F2xF2Gen' does not depend on any axioms
'RhoFloor.Track59.F₄' does not depend on any axioms
'RhoFloor.Track59.Base' does not depend on any axioms
'RhoFloor.Track59.Cochain' does not depend on any axioms
'RhoFloor.Track59.edge' does not depend on any axioms
'RhoFloor.Track59.path' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.dest' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.path_pos' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.square' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.square_dest' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.treeEdge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.treeCut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.treeCut_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.f2xF2_treeCutDeltaCochain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WordDag' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.WordDag.eval' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Definitions' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.expand' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.retract' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.defRel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.retract_map' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.retract_defRel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.ProofDag' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.f2xF2ExtRelators' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Cell' does not depend on any axioms
'RhoFloor.Track59.Cell.loop' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.fill' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.HomFills' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.vanKampenArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.homArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.places' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.targetCells' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.f2xF2TargetWord' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.dest_inl' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.fill_fee' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cell_fee' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.height' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.totalCut' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.totalCut_cell' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.f2xF2TargetWord_area_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.target_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.target_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.chain_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.proof_places' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.f2xF2_homSlp_exp_sep_from_logArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.f2xF2_proofDag_exp_sep_from_logArea' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.f2xF2_homSlp_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.f2xF2_proofDag_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.target_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.signedSupport_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Alphabet' does not depend on any axioms
'RhoFloor.Track59.windows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.both' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.freeRed_subword_card_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.slpDehn_subword_complexity_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.slpDehn_extended_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.binaryBlock' does not depend on any axioms
'RhoFloor.Track59.deBruijn_loop_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.seen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.outgoing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.TrailState' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.preferA_deBruijn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.torusRel' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Tiles' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.sorted' does not depend on any axioms
'RhoFloor.Track59.torusLoop' does not depend on any axioms
'RhoFloor.Track59.deBruijn_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.bit' does not depend on any axioms
'RhoFloor.Track59.binaryMatrix' depends on axioms: [Quot.sound]
'RhoFloor.Track59.hadamardMax' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.supportCube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.hadamard_cramer_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.supportCube_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.residueBit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.legendreHankelF2_sq_eq_one_of_mod_eight_eq_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track59.paley_determinants' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.wireSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.fanOut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.fanIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.heavy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.light' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.charge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.wire_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.piece' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.split_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.depth2_dyadic_bucketing_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.dyadic_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.depth2_wireSize_gt_logSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.legendreHankelF2_depth2_wireSize_gt_logSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.circulantLegendreToeplitzF2_depth2_wireSize_gt_logSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track59.Binary' does not depend on any axioms
'RhoFloor.Track59.Graph' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Adj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Circuit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cnotGraphSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.rowAdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runCnot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.block' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.pairRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cutRankPotential' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.crossing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.load' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.maxEdgeCongestion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.load_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cutRank_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cnotGraph_dualCutRank_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.pairRank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cutRankPotential_le_edgeExpansion_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.route_load' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.averageDistance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cutRankPotential_le_averageDistance_ceiling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Track59.unitCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.disjointCuts_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.tree_full_block_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.permMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.permutation_block_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.tree_cnot_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Grid' does not depend on any axioms
'RhoFloor.Track59.dGridGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.reverseGrid' does not depend on any axioms
'RhoFloor.Track59.slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.grid_pairRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.dGrid_rev_cnot_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Bit' does not depend on any axioms
'RhoFloor.Track59.Input' does not depend on any axioms
'RhoFloor.Track59.BFun' does not depend on any axioms
'RhoFloor.Track59.monomial' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.vector' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.anfCoeff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.anfDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.anfCoeff_monomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.raise' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.times' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.proj_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate' does not depend on any axioms
'RhoFloor.Track59.gateEval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runLogic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.toffoliCount' depends on axioms: [propext]
'RhoFloor.Track59.logic_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.toffoli_anf_degree_le_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.controlledX_toffoli_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.controlledX' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cascade_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cubeEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.bijection_anf_degree_lt_N' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.track59_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.both.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.rec' does not depend on any axioms
'RhoFloor.Track59.torusLoop.eq_1' does not depend on any axioms
'RhoFloor.Track59.Cell.ctorIdx' does not depend on any axioms
'RhoFloor.Track59.Steps.below.base' does not depend on any axioms
'RhoFloor.Track59.Steps.below.casesOn' does not depend on any axioms
'RhoFloor.Track59.Dag.ctorIdx' does not depend on any axioms
'RhoFloor.Track59.gamma.match_1' depends on axioms: [propext]
'RhoFloor.Track59.edge.eq_2' does not depend on any axioms
'RhoFloor.Track59.binaryMatrix.eq_1' depends on axioms: [Quot.sound]
'RhoFloor.Track59.cubeEquiv._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.noConfusionType' does not depend on any axioms
'RhoFloor.Track59.LogicGate.toffoli.injEq' depends on axioms: [propext]
'RhoFloor.Track59.Depth2LinearCircuit.light.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.noConfusion' does not depend on any axioms
'RhoFloor.Track59.runCnot._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.atom' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Cell._sizeOf_1' does not depend on any axioms
'RhoFloor.Track59.code.eq_1' does not depend on any axioms
'RhoFloor.Track59.Poly.below.plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.height.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.maxEdgeCongestion.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.fill.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.permMatrix.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.gateEval.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Cell.atWord' does not depend on any axioms
'RhoFloor.Track59.Dag.casesOn' does not depend on any axioms
'RhoFloor.Track59.runLogic.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.code._sunfold' does not depend on any axioms
'RhoFloor.Track59.crossing.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track59.gamma._sparseCasesOn_1' depends on axioms: [propext]
'RhoFloor.Track59.load.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.out' does not depend on any axioms
'RhoFloor.Track59.TrailState.head' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.cubeEquiv._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Cell.noConfusionType' does not depend on any axioms
'RhoFloor.Track59.Dag._sizeOf_1' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.heavy.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.rec' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.B' does not depend on any axioms
'RhoFloor.Track59.LogicGate.xor.elim' does not depend on any axioms
'RhoFloor.Track59.Dag.mk.inj' does not depend on any axioms
'RhoFloor.Track59.Route.next' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.rowAdd.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.fanOut.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.recOn' does not depend on any axioms
'RhoFloor.Track59.TrailState.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.windows.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.base' does not depend on any axioms
'RhoFloor.Track59.LogicGate.xor.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.charge._proof_1' depends on axioms: [propext]
'RhoFloor.Track59.Poly.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.here' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.rec' does not depend on any axioms
'RhoFloor.Track59.TrailState.flow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.below.next' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.flip.injEq' depends on axioms: [propext]
'RhoFloor.Track59.LogicGate.xor.inj' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.fanIn.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.toffoliCount._sparseCasesOn_1' depends on axioms: [propext]
'RhoFloor.Track59.TrailState.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.proofSize' does not depend on any axioms
'RhoFloor.Track59.LogicGate.xor.injEq' depends on axioms: [propext]
'RhoFloor.Track59.Route.below.here' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn.below.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.slice.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.xor' does not depend on any axioms
'RhoFloor.Track59.controlledX.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Poly.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.instGroup._proof_10' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Steps.below.start' does not depend on any axioms
'RhoFloor.Track59.gateEval.match_1' does not depend on any axioms
'RhoFloor.Track59.WeightedCutFamily.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runCnot._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runLogic.match_1' does not depend on any axioms
'RhoFloor.Track59.block.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Tiles.unit' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.mk._flat_ctor' does not depend on any axioms
'RhoFloor.Track59.expand._unsafe_rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.occ._f' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.occ.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.piece.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.eval.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Tiles.below.weaken' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.m' does not depend on any axioms
'RhoFloor.Track59.cutRankPotential.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Tiles.join' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.toffoliCount.eq_3' depends on axioms: [propext]
'RhoFloor.Track59.Travel.mk.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Travel.pos' does not depend on any axioms
'RhoFloor.Track59.Route.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runLogic.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.toffoli.elim' does not depend on any axioms
'RhoFloor.Track59.pairRank.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.occ._sunfold' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.edge.eq_1' does not depend on any axioms
'RhoFloor.Track59.Tiles.recOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Cell.mk' does not depend on any axioms
'RhoFloor.Track59.gamma._sparseCasesOn_1.else_eq' depends on axioms: [propext]
'RhoFloor.Track59.reverseGrid.eq_1' does not depend on any axioms
'RhoFloor.Track59.Steps.rec' does not depend on any axioms
'RhoFloor.Track59.Tiles.below' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.edge.match_1' does not depend on any axioms
'RhoFloor.Track59.SlpDehn.inv' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.bifixWord.eq_1' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit._sizeOf_1' does not depend on any axioms
'RhoFloor.Track59.Travel.instGroup._proof_3' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.SlpDehn.conj' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Cell.noConfusion' does not depend on any axioms
'RhoFloor.Track59.LogicGate.ctorElim' does not depend on any axioms
'RhoFloor.Track59.sorted.eq_1' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.light.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.casesOn' does not depend on any axioms
'RhoFloor.Track59.Tiles.below.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.LogicGate.flip.inj' does not depend on any axioms
'RhoFloor.Track59.WeightedCutFamily.ctorIdx' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.mk.injEq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.TrailState.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.dest.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Steps.below.flip' does not depend on any axioms
'RhoFloor.Track59.Cell.rec' does not depend on any axioms
'RhoFloor.Track59.runLogic._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.targetCells.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Cell.mk._flat_ctor' does not depend on any axioms
'RhoFloor.Track59.code.match_1' does not depend on any axioms
'RhoFloor.Track59.orderedProd._sunfold' depends on axioms: [propext]
'RhoFloor.Track59.runCnot.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.evalProof' does not depend on any axioms
'RhoFloor.Track59.SlpDehn.start' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.fee' does not depend on any axioms
'RhoFloor.Track59.runLogic._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.degree.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.gamma.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn.below.inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.side' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate._sizeOf_inst' does not depend on any axioms
'RhoFloor.Track59.Travel.instGroup._proof_7' depends on axioms: [propext]
'RhoFloor.Track59.gateEval.eq_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.totalCut.match_1' does not depend on any axioms
'RhoFloor.Track59.Tiles.shift' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.runLogic.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit._sizeOf_inst' does not depend on any axioms
'RhoFloor.Track59.LogicGate.xor.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.retract.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.fanOut.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.wireSize.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.mk.sizeOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel._sizeOf_inst' does not depend on any axioms
'RhoFloor.Track59.LogicGate.ctorIdx' does not depend on any axioms
'RhoFloor.Track59.Poly.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track59.Tiles.brecOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.occ.eq_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.path.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.LogicGate.flip.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.SlpDehn.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.flip.elim' does not depend on any axioms
'RhoFloor.Track59.LogicGate.toffoli.inj' does not depend on any axioms
'RhoFloor.Track59.expand._proof_1' does not depend on any axioms
'RhoFloor.Track59.toffoliCount.match_1' depends on axioms: [propext]
'RhoFloor.Track59.gateEval.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.orderedProd.eq_2' depends on axioms: [propext]
'RhoFloor.Track59.Travel.mk' does not depend on any axioms
'RhoFloor.Track59.TrailState.pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.orderedProd.eq_1' depends on axioms: [propext]
'RhoFloor.Track59.Travel.ext' does not depend on any axioms
'RhoFloor.Track59.code._unsafe_rec' does not depend on any axioms
'RhoFloor.Track59.Tiles.below.square' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track59.LogicGate.casesOn' does not depend on any axioms
'RhoFloor.Track59.Steps.below.plus' does not depend on any axioms
'RhoFloor.Track59.Route.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.seen.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.TrailState.found' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runCnot.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Travel.instGroup._proof_6' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.boundary.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.instGroup._proof_5' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Steps.recOn' does not depend on any axioms
'RhoFloor.Track59.toffoliCount._unsafe_rec' depends on axioms: [propext]
'RhoFloor.Track59.WeightedCutFamily.weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.ctorIdx' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.fanIn.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.brooksCount.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.vector.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.incoming.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.below.atom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.code.eq_2' does not depend on any axioms
'RhoFloor.Track59.coefficient.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runCnot._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.TrailState.headSize' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.residueBit._proof_1' depends on axioms: [propext]
'RhoFloor.Track59.Tiles.rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Steps.below.rec' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.mk.inj' does not depend on any axioms
'RhoFloor.Track59.dest.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.ctorIdx' does not depend on any axioms
'RhoFloor.Track59.Travel.rec' does not depend on any axioms
'RhoFloor.Track59.SlpDehn.below.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Positive.eq_1' does not depend on any axioms
'RhoFloor.Track59.runLogic._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.expand._proof_3' does not depend on any axioms
'RhoFloor.Track59.Dag.mk.noConfusion' does not depend on any axioms
'RhoFloor.Track59.treeEdge.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.averageDistance.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.plus' does not depend on any axioms
'RhoFloor.Track59.Cell.j' does not depend on any axioms
'RhoFloor.Track59.Dag.noConfusionType' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Cell.casesOn' does not depend on any axioms
'RhoFloor.Track59.gamma._sparseCasesOn_2' depends on axioms: [propext]
'RhoFloor.Track59.TrailState.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.pairRank.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.charge.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.shift' does not depend on any axioms
'RhoFloor.Track59.Poly.plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.toffoliCount._sparseCasesOn_1.else_eq' depends on axioms: [propext]
'RhoFloor.Track59.orderedProd._unsafe_rec' depends on axioms: [propext]
'RhoFloor.Track59.Depth2LinearCircuit.A' does not depend on any axioms
'RhoFloor.Track59.Poly.brecOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Tiles.weaken' does not depend on any axioms
'RhoFloor.Track59.occ._unsafe_rec' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.bit.eq_1' does not depend on any axioms
'RhoFloor.Track59.cubeEquiv.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.below' does not depend on any axioms
'RhoFloor.Track59.WeightedCutFamily._sizeOf_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.start' does not depend on any axioms
'RhoFloor.Track59.expand.eq_def' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.degree.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.casesOn' does not depend on any axioms
'RhoFloor.Track59.Dag._sizeOf_inst' does not depend on any axioms
'RhoFloor.Track59.Travel.mk._flat_ctor' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.gateEval.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.mk.inj' does not depend on any axioms
'RhoFloor.Track59.spike.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.SlpDehn.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.toffoliCount.eq_def' depends on axioms: [propext]
'RhoFloor.Track59.Travel.instGroup._proof_9' depends on axioms: [propext]
'RhoFloor.Track59.LogicGate._sizeOf_1' does not depend on any axioms
'RhoFloor.Track59.Tiles.below.shift' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.index' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.expand._proof_4' does not depend on any axioms
'RhoFloor.Track59.Cell.mk.injEq' depends on axioms: [propext]
'RhoFloor.Track59.Cell.mk.inj' does not depend on any axioms
'RhoFloor.Track59.Travel.noConfusionType' does not depend on any axioms
'RhoFloor.Track59.residueBit.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.Dag.mk._flat_ctor' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.mk.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Poly.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.TrailState.size' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.occ.match_1' does not depend on any axioms
'RhoFloor.Track59.LogicGate.flip' does not depend on any axioms
'RhoFloor.Track59.residueBit.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel._sizeOf_1' does not depend on any axioms
'RhoFloor.Track59.toffoliCount._sunfold' depends on axioms: [propext]
'RhoFloor.Track59.SlpDehn.mul' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.SlpDehn.below.mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Cell.mk.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.runCnot.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.instGroup._proof_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Travel.instGroup._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Cell.i' does not depend on any axioms
'RhoFloor.Track59.Travel.instGroup._proof_8' depends on axioms: [propext]
'RhoFloor.Track59.expand.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.monomial.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.totalCut.eq_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.TrailState.mk._flat_ctor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Poly.below.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Cell.positive' does not depend on any axioms
'RhoFloor.Track59.totalCut.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.anfCoeff.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.mk' does not depend on any axioms
'RhoFloor.Track59.Cell.recOn' does not depend on any axioms
'RhoFloor.Track59.Poly.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Steps.below.shift' does not depend on any axioms
'RhoFloor.Track59.Poly.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.noConfusionType' does not depend on any axioms
'RhoFloor.Track59.SlpDehn.leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Tiles.below.unit' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Steps.flip' does not depend on any axioms
'RhoFloor.Track59.Depth2LinearCircuit.mk' does not depend on any axioms
'RhoFloor.Track59.TrailState.prefer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.heavy.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.outgoing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.TrailState.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.D' does not depend on any axioms
'RhoFloor.Track59.LogicGate.flip.noConfusion' does not depend on any axioms
'RhoFloor.Track59.Tiles.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.wireSize.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.gamma.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.below.rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.instGroup._proof_4' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.gamma._sparseCasesOn_2.else_eq' depends on axioms: [propext]
'RhoFloor.Track59.Travel.dest._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.SlpDehn.below.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn.below.conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.runCnot.match_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.f2xF2TargetWord.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.expand._proof_2' depends on axioms: [propext]
'RhoFloor.Track59.toffoliCount._f' depends on axioms: [propext]
'RhoFloor.Track59.LogicGate.toffoli' does not depend on any axioms
'RhoFloor.Track59.Travel.recOn' does not depend on any axioms
'RhoFloor.Track59.LogicGate.ctorElimType' does not depend on any axioms
'RhoFloor.Track59.Travel.ext_iff' does not depend on any axioms
'RhoFloor.Track59.LogicGate.ctorIdx._impl' does not depend on any axioms
'RhoFloor.Track59.toffoliCount.eq_2' depends on axioms: [propext]
'RhoFloor.Track59.Cell._sizeOf_inst' does not depend on any axioms
'RhoFloor.Track59.Steps.brecOn' does not depend on any axioms
'RhoFloor.Track59.crossing.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.LogicGate.toffoli.noConfusion' does not depend on any axioms
'RhoFloor.Track59.toffoliCount.eq_1' depends on axioms: [propext]
'RhoFloor.Track59.Depth2LinearCircuit.recOn' does not depend on any axioms
'RhoFloor.Track59.WeightedCutFamily.noConfusionType' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.maxEdgeCongestion.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.rowAdd.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Depth2LinearCircuit.casesOn' does not depend on any axioms
'RhoFloor.Track59.Tiles.below.casesOn' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.SlpDehn.recOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.mk.noConfusion' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Dag.pool' does not depend on any axioms
'RhoFloor.Track59.Tiles.below.join' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily._sizeOf_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.SlpDehn.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Travel.dest._proof_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.orderedProd._f' depends on axioms: [propext]
'RhoFloor.Track59.LogicGate.recOn' does not depend on any axioms
'RhoFloor.Track59.Dag.run' does not depend on any axioms
'RhoFloor.Track59.Dag.shifts' does not depend on any axioms
'RhoFloor.Track59.WeightedCutFamily.mk.inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Route.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.WeightedCutFamily.casesOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.square.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.code._f' does not depend on any axioms
'RhoFloor.Track59.LogicGate.toffoli.sizeOf_spec' does not depend on any axioms
'RhoFloor.Track59.binaryBlock.eq_1' does not depend on any axioms
'RhoFloor.Track59.TrailState.mk' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.load.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Track59.Tiles.square' depends on axioms: [propext, Quot.sound]
'RhoFloor.Track59.orderedProd.match_1' does not depend on any axioms
'RhoFloor.Track59.Cell.mk.noConfusion' does not depend on any axioms
```

## Alignment

```text
isDefEq checked all 82 theorem types in order.
```

## Verifier

```text
Windows   14641 products, sharp increment 4, orders 5..14, length 32794
Cube      64 signed programs, H(1..3) = 1,1,2, strict-gap control, five collapses
Product   16 codes, 8 sign cases, 1800 pairs, translated squares, rank tests through n=200
Depth 2   Paley and controls, 80 actual factorizations, integer guards B=128..4096
Cuts      4 grids, 160 weighted gate steps, tree 68, GP(8,3) expansion 3/4, K16 cap 30
Logic     75 circuits, 5 tight chains, 4 commutators, reversible and unbalanced controls
Record    7 hashes, 246 anchors, 203 public declarations, 561 dependency results, 82 conjuncts
Track 59 checks passed.
```
