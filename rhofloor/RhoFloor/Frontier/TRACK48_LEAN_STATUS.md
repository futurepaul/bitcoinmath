# Track 48 Lean status

The five new Lean 4.36.0 modules build successfully. All five direct warning-as-error runs returned zero with no diagnostics. The umbrella contains 36 closed theorem statements, including the counterexample and both rim walls. Independent Lean comparison of each conjunct with its component type succeeded.

The direct imports are Track 44 and the new Track 48 modules. The original checkout was `d14714d481508d9076d8f319bb08a77769ae020b`. No pre-existing Lean source or Stage 1 file changed. See the [brief](../../sketches/frontier_tracks/track48_neon_deg8_partrank_and_variety_mm/BRIEF.md) for corrections and the [proof draft](../../sketches/frontier_tracks/track48_neon_deg8_partrank_and_variety_mm/PROOF_DRAFT.md) for the arguments.

## Inventory

Source counts use one entry for each explicitly named declaration. The public columns count definitions, abbreviations, lemmas and theorems. The last two columns include private helpers.

| Module | Lines | Def | Abbrev | Lemma | Theorem | Public | Private | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Track48PartRankUniversal.lean | 918 | 7 | 0 | 2 | 14 | 23 | 26 | 49 |
| Track48SquareFreeQIdeal.lean | 455 | 5 | 0 | 3 | 4 | 12 | 10 | 22 |
| Track48UnstructuredDeg8MM.lean | 1655 | 16 | 0 | 7 | 5 | 28 | 88 | 116 |
| Track48VarietyMM.lean | 858 | 8 | 2 | 10 | 13 | 33 | 24 | 57 |
| Track48.lean | 258 | 0 | 0 | 0 | 1 | 1 | 0 | 1 |
| Total | 4144 | 36 | 2 | 22 | 37 | 97 | 148 | 245 |

## Reproduction

Run from the `rhofloor` directory with the project cache present. The resource wrapper applies both to the umbrella build and to each direct module check.

```bash
set -eu
run_track48_lean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 \
    taskset -c 6 env LEAN_NUM_THREADS=1 "$@"
}
run_track48_lean lake build RhoFloor.Frontier.Track48
for source in RhoFloor/Frontier/Track48*.lean; do
  run_track48_lean lake env lean -DwarningAsError=true "$source"
done
script=sketches/frontier_tracks/track48_neon_deg8_partrank_and_variety_mm/verify_track48.py
taskset -c 6 python3 -W error -B "$script"
taskset -c 6 python3 -W error -B "$script" --lean
git diff --check d14714d..HEAD
```

The default verifier checks Stage 1 hashes, source hygiene, declaration counts, all public-index anchors, the capstone source, the dependency inventory and finite mathematical tests. It compares its own output to the recorded transcript. The optional live mode uses the same resource wrapper on a temporary file importing the umbrella. It checks definitional equality on all 36 conjunction factors using fresh universe levels. It enumerates every constant with the Track 48 namespace prefix, then runs `#print axioms` on each name in lexicographic order and compares the output byte for byte.

There are 97 public source declarations and 40 additional Lean-generated names such as equations, auxiliary proofs and recursion machinery. The transcript includes both groups. The generated name for the internal recursion code of `curryIter` comes from Lean. All 137 dependency sets are subsets of `[propext, Classical.choice, Quot.sound]`. The scope launcher writes its transient unit ID to standard error. The blocks below contain verbatim standard output.

## Public declaration index

### Track48PartRankUniversal

- [`curryIter`](Track48PartRankUniversal.lean#L34) · def
- [`curryIter_wedge_all_products`](Track48PartRankUniversal.lean#L50) · theorem
- [`leibniz_partRank_lt`](Track48PartRankUniversal.lean#L82) · theorem
- [`leibniz_partRank_eq`](Track48PartRankUniversal.lean#L108) · theorem
- [`universal_mixed_bidegree_partRank_decoupling`](Track48PartRankUniversal.lean#L126) · theorem
- [`all_s_p_k_lower_deg_partRank_rigidity`](Track48PartRankUniversal.lean#L161) · theorem
- [`single_form_all_k_partRank_rigidity`](Track48PartRankUniversal.lean#L171) · theorem
- [`single_form_kernel_dim`](Track48PartRankUniversal.lean#L188) · theorem
- [`cubic_slice_eq_part`](Track48PartRankUniversal.lean#L213) · lemma
- [`single_cubic_sliceRank_rigidity_7`](Track48PartRankUniversal.lean#L224) · theorem
- [`partRankKoszulBound`](Track48PartRankUniversal.lean#L228) · def
- [`multiWedgeAlt`](Track48PartRankUniversal.lean#L230) · def
- [`defect_bound`](Track48PartRankUniversal.lean#L265) · lemma
- [`universal_all_s_k_partRank_koszul_rigidity`](Track48PartRankUniversal.lean#L429) · theorem
- [`ReadsOnly`](Track48PartRankUniversal.lean#L568) · def
- [`TensorSplit`](Track48PartRankUniversal.lean#L571) · def
- [`diagonalTensor`](Track48PartRankUniversal.lean#L584) · def
- [`naslund_diag_tensor_partRank`](Track48PartRankUniversal.lean#L607) · theorem
- [`diagonal_partRank_bound`](Track48PartRankUniversal.lean#L708) · theorem
- [`simplexBlade`](Track48PartRankUniversal.lean#L725) · def
- [`nonvacuity_all_s_k_partRank`](Track48PartRankUniversal.lean#L752) · theorem
- [`gammaTwo_partRank_le_half_m`](Track48PartRankUniversal.lean#L846) · theorem
- [`pointwise_vanishing_span_counterexample_gr24`](Track48PartRankUniversal.lean#L883) · theorem

### Track48SquareFreeQIdeal

- [`RegularQ`](Track48SquareFreeQIdeal.lean#L25) · def
- [`RegularQ.weaken`](Track48SquareFreeQIdeal.lean#L28) · lemma
- [`RegularQ.subfamily`](Track48SquareFreeQIdeal.lean#L31) · lemma
- [`quadSymbol`](Track48SquareFreeQIdeal.lean#L50) · def
- [`InQIdeal`](Track48SquareFreeQIdeal.lean#L54) · def
- [`universal_squarefree_Q_ideal`](Track48SquareFreeQIdeal.lean#L117) · theorem
- [`squarefree_Q_ideal_pullback`](Track48SquareFreeQIdeal.lean#L176) · theorem
- [`tripleSpace`](Track48SquareFreeQIdeal.lean#L217) · def
- [`deg6_triple_quad_4r_cut_bound`](Track48SquareFreeQIdeal.lean#L302) · theorem
- [`RegularQ.restrict`](Track48SquareFreeQIdeal.lean#L344) · lemma
- [`wallQuartics`](Track48SquareFreeQIdeal.lean#L360) · def
- [`rim_wall_48A_abstract_deg4_non_collapsible`](Track48SquareFreeQIdeal.lean#L401) · theorem

### Track48UnstructuredDeg8MM

- [`onSpace`](Track48UnstructuredDeg8MM.lean#L29) · def
- [`prodSum`](Track48UnstructuredDeg8MM.lean#L32) · def
- [`pair48`](Track48UnstructuredDeg8MM.lean#L67) · def
- [`sum48`](Track48UnstructuredDeg8MM.lean#L69) · def
- [`qForm`](Track48UnstructuredDeg8MM.lean#L72) · def
- [`degPair48`](Track48UnstructuredDeg8MM.lean#L76) · lemma
- [`res48`](Track48UnstructuredDeg8MM.lean#L324) · def
- [`PairRep`](Track48UnstructuredDeg8MM.lean#L326) · def
- [`PairRep.mono`](Track48UnstructuredDeg8MM.lean#L332) · lemma
- [`PairRep.add`](Track48UnstructuredDeg8MM.lean#L338) · lemma
- [`HighPool`](Track48UnstructuredDeg8MM.lean#L360) · def
- [`HighPool.mono`](Track48UnstructuredDeg8MM.lean#L363) · lemma
- [`PairRep.drop`](Track48UnstructuredDeg8MM.lean#L395) · lemma
- [`PairRep.vanish`](Track48UnstructuredDeg8MM.lean#L400) · lemma
- [`cascadeCost`](Track48UnstructuredDeg8MM.lean#L783) · def
- [`deg8_relation4_cascade_step`](Track48UnstructuredDeg8MM.lean#L787) · theorem
- [`enum48`](Track48UnstructuredDeg8MM.lean#L837) · def
- [`pool`](Track48UnstructuredDeg8MM.lean#L840) · def
- [`PoolRep`](Track48UnstructuredDeg8MM.lean#L843) · def
- [`poolRep_mono`](Track48UnstructuredDeg8MM.lean#L861) · lemma
- [`poolPotential`](Track48UnstructuredDeg8MM.lean#L1023) · def
- [`chronological_quad_pool_peeling`](Track48UnstructuredDeg8MM.lean#L1026) · theorem
- [`deg8PoolRankThreshold`](Track48UnstructuredDeg8MM.lean#L1051) · def
- [`unstructuredDeg8CutBudget`](Track48UnstructuredDeg8MM.lean#L1053) · def
- [`IsDeg3OrArbitraryQuarticQuarticProgram`](Track48UnstructuredDeg8MM.lean#L1173) · def
- [`unstructured_deg8_quartic_quartic_collapse_to_deg3`](Track48UnstructuredDeg8MM.lean#L1473) · theorem
- [`track48_unstructured_deg8_mm`](Track48UnstructuredDeg8MM.lean#L1586) · theorem
- [`track48_unstructured_deg8_matsq_quarter_nsq`](Track48UnstructuredDeg8MM.lean#L1620) · theorem

### Track48VarietyMM

- [`reed_muller_min_weight`](Track48VarietyMM.lean#L25) · theorem
- [`deg_prod48`](Track48VarietyMM.lean#L71) · lemma
- [`zeroMask`](Track48VarietyMM.lean#L84) · def
- [`mask_deg`](Track48VarietyMM.lean#L87) · lemma
- [`mask_ne`](Track48VarietyMM.lean#L93) · lemma
- [`warning_f2_variety_card`](Track48VarietyMM.lean#L97) · theorem
- [`DegreeFloor`](Track48VarietyMM.lean#L104) · def
- [`ExactDegree`](Track48VarietyMM.lean#L107) · def
- [`subspace_floor`](Track48VarietyMM.lean#L110) · lemma
- [`fibre_degree`](Track48VarietyMM.lean#L152) · lemma
- [`Mat48`](Track48VarietyMM.lean#L182) · abbrev
- [`detSet`](Track48VarietyMM.lean#L184) · def
- [`determinantal_min_deg_sq_floor`](Track48VarietyMM.lean#L213) · theorem
- [`determinantal_upper`](Track48VarietyMM.lean#L265) · theorem
- [`determinantal_min_deg_k0`](Track48VarietyMM.lean#L285) · theorem
- [`determinantal_min_deg_k1`](Track48VarietyMM.lean#L315) · theorem
- [`determinantal_min_deg_km1`](Track48VarietyMM.lean#L515) · theorem
- [`determinantal_min_deg_rect_lift`](Track48VarietyMM.lean#L541) · theorem
- [`MMInput`](Track48VarietyMM.lean#L580) · abbrev
- [`output48`](Track48VarietyMM.lean#L582) · def
- [`outputSpan`](Track48VarietyMM.lean#L585) · def
- [`outputDim`](Track48VarietyMM.lean#L589) · def
- [`output48_pack`](Track48VarietyMM.lean#L591) · lemma
- [`mm_support_floor`](Track48VarietyMM.lean#L668) · theorem
- [`square_floor_le3`](Track48VarietyMM.lean#L695) · lemma
- [`mm_support_floor_sharp_le3`](Track48VarietyMM.lean#L704) · lemma
- [`variety_cut_mm_output_non_erasure_unconditional`](Track48VarietyMM.lean#L710) · theorem
- [`variety_cut_mm_output_non_erasure_sharp_le3`](Track48VarietyMM.lean#L719) · theorem
- [`firstZero`](Track48VarietyMM.lean#L744) · def
- [`firstZero_output`](Track48VarietyMM.lean#L747) · lemma
- [`firstZero_dim`](Track48VarietyMM.lean#L755) · lemma
- [`rim_wall_48B_or_packing_quadratic_sharpness`](Track48VarietyMM.lean#L814) · theorem
- [`mm_zero_min_deg_le3`](Track48VarietyMM.lean#L838) · theorem

### Track48

- [`track48_master_capstone`](Track48.lean#L31) · theorem

## Lean dependency transcript

```text
'RhoFloor.Frontier.Track48.DegreeFloor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.DegreeFloor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.ExactDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.HighPool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.HighPool._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.HighPool.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.InQIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.IsDeg3OrArbitraryQuarticQuarticProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.IsDeg3OrArbitraryQuarticQuarticProgram._proof_2' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track48.IsDeg3OrArbitraryQuarticQuarticProgram._proof_4' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track48.MMInput' does not depend on any axioms
'RhoFloor.Frontier.Track48.Mat48' does not depend on any axioms
'RhoFloor.Frontier.Track48.PairRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.PairRep.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.PairRep.drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.PairRep.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.PairRep.vanish' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.PoolRep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.ReadsOnly' does not depend on any axioms
'RhoFloor.Frontier.Track48.RegularQ' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ._proof_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ.subfamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.RegularQ.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.TensorSplit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.all_s_p_k_lower_deg_partRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.cascadeCost' does not depend on any axioms
'RhoFloor.Frontier.Track48.chronological_quad_pool_peeling' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.cubic_slice_eq_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._f' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._proof_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._proof_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._proof_6' depends on axioms: [propext]
'RhoFloor.Frontier.Track48.curryIter._sunfold' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter.eq_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.curryIter.match_1' does not depend on any axioms
'RhoFloor.Frontier.Track48.curryIter_wedge_all_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.defect_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.deg6_triple_quad_4r_cut_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.deg8PoolRankThreshold' depends on axioms: [propext]
'RhoFloor.Frontier.Track48.deg8_relation4_cascade_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.degPair48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.deg_prod48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.detSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.determinantal_min_deg_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.determinantal_min_deg_k1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.determinantal_min_deg_km1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.determinantal_min_deg_rect_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.determinantal_min_deg_sq_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.determinantal_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.diagonalTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.diagonalTensor.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.diagonal_partRank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.enum48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.enum48._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.fibre_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.firstZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.firstZero_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.firstZero_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.gammaTwo_partRank_le_half_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.leibniz_partRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.leibniz_partRank_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.mask_deg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.mask_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.mm_support_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.mm_support_floor_sharp_le3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.mm_zero_min_deg_le3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.multiWedgeAlt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.multiWedgeAlt._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.multiWedgeAlt._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.naslund_diag_tensor_partRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.nonvacuity_all_s_k_partRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.onSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.output48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.output48._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.output48.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.output48_pack' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.outputDim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.outputDim._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.outputSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.pair48' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track48.pair48.eq_1' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track48.partRankKoszulBound' depends on axioms: [propext]
'RhoFloor.Frontier.Track48.pointwise_vanishing_span_counterexample_gr24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.pool' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.pool.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.poolPotential' does not depend on any axioms
'RhoFloor.Frontier.Track48.poolPotential.eq_1' does not depend on any axioms
'RhoFloor.Frontier.Track48.poolRep_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.prodSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.prodSum.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.qForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.qForm.congr_simp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.qForm.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.quadSymbol' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.quadSymbol.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.reed_muller_min_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.res48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.res48.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.rim_wall_48A_abstract_deg4_non_collapsible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.rim_wall_48B_or_packing_quadratic_sharpness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.simplexBlade' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.simplexBlade._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.simplexBlade._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.single_cubic_sliceRank_rigidity_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.single_form_all_k_partRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.single_form_kernel_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.square_floor_le3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.squarefree_Q_ideal_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.subspace_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.sum48' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.sum48.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.track48_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.track48_unstructured_deg8_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.track48_unstructured_deg8_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.tripleSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.universal_all_s_k_partRank_koszul_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.universal_mixed_bidegree_partRank_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.universal_squarefree_Q_ideal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.unstructuredDeg8CutBudget' depends on axioms: [propext]
'RhoFloor.Frontier.Track48.unstructured_deg8_quartic_quartic_collapse_to_deg3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.variety_cut_mm_output_non_erasure_sharp_le3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.variety_cut_mm_output_non_erasure_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track48.wallQuartics' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.wallQuartics._proof_1' depends on axioms: [propext]
'RhoFloor.Frontier.Track48.warning_f2_variety_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.zeroMask' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track48.zeroMask.eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Independent verifier transcript

```text
Provenance 3/3. Hygiene passed for 5 modules, 4144 lines and 245 source declarations.
All 97 public anchors and 36 capstone statements and proof terms matched.
Dependency transcript passed for 137 names including 40 generated constants.
80 Leibniz expansions passed. A regular 28-dimensional pencil has kernel dimensions 0 and 3 at degrees 1 and 2.
Square-free pair kernels have dimensions 0, 0, 8 for p = 0, 1, 2. The tested disjoint pullback has dimension 2.
Divided-power decompositions passed through m = 12. All 35 planes confirm the pointwise counterexample.
Order-three diagonal needs at least three terms. All nonzero simplex combinations through s = 6 have active unit labels.
40 triple contractions passed ideal membership after 6 + 4r cuts, including 29 nonzero mixtures.
Quartic wall, exact Boolean lifts, 2048 pivot identities and chronological substitutions passed.
Size-dependent potential and uniform product correction passed for t = 0 through 256.
All 65535 nonzero four-variable functions passed minimum weight. 256 nonlinear cuts passed Warning and output bounds.
Determinantal RM checks passed for 6 shapes/ranks. At 4x4 rank <= 2, degree 7/8 nullities are 0/70 and indicator span has dimension 69.
AB = 0 has minimum degrees 1, 4, 9 for n = 1, 2, 3. All 9 row-erasure cuts have exact output dimension.
Track 48 verification passed.
```
