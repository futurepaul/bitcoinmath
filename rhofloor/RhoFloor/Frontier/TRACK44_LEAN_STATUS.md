# Track 44 Lean status

**Stage 2 passed.** Lean 4.36.0 checked the five modules individually with warnings as errors. Each command returned 0 and produced no diagnostics. The umbrella build completed successfully (6403 jobs). There are 3,625 source lines, 98 public declarations (43 theorems, 37 lemmas, 18 definitions) and 81 private helpers. Every file is below 4,500 lines.

[Brief and capstone index](../../sketches/frontier_tracks/track44_neon_purification_and_unbounded_mm/BRIEF.md) · [Mathematical proof](../../sketches/frontier_tracks/track44_neon_purification_and_unbounded_mm/PROOF_DRAFT.md) · [Independent verifier](../../sketches/frontier_tracks/track44_neon_purification_and_unbounded_mm/verify_track44.py)

## Scope for review

* The umbrella conjoins all 42 public component theorems in source order. The cubic family threshold is `6s(s+1)+1`. The circuit hypothesis bounds the number of exceptional gates and requires two earlier-wire operands of degree at most three per exceptional gate. The cost is `18t³+t²` plus the original degree-two quotient dimension in the tensor extraction.
* **Stage 1 correction at k = 2.** At s = 1 the proposed threshold is 5. A nonzero symplectic form of rank 10 has partition rank exactly 5 and annihilates itself. The quadratic-multiplier injectivity theorems require **k ≥ 3**. They give both `3s+1` and the proposed `ks(s+1)/2+k+1` sufficient bounds.
* **WL2A.1 is proved** as stated in the Stage 1 wish list, with constant 14 and only the first cubic required to be nonzero. The proof expands three contractions. For one quartic of partition rank at least 15 the degree-four kernel consists of zero and that quartic. The general partition-rank program and the unrestricted-depth matrix multiplication problem remain open. The three Stage 1 files retain their original statements as provenance.

## Module totals and dependencies

| File | Lines | Theorems | Lemmas | Definitions | Public |
|---|---:|---:|---:|---:|---:|
| `Track44SliceRankCore.lean` | 893 | 12 | 21 | 7 | 40 |
| `Track44MultiFormSliceRank.lean` | 727 | 10 | 6 | 4 | 20 |
| `Track44UnstructuredDeg6MM.lean` | 930 | 7 | 0 | 2 | 9 |
| `Track44QuarticPartitionRank.lean` | 745 | 13 | 10 | 5 | 28 |
| `Track44.lean` | 330 | 1 | 0 | 0 | 1 |

The umbrella imports `Track44UnstructuredDeg6MM` and `Track44QuarticPartitionRank`. The circuit module imports `Track44MultiFormSliceRank`. The multi-form and quartic modules each import `Track44SliceRankCore`, whose two imports are `RhoFloor.Frontier.Track42` and `Mathlib.LinearAlgebra.Alternating.Curry`.

The complete earlier project closure comprises `Track23`, `Track30`, `Track35`, `Track36`, `Track39`, `Track42`, `Track42SingleForm`, `Track42MultiForm` and `Track42Deg6MM`, all under `RhoFloor.Frontier`. All other import edges leaving these project modules enter Mathlib. There are no Era-2 shards. The verifier walks this graph, scans the raw Lean text including comments for the full forbidden list, checks local URL hygiene across all three source formats, and compares the line counts, anchors, proof order and archived axiom reports with the source inventory.

## Reproduction from the rhofloor directory

The resource wrapper applies to each build, elaboration and audit invocation. The audit input is generated outside the checkout. The Python check does not run the compiler.

```bash
set -eu
bounded_lean() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 "$@"
}
suite=sketches/frontier_tracks/track44_neon_purification_and_unbounded_mm/verify_track44.py
bounded_lean lake build RhoFloor.Frontier.Track44
for src in RhoFloor/Frontier/Track44{SliceRankCore,MultiFormSliceRank,UnstructuredDeg6MM,QuarticPartitionRank,}.lean
do
  bounded_lean lake env lean -DwarningAsError=true "$src"
done
audit=$(mktemp -d)
taskset -c 4 python3 -W error -B "$suite" --emit-audit > "$audit/Audit.lean"
bounded_lean lake env lean -DwarningAsError=true "$audit/Audit.lean"
taskset -c 4 python3 -W error -B "$suite"
```

## Public declarations

The line number identifies the declaration keyword. All names are relative to `RhoFloor.Frontier.Track44`.

### [Track44SliceRankCore.lean](Track44SliceRankCore.lean)

| Kind | Name | Source |
|---|---|---|
| `def` | `HasSliceRankLe` | [L24](Track44SliceRankCore.lean#L24) |
| `def` | `HasKillCodimLe` | [L28](Track44SliceRankCore.lean#L28) |
| `def` | `minKillCodim` | [L31](Track44SliceRankCore.lean#L31) |
| `def` | `sliceRank` | [L34](Track44SliceRankCore.lean#L34) |
| `lemma` | `cut_basis` | [L36](Track44SliceRankCore.lean#L36) |
| `theorem` | `hasSliceRankLe_iff_hasKillCodimLe` | [L62](Track44SliceRankCore.lean#L62) |
| `theorem` | `sliceRank_eq_minKillCodim` | [L79](Track44SliceRankCore.lean#L79) |
| `lemma` | `zero_cut` | [L84](Track44SliceRankCore.lean#L84) |
| `theorem` | `sliceRank_spec` | [L91](Track44SliceRankCore.lean#L91) |
| `lemma` | `sliceRank_le` | [L97](Track44SliceRankCore.lean#L97) |
| `lemma` | `sliceRank_zero` | [L101](Track44SliceRankCore.lean#L101) |
| `lemma` | `codim_inf` | [L104](Track44SliceRankCore.lean#L104) |
| `lemma` | `vanish_mono` | [L111](Track44SliceRankCore.lean#L111) |
| `lemma` | `sliceRank_add` | [L116](Track44SliceRankCore.lean#L116) |
| `lemma` | `sliceRank_smul` | [L125](Track44SliceRankCore.lean#L125) |
| `theorem` | `sliceRank_le_codim_add_restrict` | [L130](Track44SliceRankCore.lean#L130) |
| `lemma` | `sliceRank_pull` | [L144](Track44SliceRankCore.lean#L144) |
| `theorem` | `sliceRank_le_codim_radical` | [L160](Track44SliceRankCore.lean#L160) |
| `lemma` | `wedge_deriv` | [L194](Track44SliceRankCore.lean#L194) |
| `lemma` | `wedge_const` | [L212](Track44SliceRankCore.lean#L212) |
| `lemma` | `form2_ext` | [L224](Track44SliceRankCore.lean#L224) |
| `lemma` | `form3_ext` | [L229](Track44SliceRankCore.lean#L229) |
| `lemma` | `cut23_eval` | [L242](Track44SliceRankCore.lean#L242) |
| `def` | `pairCuts` | [L272](Track44SliceRankCore.lean#L272) |
| `def` | `tripleCuts` | [L276](Track44SliceRankCore.lean#L276) |
| `lemma` | `cut33_eval` | [L279](Track44SliceRankCore.lean#L279) |
| `lemma` | `common_cuts` | [L293](Track44SliceRankCore.lean#L293) |
| `lemma` | `pair_cut_bound` | [L301](Track44SliceRankCore.lean#L301) |
| `theorem` | `single_quad_wedge_cubic_sliceRank_rigidity_4` | [L315](Track44SliceRankCore.lean#L315) |
| `theorem` | `multiform_lin_wedge_cubic_sliceRank_rigidity` | [L328](Track44SliceRankCore.lean#L328) |
| `lemma` | `schur_rank` | [L356](Track44SliceRankCore.lean#L356) |
| `theorem` | `schur_complement_halving` | [L409](Track44SliceRankCore.lean#L409) |
| `theorem` | `contraction_density` | [L462](Track44SliceRankCore.lean#L462) |
| `lemma` | `uniform_alternative` | [L547](Track44SliceRankCore.lean#L547) |
| `lemma` | `orthogonal_collinear` | [L562](Track44SliceRankCore.lean#L562) |
| `def` | `Isotropic` | [L573](Track44SliceRankCore.lean#L573) |
| `theorem` | `max_isotropic_vanish_collinear` | [L576](Track44SliceRankCore.lean#L576) |
| `lemma` | `alt3_swap` | [L600](Track44SliceRankCore.lean#L600) |
| `theorem` | `alt3_fin6_sliceRank_le_2` | [L655](Track44SliceRankCore.lean#L655) |
| `theorem` | `sharp_quad_wedge_cubic_witness_7` | [L851](Track44SliceRankCore.lean#L851) |

### [Track44MultiFormSliceRank.lean](Track44MultiFormSliceRank.lean)

| Kind | Name | Source |
|---|---|---|
| `def` | `sliceRankQuadBound` | [L22](Track44MultiFormSliceRank.lean#L22) |
| `def` | `sliceRankCubicBound` | [L23](Track44MultiFormSliceRank.lean#L23) |
| `theorem` | `quad_wedge_cubic_linear_bound` | [L26](Track44MultiFormSliceRank.lean#L26) |
| `theorem` | `multiform_quad_wedge_cubic_sliceRank_rigidity` | [L38](Track44MultiFormSliceRank.lean#L38) |
| `def` | `jointSliceRank` | [L50](Track44MultiFormSliceRank.lean#L50) |
| `theorem` | `multiform_wedge33_kill_bound` | [L96](Track44MultiFormSliceRank.lean#L96) |
| `def` | `combine` | [L150](Track44MultiFormSliceRank.lean#L150) |
| `lemma` | `combine_apply` | [L157](Track44MultiFormSliceRank.lean#L157) |
| `lemma` | `triple_cut_bound` | [L162](Track44MultiFormSliceRank.lean#L162) |
| `lemma` | `sr_sum` | [L181](Track44MultiFormSliceRank.lean#L181) |
| `lemma` | `sr_independent` | [L222](Track44MultiFormSliceRank.lean#L222) |
| `theorem` | `cubic_relation` | [L273](Track44MultiFormSliceRank.lean#L273) |
| `theorem` | `cubic_rigidity_quadratic_threshold` | [L360](Track44MultiFormSliceRank.lean#L360) |
| `lemma` | `cubic_threshold_le` | [L450](Track44MultiFormSliceRank.lean#L450) |
| `theorem` | `multiform_cubic_wedge_cubic_sliceRank_rigidity` | [L457](Track44MultiFormSliceRank.lean#L457) |
| `lemma` | `sliceRank_ge_of_contractions` | [L468](Track44MultiFormSliceRank.lean#L468) |
| `theorem` | `galois_det3_and_rimWall42A_sliceRank_witness` | [L483](Track44MultiFormSliceRank.lean#L483) |
| `theorem` | `radical_extension` | [L497](Track44MultiFormSliceRank.lean#L497) |
| `theorem` | `galois_lin_wedge_cubic_sharp_s` | [L530](Track44MultiFormSliceRank.lean#L530) |
| `theorem` | `galois_cubic_sliceRank_lower_bound_3s` | [L710](Track44MultiFormSliceRank.lean#L710) |

### [Track44UnstructuredDeg6MM.lean](Track44UnstructuredDeg6MM.lean)

| Kind | Name | Source |
|---|---|---|
| `theorem` | `hybrid_quad_cubic_sliceRank_decoupling` | [L24](Track44UnstructuredDeg6MM.lean#L24) |
| `theorem` | `hybrid_lin_cubic_plus_quad_quad_sliceRank_decoupling` | [L94](Track44UnstructuredDeg6MM.lean#L94) |
| `def` | `unstructuredDeg6CutBudget` | [L165](Track44UnstructuredDeg6MM.lean#L165) |
| `theorem` | `cutBudget_le_stage1` | [L167](Track44UnstructuredDeg6MM.lean#L167) |
| `theorem` | `chronological_cubic_sliceRank_peeling` | [L468](Track44UnstructuredDeg6MM.lean#L468) |
| `def` | `IsDeg3OrArbitraryCubicCubicProgram` | [L520](Track44UnstructuredDeg6MM.lean#L520) |
| `theorem` | `unstructured_deg6_cubic_cubic_collapse_to_deg3` | [L743](Track44UnstructuredDeg6MM.lean#L743) |
| `theorem` | `track44_unstructured_deg6_mm` | [L861](Track44UnstructuredDeg6MM.lean#L861) |
| `theorem` | `track44_unstructured_deg6_matsq_quarter_nsq` | [L895](Track44UnstructuredDeg6MM.lean#L895) |

### [Track44QuarticPartitionRank.lean](Track44QuarticPartitionRank.lean)

| Kind | Name | Source |
|---|---|---|
| `def` | `ProductForm` | [L23](Track44QuarticPartitionRank.lean#L23) |
| `def` | `HasPartRankLe` | [L27](Track44QuarticPartitionRank.lean#L27) |
| `def` | `partRank` | [L30](Track44QuarticPartitionRank.lean#L30) |
| `lemma` | `partRank_le` | [L33](Track44QuarticPartitionRank.lean#L33) |
| `lemma` | `product_wedge` | [L37](Track44QuarticPartitionRank.lean#L37) |
| `lemma` | `product_one` | [L42](Track44QuarticPartitionRank.lean#L42) |
| `lemma` | `part_add` | [L46](Track44QuarticPartitionRank.lean#L46) |
| `lemma` | `partRank_le_sliceRank` | [L67](Track44QuarticPartitionRank.lean#L67) |
| `lemma` | `partRank_spec` | [L74](Track44QuarticPartitionRank.lean#L74) |
| `lemma` | `partRank_pos` | [L78](Track44QuarticPartitionRank.lean#L78) |
| `lemma` | `wedge_const_right` | [L86](Track44QuarticPartitionRank.lean#L86) |
| `theorem` | `quad_wedge_partRank_linear` | [L118](Track44QuarticPartitionRank.lean#L118) |
| `theorem` | `all_s_k_quad_wedge_kform_partRank_rigidity` | [L152](Track44QuarticPartitionRank.lean#L152) |
| `lemma` | `rank_le_twice_partRank` | [L177](Track44QuarticPartitionRank.lean#L177) |
| `theorem` | `quad_endpoint_counterexample` | [L191](Track44QuarticPartitionRank.lean#L191) |
| `theorem` | `quad_endpoint_rank10` | [L202](Track44QuarticPartitionRank.lean#L202) |
| `def` | `wedgeBy` | [L220](Track44QuarticPartitionRank.lean#L220) |
| `theorem` | `rim_wall_44B_quartic_sliceRank_unbounded_nonrigid` | [L282](Track44QuarticPartitionRank.lean#L282) |
| `def` | `gammaTwo` | [L333](Track44QuarticPartitionRank.lean#L333) |
| `lemma` | `form_collinear` | [L432](Track44QuarticPartitionRank.lean#L432) |
| `theorem` | `cubic_quartic_partRank_bound` | [L486](Track44QuarticPartitionRank.lean#L486) |
| `theorem` | `cubic_wedge_quartic_partRank_rigidity` | [L496](Track44QuarticPartitionRank.lean#L496) |
| `theorem` | `two_cubic_quartic_eval` | [L503](Track44QuarticPartitionRank.lean#L503) |
| `theorem` | `wl2a1` | [L514](Track44QuarticPartitionRank.lean#L514) |
| `theorem` | `quartic_partition_rigidity` | [L522](Track44QuarticPartitionRank.lean#L522) |
| `theorem` | `quartic_wedge_kill_bound` | [L543](Track44QuarticPartitionRank.lean#L543) |
| `theorem` | `gammaTwo_rigidity` | [L701](Track44QuarticPartitionRank.lean#L701) |
| `theorem` | `quartic_wedge_quartic_exact_min_dim_12` | [L719](Track44QuarticPartitionRank.lean#L719) |

### [Track44.lean](Track44.lean)

| Kind | Name | Source |
|---|---|---|
| `theorem` | `track44_master_capstone` | [L28](Track44.lean#L28) |

## Kernel audit

The 98 independent `#print axioms` queries returned 98 reports, with zero missing or extra names and zero unapproved dependencies. All 80 public theorems and lemmas use exactly `[propext, Classical.choice, Quot.sound]`. Including definitions, 95 reports give that set, two give `[propext]` and one gives the empty set. The next block reproduces standard output verbatim, including wrapped lines.

<!-- audit-start -->
```text
'RhoFloor.Frontier.Track44.HasSliceRankLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.HasKillCodimLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.minKillCodim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cut_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.hasSliceRankLe_iff_hasKillCodimLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_eq_minKillCodim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.zero_cut' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.codim_inf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.vanish_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_le_codim_add_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_pull' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_le_codim_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.wedge_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.wedge_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.form2_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.form3_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cut23_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.pairCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.tripleCuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cut33_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.common_cuts' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.pair_cut_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.single_quad_wedge_cubic_sliceRank_rigidity_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.multiform_lin_wedge_cubic_sliceRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.schur_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.schur_complement_halving' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.contraction_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.uniform_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.orthogonal_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.Isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.max_isotropic_vanish_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.alt3_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.alt3_fin6_sliceRank_le_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sharp_quad_wedge_cubic_witness_7' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sliceRankQuadBound' does not depend on any axioms
'RhoFloor.Frontier.Track44.sliceRankCubicBound' depends on axioms: [propext]
'RhoFloor.Frontier.Track44.quad_wedge_cubic_linear_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.multiform_quad_wedge_cubic_sliceRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.jointSliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.multiform_wedge33_kill_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.combine_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.triple_cut_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sr_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.sr_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cubic_relation' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cubic_rigidity_quadratic_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.cubic_threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.multiform_cubic_wedge_cubic_sliceRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.sliceRank_ge_of_contractions' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.galois_det3_and_rimWall42A_sliceRank_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.radical_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.galois_lin_wedge_cubic_sharp_s' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.galois_cubic_sliceRank_lower_bound_3s' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.hybrid_quad_cubic_sliceRank_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.hybrid_lin_cubic_plus_quad_quad_sliceRank_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.unstructuredDeg6CutBudget' depends on axioms: [propext]
'RhoFloor.Frontier.Track44.cutBudget_le_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.chronological_cubic_sliceRank_peeling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.IsDeg3OrArbitraryCubicCubicProgram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.unstructured_deg6_cubic_cubic_collapse_to_deg3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.track44_unstructured_deg6_mm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.track44_unstructured_deg6_matsq_quarter_nsq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.ProductForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.HasPartRankLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.partRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.partRank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.product_wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.product_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.part_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.partRank_le_sliceRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.partRank_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.partRank_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.wedge_const_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.quad_wedge_partRank_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.all_s_k_quad_wedge_kform_partRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.rank_le_twice_partRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.quad_endpoint_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.quad_endpoint_rank10' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.wedgeBy' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.rim_wall_44B_quartic_sliceRank_unbounded_nonrigid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.gammaTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.form_collinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cubic_quartic_partRank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.cubic_wedge_quartic_partRank_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.two_cubic_quartic_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.wl2a1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.quartic_partition_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.quartic_wedge_kill_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.gammaTwo_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track44.quartic_wedge_quartic_exact_min_dim_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track44.track44_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- audit-end -->

## Independent verification

The standard-library implementation uses binary elimination and exterior products on monomial supports. It tests examples and negative controls independently of the Stage 1 probe. The kernel proofs carry the universal claims. The run on CPU 4 returned 0 with warnings promoted to errors. Standard output follows verbatim.

<!-- verifier-start -->
```text
Sources OK | 5 modules | 3625 lines | 42 capstone conjuncts
Audit OK | 98 public anchors and axiom reports | 0 forbidden hits | 9 earlier modules
Cubics OK | 65198 determinant contractions | sharp s = 1..4 and 3 vs 4
Cubic kernels OK | 9D det & rank-4 nullity-6 obstructions | 39D nullity 1 | 18D pair 57 | 24D pair 3 | duplicate fails
Endpoint falsified | k = 2 | s = 1 | rank 10 | partition rank 5 | square zero
Quartics OK | 44B nullity 225 of 495 | gamma nullities 0,0,1 in 12D and 14D
WL2A.1 OK | 2640 triple tests | 180 nonzero reconstructions | at most 14 products
Circuits OK | 2048 pivots | 512 fail without diagonal | 64 ANF inputs
MM OK | 256 matrix pairs | plain erasure changes 32 outputs
Bounds OK | t = 0..1000 | cut budget 18t^3 + t^2
PASS
```
<!-- verifier-end -->
