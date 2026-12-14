# Track 46 • Lean verification status

Lean 4.36.0, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Mathlib 4.36.0. All four modules passed both the Lake build and individual compilation with warnings promoted to errors. The build of `RhoFloor.Frontier.Track41` ran first. The final `RhoFloor.Frontier.Track46` build completed successfully with 6,391 jobs.

The [brief](../../sketches/frontier_tracks/track46_neon_pfr_quadric_rect56/BRIEF.md) states the results. The [proof guide](../../sketches/frontier_tracks/track46_neon_pfr_quadric_rect56/PROOF_DRAFT.md) follows the Lean proofs, including the replacement for the Stage 1 span argument and the uniform overlap bound. The [verifier](../../sketches/frontier_tracks/track46_neon_pfr_quadric_rect56/verify_track46.py) checks the index below against the exact source files.

## Scope

* Over any field the hitting codimension is at least $b-m+4$ when $5\le m<b$. The least avoiding codimension is exactly $b$ at $m=5$ and exactly $\min(m+1,6)$ on the first diagonal for $m\ge2$. The definition [ExactAvoid](./Track46Rect.lean#L3906) includes an avoiding witness.
* The binary results include unique affine lifts, the Lagrangian count, intersection sizes, saturated directions, the odd-dimensional exclusion, Walsh identities, and the 19-sheet ceiling at $b=5$. The maximum multiplicity of a hypothetical maximal 19-sheet cover lies in $[6,15]$. Whether such a cover exists remains open.
* The values 6, 64 and 4096 are induced lower bounds for nonempty-sheet input width, Boolean input indices and an extension-field avoiding cover, respectively. The last estimate concerns a cover of the full extension-field domain. It is a separate assertion from the refutation bound.

## Source inventory

There are **7,082 Lean lines**, **46 public theorems** and **4 public lemmas**. All three component modules are below 4,500 lines and the umbrella is below 500. The only prior local modules imported directly are from Tracks 20, 31, 37 and 41. All four files have zero occurrences of the ten forbidden substrings, including the linter prefix, with comments and docstrings included. The three Stage 1 file hashes match `ae8e4a3a5730ef6ae1d8305301af2e09674fa4b0`.

| Module | Lines | Public proofs | SHA-256 |
| --- | ---: | ---: | --- |
| [Track46RectCore](./Track46RectCore.lean) | 998 | 9 | 73e9119b1b77c6f836b91d06c741ae38b967128e047e70109dbd055d3535e10f |
| [Track46Rect](./Track46Rect.lean) | 4002 | 10 | 167b157cea35d2bc61a7f34bf2786c67fa24318049e9544c1bec7781739d174c |
| [Track46Hyperbolic](./Track46Hyperbolic.lean) | 1744 | 24 | 56d743beea691f5c57a62fe3be2c66fad584b420040d3ee023b646f6cf79463a |
| [Track46](./Track46.lean) | 338 | 7 | 0f7d7b970fff2bf3c5bdfdb3892ea2d4a080a285404be3a83132c7156d195d71 |

## Public proof index

All names below belong to `RhoFloor.Frontier.Track46`. The four `Sheets` lemmas are included.

| Declaration | Source line | Kind |
| --- | --- | --- |
| [exists_li_triple_shift_li](./Track46RectCore.lean#L93) | [L93] | theorem |
| [trace_inv_add_trace_codim3_of_li_transvection](./Track46RectCore.lean#L117) | [L117] | theorem |
| [no_constant_kernel_rank2_triple](./Track46RectCore.lean#L407) | [L407] | theorem |
| [rank2_triple_good_span_top](./Track46RectCore.lean#L417) | [L417] | theorem |
| [trace_inv_add_trace_codim3_surjective_glm](./Track46RectCore.lean#L644) | [L644] | theorem |
| [matmul_mm_codim3_surjective_of_isUnit](./Track46RectCore.lean#L679) | [L679] | theorem |
| [matmul_mm_codim3_surjective_unless_rank_m_sub_1](./Track46RectCore.lean#L942) | [L942] | theorem |
| [trace_inv_add_trace_codim3_case_r1](./Track46RectCore.lean#L960) | [L960] | theorem |
| [trace_inv_add_trace_codim3_case_2pure_rk1](./Track46RectCore.lean#L982) | [L982] | theorem |
| [exists_avoiding_d_subspace_3d](./Track46Rect.lean#L722) | [L722] | theorem |
| [exists_k_dim_obstruction](./Track46Rect.lean#L1074) | [L1074] | theorem |
| [matmul_rank_m_sub_1_codim_b_sub_m_add_4](./Track46Rect.lean#L2413) | [L2413] | theorem |
| [matmul_surjective_of_codim_le_b_sub_m_add_4](./Track46Rect.lean#L3660) | [L3660] | theorem |
| [matmul_m5_rect_exact_min_avoid_codim](./Track46Rect.lean#L3916) | [L3916] | theorem |
| [matmul_diag_m_ge_6_exact_min_avoid_codim](./Track46Rect.lean#L3922) | [L3922] | theorem |
| [matmul_56_exact_min_avoid_codim](./Track46Rect.lean#L3931) | [L3931] | theorem |
| [matmul_67_exact_min_avoid_codim](./Track46Rect.lean#L3934) | [L3934] | theorem |
| [matmul_diag_exact_min_avoid_codim](./Track46Rect.lean#L3937) | [L3937] | theorem |
| [matmul_rect_sheet_cover_lb_m5](./Track46Rect.lean#L3948) | [L3948] | theorem |
| [f2_lagrangian_unique_zero_coset](./Track46Hyperbolic.lean#L141) | [L141] | theorem |
| [f2_lagrangian_sheet_bijection](./Track46Hyperbolic.lean#L186) | [L186] | theorem |
| [f2_affine_sheet_inter_card_eq](./Track46Hyperbolic.lean#L209) | [L209] | theorem |
| [Sheets.zero_freq](./Track46Hyperbolic.lean#L239) | [L239] | lemma |
| [Sheets.excess_nonneg](./Track46Hyperbolic.lean#L241) | [L241] | lemma |
| [Sheets.count_off](./Track46Hyperbolic.lean#L250) | [L250] | lemma |
| [Sheets.perp](./Track46Hyperbolic.lean#L257) | [L257] | lemma |
| [f2_odd_cover_walsh_fourier_eq](./Track46Hyperbolic.lean#L399) | [L399] | theorem |
| [f2_odd_cover_master_slice](./Track46Hyperbolic.lean#L424) | [L424] | theorem |
| [f2_odd_cover_hyperbolic_triangle_ineq](./Track46Hyperbolic.lean#L475) | [L475] | theorem |
| [f2_odd_cover_isotropic_pair_ineq](./Track46Hyperbolic.lean#L489) | [L489] | theorem |
| [f2_odd_cover_half_saturated_totally_isotropic](./Track46Hyperbolic.lean#L495) | [L495] | theorem |
| [f2_odd_cover_saturated_eq_subspace](./Track46Hyperbolic.lean#L521) | [L521] | theorem |
| [f2_odd_cover_saturated_partition_sum](./Track46Hyperbolic.lean#L559) | [L559] | theorem |
| [f2_saturated_overlap_phase](./Track46Hyperbolic.lean#L583) | [L583] | theorem |
| [f2_odd_cover_second_moment_duality](./Track46Hyperbolic.lean#L604) | [L604] | theorem |
| [f2_odd_cover_third_moment_eq](./Track46Hyperbolic.lean#L659) | [L659] | theorem |
| [f2_odd_all_affine_saturated_dim_lt_b](./Track46Hyperbolic.lean#L1062) | [L1062] | theorem |
| [ip_f2_b5_affine19_mult_le_15](./Track46Hyperbolic.lean#L1494) | [L1494] | theorem |
| [ip_f2_b5_affine19_max_window](./Track46Hyperbolic.lean#L1559) | [L1559] | theorem |
| [f2_symplectic_affine_lift](./Track46Hyperbolic.lean#L1569) | [L1569] | theorem |
| [f2_lagrangian_card](./Track46Hyperbolic.lean#L1725) | [L1725] | theorem |
| [f2_affine_sheet_card](./Track46Hyperbolic.lean#L1731) | [L1731] | theorem |
| [f2_affine_sheet_card_five](./Track46Hyperbolic.lean#L1737) | [L1737] | theorem |
| [res_xor_f4_rect_matmul_m5_upgraded_width_and_count](./Track46.lean#L27) | [L27] | theorem |
| [res_xor_f4_matmul_m5_induced_lb](./Track46.lean#L133) | [L133] | theorem |
| [res_xor_f4_matmul_diag_induced_lb](./Track46.lean#L156) | [L156] | theorem |
| [res_xor_f4_matmul_56_induced_lb](./Track46.lean#L172) | [L172] | theorem |
| [res_xor_f4_matmul_67_induced_lb](./Track46.lean#L186) | [L186] | theorem |
| [rect_matmul_f4_omega_fiber](./Track46.lean#L200) | [L200] | theorem |
| [res_xor_f4_rect_matmul_nonvacuous](./Track46.lean#L310) | [L310] | theorem |

## Kernel dependency audit

The verifier generates one `#print axioms` command for every public theorem and lemma, imports the umbrella, and checks the exact multiset of returned names and every reported dependency. All **50 of 50** returned precisely `[propext, Classical.choice, Quot.sound]`. By module this covers 9 of 9 in RectCore, 10 of 10 in Rect, 24 of 24 in Hyperbolic, and 7 of 7 in the umbrella. There are no additional dependencies in these reports. The audit covers theorem dependencies transitively through private helpers.

## Reproduce from the rhofloor directory

```bash
set -e
run_track46_checked() {
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 3 env LEAN_NUM_THREADS=1 "$@"
}
run_track46_checked lake build RhoFloor.Frontier.Track41
run_track46_checked lake build RhoFloor.Frontier.Track46
for name in Track46RectCore Track46Rect Track46Hyperbolic Track46
do
  run_track46_checked lake env lean -DwarningAsError=true "RhoFloor/Frontier/$name.lean"
done
dir=sketches/frontier_tracks/track46_neon_pfr_quadric_rect56
taskset -c 3 python3 -W error -B "$dir/probe_track46.py"
taskset -c 3 python3 -W error -B "$dir/verify_track46.py"
taskset -c 3 python3 -W error -B "$dir/verify_track46.py" --audit
```

The independent Python checks enumerate binary examples and test finite arithmetic ranges. Lean handles the universal quantifiers. The Stage 1 probe and both Stage 2 verifier modes exit 0. The live audit uses the same systemd resource limits internally. The default verifier emits the same lines below except for the dependency row.

## Verifier output with the live audit

```text
PASS  Track46RectCore 998, Track46Rect 4002, Track46Hyperbolic 1744, Track46 338
PASS  50 public proofs with exact anchors, source digests, imports and raw token checks
PASS  Stage 1 hashes unchanged, no local file URIs in tracked Lean, Markdown or Python
PASS  All 512 binary triple shifts, 64 quadratic minors, span regression and F4 roots
PASS  Unique affine lifts for all 720 binary symplectic maps in dimension four
PASS  Q2 has 15 maximal sheets and 390 four-sheet covers up to order (60 repeated)
PASS  418080 slices, all triangles, pairs, saturated spaces and moments
PASS  Four parity cases for 32752 parameter pairs, both multiplicity exclusions
PASS  #print axioms for 50 proofs using [Classical.choice, Quot.sound, propext]
PASS  Track 46 verification complete
```
