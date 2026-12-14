# Track 45 Lean status · Code-MC and Walsh bounds

**Lean 4.36.0 verified on Core 5.** The three modules contain 2,778 lines. All 195 named results and all 91 other explicit declarations passed the dependency audit, including the 23-part [master theorem](Track45.lean#L22). Each module checked with warnings promoted to errors. The maximum module length is 2,255 lines. No per-declaration budget overrides or extra project libraries were needed.

The [brief](../../sketches/frontier_tracks/track45_neon_code_mc/BRIEF.md) distinguishes the models. The [proof draft](../../sketches/frontier_tracks/track45_neon_code_mc/PROOF_DRAFT.md) follows the capstone and links the individual proofs. Both are scoped to the integer Lean claims. The numerical estimates in the preserved [Stage 1 ledger](../../sketches/frontier_tracks/track45_neon_code_mc/SKETCH.md) have separate status.

## Public surface

| Module | Theorems | Lemmas | Definitions | Abbreviations | Structures | Instances | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Track45CodeMC](Track45CodeMC.lean) | 34 | 132 | 63 | 5 | 1 | 1 | 236 |
| [Track45WalshUpgrade](Track45WalshUpgrade.lean) | 5 | 23 | 16 | 5 | 0 | 0 | 49 |
| [Track45](Track45.lean) | 1 | 0 | 0 | 0 | 0 | 0 | 1 |
| **Total** | **40** | **155** | **79** | **10** | **1** | **1** | **286** |

The counts refer to explicitly written named declarations. They exclude compiler-generated projections, recursion principles and equation lemmas. The dependency sets for the 286 queries were exactly as follows.

| Dependency set | Count |
| --- | ---: |
| Empty | 7 |
| `propext`, `Quot.sound` | 1 |
| `propext`, `Classical.choice`, `Quot.sound` | 278 |
| Outside these sets | 0 |

The only external RhoFloor import is [Track38/BeyondDegreeCore](Track38/BeyondDegreeCore.lean). It supplies the [MC model](Track38/BeyondDegreeCore.lean#L117), [B₂ model](Track38/BeyondDegreeCore.lean#L191), [compiler](Track38/BeyondDegreeCore.lean#L411), [basis](Track38/BeyondDegreeCore.lean#L1957), [target](Track38/BeyondDegreeCore.lean#L1965) and [earlier bound](Track38/BeyondDegreeCore.lean#L2167). Its only project dependency is the small core certificate [ExteriorCert](Track38/ExteriorCert.lean). The build did not invoke the project umbrella or any Era-2 shards.

## Scope and checks

- Start commit `8a5aa843e44c72be027d61e37e0c982913585fd5` on `track45/neon-code-mc-000067`. The three original Stage 1 files match their recorded SHA-256 hashes.
- No forbidden raw substring occurs in the three Track 45 Lean sources, including comments. No local file URI occurs in any Track 45 Lean, Markdown or Python file. The original repository contains matches outside Track 45 in 665 Lean files for the token scan and 78 files for the URI scan. These are pre-existing and were left untouched.
- The exact small-field witnesses use the basis selected in Lean. The Python checks independently instantiate polynomial bases. The Gram obstruction in the last conjunct is the identity-matrix case. No assumption about a uniformly positive mixed-mask Gram rank is made.
- The short-code branch is kept in the general shortening formula. The circuit applications separately prove that the chosen cutoff fits. At k = 1 the logarithmic arithmetic also checks. At k = 2 the depth-two minimum is five, even allowing degree-four gates. At r = 2 the unrestricted Walsh bound ties the earlier Track 38 bound.

## Reproduction

Run from the `rhofloor` directory with the project toolchain. The following commands succeeded. The final verifier command builds the named target and regenerates all the queries below via standard input, with the same resource wrapper on each tool invocation.

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track38.BeyondDegreeCore
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake build RhoFloor.Frontier.Track45
for module in Track45WalshUpgrade Track45CodeMC Track45; do
  systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 5 env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true RhoFloor/Frontier/$module.lean
done
cd sketches/frontier_tracks/track45_neon_code_mc
taskset -c 5 python3 -W error -B probe_track45.py
taskset -c 5 python3 -W error -B verify_track45.py
taskset -c 5 python3 -W error -B verify_track45.py --kernel
```

The [verifier](../../sketches/frontier_tracks/track45_neon_code_mc/verify_track45.py) checks declaration names and anchors, source fingerprints, provenance, the recorded audit, both controls, all four-dimensional Pfaffian pairs and small-field truth tables. Its shortening sweep tests the finite inequalities. The general proofs are in Lean.

### Verifier output

```text
Sources OK   2778 Lean lines (2255 + 394 + 129), 286 exact anchors
Hygiene OK   Track 45 tokens, URLs, source hashes and all three Stage 1 hashes
Kernel OK    Targeted Lake build and fresh audit match the recorded dependencies
Audit OK     40 theorems, 155 lemmas, 286 declarations total, no extra dependencies
Controls OK  Two 32-row truth tables, all 64 Walsh coefficients and 448 Pfaffian pairs
Fields OK    k = 1..4, D = 2..5, all nonzero masks, 576 witness inputs and 574 slices
Coding OK    Shortening, integer bounds and binary residual costs for k = 1..96
Track 45 verification passed
```

## Source fingerprints

| File | Lines | SHA-256 |
| --- | ---: | --- |
| Track45CodeMC.lean | 2255 | `3f2b948374a124a1bcb15da2c16434870ff9456828ee57585f3d33bca159a70b` |
| Track45WalshUpgrade.lean | 394 | `6cd2b7f2cf22320f4600633df69c7a517b9d798781321a81c65dc827e9d1b771` |
| Track45.lean | 129 | `4804a42f4e69c0e7f2587cf10817df62c994c963266a7db05b24e7dacf457a67` |

## Exact declaration anchors

### Track45CodeMC.lean

| Line | Kind | Name |
| --- | --- | --- |
| [L30](Track45CodeMC.lean#L30) | def | `wt` |
| [L32](Track45CodeMC.lean#L32) | lemma | `wt_sum` |
| [L35](Track45CodeMC.lean#L35) | lemma | `rank_bound` |
| [L40](Track45CodeMC.lean#L40) | lemma | `dim_prod` |
| [L44](Track45CodeMC.lean#L44) | lemma | `cardF` |
| [L48](Track45CodeMC.lean#L48) | lemma | `column_bound` |
| [L66](Track45CodeMC.lean#L66) | lemma | `plotkin` |
| [L95](Track45CodeMC.lean#L95) | lemma | `shorten` |
| [L118](Track45CodeMC.lean#L118) | theorem | `shortened_additive_plotkin` |
| [L128](Track45CodeMC.lean#L128) | lemma | `shorten_log` |
| [L135](Track45CodeMC.lean#L135) | lemma | `binary_two` |
| [L145](Track45CodeMC.lean#L145) | abbrev | `Bil` |
| [L150](Track45CodeMC.lean#L150) | def | `altRank` |
| [L152](Track45CodeMC.lean#L152) | def | `pullBilin` |
| [L155](Track45CodeMC.lean#L155) | lemma | `rank_via_kernel` |
| [L164](Track45CodeMC.lean#L164) | def | `CostTwo` |
| [L166](Track45CodeMC.lean#L166) | lemma | `rank_weight` |
| [L185](Track45CodeMC.lean#L185) | lemma | `iso_bound` |
| [L203](Track45CodeMC.lean#L203) | abbrev | `sliceBilin` |
| [L205](Track45CodeMC.lean#L205) | theorem | `maximal_isotropic_rigidity` |
| [L242](Track45CodeMC.lean#L242) | def | `diff` |
| [L243](Track45CodeMC.lean#L243) | def | `pol` |
| [L244](Track45CodeMC.lean#L244) | def | `cube` |
| [L248](Track45CodeMC.lean#L248) | def | `High` |
| [L252](Track45CodeMC.lean#L252) | lemma | `cube_swap` |
| [L255](Track45CodeMC.lean#L255) | lemma | `cube_swap'` |
| [L258](Track45CodeMC.lean#L258) | lemma | `add_self_v` |
| [L260](Track45CodeMC.lean#L260) | lemma | `cube_diag` |
| [L263](Track45CodeMC.lean#L263) | lemma | `mk_bil` |
| [L275](Track45CodeMC.lean#L275) | abbrev | `Tri` |
| [L277](Track45CodeMC.lean#L277) | def | `Division` |
| [L282](Track45CodeMC.lean#L282) | lemma | `separate_dual` |
| [L296](Track45CodeMC.lean#L296) | def | `NoZeroPairs` |
| [L298](Track45CodeMC.lean#L298) | lemma | `division_iff` |
| [L302](Track45CodeMC.lean#L302) | def | `triple` |
| [L306](Track45CodeMC.lean#L306) | def | `cross` |
| [L311](Track45CodeMC.lean#L311) | lemma | `cube_triple` |
| [L317](Track45CodeMC.lean#L317) | lemma | `ker_dim` |
| [L323](Track45CodeMC.lean#L323) | lemma | `cross_radical` |
| [L351](Track45CodeMC.lean#L351) | theorem | `tripartite_high` |
| [L381](Track45CodeMC.lean#L381) | def | `trTensor` |
| [L396](Track45CodeMC.lean#L396) | lemma | `trace_division` |
| [L402](Track45CodeMC.lean#L402) | def | `output` |
| [L404](Track45CodeMC.lean#L404) | lemma | `trace_output` |
| [L412](Track45CodeMC.lean#L412) | theorem | `trace_high` |
| [L417](Track45CodeMC.lean#L417) | def | `affDepth` |
| [L420](Track45CodeMC.lean#L420) | def | `progWireDepth` |
| [L425](Track45CodeMC.lean#L425) | def | `mcCircuit_multDepth` |
| [L427](Track45CodeMC.lean#L427) | abbrev | `Layer` |
| [L430](Track45CodeMC.lean#L430) | def | `progLayerCount` |
| [L433](Track45CodeMC.lean#L433) | lemma | `layer_card` |
| [L436](Track45CodeMC.lean#L436) | def | `oneLinear` |
| [L441](Track45CodeMC.lean#L441) | def | `BilinearLinearDepth2` |
| [L443](Track45CodeMC.lean#L443) | def | `wire` |
| [L444](Track45CodeMC.lean#L444) | def | `layerFun` |
| [L446](Track45CodeMC.lean#L446) | lemma | `dep_old` |
| [L450](Track45CodeMC.lean#L450) | lemma | `dep_last` |
| [L455](Track45CodeMC.lean#L455) | lemma | `dep_pos` |
| [L464](Track45CodeMC.lean#L464) | lemma | `dep_le` |
| [L467](Track45CodeMC.lean#L467) | lemma | `dep_cases` |
| [L473](Track45CodeMC.lean#L473) | lemma | `split_layers` |
| [L486](Track45CodeMC.lean#L486) | lemma | `size_layers` |
| [L490](Track45CodeMC.lean#L490) | lemma | `depth_bound` |
| [L494](Track45CodeMC.lean#L494) | def | `pad` |
| [L497](Track45CodeMC.lean#L497) | lemma | `pad_depth` |
| [L512](Track45CodeMC.lean#L512) | lemma | `pad_aff` |
| [L518](Track45CodeMC.lean#L518) | lemma | `gate_access` |
| [L543](Track45CodeMC.lean#L543) | structure | `Aff` |
| [L547](Track45CodeMC.lean#L547) | instance | `affCoe` |
| [L549](Track45CodeMC.lean#L549) | def | `mixing` |
| [L552](Track45CodeMC.lean#L552) | def | `part` |
| [L555](Track45CodeMC.lean#L555) | def | `baseAff` |
| [L558](Track45CodeMC.lean#L558) | lemma | `expand_aff` |
| [L571](Track45CodeMC.lean#L571) | lemma | `part_zero` |
| [L582](Track45CodeMC.lean#L582) | lemma | `low_aff` |
| [L588](Track45CodeMC.lean#L588) | lemma | `layer_one` |
| [L598](Track45CodeMC.lean#L598) | lemma | `layer_two` |
| [L608](Track45CodeMC.lean#L608) | lemma | `out_expand` |
| [L616](Track45CodeMC.lean#L616) | def | `Quad` |
| [L619](Track45CodeMC.lean#L619) | def | `Cubic` |
| [L620](Track45CodeMC.lean#L620) | def | `IsDeg3Program` |
| [L622](Track45CodeMC.lean#L622) | lemma | `pol_add` |
| [L625](Track45CodeMC.lean#L625) | lemma | `pol_scale` |
| [L628](Track45CodeMC.lean#L628) | lemma | `pol_sum` |
| [L631](Track45CodeMC.lean#L631) | lemma | `cube_add` |
| [L635](Track45CodeMC.lean#L635) | lemma | `cube_scale` |
| [L638](Track45CodeMC.lean#L638) | lemma | `cube_sum` |
| [L642](Track45CodeMC.lean#L642) | lemma | `pol_aff` |
| [L645](Track45CodeMC.lean#L645) | lemma | `cube_aff` |
| [L649](Track45CodeMC.lean#L649) | def | `wedge` |
| [L651](Track45CodeMC.lean#L651) | lemma | `pol_prod` |
| [L655](Track45CodeMC.lean#L655) | lemma | `quad_prod` |
| [L659](Track45CodeMC.lean#L659) | lemma | `quad_mix` |
| [L666](Track45CodeMC.lean#L666) | lemma | `first_quad` |
| [L671](Track45CodeMC.lean#L671) | lemma | `of_pol_zero` |
| [L681](Track45CodeMC.lean#L681) | lemma | `polar_bil` |
| [L691](Track45CodeMC.lean#L691) | lemma | `diff_repr` |
| [L700](Track45CodeMC.lean#L700) | lemma | `diff_prod` |
| [L705](Track45CodeMC.lean#L705) | def | `wed3` |
| [L708](Track45CodeMC.lean#L708) | lemma | `cube_qa` |
| [L719](Track45CodeMC.lean#L719) | lemma | `cube_ql` |
| [L723](Track45CodeMC.lean#L723) | lemma | `cube_mix` |
| [L732](Track45CodeMC.lean#L732) | lemma | `cube_top` |
| [L739](Track45CodeMC.lean#L739) | def | `Collapse` |
| [L742](Track45CodeMC.lean#L742) | lemma | `collect_terms` |
| [L751](Track45CodeMC.lean#L751) | lemma | `bilinear_collapse` |
| [L776](Track45CodeMC.lean#L776) | lemma | `wedge_cost` |
| [L780](Track45CodeMC.lean#L780) | lemma | `det_cost` |
| [L791](Track45CodeMC.lean#L791) | lemma | `pol_mix` |
| [L797](Track45CodeMC.lean#L797) | lemma | `constant_diff` |
| [L803](Track45CodeMC.lean#L803) | lemma | `still_cube` |
| [L814](Track45CodeMC.lean#L814) | lemma | `pair_dim` |
| [L817](Track45CodeMC.lean#L817) | theorem | `general_layer_code` |
| [L850](Track45CodeMC.lean#L850) | theorem | `general_depth2_layer1_ge_three_halves_k` |
| [L859](Track45CodeMC.lean#L859) | lemma | `first_polar` |
| [L864](Track45CodeMC.lean#L864) | theorem | `global_code` |
| [L886](Track45CodeMC.lean#L886) | theorem | `trilinear_rank_ge_fifteen_sevenths_k` |
| [L900](Track45CodeMC.lean#L900) | lemma | `rigid_collapse` |
| [L927](Track45CodeMC.lean#L927) | theorem | `bilinear_codes` |
| [L972](Track45CodeMC.lean#L972) | theorem | `bilinearLinearDepth2_codeMC_plotkin_all_k` |
| [L984](Track45CodeMC.lean#L984) | theorem | `bilinearLinearDepth2_trGF2k` |
| [L989](Track45CodeMC.lean#L989) | theorem | `bilinearLinearDepth2_trF8_lower` |
| [L1011](Track45CodeMC.lean#L1011) | abbrev | `Pairing` |
| [L1013](Track45CodeMC.lean#L1013) | def | `Joined` |
| [L1016](Track45CodeMC.lean#L1016) | def | `Simple` |
| [L1018](Track45CodeMC.lean#L1018) | lemma | `Joined.symm` |
| [L1021](Track45CodeMC.lean#L1021) | lemma | `Joined.add` |
| [L1027](Track45CodeMC.lean#L1027) | lemma | `joined_of_cubic` |
| [L1037](Track45CodeMC.lean#L1037) | lemma | `pol_symm` |
| [L1040](Track45CodeMC.lean#L1040) | lemma | `polar_row` |
| [L1044](Track45CodeMC.lean#L1044) | lemma | `simple_pivot` |
| [L1052](Track45CodeMC.lean#L1052) | lemma | `separate_rows` |
| [L1068](Track45CodeMC.lean#L1068) | lemma | `split_pair` |
| [L1082](Track45CodeMC.lean#L1082) | lemma | `pivot_rows` |
| [L1100](Track45CodeMC.lean#L1100) | lemma | `pivot_simple` |
| [L1131](Track45CodeMC.lean#L1131) | lemma | `quad_add` |
| [L1134](Track45CodeMC.lean#L1134) | theorem | `pfaffian_alternative` |
| [L1154](Track45CodeMC.lean#L1154) | def | `pf` |
| [L1157](Track45CodeMC.lean#L1157) | theorem | `pfaffian_sum_zero` |
| [L1163](Track45CodeMC.lean#L1163) | lemma | `pol_ll` |
| [L1166](Track45CodeMC.lean#L1166) | lemma | `simple_rep` |
| [L1172](Track45CodeMC.lean#L1172) | lemma | `simple_contact` |
| [L1202](Track45CodeMC.lean#L1202) | def | `GateCollapse` |
| [L1206](Track45CodeMC.lean#L1206) | lemma | `contact_collapse` |
| [L1212](Track45CodeMC.lean#L1212) | lemma | `gate_collapse` |
| [L1228](Track45CodeMC.lean#L1228) | lemma | `collapse_top_gate` |
| [L1242](Track45CodeMC.lean#L1242) | theorem | `deg3_depth2_pfaffian_collapse` |
| [L1251](Track45CodeMC.lean#L1251) | theorem | `deg3_depth2_trGF2k` |
| [L1258](Track45CodeMC.lean#L1258) | theorem | `general_depth2_trGF2k` |
| [L1264](Track45CodeMC.lean#L1264) | lemma | `quad_of_pol` |
| [L1271](Track45CodeMC.lean#L1271) | lemma | `single_obstruction` |
| [L1326](Track45CodeMC.lean#L1326) | theorem | `general_depth2_trF4_lower` |
| [L1369](Track45CodeMC.lean#L1369) | def | `Available` |
| [L1372](Track45CodeMC.lean#L1372) | lemma | `available_linear` |
| [L1387](Track45CodeMC.lean#L1387) | lemma | `available_sum` |
| [L1404](Track45CodeMC.lean#L1404) | def | `Good` |
| [L1406](Track45CodeMC.lean#L1406) | lemma | `extend_layer` |
| [L1451](Track45CodeMC.lean#L1451) | theorem | `compile_bilinear` |
| [L1465](Track45CodeMC.lean#L1465) | def | `coord1` |
| [L1466](Track45CodeMC.lean#L1466) | def | `coord2` |
| [L1468](Track45CodeMC.lean#L1468) | def | `coord3` |
| [L1471](Track45CodeMC.lean#L1471) | lemma | `trace_expand` |
| [L1491](Track45CodeMC.lean#L1491) | def | `entry` |
| [L1494](Track45CodeMC.lean#L1494) | lemma | `entry_symm` |
| [L1497](Track45CodeMC.lean#L1497) | lemma | `compile_trace` |
| [L1516](Track45CodeMC.lean#L1516) | def | `sixForms` |
| [L1520](Track45CodeMC.lean#L1520) | def | `sixCoeffs` |
| [L1524](Track45CodeMC.lean#L1524) | lemma | `six_products` |
| [L1531](Track45CodeMC.lean#L1531) | def | `threeForms` |
| [L1535](Track45CodeMC.lean#L1535) | def | `threeCoeffs` |
| [L1538](Track45CodeMC.lean#L1538) | lemma | `three_products` |
| [L1545](Track45CodeMC.lean#L1545) | theorem | `bilinearLinearDepth2_trF8_eq_9` |
| [L1555](Track45CodeMC.lean#L1555) | theorem | `general_depth2_trF4_eq_5` |
| [L1566](Track45CodeMC.lean#L1566) | lemma | `peel_monom` |
| [L1575](Track45CodeMC.lean#L1575) | theorem | `cubic_of_polyLe` |
| [L1604](Track45CodeMC.lean#L1604) | lemma | `program_of_anf` |
| [L1610](Track45CodeMC.lean#L1610) | lemma | `log_estimate` |
| [L1620](Track45CodeMC.lean#L1620) | lemma | `pow_twice` |
| [L1625](Track45CodeMC.lean#L1625) | theorem | `bilinearLinearDepth2_beyond` |
| [L1652](Track45CodeMC.lean#L1652) | theorem | `trilinear_mod_quad` |
| [L1668](Track45CodeMC.lean#L1668) | theorem | `tripartite_codeMC` |
| [L1674](Track45CodeMC.lean#L1674) | theorem | `trace_depth2_bounds` |
| [L1685](Track45CodeMC.lean#L1685) | def | `unitVec` |
| [L1686](Track45CodeMC.lean#L1686) | def | `axis` |
| [L1687](Track45CodeMC.lean#L1687) | def | `join` |
| [L1688](Track45CodeMC.lean#L1688) | def | `R11` |
| [L1695](Track45CodeMC.lean#L1695) | def | `mixed` |
| [L1698](Track45CodeMC.lean#L1698) | lemma | `mixed_grid` |
| [L1704](Track45CodeMC.lean#L1704) | def | `PureVariable` |
| [L1708](Track45CodeMC.lean#L1708) | lemma | `pure_zero` |
| [L1715](Track45CodeMC.lean#L1715) | lemma | `pure_mix` |
| [L1720](Track45CodeMC.lean#L1720) | lemma | `mixed_product` |
| [L1734](Track45CodeMC.lean#L1734) | def | `maskForm` |
| [L1737](Track45CodeMC.lean#L1737) | lemma | `output_mixed` |
| [L1751](Track45CodeMC.lean#L1751) | def | `gfMulBits` |
| [L1755](Track45CodeMC.lean#L1755) | lemma | `field_full` |
| [L1769](Track45CodeMC.lean#L1769) | lemma | `bil_ext` |
| [L1772](Track45CodeMC.lean#L1772) | lemma | `pure_distance` |
| [L1806](Track45CodeMC.lean#L1806) | theorem | `pureVariableIdealQuotient` |
| [L1839](Track45CodeMC.lean#L1839) | def | `griesmer` |
| [L1846](Track45CodeMC.lean#L1846) | def | `puncture` |
| [L1849](Track45CodeMC.lean#L1849) | lemma | `residual_identity` |
| [L1865](Track45CodeMC.lean#L1865) | lemma | `residual_distance` |
| [L1873](Track45CodeMC.lean#L1873) | lemma | `residual_ker` |
| [L1888](Track45CodeMC.lean#L1888) | theorem | `binary_griesmer` |
| [L1924](Track45CodeMC.lean#L1924) | theorem | `pureVariable_griesmer` |
| [L1932](Track45CodeMC.lean#L1932) | def | `gram` |
| [L1935](Track45CodeMC.lean#L1935) | lemma | `gram_apply` |
| [L1940](Track45CodeMC.lean#L1940) | theorem | `gram_interlacing` |
| [L1977](Track45CodeMC.lean#L1977) | lemma | `restricted_cost` |
| [L1998](Track45CodeMC.lean#L1998) | lemma | `mixed_mask_bound` |
| [L2025](Track45CodeMC.lean#L2025) | theorem | `gram_zero_diagonal` |
| [L2034](Track45CodeMC.lean#L2034) | lemma | `field_polar` |
| [L2072](Track45CodeMC.lean#L2072) | def | `OperandChoices` |
| [L2076](Track45CodeMC.lean#L2076) | theorem | `mixed_gram_code` |
| [L2103](Track45CodeMC.lean#L2103) | def | `chain` |
| [L2110](Track45CodeMC.lean#L2110) | def | `hidden` |
| [L2116](Track45CodeMC.lean#L2116) | def | `outWeight` |
| [L2119](Track45CodeMC.lean#L2119) | def | `twoPairs` |
| [L2121](Track45CodeMC.lean#L2121) | lemma | `chain_depth` |
| [L2124](Track45CodeMC.lean#L2124) | lemma | `hidden_depth` |
| [L2126](Track45CodeMC.lean#L2126) | lemma | `eval_var` |
| [L2135](Track45CodeMC.lean#L2135) | lemma | `eval_add` |
| [L2141](Track45CodeMC.lean#L2141) | lemma | `eval_not` |
| [L2146](Track45CodeMC.lean#L2146) | lemma | `chain_eval` |
| [L2154](Track45CodeMC.lean#L2154) | lemma | `chain_anf` |
| [L2162](Track45CodeMC.lean#L2162) | lemma | `hide_identity` |
| [L2165](Track45CodeMC.lean#L2165) | lemma | `hidden_eval` |
| [L2174](Track45CodeMC.lean#L2174) | lemma | `chain_deriv` |
| [L2181](Track45CodeMC.lean#L2181) | def | `sympRank` |
| [L2184](Track45CodeMC.lean#L2184) | lemma | `sympRank_eq` |
| [L2192](Track45CodeMC.lean#L2192) | lemma | `pairs_quad` |
| [L2197](Track45CodeMC.lean#L2197) | lemma | `pairs_rank` |
| [L2228](Track45CodeMC.lean#L2228) | theorem | `depth3_chain_obstruction` |
| [L2239](Track45CodeMC.lean#L2239) | lemma | `pairs_bias` |
| [L2242](Track45CodeMC.lean#L2242) | theorem | `output_weight_one_obstruction` |

### Track45WalshUpgrade.lean

| Line | Kind | Name |
| --- | --- | --- |
| [L24](Track45WalshUpgrade.lean#L24) | abbrev | `F` |
| [L25](Track45WalshUpgrade.lean#L25) | abbrev | `V` |
| [L26](Track45WalshUpgrade.lean#L26) | abbrev | `Bits` |
| [L27](Track45WalshUpgrade.lean#L27) | abbrev | `Form` |
| [L29](Track45WalshUpgrade.lean#L29) | def | `encode` |
| [L35](Track45WalshUpgrade.lean#L35) | def | `splitVec` |
| [L45](Track45WalshUpgrade.lean#L45) | def | `vc` |
| [L47](Track45WalshUpgrade.lean#L47) | def | `blocks` |
| [L51](Track45WalshUpgrade.lean#L51) | abbrev | `GF` |
| [L53](Track45WalshUpgrade.lean#L53) | def | `fieldVec` |
| [L55](Track45WalshUpgrade.lean#L55) | def | `trProd` |
| [L58](Track45WalshUpgrade.lean#L58) | def | `trGF2kTripleMul` |
| [L62](Track45WalshUpgrade.lean#L62) | def | `dot` |
| [L67](Track45WalshUpgrade.lean#L67) | lemma | `dot_apply` |
| [L69](Track45WalshUpgrade.lean#L69) | lemma | `dot_ne` |
| [L75](Track45WalshUpgrade.lean#L75) | def | `wires` |
| [L78](Track45WalshUpgrade.lean#L78) | def | `lin` |
| [L79](Track45WalshUpgrade.lean#L79) | def | `aff` |
| [L81](Track45WalshUpgrade.lean#L81) | lemma | `aff_eval` |
| [L84](Track45WalshUpgrade.lean#L84) | lemma | `wire_old` |
| [L88](Track45WalshUpgrade.lean#L88) | lemma | `wire_last` |
| [L95](Track45WalshUpgrade.lean#L95) | def | `sign` |
| [L97](Track45WalshUpgrade.lean#L97) | def | `bias` |
| [L98](Track45WalshUpgrade.lean#L98) | def | `walshSum` |
| [L101](Track45WalshUpgrade.lean#L101) | lemma | `sign_flip` |
| [L104](Track45WalshUpgrade.lean#L104) | lemma | `bias_linear` |
| [L115](Track45WalshUpgrade.lean#L115) | lemma | `sign_and` |
| [L121](Track45WalshUpgrade.lean#L121) | lemma | `div_step` |
| [L132](Track45WalshUpgrade.lean#L132) | lemma | `wires_div` |
| [L170](Track45WalshUpgrade.lean#L170) | theorem | `walsh_two_adic_divisibility_mc` |
| [L186](Track45WalshUpgrade.lean#L186) | lemma | `dimV` |
| [L188](Track45WalshUpgrade.lean#L188) | lemma | `small_kernel` |
| [L197](Track45WalshUpgrade.lean#L197) | lemma | `prefix_mask` |
| [L250](Track45WalshUpgrade.lean#L250) | lemma | `zero_mask` |
| [L254](Track45WalshUpgrade.lean#L254) | lemma | `field_separates` |
| [L263](Track45WalshUpgrade.lean#L263) | lemma | `field_bias` |
| [L274](Track45WalshUpgrade.lean#L274) | lemma | `dim_card` |
| [L276](Track45WalshUpgrade.lean#L276) | lemma | `tr_bias` |
| [L295](Track45WalshUpgrade.lean#L295) | def | `split3` |
| [L298](Track45WalshUpgrade.lean#L298) | lemma | `fold_eq` |
| [L305](Track45WalshUpgrade.lean#L305) | def | `fieldMul` |
| [L308](Track45WalshUpgrade.lean#L308) | lemma | `beyond_eval` |
| [L323](Track45WalshUpgrade.lean#L323) | lemma | `masked_field` |
| [L328](Track45WalshUpgrade.lean#L328) | lemma | `beyond_bias` |
| [L351](Track45WalshUpgrade.lean#L351) | lemma | `valuation_floor` |
| [L358](Track45WalshUpgrade.lean#L358) | theorem | `beyondSharpTarget_unrestricted_mc_ge_D_add_2r_sub_3` |
| [L372](Track45WalshUpgrade.lean#L372) | theorem | `beyondSharpTarget_unrestricted_b2_ge_D_add_2r_sub_3` |
| [L379](Track45WalshUpgrade.lean#L379) | theorem | `trGF2kTripleMul_unrestricted_mc_ge_two_k` |
| [L387](Track45WalshUpgrade.lean#L387) | theorem | `trGF2kTripleMul_unrestricted_b2_ge_two_k` |

### Track45.lean

| Line | Kind | Name |
| --- | --- | --- |
| [L22](Track45.lean#L22) | theorem | `track45_master_capstone` |

## Full kernel transcript

Each entry is the output of one `#print axioms` for the fully qualified name shown. The transcript and index are in identical order.

<!-- audit-begin -->
```text
'RhoFloor.Frontier.Track45.wt' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wt_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dim_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cardF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.column_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.plotkin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.shorten' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.shortened_additive_plotkin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.shorten_log' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.binary_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Bil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.altRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pullBilin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.rank_via_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.CostTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.rank_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.iso_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sliceBilin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.maximal_isotropic_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.High' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_swap'' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.add_self_v' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mk_bil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Tri' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Division' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.separate_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.NoZeroPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.division_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cross' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_triple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.ker_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cross_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.tripartite_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trTensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trace_division' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.output' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trace_output' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trace_high' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.affDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.progWireDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mcCircuit_multDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.progLayerCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.layer_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.oneLinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.BilinearLinearDepth2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wire' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.layerFun' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dep_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dep_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dep_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dep_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dep_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.split_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.size_layers' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.depth_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pad' does not depend on any axioms
'RhoFloor.Frontier.Track45.pad_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pad_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gate_access' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.affCoe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mixing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.part' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.baseAff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.expand_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.part_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.low_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.layer_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.layer_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.out_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.IsDeg3Program' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.quad_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.quad_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.first_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.of_pol_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.polar_bil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.diff_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.diff_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wed3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_qa' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_ql' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cube_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.collect_terms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bilinear_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wedge_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.det_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.constant_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.still_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pair_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.general_layer_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.general_depth2_layer1_ge_three_halves_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.first_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.global_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trilinear_rank_ge_fifteen_sevenths_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.rigid_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bilinear_codes' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bilinearLinearDepth2_codeMC_plotkin_all_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.bilinearLinearDepth2_trGF2k' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bilinearLinearDepth2_trF8_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Pairing' does not depend on any axioms
'RhoFloor.Frontier.Track45.Joined' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Joined.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Joined.add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.joined_of_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.polar_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.simple_pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.separate_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.split_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pivot_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pivot_simple' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.quad_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pfaffian_alternative' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pfaffian_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pol_ll' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.simple_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.simple_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.GateCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.contact_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gate_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.collapse_top_gate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.deg3_depth2_pfaffian_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.deg3_depth2_trGF2k' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.general_depth2_trGF2k' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.quad_of_pol' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.single_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.general_depth2_trF4_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Available' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.available_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.available_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.Good' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.extend_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.compile_bilinear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.coord1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.coord2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.coord3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trace_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.entry_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.compile_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sixForms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sixCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.six_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.threeForms' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.threeCoeffs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.three_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bilinearLinearDepth2_trF8_eq_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.general_depth2_trF4_eq_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.peel_monom' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.cubic_of_polyLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.program_of_anf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.log_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pow_twice' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track45.bilinearLinearDepth2_beyond' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trilinear_mod_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.tripartite_codeMC' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trace_depth2_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.unitVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.join' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.R11' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mixed_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.PureVariable' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pure_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pure_mix' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mixed_product' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.maskForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.output_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gfMulBits' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.field_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bil_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pure_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pureVariableIdealQuotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.griesmer' does not depend on any axioms
'RhoFloor.Frontier.Track45.puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.residual_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.residual_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.residual_ker' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.binary_griesmer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pureVariable_griesmer' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gram_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gram_interlacing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.restricted_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mixed_mask_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.gram_zero_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.field_polar' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.OperandChoices' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.mixed_gram_code' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.outWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.twoPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.chain_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.hidden_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.eval_var' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.eval_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.eval_not' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.chain_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.chain_anf' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.hide_identity' does not depend on any axioms
'RhoFloor.Frontier.Track45.hidden_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.chain_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sympRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sympRank_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pairs_quad' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pairs_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.depth3_chain_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.pairs_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.output_weight_one_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.F' does not depend on any axioms
'RhoFloor.Frontier.Track45.V' does not depend on any axioms
'RhoFloor.Frontier.Track45.Bits' does not depend on any axioms
'RhoFloor.Frontier.Track45.Form' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.encode' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.splitVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.vc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.GF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.fieldVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trProd' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.trGF2kTripleMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dot_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dot_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wires' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.lin' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.aff' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.aff_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wire_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wire_last' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sign' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.walshSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sign_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.bias_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.sign_and' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.div_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.wires_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.walsh_two_adic_divisibility_mc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dimV' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.small_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.prefix_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.zero_mask' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.field_separates' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.field_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.dim_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.tr_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.split3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.fold_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.fieldMul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.beyond_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.masked_field' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.beyond_bias' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.valuation_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track45.beyondSharpTarget_unrestricted_mc_ge_D_add_2r_sub_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.beyondSharpTarget_unrestricted_b2_ge_D_add_2r_sub_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.trGF2kTripleMul_unrestricted_mc_ge_two_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.trGF2kTripleMul_unrestricted_b2_ge_two_k' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track45.track45_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
```
<!-- audit-end -->
