# Track 52 · Lean verification record

The Stage 2 base is `cd70003` on `track52/neon-alman-f4-rigidity-and-det-mindeg`, including `44e2194` from main. The three Stage 1 files are checked against `29107c2`. All commands below run from `rhofloor` using the project’s Lean 4.36.0 toolchain. The [brief](BRIEF.md) states the bounds and the [proof draft](PROOF_DRAFT.md) explains the arguments and open cases.

The 17 source modules contain **3,514 lines** and **211 named public declarations**. These comprise 47 theorems, 81 lemmas, 62 definitions, 12 abbreviations and 9 instances. The inventory counts explicit public declarations in the sources, excluding private helpers and compiler-generated names. The entry point [`track52_master_capstone` · Track52.lean:22](../../../RhoFloor/Frontier/Track52.lean#L22) has 45 explicit conjuncts. Both entry packages are available through the umbrella import.

All 17 modules rebuilt with zero warnings. The standalone check reports exactly the three allowed dependencies for 196 declarations, `propext` and `Quot.sound` for 11, only `Quot.sound` for one, and none for three. No declaration uses a dependency outside the allowed set. The independent verifier checks the entire inventory and the captured dependency list. The Lean build and the standalone dependency check are separate from the Python verification.

## Inventory

| Module | Lines | Public | SHA-256 |
| --- | ---: | ---: | --- |
| Track52.lean | 232 | 1 | `037a2c02544769419a1769ef95bf7ccea3ee5669a14d870ace3b7faa270b9708` |
| Track52Affine.lean | 211 | 15 | `913a691b92efae25303e21ad735186269fd53c56636672f626a6c521b9b86e46` |
| Track52Averages.lean | 187 | 10 | `3497cbbe8d75ecaeac1e9a86a8584877b579f0b7332cc9d963ff6616c11c4e1f` |
| Track52Characters.lean | 129 | 37 | `079af45f99dd5b32ec26ea0daf643bd74fa466148ca26d2b2dae1c659d52071f` |
| Track52CubicDimension.lean | 269 | 1 | `c2ed146ac7e5ff7198c1e5443b80543d420edac6e097f7260193153aba0fe3d0` |
| Track52Deficit.lean | 197 | 1 | `d66c0be818ef498b9c0f877dae209ffd93bce4ad15e9e197869aeee969529dc7` |
| Track52Dense.lean | 247 | 13 | `0ef870f784ad2195c8422e48dafd290178b3fa06c6b4bd151cd86f098625ca68` |
| Track52Fourier.lean | 225 | 3 | `19c2711f5d49de67f38e29151c29ffbed7611d5f0a4db48c9ee76d9b2cfb6b9e` |
| Track52MinorIdeal.lean | 212 | 16 | `0383a6f984029f6df4425bb0722e62266aa3dfb6503b10855b624ef6fa224bfd` |
| Track52Reduction.lean | 219 | 19 | `40f9181899c8efd06413555a5e86d12b6c2b7d6f1d35552923e3b07be6bf236b` |
| Track52Signal.lean | 208 | 4 | `c3f332d71dad18ffb1b7b5bf5779bb20c55f31e0657085d7c8adbba7aed43e58` |
| Track52Span.lean | 122 | 10 | `2c54d65bda30124858f907bbe95fbc03b6051aab6ff1e9fb486745df8b362c84` |
| Track52SquareFree.lean | 149 | 26 | `52cf7dcb6a71ed884d143ce16a8aaea5c5744bcd10dd28ff5ff4243cf25fbc7e` |
| Track52SquareFreeDetMinDeg.lean | 258 | 11 | `5d43e5af410f5ec8914c7231a13c8a77b353f5332d69501963706b845efecfd5` |
| Track52SuperLogF2Rigidity.lean | 228 | 19 | `638aadd1663b8d126bb4b208b8fed74ff377b95e62f0197c284e0035c304d573` |
| Track52Tail.lean | 277 | 19 | `bac9ecfb8c0e8628fc244f49881edd9e997dfd8a16e89aa00fea7e9637783a8d` |
| Track52Witnesses.lean | 144 | 6 | `72c77f328581c879944e8ee4594f293ef7d7f1bf41720cfeb1a2369c650a7403` |

### Public declarations in source order

- theorem [`track52_master_capstone` · Track52.lean:22](../../../RhoFloor/Frontier/Track52.lean#L22)
- def [`stack` · Track52Affine.lean:23](../../../RhoFloor/Frontier/Track52Affine.lean#L23)
- lemma [`stack_top` · Track52Affine.lean:25](../../../RhoFloor/Frontier/Track52Affine.lean#L25)
- lemma [`stack_bottom` · Track52Affine.lean:28](../../../RhoFloor/Frontier/Track52Affine.lean#L28)
- def [`AffineRankAvoid` · Track52Affine.lean:31](../../../RhoFloor/Frontier/Track52Affine.lean#L31)
- def [`pivots` · Track52Affine.lean:36](../../../RhoFloor/Frontier/Track52Affine.lean#L36)
- lemma [`pivot_lower` · Track52Affine.lean:38](../../../RhoFloor/Frontier/Track52Affine.lean#L38)
- lemma [`pivot_recover` · Track52Affine.lean:45](../../../RhoFloor/Frontier/Track52Affine.lean#L45)
- theorem [`stack_avoid` · Track52Affine.lean:71](../../../RhoFloor/Frontier/Track52Affine.lean#L71)
- def [`codimTop` · Track52Affine.lean:99](../../../RhoFloor/Frontier/Track52Affine.lean#L99)
- theorem [`affineAvoidCodim1_rect` · Track52Affine.lean:113](../../../RhoFloor/Frontier/Track52Affine.lean#L113)
- def [`affineAvoidCodim1` · Track52Affine.lean:155](../../../RhoFloor/Frontier/Track52Affine.lean#L155)
- theorem [`affineAvoidCodim1_rank` · Track52Affine.lean:159](../../../RhoFloor/Frontier/Track52Affine.lean#L159)
- def [`rankOneTop` · Track52Affine.lean:179](../../../RhoFloor/Frontier/Track52Affine.lean#L179)
- def [`affineAvoidRank1` · Track52Affine.lean:183](../../../RhoFloor/Frontier/Track52Affine.lean#L183)
- theorem [`affineAvoidRank1_rank` · Track52Affine.lean:185](../../../RhoFloor/Frontier/Track52Affine.lean#L185)
- def [`avg` · Track52Averages.lean:24](../../../RhoFloor/Frontier/Track52Averages.lean#L24)
- def [`normInnerG` · Track52Averages.lean:26](../../../RhoFloor/Frontier/Track52Averages.lean#L26)
- lemma [`avg_mono` · Track52Averages.lean:28](../../../RhoFloor/Frontier/Track52Averages.lean#L28)
- lemma [`avg_const` · Track52Averages.lean:31](../../../RhoFloor/Frontier/Track52Averages.lean#L31)
- lemma [`avg_swap` · Track52Averages.lean:34](../../../RhoFloor/Frontier/Track52Averages.lean#L34)
- lemma [`avg_pair` · Track52Averages.lean:39](../../../RhoFloor/Frontier/Track52Averages.lean#L39)
- lemma [`avg_tensor` · Track52Averages.lean:44](../../../RhoFloor/Frontier/Track52Averages.lean#L44)
- theorem [`rat_even_pow_tangent` · Track52Averages.lean:63](../../../RhoFloor/Frontier/Track52Averages.lean#L63)
- lemma [`avg_even_pow` · Track52Averages.lean:85](../../../RhoFloor/Frontier/Track52Averages.lean#L85)
- theorem [`small_output_overlap_rat` · Track52Averages.lean:151](../../../RhoFloor/Frontier/Track52Averages.lean#L151)
- abbrev [`F4` · Track52Characters.lean:21](../../../RhoFloor/Frontier/Track52Characters.lean#L21)
- abbrev [`EisensteinQ` · Track52Characters.lean:22](../../../RhoFloor/Frontier/Track52Characters.lean#L22)
- abbrev [`V3` · Track52Characters.lean:23](../../../RhoFloor/Frontier/Track52Characters.lean#L23)
- instance [`f4Irred` · Track52Characters.lean:25](../../../RhoFloor/Frontier/Track52Characters.lean#L25)
- instance [`f4Finite` · Track52Characters.lean:26](../../../RhoFloor/Frontier/Track52Characters.lean#L26)
- lemma [`f4_card` · Track52Characters.lean:28](../../../RhoFloor/Frontier/Track52Characters.lean#L28)
- lemma [`v3_card` · Track52Characters.lean:31](../../../RhoFloor/Frontier/Track52Characters.lean#L31)
- def [`f4Omega` · Track52Characters.lean:34](../../../RhoFloor/Frontier/Track52Characters.lean#L34)
- def [`f4OmegaPow` · Track52Characters.lean:35](../../../RhoFloor/Frontier/Track52Characters.lean#L35)
- def [`psiF4` · Track52Characters.lean:36](../../../RhoFloor/Frontier/Track52Characters.lean#L36)
- lemma [`f4OmegaPow_add` · Track52Characters.lean:38](../../../RhoFloor/Frontier/Track52Characters.lean#L38)
- lemma [`f4_double` · Track52Characters.lean:41](../../../RhoFloor/Frontier/Track52Characters.lean#L41)
- lemma [`psiF4_add` · Track52Characters.lean:45](../../../RhoFloor/Frontier/Track52Characters.lean#L45)
- lemma [`sum_z3` · Track52Characters.lean:51](../../../RhoFloor/Frontier/Track52Characters.lean#L51)
- lemma [`psiF4_unit_sum` · Track52Characters.lean:56](../../../RhoFloor/Frontier/Track52Characters.lean#L56)
- def [`conj` · Track52Characters.lean:62](../../../RhoFloor/Frontier/Track52Characters.lean#L62)
- def [`normSq` · Track52Characters.lean:63](../../../RhoFloor/Frontier/Track52Characters.lean#L63)
- abbrev [`ofRat` · Track52Characters.lean:64](../../../RhoFloor/Frontier/Track52Characters.lean#L64)
- def [`zetaPow` · Track52Characters.lean:65](../../../RhoFloor/Frontier/Track52Characters.lean#L65)
- lemma [`zetaPow_add` · Track52Characters.lean:68](../../../RhoFloor/Frontier/Track52Characters.lean#L68)
- lemma [`eisenstein_three_point_dft` · Track52Characters.lean:71](../../../RhoFloor/Frontier/Track52Characters.lean#L71)
- def [`coeff3` · Track52Characters.lean:76](../../../RhoFloor/Frontier/Track52Characters.lean#L76)
- lemma [`dft_weights` · Track52Characters.lean:78](../../../RhoFloor/Frontier/Track52Characters.lean#L78)
- theorem [`trace16_subfield_collapse` · Track52Characters.lean:84](../../../RhoFloor/Frontier/Track52Characters.lean#L84)
- def [`dftF3F4` · Track52Characters.lean:93](../../../RhoFloor/Frontier/Track52Characters.lean#L93)
- def [`HasRectRankLe` · Track52Characters.lean:96](../../../RhoFloor/Frontier/Track52Characters.lean#L96)
- def [`rectSparsity` · Track52Characters.lean:99](../../../RhoFloor/Frontier/Track52Characters.lean#L99)
- abbrev [`Frame` · Track52Characters.lean:102](../../../RhoFloor/Frontier/Track52Characters.lean#L102)
- abbrev [`Good` · Track52Characters.lean:104](../../../RhoFloor/Frontier/Track52Characters.lean#L104)
- abbrev [`ProbeF4` · Track52Characters.lean:105](../../../RhoFloor/Frontier/Track52Characters.lean#L105)
- def [`col` · Track52Characters.lean:107](../../../RhoFloor/Frontier/Track52Characters.lean#L107)
- lemma [`frame_sum` · Track52Characters.lean:109](../../../RhoFloor/Frontier/Track52Characters.lean#L109)
- def [`probeSpan` · Track52Characters.lean:112](../../../RhoFloor/Frontier/Track52Characters.lean#L112)
- def [`signedVec` · Track52Characters.lean:114](../../../RhoFloor/Frontier/Track52Characters.lean#L114)
- def [`probeVec` · Track52Characters.lean:117](../../../RhoFloor/Frontier/Track52Characters.lean#L117)
- lemma [`psi_sum` · Track52Characters.lean:119](../../../RhoFloor/Frontier/Track52Characters.lean#L119)
- lemma [`probe_unit` · Track52Characters.lean:126](../../../RhoFloor/Frontier/Track52Characters.lean#L126)
- theorem [`indicator_gap_332_exact` · Track52CubicDimension.lean:264](../../../RhoFloor/Frontier/Track52CubicDimension.lean#L264)
- theorem [`indicator_gap_332` · Track52Deficit.lean:186](../../../RhoFloor/Frontier/Track52Deficit.lean#L186)
- def [`Reduction.neighbors` · Track52Dense.lean:22](../../../RhoFloor/Frontier/Track52Dense.lean#L22)
- lemma [`Reduction.low_col` · Track52Dense.lean:25](../../../RhoFloor/Frontier/Track52Dense.lean#L25)
- lemma [`Reduction.mem_neighbors` · Track52Dense.lean:44](../../../RhoFloor/Frontier/Track52Dense.lean#L44)
- lemma [`Reduction.neighbors_card` · Track52Dense.lean:47](../../../RhoFloor/Frontier/Track52Dense.lean#L47)
- lemma [`Reduction.split_row` · Track52Dense.lean:52](../../../RhoFloor/Frontier/Track52Dense.lean#L52)
- lemma [`Reduction.split_col` · Track52Dense.lean:71](../../../RhoFloor/Frontier/Track52Dense.lean#L71)
- lemma [`Reduction.lift_top` · Track52Dense.lean:82](../../../RhoFloor/Frontier/Track52Dense.lean#L82)
- lemma [`Reduction.full` · Track52Dense.lean:93](../../../RhoFloor/Frontier/Track52Dense.lean#L93)
- theorem [`Reduction.zrow_le_one_elimination` · Track52Dense.lean:103](../../../RhoFloor/Frontier/Track52Dense.lean#L103)
- lemma [`Reduction.many_neighbors` · Track52Dense.lean:156](../../../RhoFloor/Frontier/Track52Dense.lean#L156)
- lemma [`Reduction.lift_many` · Track52Dense.lean:165](../../../RhoFloor/Frontier/Track52Dense.lean#L165)
- theorem [`Reduction.top_near` · Track52Dense.lean:177](../../../RhoFloor/Frontier/Track52Dense.lean#L177)
- lemma [`Reduction.rank_one_zero` · Track52Dense.lean:212](../../../RhoFloor/Frontier/Track52Dense.lean#L212)
- def [`amplitude` · Track52Fourier.lean:65](../../../RhoFloor/Frontier/Track52Fourier.lean#L65)
- theorem [`subspace_fourier_weight_f4` · Track52Fourier.lean:96](../../../RhoFloor/Frontier/Track52Fourier.lean#L96)
- theorem [`overlap_bound_f4` · Track52Fourier.lean:207](../../../RhoFloor/Frontier/Track52Fourier.lean#L207)
- def [`pairing` · Track52MinorIdeal.lean:20](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L20)
- lemma [`pair_term` · Track52MinorIdeal.lean:25](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L25)
- lemma [`annihilate` · Track52MinorIdeal.lean:33](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L33)
- lemma [`apply_minor` · Track52MinorIdeal.lean:51](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L51)
- lemma [`sf_restrict` · Track52MinorIdeal.lean:104](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L104)
- abbrev [`SFQuot` · Track52MinorIdeal.lean:141](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L141)
- def [`qX` · Track52MinorIdeal.lean:143](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L143)
- lemma [`q_nil` · Track52MinorIdeal.lean:146](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L146)
- lemma [`q_minor` · Track52MinorIdeal.lean:151](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L151)
- lemma [`q_mem` · Track52MinorIdeal.lean:170](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L170)
- lemma [`sf_of_top` · Track52MinorIdeal.lean:175](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L175)
- def [`scalarSF` · Track52MinorIdeal.lean:182](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L182)
- theorem [`sfMinorIdeal_rect_lift` · Track52MinorIdeal.lean:189](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L189)
- theorem [`sfMinorIdeal_k_eq_m_sub_1` · Track52MinorIdeal.lean:197](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L197)
- theorem [`sfMinorIdeal_k_eq_m_sub_2` · Track52MinorIdeal.lean:201](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L201)
- theorem [`sfMinorIdeal_k_eq_1` · Track52MinorIdeal.lean:206](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L206)
- def [`Reduction.mono` · Track52Reduction.lean:24](../../../RhoFloor/Frontier/Track52Reduction.lean#L24)
- def [`Reduction.NilSq` · Track52Reduction.lean:26](../../../RhoFloor/Frontier/Track52Reduction.lean#L26)
- def [`Reduction.Word` · Track52Reduction.lean:29](../../../RhoFloor/Frontier/Track52Reduction.lean#L29)
- lemma [`Reduction.word_of` · Track52Reduction.lean:32](../../../RhoFloor/Frontier/Track52Reduction.lean#L32)
- lemma [`Reduction.Word.weaken` · Track52Reduction.lean:35](../../../RhoFloor/Frontier/Track52Reduction.lean#L35)
- lemma [`Reduction.word_one` · Track52Reduction.lean:41](../../../RhoFloor/Frontier/Track52Reduction.lean#L41)
- lemma [`Reduction.word_x` · Track52Reduction.lean:44](../../../RhoFloor/Frontier/Track52Reduction.lean#L44)
- lemma [`Reduction.overlap_zero` · Track52Reduction.lean:49](../../../RhoFloor/Frontier/Track52Reduction.lean#L49)
- lemma [`Reduction.Word.times` · Track52Reduction.lean:55](../../../RhoFloor/Frontier/Track52Reduction.lean#L55)
- lemma [`Reduction.word_prod` · Track52Reduction.lean:65](../../../RhoFloor/Frontier/Track52Reduction.lean#L65)
- def [`Reduction.Test` · Track52Reduction.lean:78](../../../RhoFloor/Frontier/Track52Reduction.lean#L78)
- def [`Reduction.Top` · Track52Reduction.lean:83](../../../RhoFloor/Frontier/Track52Reduction.lean#L83)
- lemma [`Reduction.Test.strip` · Track52Reduction.lean:86](../../../RhoFloor/Frontier/Track52Reduction.lean#L86)
- lemma [`Reduction.top_zero` · Track52Reduction.lean:93](../../../RhoFloor/Frontier/Track52Reduction.lean#L93)
- def [`Reduction.row` · Track52Reduction.lean:102](../../../RhoFloor/Frontier/Track52Reduction.lean#L102)
- lemma [`Reduction.word_row` · Track52Reduction.lean:104](../../../RhoFloor/Frontier/Track52Reduction.lean#L104)
- lemma [`Reduction.row_kill` · Track52Reduction.lean:109](../../../RhoFloor/Frontier/Track52Reduction.lean#L109)
- theorem [`Reduction.RowMinorReduction` · Track52Reduction.lean:132](../../../RhoFloor/Frontier/Track52Reduction.lean#L132)
- theorem [`Reduction.TwoTermSwap` · Track52Reduction.lean:163](../../../RhoFloor/Frontier/Track52Reduction.lean#L163)
- theorem [`correlation_lower_bound_f4` · Track52Signal.lean:79](../../../RhoFloor/Frontier/Track52Signal.lean#L79)
- lemma [`outputs_le` · Track52Signal.lean:114](../../../RhoFloor/Frontier/Track52Signal.lean#L114)
- theorem [`dftF3F4_superlog_rigid_f4` · Track52Signal.lean:176](../../../RhoFloor/Frontier/Track52Signal.lean#L176)
- theorem [`dftF3F4_high_error` · Track52Signal.lean:193](../../../RhoFloor/Frontier/Track52Signal.lean#L193)
- abbrev [`Vec` · Track52Span.lean:21](../../../RhoFloor/Frontier/Track52Span.lean#L21)
- abbrev [`Plane` · Track52Span.lean:22](../../../RhoFloor/Frontier/Track52Span.lean#L22)
- def [`qBinom2` · Track52Span.lean:25](../../../RhoFloor/Frontier/Track52Span.lean#L25)
- def [`containsSpace` · Track52Span.lean:29](../../../RhoFloor/Frontier/Track52Span.lean#L29)
- def [`rcIndicator` · Track52Span.lean:32](../../../RhoFloor/Frontier/Track52Span.lean#L32)
- def [`rowColSpan` · Track52Span.lean:36](../../../RhoFloor/Frontier/Track52Span.lean#L36)
- lemma [`row_col_sum` · Track52Span.lean:61](../../../RhoFloor/Frontier/Track52Span.lean#L61)
- theorem [`row_col_span_deficit` · Track52Span.lean:68](../../../RhoFloor/Frontier/Track52Span.lean#L68)
- lemma [`plane_count_le` · Track52Span.lean:85](../../../RhoFloor/Frontier/Track52Span.lean#L85)
- def [`singularCubics` · Track52Span.lean:111](../../../RhoFloor/Frontier/Track52Span.lean#L111)
- abbrev [`Edges` · Track52SquareFree.lean:18](../../../RhoFloor/Frontier/Track52SquareFree.lean#L18)
- def [`SFPoly` · Track52SquareFree.lean:21](../../../RhoFloor/Frontier/Track52SquareFree.lean#L21)
- instance [`SFPoly.additive` · Track52SquareFree.lean:27](../../../RhoFloor/Frontier/Track52SquareFree.lean#L27)
- def [`SFPoly.term` · Track52SquareFree.lean:29](../../../RhoFloor/Frontier/Track52SquareFree.lean#L29)
- def [`SFPoly.coeff` · Track52SquareFree.lean:31](../../../RhoFloor/Frontier/Track52SquareFree.lean#L31)
- lemma [`SFPoly.coeff_term` · Track52SquareFree.lean:36](../../../RhoFloor/Frontier/Track52SquareFree.lean#L36)
- lemma [`SFPoly.term_zero` · Track52SquareFree.lean:39](../../../RhoFloor/Frontier/Track52SquareFree.lean#L39)
- lemma [`SFPoly.decomp` · Track52SquareFree.lean:41](../../../RhoFloor/Frontier/Track52SquareFree.lean#L41)
- instance [`SFPoly.one` · Track52SquareFree.lean:46](../../../RhoFloor/Frontier/Track52SquareFree.lean#L46)
- instance [`SFPoly.mult` · Track52SquareFree.lean:49](../../../RhoFloor/Frontier/Track52SquareFree.lean#L49)
- lemma [`SFPoly.comm` · Track52SquareFree.lean:52](../../../RhoFloor/Frontier/Track52SquareFree.lean#L52)
- lemma [`SFPoly.distrib` · Track52SquareFree.lean:59](../../../RhoFloor/Frontier/Track52SquareFree.lean#L59)
- lemma [`SFPoly.term_mul` · Track52SquareFree.lean:84](../../../RhoFloor/Frontier/Track52SquareFree.lean#L84)
- lemma [`SFPoly.assoc` · Track52SquareFree.lean:96](../../../RhoFloor/Frontier/Track52SquareFree.lean#L96)
- lemma [`SFPoly.unit` · Track52SquareFree.lean:105](../../../RhoFloor/Frontier/Track52SquareFree.lean#L105)
- instance [`SFPoly.ring` · Track52SquareFree.lean:111](../../../RhoFloor/Frontier/Track52SquareFree.lean#L111)
- def [`sfMonomial` · Track52SquareFree.lean:116](../../../RhoFloor/Frontier/Track52SquareFree.lean#L116)
- lemma [`sf_mul` · Track52SquareFree.lean:118](../../../RhoFloor/Frontier/Track52SquareFree.lean#L118)
- def [`sfX` · Track52SquareFree.lean:122](../../../RhoFloor/Frontier/Track52SquareFree.lean#L122)
- lemma [`sf_sq` · Track52SquareFree.lean:125](../../../RhoFloor/Frontier/Track52SquareFree.lean#L125)
- lemma [`sf_prod` · Track52SquareFree.lean:128](../../../RhoFloor/Frontier/Track52SquareFree.lean#L128)
- def [`minor` · Track52SquareFree.lean:134](../../../RhoFloor/Frontier/Track52SquareFree.lean#L134)
- def [`sfMinor` · Track52SquareFree.lean:137](../../../RhoFloor/Frontier/Track52SquareFree.lean#L137)
- def [`sfMinorIdeal` · Track52SquareFree.lean:140](../../../RhoFloor/Frontier/Track52SquareFree.lean#L140)
- def [`SFTop` · Track52SquareFree.lean:143](../../../RhoFloor/Frontier/Track52SquareFree.lean#L143)
- lemma [`sf_upward` · Track52SquareFree.lean:146](../../../RhoFloor/Frontier/Track52SquareFree.lean#L146)
- theorem [`parity_degree_floor` · Track52SquareFreeDetMinDeg.lean:46](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L46)
- def [`moment` · Track52SquareFreeDetMinDeg.lean:54](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L54)
- theorem [`sfMinorIdeal_top_implies_detMinDeg` · Track52SquareFreeDetMinDeg.lean:150](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L150)
- theorem [`detMinDeg_m_sub_2` · Track52SquareFreeDetMinDeg.lean:176](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L176)
- theorem [`detMinDeg_four_all_k` · Track52SquareFreeDetMinDeg.lean:182](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L182)
- theorem [`variety_cut_mm_output_non_erasure_sharp_le4` · Track52SquareFreeDetMinDeg.lean:190](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L190)
- theorem [`variety_cut_mm_output_non_erasure_sharp_four` · Track52SquareFreeDetMinDeg.lean:205](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L205)
- theorem [`sfMinorIdeal_zrow_or_col` · Track52SquareFreeDetMinDeg.lean:228](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L228)
- theorem [`sfMinorIdeal_k_eq_0` · Track52SquareFreeDetMinDeg.lean:246](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L246)
- theorem [`detMinDeg_m_sub_1` · Track52SquareFreeDetMinDeg.lean:249](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L249)
- theorem [`detMinDeg_k_eq_1` · Track52SquareFreeDetMinDeg.lean:255](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L255)
- def [`phi2Entry` · Track52SuperLogF2Rigidity.lean:22](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L22)
- def [`blockIndex` · Track52SuperLogF2Rigidity.lean:26](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L26)
- def [`regLift` · Track52SuperLogF2Rigidity.lean:30](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L30)
- def [`regLiftDftF3F4` · Track52SuperLogF2Rigidity.lean:36](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L36)
- theorem [`fieldExtension_rigidity_lower` · Track52SuperLogF2Rigidity.lean:97](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L97)
- theorem [`regLiftDftF3F4_isRigidMatrix_f2` · Track52SuperLogF2Rigidity.lean:113](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L113)
- theorem [`regLiftDftF3F4_high_error` · Track52SuperLogF2Rigidity.lean:124](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L124)
- def [`padBinary` · Track52SuperLogF2Rigidity.lean:135](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L135)
- def [`paddedDft` · Track52SuperLogF2Rigidity.lean:156](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L156)
- theorem [`paddedDft_isRigidMatrix_f2` · Track52SuperLogF2Rigidity.lean:158](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L158)
- theorem [`hasRectRankLe_iff_rank_le` · Track52SuperLogF2Rigidity.lean:175](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L175)
- theorem [`dftF3F4_rank_floor` · Track52SuperLogF2Rigidity.lean:200](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L200)
- theorem [`f4OmegaPow_units` · Track52SuperLogF2Rigidity.lean:206](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L206)
- abbrev [`F16` · Track52SuperLogF2Rigidity.lean:210](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L210)
- instance [`f16Irred` · Track52SuperLogF2Rigidity.lean:212](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L212)
- instance [`f16Finite` · Track52SuperLogF2Rigidity.lean:216](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L216)
- lemma [`f16_card` · Track52SuperLogF2Rigidity.lean:219](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L219)
- def [`psi16` · Track52SuperLogF2Rigidity.lean:222](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L222)
- theorem [`trace16_constant_phase` · Track52SuperLogF2Rigidity.lean:224](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L224)
- def [`frameEquiv` · Track52Tail.lean:21](../../../RhoFloor/Frontier/Track52Tail.lean#L21)
- instance [`frameFinite` · Track52Tail.lean:24](../../../RhoFloor/Frontier/Track52Tail.lean#L24)
- lemma [`avg_equiv` · Track52Tail.lean:26](../../../RhoFloor/Frontier/Track52Tail.lean#L26)
- lemma [`col_equiv` · Track52Tail.lean:31](../../../RhoFloor/Frontier/Track52Tail.lean#L31)
- lemma [`avg_col` · Track52Tail.lean:34](../../../RhoFloor/Frontier/Track52Tail.lean#L34)
- def [`indic` · Track52Tail.lean:38](../../../RhoFloor/Frontier/Track52Tail.lean#L38)
- lemma [`indic_nonneg` · Track52Tail.lean:40](../../../RhoFloor/Frontier/Track52Tail.lean#L40)
- lemma [`avg_indic` · Track52Tail.lean:42](../../../RhoFloor/Frontier/Track52Tail.lean#L42)
- lemma [`raw_tail` · Track52Tail.lean:118](../../../RhoFloor/Frontier/Track52Tail.lean#L118)
- lemma [`bad_frames` · Track52Tail.lean:147](../../../RhoFloor/Frontier/Track52Tail.lean#L147)
- def [`loss` · Track52Tail.lean:164](../../../RhoFloor/Frontier/Track52Tail.lean#L164)
- lemma [`loss_nonneg` · Track52Tail.lean:166](../../../RhoFloor/Frontier/Track52Tail.lean#L166)
- lemma [`loss_half` · Track52Tail.lean:169](../../../RhoFloor/Frontier/Track52Tail.lean#L169)
- lemma [`good_nonempty` · Track52Tail.lean:174](../../../RhoFloor/Frontier/Track52Tail.lean#L174)
- lemma [`split_frames` · Track52Tail.lean:179](../../../RhoFloor/Frontier/Track52Tail.lean#L179)
- theorem [`subspace_intersection_tail_f3` · Track52Tail.lean:194](../../../RhoFloor/Frontier/Track52Tail.lean#L194)
- lemma [`avg_sum` · Track52Tail.lean:235](../../../RhoFloor/Frontier/Track52Tail.lean#L235)
- lemma [`avg_mul` · Track52Tail.lean:240](../../../RhoFloor/Frontier/Track52Tail.lean#L240)
- theorem [`high_moment_overlap_f4` · Track52Tail.lean:245](../../../RhoFloor/Frontier/Track52Tail.lean#L245)
- def [`ut44` · Track52Witnesses.lean:20](../../../RhoFloor/Frontier/Track52Witnesses.lean#L20)
- theorem [`ut44_avoid` · Track52Witnesses.lean:35](../../../RhoFloor/Frontier/Track52Witnesses.lean#L35)
- def [`ut45` · Track52Witnesses.lean:59](../../../RhoFloor/Frontier/Track52Witnesses.lean#L59)
- theorem [`ut45_avoid` · Track52Witnesses.lean:75](../../../RhoFloor/Frontier/Track52Witnesses.lean#L75)
- def [`ut55` · Track52Witnesses.lean:100](../../../RhoFloor/Frontier/Track52Witnesses.lean#L100)
- theorem [`ut55_avoid` · Track52Witnesses.lean:118](../../../RhoFloor/Frontier/Track52Witnesses.lean#L118)

## Build transcript

```bash
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake build RhoFloor.RangeAvoidanceDeepFloor RhoFloor.Frontier.Track48VarietyMM RhoFloor.Frontier.Track52
```

```text
Running as unit: run-p2838626-i19582488.scope; invocation ID: 812ab6e98a644500907c3329d9b8d6ef
✔ [6964/6996] Built RhoFloor.Frontier.Track52Averages (2.3s)
✔ [6972/7008] Built RhoFloor.Frontier.Track52Characters (1.5s)
✔ [6977/7012] Built RhoFloor.Frontier.Track52Fourier (1.5s)
✔ [6984/7022] Built RhoFloor.Frontier.Track52Tail (1.5s)
✔ [6987/7022] Built RhoFloor.Frontier.Track52SquareFree (1.1s)
✔ [6992/7022] Built RhoFloor.Frontier.Track52Signal (2.9s)
✔ [6995/7022] Built RhoFloor.Frontier.Track52Reduction (1.1s)
✔ [6998/7022] Built RhoFloor.Frontier.Track52SuperLogF2Rigidity (2.3s)
✔ [7003/7022] Built RhoFloor.Frontier.Track52Dense (1.5s)
✔ [7005/7022] Built RhoFloor.Frontier.Track52MinorIdeal (1.4s)
✔ [7009/7022] Built RhoFloor.Frontier.Track52Span (1.7s)
✔ [7010/7022] Built RhoFloor.Frontier.Track52Affine (2.0s)
✔ [7013/7022] Built RhoFloor.Frontier.Track52Deficit (6.1s)
✔ [7014/7022] Built RhoFloor.Frontier.Track52Witnesses (17s)
✔ [7017/7022] Built RhoFloor.Frontier.Track52CubicDimension (1.6s)
✔ [7019/7022] Built RhoFloor.Frontier.Track52SquareFreeDetMinDeg (1.5s)
✔ [7021/7022] Built RhoFloor.Frontier.Track52 (1.0s)
Build completed successfully (7022 jobs).
```

## Dependency transcript

The first command recreates the standalone file with one umbrella import and 211 fully qualified `#print axioms` commands. The second command checks it. The temporary input is reproducible from the verifier.

```bash
taskset -c 4 python3 -W error -B sketches/frontier_tracks/track52_neon_alman_f4_rigidity_and_det_mindeg/verify_track52.py --audit-input > Check52.lean
systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 4 env LEAN_NUM_THREADS=1 lake env lean Check52.lean
```

```text
Running as unit: run-p2843374-i19582752.scope; invocation ID: 1bb7de63c43643a6bf5aded251f09177
'RhoFloor.Frontier.Track52.track52_master_capstone' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.stack' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.stack_top' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.stack_bottom' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.AffineRankAvoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.pivots' depends on axioms: [Quot.sound]
'RhoFloor.Frontier.Track52.pivot_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.pivot_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.stack_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.codimTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.affineAvoidCodim1_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.affineAvoidCodim1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.affineAvoidCodim1_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.rankOneTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.affineAvoidRank1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.affineAvoidRank1_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.normInnerG' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_tensor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.rat_even_pow_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_even_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.small_output_overlap_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.F4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.EisensteinQ' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.V3' does not depend on any axioms
'RhoFloor.Frontier.Track52.f4Irred' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4Finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.v3_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4Omega' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4OmegaPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.psiF4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4OmegaPow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4_double' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.psiF4_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sum_z3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.psiF4_unit_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.normSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ofRat' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.zetaPow' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.zetaPow_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.eisenstein_three_point_dft' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.coeff3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.dft_weights' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.trace16_subfield_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.dftF3F4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.HasRectRankLe' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.rectSparsity' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Good' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ProbeF4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.col' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.frame_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.probeSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.signedVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.probeVec' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.psi_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.probe_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.indicator_gap_332_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.indicator_gap_332' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.low_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.mem_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.neighbors_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.split_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.split_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.lift_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.full' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.zrow_le_one_elimination' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.many_neighbors' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.lift_many' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.top_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.rank_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.amplitude' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.subspace_fourier_weight_f4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.overlap_bound_f4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.pair_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.annihilate' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.apply_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sf_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFQuot' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.qX' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.q_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.q_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.q_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sf_of_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.scalarSF' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_rect_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_k_eq_m_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_k_eq_m_sub_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_k_eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.mono' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.NilSq' does not depend on any axioms
'RhoFloor.Frontier.Track52.Reduction.Word' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.word_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.Word.weaken' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.word_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.word_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.overlap_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.Word.times' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.word_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.Test' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.Top' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.Test.strip' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.top_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.row' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.word_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.row_kill' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.RowMinorReduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Reduction.TwoTermSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.correlation_lower_bound_f4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.outputs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.dftF3F4_superlog_rigid_f4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.dftF3F4_high_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Vec' does not depend on any axioms
'RhoFloor.Frontier.Track52.Plane' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.qBinom2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.containsSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.rcIndicator' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.rowColSpan' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.row_col_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.row_col_span_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.plane_count_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.singularCubics' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.Edges' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.additive' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.coeff' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.coeff_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.term_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.decomp' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.one' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.mult' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.distrib' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.term_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFPoly.ring' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMonomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sf_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfX' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sf_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sf_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.minor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.SFTop' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sf_upward' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.parity_degree_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_top_implies_detMinDeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track52.detMinDeg_m_sub_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.detMinDeg_four_all_k' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.variety_cut_mm_output_non_erasure_sharp_le4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track52.variety_cut_mm_output_non_erasure_sharp_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_zrow_or_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.sfMinorIdeal_k_eq_0' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.detMinDeg_m_sub_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.detMinDeg_k_eq_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.phi2Entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.blockIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.regLift' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.regLiftDftF3F4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.fieldExtension_rigidity_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.regLiftDftF3F4_isRigidMatrix_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.regLiftDftF3F4_high_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.padBinary' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.paddedDft' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.paddedDft_isRigidMatrix_f2' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.hasRectRankLe_iff_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.dftF3F4_rank_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f4OmegaPow_units' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.F16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f16Irred' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f16Finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.f16_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.psi16' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.trace16_constant_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.frameEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.frameFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.col_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.indic' depends on axioms: [propext, Quot.sound]
'RhoFloor.Frontier.Track52.indic_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_indic' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.raw_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.bad_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.loss_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.good_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.split_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.subspace_intersection_tail_f3' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.avg_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.high_moment_overlap_f4' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ut44' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ut44_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ut45' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ut45_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ut55' depends on axioms: [propext, Classical.choice, Quot.sound]
'RhoFloor.Frontier.Track52.ut55_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Independent verifier

```bash
taskset -c 4 python3 -W error -B sketches/frontier_tracks/track52_neon_alman_f4_rigidity_and_det_mindeg/verify_track52.py
```

```text
A1 / N52.A1  F4, both lift columns, exact Eisenstein DFT, weights 1:4:4, F16 trace OK
A2-A5  rational tangent and moments, signed sampling, all 78 probes and 6084 overlaps OK
A6  both thresholds for every residue mod 8, m >= 24 and m >= 48, transfer and padding OK
B1-B5  SFPoly, RowMinorReduction, TwoTermSwap and 11440 degree-nine monomials over Z OK
B6  square and rectangular D_m, rank-one M(z,X), all 256 + 1024 + 1024 UT points OK
N52.B1  rank 13, cubic nullity 130 - 116 = 14, extra cubic and all 330 flats OK
Sources  17 modules, 3514 lines, 211 public declarations, 45 conjuncts OK
Hygiene  zero forbidden tokens or local URLs, rational direct imports, three Stage 1 blobs OK
Documentation  line anchors, source digests, inventory and dependency whitelist OK
```
