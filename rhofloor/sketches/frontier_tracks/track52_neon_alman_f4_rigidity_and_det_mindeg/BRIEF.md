# Track 52 · Stage 2 results

Import `RhoFloor.Frontier.Track52`. The 45 explicit conjuncts of [`track52_master_capstone` · Track52.lean:22](../../../RhoFloor/Frontier/Track52.lean#L22) live in namespace `RhoFloor.Frontier.Track52`. The two package entry points are `Track52SuperLogF2Rigidity` and `Track52SquareFreeDetMinDeg`. The [proof](PROOF_DRAFT.md) and [build and audit record](TRACK52_LEAN_STATUS.md) give the details.

## Constant-fraction rigidity

Let `v = 3^m` and `D = 2v`. Each row below says that **every** change of at most the indicated number of entries leaves rank strictly above the stated bound. All divisions of natural numbers round down.

| Construction | Range | Rank bound | Changes allowed | Lean |
| --- | --- | --- | --- | --- |
| Ternary Fourier matrix over F₄ | m ≥ 24 | m²/16 | v²/50 | [`dftF3F4_superlog_rigid_f4` · Track52Signal.lean:176](../../../RhoFloor/Frontier/Track52Signal.lean#L176) and [`dftF3F4_rank_floor` · Track52SuperLogF2Rigidity.lean:200](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L200) |
| Binary lift | m ≥ 24 | m²/16 | D²/100 | [`regLiftDftF3F4_isRigidMatrix_f2` · Track52SuperLogF2Rigidity.lean:113](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L113) |
| Ternary Fourier matrix over F₄ | m ≥ 48 | m²/30 | v²/10 | [`dftF3F4_high_error` · Track52Signal.lean:193](../../../RhoFloor/Frontier/Track52Signal.lean#L193) |
| Binary lift | m ≥ 48 | m²/30 | D²/20 | [`regLiftDftF3F4_high_error` · Track52SuperLogF2Rigidity.lean:124](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L124) |
| Zero-padded binary lift | N ≥ 2·3²⁴, m = ⌊log₃ ⌊N/2⌋⌋ | m²/16 | N²/900 | [`paddedDft_isRigidMatrix_f2` · Track52SuperLogF2Rigidity.lean:158](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L158) |

The binary conclusions use `RangeAvoidanceDeepFloor.IsRigidMatrix` directly. [`fieldExtension_rigidity_lower` · Track52SuperLogF2Rigidity.lean:97](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L97) decodes the two columns of each block separately. [`blockIndex` · Track52SuperLogF2Rigidity.lean:26](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L26) uses base-three enumeration. The estimates use rational arithmetic and quadratic algebras. No Track 50 dependency, executable complexity bound or historical priority claim is needed.

**N52.A1** falsifies the unrestricted phase argument. [`trace16_subfield_collapse` · Track52Characters.lean:84](../../../RhoFloor/Frontier/Track52Characters.lean#L84) and [`trace16_constant_phase` · Track52SuperLogF2Rigidity.lean:224](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L224) give zero trace and a constant sign on the order-three subgroup of a concrete 16-element field.

## Determinantal degree and matrix multiplication

For `0 ≤ k < m ≤ n`, [`sfMinorIdeal_top_implies_detMinDeg` · Track52SquareFreeDetMinDeg.lean:150](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L150) converts degree-`kn+1` minor ideal membership over F₂ into Track 48’s `ExactDegree (detSet m n k) (n*(m-k))`. Degree uses Track 23’s iterated differences. The following **ideal identities hold over every commutative ring**. Boolean minimum degree is a statement over F₂.

- [`sfMinorIdeal_rect_lift` · Track52MinorIdeal.lean:189](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L189) reduces `m < n` to width `n-1` at the same k. [`sfMinorIdeal_zrow_or_col` · Track52SquareFreeDetMinDeg.lean:228](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L228) reduces a square with at most one missing position in some row or column to the smaller square at rank parameter one less.
- The unconditional cases are [`sfMinorIdeal_k_eq_0` · Track52SquareFreeDetMinDeg.lean:246](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L246), [`sfMinorIdeal_k_eq_1` · Track52MinorIdeal.lean:206](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L206), [`sfMinorIdeal_k_eq_m_sub_1` · Track52MinorIdeal.lean:197](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L197) and [`sfMinorIdeal_k_eq_m_sub_2` · Track52MinorIdeal.lean:201](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L201). For **every 2 ≤ m ≤ n**, [`detMinDeg_m_sub_2` · Track52SquareFreeDetMinDeg.lean:176](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L176) gives **2n**.
- [`detMinDeg_four_all_k` · Track52SquareFreeDetMinDeg.lean:182](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L182) covers all `k < 4`. For any finite system of Boolean equations of degrees at most `dᵢ` on pairs of matrices with nonempty common zero set V, [`variety_cut_mm_output_non_erasure_sharp_le4` · Track52SquareFreeDetMinDeg.lean:190](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L190) gives `n² ≤ outputDim V + ∑ dᵢ` for `n ≤ 4`. In particular [`variety_cut_mm_output_non_erasure_sharp_four` · Track52SquareFreeDetMinDeg.lean:205](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L205) gives **16 − ∑ dᵢ ≤ outputDim V**. This is the dimension of the coordinate span modulo constants.
- [`affineAvoidCodim1_rect` · Track52Affine.lean:113](../../../RhoFloor/Frontier/Track52Affine.lean#L113) gives dimension n at rank m−1. [`affineAvoidRank1_rank` · Track52Affine.lean:185](../../../RhoFloor/Frontier/Track52Affine.lean#L185) gives dimension (m−1)n at rank one for 2 ≤ m ≤ n. The interior witnesses [`ut44_avoid` · Track52Witnesses.lean:35](../../../RhoFloor/Frontier/Track52Witnesses.lean#L35), [`ut45_avoid` · Track52Witnesses.lean:75](../../../RhoFloor/Frontier/Track52Witnesses.lean#L75) and [`ut55_avoid` · Track52Witnesses.lean:118](../../../RhoFloor/Frontier/Track52Witnesses.lean#L118) have dimensions 8, 10 and 10 at (4,4,2), (4,5,2) and (5,5,3).
- **N52.B1** falsifies the proposed spanning property. [`row_col_span_deficit` · Track52Span.lean:68](../../../RhoFloor/Frontier/Track52Span.lean#L68) gives the upper bound `2*qBinom2 n k - 1`. [`indicator_gap_332_exact` · Track52CubicDimension.lean:264](../../../RhoFloor/Frontier/Track52CubicDimension.lean#L264) proves the exact dimensions **13 < 14** and strict inclusion at (3,3,2).

## Open scope

**WL52.1 remains open** for balanced squares with n ≥ 5, 2 ≤ k ≤ n−3 and at least two missing positions in each row and column. The smaller-square hypothesis in the elimination theorem is essential to this reduction. **WL52.2 remains open** for a uniform closed-form interior affine family, 2 ≤ r ≤ n−2. This development makes no general Mersenne-prime assertion and includes no MM₅ certificate.
