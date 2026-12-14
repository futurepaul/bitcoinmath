# Track 51 · Stage 2 brief

`Track51.lean:25 track51_master_capstone` states 32 explicit conjuncts. All results use the namespace `RhoFloor.Frontier.Track51`. The two circuit measures below are multiplicative complexity of XOR–AND circuits with affine wiring and the number of nonlinear binary gates. Each lower bound applies to every computing circuit. Integer quotients round down.

## Exterior obstructions

| Result | Hypotheses and conclusion |
|---|---|
| `AllSExterior.lean:1476 mcCircuit_s2_exterior_dichotomy` | A1. For $N,D\ge2$, degree at most $D$ and at most $D+1$ ANDs, either a nonzero pure two-blade annihilates the degree-$D$ part in the exterior algebra or its essential dimension is at most $D+4$. |
| `AllSExterior.lean:304 mcCircuit_all_s_exterior_dichotomy` | A2. For $1\le s\le N$, $D\ge2$, at most $D+s-1$ ANDs and degree at most $D$, there are $s-1$ independent masks. Either a further independent factor kills the exterior product or the restricted essential dimension is at most $D+2$. |
| `AllSExterior.lean:460 mc_and_b2_nl_ge_add_s_of_exterior_obstruction` | A3. Under A2's dimension constraints, $m\ge1$ outputs of degree at most $D$ obstructing both branches for every nonzero combination give $D+m+s-1$. |
| `AllSExterior.lean:1510 mc_and_b2_nl_ge_add_one_of_s2_obstruction` | The unrestricted A1 obstruction on each nonzero combination gives $D+m+1$ for $m\ge1$. |

A1 uses a common two-gate argument covering all six regimes, including $D=2$. Throughout this brief, a pure $k$-blade "divisor" means a nonzero pure $k$-blade whose exterior product with the form vanishes (for $k=2$ this is weaker than literal divisibility, as witnessed by $h_8$). A2 encodes restrictions by multiplication in the Boolean ring. Its radical witness is contained in the common kernel of the masks.

## Explicit families and boundaries

| Lean declaration | Result |
|---|---|
| `CubicPowerAndMoore5.lean:284 gf2_x7_mc_and_b2_nl_ge` | For every binary basis of $\mathbb F_{2^n}$, $n\ge7$, the vector seventh power requires $\lfloor(3n-1)/2\rfloor=n+3+\lfloor(n-7)/2\rfloor$. |
| `CubicPowerAndMoore5.lean:304 gf2_tr_x7_mc_and_b2_nl_ge` | Absolute trace of the seventh power requires $\lfloor(n+1)/2\rfloor$ for $n\ge7$. |
| `CubicPowerAndMoore5.lean:321 gf2_x7_subfield_wall` | At $n=2d$, $d\ge3$, a nonzero trace multiplier makes the entire scalar function zero on an embedded dimension-$d$ subfield. |
| `CubicPowerAndMoore5.lean:691 gf2_moore5_hodge_mc_and_b2_nl_ge` | For $n\ge11$, the shared-input Hodge dual of the order-five Moore determinant requires $2n-4$. |
| `CubicPowerAndMoore5.lean:725 gf2_moore5_single_mc_and_b2_nl_ge` | Every nonzero binary linear functional on that determinant gives a scalar dual requiring $n-3$. |
| `CubicPowerAndMoore5.lean:734 five_partite_blade` | Counterexample for five parts of size $m\ge2$. Support meeting the first part at most once suffices for a two-blade divisor. |
| `CubicPowerAndMoore5.lean:1666 sparse_exterior` | In every dimension $N\ge8$, the explicit degree-$(N-5)$ dual has full essential dimension and no pure two-blade divisor. |
| `CubicPowerAndMoore5.lean:1684 s2SingleTarget_mc_and_b2_nl_ge` | $D\ge3$, $N=D+5$, both parities, lower bound $D+2$. |
| `CubicPowerAndMoore5.lean:1707 s2MultiDisjointTarget_mc_and_b2_nl_ge` | $r\ge1$ disjoint copies on $r(D+5)$ inputs, $D\ge3$, lower bound $D+r+1$. |
| `RimWalls.lean:182 rimWall51A` | $s+1$ disjoint quadratic products use $s+1$ ANDs, have essential dimension $2s+2$ and no pure $s$-blade divisor for $s\ge1$. |
| `RimWalls.lean:561 rimWall51B` | Nine ANDs on 14 inputs give degree eight, essential dimension 13, no linear divisor and the blade $(x_0+x_2)\wedge x_8$. |
| `AllSExterior.lean:492 rimWall51C` | Refuting the restricted radical branch requires $D+s\le N-2$. The gap $N-(D+s)$ is invariant under a simultaneous dimension and spare decrement. |

## Hyperbolic covers

For $Q_b(x,y)=x\cdot y$ over $\mathbb F_2$, `Sheets` means an indexed family of dimension-$b$ affine sheets in the zero set. Assume coverage and $M=2^{b-1}+s$. Frequencies count directions. Multiplicities count actual sheet membership.

| Lean declaration | Result |
|---|---|
| `HyperbolicDim2kSub1.lean:74 f2_odd_cover_vs_coset_rigidity` | H1. For $b,s\ge2$, frequency is at most one outside $V_s^\perp$ and constant on its nonzero cosets modulo $V_s$. |
| `HyperbolicDim2kSub1.lean:525 f2_odd_cover_dim_2k_zero_slack_and_caps` | H2. For $b=2k+1$, $k,s\ge2$, assuming $\dim V_s=2k$, the three frequencies sum to $s+1$. Each sheet has a unique class, with exact power-of-two budgets and both parity caps. |
| `HyperbolicDim2kSub1.lean:725 f2_odd_cover_satSpace_finrank_le_2k_sub_1` | H3. For $k\ge2$ and $2\le s\le2^{k-1}+1$, $\dim V_s\le2k-1$. |
| `HyperbolicDim2kSub1.lean:766 q5_19_satSpace_finrank_le_3` | In particular $b=5,M=19$ forces $\dim V_3\le3$. |
| `Q5Window6To9.lean:186 f2_odd_cover_half_split_bomb` | H4. For $b,s\ge2$, a sheet missing zero splits into two equal halves. Each origin sheet meets only one half. The shifted spaces have opposite rulings, and cross-half origin counts sum to at most $s$. |
| `Q5Window6To9.lean:155 f2_odd_cover_same_ruling_hits` | For odd $b$, a hit in the same ruling contributes at least two points. |
| `Q5Window6To9.lean:725 ip_f2_b5_affine19_mult_le_9` | H5. For $b=5$, every cover by 19 affine sheets, even of smaller dimensions, has point multiplicities at most nine. |
| `Q5Window6To9.lean:790 ip_f2_b5_affine19_window_6_9` | For 19 dimension-five sheets the maximum multiplicity belongs to $[6,9]$. |

The Lean proof eliminates ten by counting incidences on $V_3$ in two ways. The verifier independently checks the Stage 1 Fano-plane cases. The window is conditional on coverage and supplies no existence claim.

## Matrix results

| Lean declaration | Result |
|---|---|
| `RectBlockInverseCore.lean:26 blockInverseUnit_mul_inv` and `RectBlockInverseCore.lean:32 blockInverseUnit_corner` | Over any commutative ring, $2r\le m$, swapping $U,V$ in the padded block matrix inverts it, with leading corner $U$. |
| `RectBlockInverseCore.lean:41 blockInverseUnit_surjective` | The leading $r$-corners of a unit and its inverse can be prescribed independently. |
| `RectBlockInverseCore.lean:52 ab_3plus1_transvection_wall` and `RectBlockInverseCore.lean:88 ab_3plus1_solved` | Over every field, $m\ge4$, both transvection orientations have evaluation span of dimension at most three. The four trace targets are jointly attainable. |
| `RectBlockInverseCore.lean:113 exists_quad_matrix_shift` and `RectBlockInverseCore.lean:143 exists_li_quad_shift_li` | Every $4\times4$ matrix is a sum of two units over any field. In finite dimension at least four every ordered quadruple is the sum of two independent quadruples. |
| `RectBlockInverseCore.lean:171 matmul_mm_codim4_avoids_rank_m_sub_2` | For every field and $m\ge3$, four independent affine conditions avoid $\operatorname{diag}(I_{m-2},0_2)$ under $XY^\top$. Column two uses zero-based indexing. |

## Open scope

- **[OPEN WISH LEMMA B1-I]** General codimension-four trace surjectivity on $\mathrm{GL}_m$ for $m\ge6$, especially the intermediate ranks two and three, and the companion singular square reduction at rank at most $m-3$.
- **[OPEN WISH LEMMA B1-II]** Simultaneous avoidance of $H_{\rm top}$ while solving the bottom equations with orthogonal row spaces and the required rank sum at rank $m-2$. The proposed rectangular bounds, including equality eight at $(6,8)$, remain open here.
- **[OPEN WISH LEMMA B2-I]** Excluding the remaining maxima six through nine for a 19-sheet cover.
- **[OPEN WISH LEMMA B2-II]** Improving the general all-affine exponent beyond the $2^{2k/3}$ scale.

The scope follows the Stage 1 list of flagships. The additional rectangular reductions B3–B5 in the discussion remain outside the capstone.
