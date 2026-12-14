# Proof notes for Track 62

These notes follow the 63 component theorems in [track62_master_capstone](../../../RhoFloor/Frontier/Track62.lean#L11). The [status record](TRACK62_LEAN_STATUS.md) gives the complete source index. All numerical inequalities below use the circuit and DAG sizes of the corresponding Lean structures.

## T62.B1a · Vector counts and program size

The Track 59 code begins with $bb$, encodes the $L$ low bits of the index in order by $ab$ or $aab$, and ends with $aaa$. The initial pair $bb$ occurs only at the start. Distinct indices below $2^L$ give words that cannot both be prefixes of the same list. Thus if a newly counted occurrence crosses a cut, a second occurrence cannot start later on its left side. This includes a start at the last letter before the cut. Its next letter would complete another $bb$ inside the first occurrence. Induction on the left list gives [bifixWord_singleBoundary_exclusive](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L146) for arbitrary lists.

Write the two reduced inputs as $ut$ and $t^{-1}v$ with maximal cancellation. In the signed count the contributions internal to $t$ cancel those in $t^{-1}$. Each of the three joins $u|v$, $u|t$, $t^{-1}|v$ contributes at most one across **all** indices, counting either the positive crossing or its reversed negative crossing. When the three pieces are nonempty, activating all three would require the first sign of $t$ to equal its own opposite. Empty sides give no crossing. This proves [brooksCount_l1_defect_le_two](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L205) for $n\le2^L$. For $n\ge2$ the common prefix of $z_0,z_1$ cancels in $z_0^{-1}z_1$ and neither remaining tail contains a code. The two changed coordinates have opposite signs, proving [brooksCount_l1_defect_eq_two_witness](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L244).

### Spikes and extensions

Track 59's `Definitions` of length $s$ allow each word DAG to use the base generators and earlier definitions. Its retraction fixes the base group and kills the defining relators. Tree-cut cochains locate each spike, including after retraction. The support-product argument places the spikes in the ordered subset products of a common list of $t<q$ shifts. The same support statement applies to the Track 59 chain coefficient, a signed tree-cut function on $F_2\times F_2$.

Let $U$ be the matrix of vector counts on those shifts and $V$ the matrix of selection bits. Iterating the defect bound costs at most $2\max(t-1,0)$ in each column. Orthogonality of the codes makes the ideal matrix $MI_n$. For $M=2n-3$, $n\ge2$ and $t<n$, the error is strictly less than $M$. A nonzero vector in the left kernel of $UV$ would contradict the column inequality at a coordinate of maximum absolute value. This is [columnGershgorin_l1_rank_full_rat](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L299) over $\mathbb Q$. Rank at most $t$ is now impossible. Consequently [f2xF2_proofDag_l1Brooks_lb_2n_sub_3](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L387) and [f2xF2_homSlp_l1Brooks_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L394) give $q\ge n+1$ independently in the two models.

[positive_fill_reachable](../../../RhoFloor/Frontier/Track62WordDag.lean#L168) starts with one relator, constructs the identity, and adds actual conjugates, retaining the seed. [positive_fill_chain_reachable](../../../RhoFloor/Frontier/Track62WordDag.lean#L201) builds the sum of translates from the coefficient of a single square. Both apply to any list of positive cells of type $[a,c]$, with arbitrary base positions. Track 59 supplies the spike areas and length. [f2xF2_target_compressed](../../../RhoFloor/Frontier/Track62WordDag.lean#L78) constructs the word DAG in the persistent pool of the same program model. A spelling of length $k$ costs at most $3k+1$ steps. Binary powering with the base in the pool costs at most $2(L+1)+1$ more, since $2n-3<2^{L+1}$. Even rebuilding the base power for the inverse gives a total at most $n(22L+55)+1$. [separation_in_input_lengths](../../../RhoFloor/Frontier/Track62WordDag.lean#L256) uses monotonicity of the ceiling logarithm when the input length is at least $n$ and the proof bound directly in the smaller case.

### Caterpillar and Rim Wall 62-1

Set $k=4m-3$, $n=mk$ with $m\ge2$. The conjugator at cell $j$ is the product $z_0\cdots z_j$. Its count vector is the prefix indicator. Summing consecutive groups of $k$ entries, sampling after each group and differencing adjacent sampled columns yields $kI_m$ in the ideal matrix. The empty prefix has an all-false selection. Applying the same operations to $UV$ preserves the rank upper bound and gives column errors at most $4\max(t-1,0)$. For $t<m$ this is below $k$. The proof and chain support arguments feed this one rank calculation.

[caterpillar_area_eq](../../../RhoFloor/Frontier/Track62WordDag.lean#L108) evaluates the total cut on the positive filling and bounds the contribution of every comparison cell by one. For [caterpillar_length](../../../RhoFloor/Frontier/Track62WordDag.lean#L132) multiply the first $j$ loops by the current prefix. Advancing then multiplies by one code and one square. Appending the final inverse prefix costs at most another $n(3L+5)$ letters.

### Retraction for Track 56 proofs

[f2xF2BaseRelators](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L613) consists of the four commutator squares. For each extension proof, `Track56.slpDehn_ext_retraction_invariance` gives a base proof of the retracted word with no increase in size. Retraction fixes the embedded target. A nonzero tree-cut fee rules out the identity for each family, so the base proof must obtain its output from the proof bank.

[track56_proofDag_to_track59_of_ne_one](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L655) maps the bank into the Track 59 model with [f2xF2EmptyDefs](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L615). The simulation forgets the multiplication depths and maps each relator, inverse, conjugation and multiplication to one step. It retains every available output under the inclusion of generators. Thus [f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L685) gives $n+1\le q$ and [f2xF2_track56_caterpillar_m1_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L699) gives $m+1\le q$ for arbitrary Track 56 definitions.

### Variation ceiling

For [totalVariation_piecewiseConst_rank_ceiling](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L727) take $x_0,\ldots,x_t\in\mathbb Q^n$, positive integer $s$ and any list of sampled times, with repeats allowed. Group indices by cumulative variation in bins of width $V/s$, including bin $s$ at the upper endpoint. Use bin zero throughout when $V=0$. Choose a visited representative for each occupied bin. Distances within a bin are bounded by differences in cumulative variation. Factoring through the $s+1$ representatives gives the rank bound. For walks with step cost at most $D+1$, the comparison with defect cost $D(s-1)$ explains the square-root limitation for fixed positive $D$. The theorem itself takes the sampled times and variation as its data.

### T62.B1b · Integral representation

[sanovHom](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L773) sends the two generators to the upper and lower unipotent shears of parameter two. Every nonempty reduced word has a column with both entries nonzero, the larger absolute entry determined by the leading generator and the relative sign by its orientation. Prepending a letter other than the inverse preserves the required signed cone. No identity column belongs to one of these cones. This gives injectivity, and one multiplication increases the maximum absolute entry by a factor of at most three, even without reduction. The result concerns integral matrices. Reduction modulo a single prime need not be faithful.

## T62.B2a · Binary-field power maps

### From reversible gates to scalar obstructions

[ToffoliAncCircuit](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L17) uses distinct target and control indices in a register of $N+a$ wires, with zero-initialized ancillas. [ToffoliAncCircuit.compileAll](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L73) maintains affine forms for every live wire in the input and the AND results. A NOT changes the constant, a CNOT sums forms and a Toffoli appends one product before updating the target. Projection keeps the program unchanged. Track 51's `prefix_lower_bound` yields a count at least $D+N$ if every nonzero output combination needs strictly more than $D$ ANDs. By [trace_output](../../../RhoFloor/Frontier/Track62Moore.lean#L203) these combinations are precisely scalar trace forms with nonzero multiplier in the trace-dual coordinates.

### Complementary coefficients

Use any finite field $K$ of size $2^N$ with an $\mathbb F_2$-algebra structure and basis $b$, and set $c=b^*$ for the trace-dual basis. For $M(b)_{ij}=b_i^{2^j}$ the entry of $M(b)M(c)^T$ is the trace pairing. This gives [mooreMatrix_mul_dual_eq_one](../../../RhoFloor/Frontier/Track62Moore.lean#L24). Squaring rotates the columns. Permutation signs disappear in characteristic two, so the nonzero determinant equals its square and hence equals one.

For any coordinate face with $N-d$ free coordinates and any injective enumeration $g$ of the $d$ omitted coordinates, [gf2n_invPow_topCoeffs_eq_dualMinors](../../../RhoFloor/Frontier/Track62Moore.lean#L172) proves
$$
 \sum_{x\text{ on the face}} \operatorname{decode}_b(x)^{2^N-2^d}
   =\det\!\left(c_{g(j)}^{2^i}\right)_{0\le i,j<d}.
$$
Expand the product of Frobenius powers with exponents indexed by $d,\ldots,N-1$. Summing over the face kills every term missing a free coordinate. The remaining assignments are permutations. To take the complementary minor, reindex omitted coordinates first and write $AB=I$, $\det A=1$. Multiplying $A$ by the block matrix with first column of blocks $(B_{11},B_{21})$ and second $(0,I)$ produces a block upper triangular matrix with diagonal $(I,A_{22})$. Determinants give $\det A_{22}=\det B_{11}$ without any invertibility hypothesis on a subblock.

### Three lower bounds

- For inversion and $N\ge3$, a scalar circuit with at most $N-3$ ANDs vanishes on the $(N-1)$-face sums by Track 38's degree bound. The one-coordinate minors give all basis coordinates of its multiplier. They cannot all vanish. See [gf2n_x_inv_toffoli_ge_2N_sub_3](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L137).
- In odd dimension and for $\alpha\ne0$, the polar form $\operatorname{Tr}(\alpha(xy^2+x^2y))$ has radical consisting of zero and the unique root of $\alpha y^3=1$. This follows from the trace pairing and bijectivity of cubing on the units. [gf2n_gold_symplectic_rank_eq_pred](../../../RhoFloor/Frontier/Track62Gold.lean#L117) gives rank $N-1$ in every basis. For $x^{2^N-4}$ the two-coordinate minors give this matrix in the dual basis. With at most $N-3$ ANDs the Track 38 blade theorem and its Hodge dual force rank at most two. Odd $N\ge5$ contradicts that bound. Applying prefix elimination gives [gf2n_x_m4_toffoli_ge_2N_sub_3](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L188).
- For cubing, [gold_half_rank](../../../RhoFloor/Frontier/Track62Gold.lean#L303) gives $N-1\le2\,\mathrm{mcSize}$ for each scalar trace with nonzero multiplier. Taking $D=(N-3)/2$ for odd $N\ge3$ gives [gf2n_x3_toffoli_ge_three_halves](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L216).

To apply `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank` directly, [track38AffineToLayer](../../../RhoFloor/Frontier/Track62Gold.lean#L144) copies the constant and mask of each affine form. [track38ProgToLayer](../../../RhoFloor/Frontier/Track62Gold.lean#L156) translates each AND in order and preserves the vector of wire values by induction. [track38CircuitToLayer](../../../RhoFloor/Frontier/Track62Gold.lean#L174) retains the gate count and translates the output forms. Hence [track38CircuitToLayer_eval](../../../RhoFloor/Frontier/Track62Gold.lean#L178) identifies all output bits on every input.

Write $T(x)=\operatorname{Tr}(\alpha x^3)$. Its Boolean encoding [goldBool](../../../RhoFloor/Frontier/Track62Gold.lean#L188) uses the given basis. Expanding $T(x+y)+T(x)+T(y)$ in characteristic two gives the Gold polar form. Evaluating on pairs of coordinate vectors and using symmetry gives [goldBool_symplecticMatrix_eq](../../../RhoFloor/Frontier/Track62Gold.lean#L222). For [goldBool_f2Degree_le_two](../../../RhoFloor/Frontier/Track62Gold.lean#L245), split a proposed nonzero coefficient of degree at least three along distinct coordinates $i,j,k$. The first difference is $T(b_i)$ plus a linear form, the second is the constant polar pairing of $b_j,b_i$, and the third vanishes. These two identities let the half-rank theorem use the translated circuit and the rank calculation above.

The three-coordinate minor is included. The existing Track 43 `galoisHodgeDet3Target_mc_ge` takes three disjoint input slots and returns one slot. Its circuit signature and target differ from the one-field map $x^{2^N-8}$. A separate obstruction for that map is outside this proof.

### Signs, synthesis and Rim Wall 62-3

[gf2n_powerPerm_sign_jacobi](../../../RhoFloor/Frontier/Track62Parity.lean#L187) proves the Zolotarev calculation for the particular multipliers $-1,3,-3$. Write $2^N-1=2h+1$. Fix zero and one in the field and label the remaining elements by pairs of opposite powers of a generator. Permuting the pairs has even sign. Inversion reverses all $h$ pairs, with $h$ odd from $N=2$. For odd $N\ge3$, $h\equiv3\bmod6$. Cubing reverses exactly the pairs with $h<3i\le2h$, an odd number. Composition gives positive sign for the inverse cube. The Jacobi values follow from the residues modulo four and twelve. No general sign formula for other exponents is required.

[ancillaFree_even](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L331) uses an unused wire to write each primitive gate as a square of a permutation when $N\ge4$. In the other direction, [even_permutation_ancillaFree](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L285) realizes large controlled flips using a borrowed bit that is restored for either initial value. Two such involutions with one shared moved point give a three-cycle by a commutator. Affine changes of coordinates transport the cycle to every distinct triple. Three-cycles generate the alternating group. Duplicating an arbitrary permutation on both values of one extra bit squares its sign, giving [permutation_oneAncilla](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L388) for $N\ge3$. Transport through the field basis yields actual witnesses and the ancilla-free exclusions in the brief.

For a Boolean function $H$ of degree at most $N-1$ let $a_i$ be its ANF coefficient omitting index $i$. Assume $N\ge3$ and $u_i a_j=u_j a_i$ for every pair. For nonzero $u$ choose $u_i=1$. Then $H+a_i\Delta_u(\prod_j x_j)$ has degree at most $N-2$. Its difference equals $\Delta_u H$ since $\Delta_u^2=0$. This proves [deg_pred_top_annihilator_diff_drop](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L231), including zero top form and zero direction. The statement describes this derivative obstruction only.

## T62.B2c · Two sweeps, pivots and matching depth

[NonCascadingCnotLayer](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L19) is an ordered list of distinct-wire control-target pairs. For any earlier and later gates, the earlier target differs from the later control. Starting at the identity, every control therefore still has its original unit row when read. Each update toggles one entry. Repetitions can cancel, explaining the inequality in [nonCascadingCnotLayer_nnz_le](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L61).

Over any field, both rank and Hamming distance are invariant under bijective reindexing. [matrixRigidity_perm_invariant](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L68) uses permutation matrices, with inverse reindexing on the right. The factor statements use $M[P(i),Q(j)]$, so both independent pivots range freely. The Toeplitz target is the Hankel target with negated column index.

For prime $p$, $128\le B$ and $2^B\le p<2^{B+1}$, realize a two-factor decomposition as a Track 59 depth-two linear circuit of width $p$ and zero direct term. Its wire count is the two nonzero counts added together. Track 59 gives the strict lower bound $pB^2/1000$. Since $B^2(1/1000-1/1150)>2$, subtracting $2p$ still leaves more than $pB^2/1150$. This proves [optimalPivot_PLU_legendreHankel_fillIn_gt_logSq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L87) for arbitrary square factors, including triangular ones. Substituting the two sweep bounds gives [twoSweepCnot_legendreHankel_gt_logSq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L112). The fill measure discounts both diagonals and does not subtract the input matrix's nonzeros.

For [MatchingLayer](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L126) the control map is a permutation restricted to selected targets, disjoint from them. A row after one simultaneous layer is supported on the union of at most two previous row supports. Thus depth $d$ gives weight at most $2^d$. For prime $p\equiv3\bmod8$, each target matrix has row weight $(p-1)/2$ by the quadratic character count. This yields [parallelMatching_depth](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L175) independently of the large-size window.

## T62.B2b · Deletion and Rim Wall 62-2

In [DeletionBound](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L331) the parameter $d\ge1$ counts **middle layers**, so the full depth is $d+1$. At each real cutoff $\Delta\ge1$ the certificate supplies a matrix $A$ of rank at most $dS/\Delta$ with Hamming distance at most $S(1+\Delta)^d$ from the target. Taking $\Delta=dS/r$ for $0<r\le S$ gives
$$
 r^d R_M(r)\le (d+1)^d S^{d+1}.
$$
[rigidity_deletion_threshold](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L336) uses actual matrix rigidity. At depth three the right side is $9S^3$. For a sequence of binary $p$-square matrices, with the certificate and rank constraints eventually valid, [depth3_superlinear_of_rigidity](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L348) proves that growth of $r^2R_M(r)$ beyond every constant multiple of $p^3$ forces $S$ beyond every constant multiple of $p$. The certificate is an explicit hypothesis. The extraction of such certificates from arbitrary graphs with skip edges is outside this package.

The independent profile calculation puts $w_a=4p(3/4)^a$ in each vertex layer and on the diagonal of the middle edge array. The off-diagonal mass is zero. The three copies have total mass $48p$ by [depth3_geometricProfile_wireMass_eq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L196). For $j,k\ge1$, write $m=\min(j,k)$. The half-sum of rank tails and the quarter-weighted residual diagonal sum are
$$
 r_0=\tfrac{16}5p((3/8)^j+(3/8)^k),\qquad s_0=\tfrac p2(3^m-1).
$$
For real $p\ge2^B$, natural $B$, $r\ge r_0$, $s\ge s_0$, one has $p\le4^m r$ and $rs\ge p^2(9/8)^m$. If $r^2\le p$ then $B\le4m$. In all cases $\log_2(p/r)\le2m$. The quadratic lower estimate $1+m/8+m(m-1)/128\le(9/8)^m$ gives
$$
 r^2\le p\ \Longrightarrow\ rs>p^2 B^2/4200,\qquad
 rs>p^2\log_2(p/r)/10 .
$$
[depth3_geometricProfile_beats_t57_and_sss](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L267) therefore includes the requested $B\ge128$ window and the usual $r\le p/4$ range for the second comparison. This shows that the relaxed budget tests permit linear total mass. It proves neither a circuit upper bound nor a universal limitation on all possible depth-three methods. The varying-ratio limit argument in Stage 1 is separate.

## Boundaries of the formalization

The proof does not formalize the Stage 1 collapse taxonomy, the modular word algorithm, the Dehn phase law or the complexity arguments involving SBR, Lohrey and Žák. **WL62-B1 remains open** for an elementary explicit exponential-Dehn example with superpolynomial proof DAGs. **WL62-B2 remains open** for a superlinear depth-three or three-sweep lower bound of the intended kind, or a bound above $2N-3$ on an explicit reversible permutation with ancillas.
