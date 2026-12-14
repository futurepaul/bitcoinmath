# Track 62 · Stage 2 results

The Lean entry point is [track62_master_capstone](../../../RhoFloor/Frontier/Track62.lean#L11). It conjoins the exact statements of 63 component theorems. [Proof notes](PROOF_DRAFT.md) explain the reductions and [the replay record](TRACK62_LEAN_STATUS.md) lists all source anchors, hashes, audit results and commands.

## Proof size in the direct product of free groups

For the binary Track 59 code with $n\le 2^L$, [brooksCount_l1_defect_le_two](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L205) bounds the **sum** of the absolute counting defects by two, independently of $n$. For $n\ge2$, the pair $x=z_0,\ y=z_0^{-1}z_1$ attains equality.

Write $L=\lceil\log_2 n\rceil$, $M=2n-3$ and $W=\prod_{j<n} z_j^M[a,c]z_j^{-M}$. For every $n\ge2$, [sharp_separation](../../../RhoFloor/Frontier/Track62WordDag.lean#L236) gives both areas equal to $n$, an explicit input program, a reachable proof and a bound on every proof over every finite triangular family of definitions. The bounds use Track 59's rules, including unrestricted conjugators and sharing.

| Quantity | Finite statement |
|---|---|
| Reduced length $\ell$ | $\le n(2M(3L+5)+4)$ |
| Constructed word DAG size | $\le n(22L+55)+1$ |
| Proof DAG size $q$ | $\ge n+1$ |
| Chain SLP size for the specified coefficient | $\ge n+1$ |

[separation_in_input_lengths](../../../RhoFloor/Frontier/Track62WordDag.lean#L256) proves $\ell\le q^2(12\lceil\log_2\ell\rceil+24)$ and $L_{\rm in}\le q(22\lceil\log_2 L_{\rm in}\rceil+56)$ for any size up to the constructed encoding size, including a shortest one. These give the $\Omega(\sqrt{\ell/\log\ell})$ and $\Omega(L_{\rm in}/\log L_{\rm in})$ rates in the usual large-length reading. There is no claim for arbitrarily padded encodings.

For $m\ge2$, $n=m(4m-3)$, the caterpillar visits each successive code prefix once. Its two areas are $n$, its length is at most $n(2(3L+5)+4)$, and both proof models require at least $m+1$ nodes. See [f2xF2_caterpillar_m1_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L570) and [f2xF2_caterpillar_homSlp_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L577).

The same two proof bounds hold in Track 56's extension model. After `Track56.slpDehn_ext_retraction_invariance` removes the definitions, [track56_proofDag_to_track59_of_ne_one](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L655) preserves the size of each base proof with nonidentity output. This gives [f2xF2_track56_proofDag_l1Brooks_lb_2n_sub_3](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L685) for the spikes and [f2xF2_track56_caterpillar_m1_lb](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L699) for the caterpillar.

**Rim Wall 62-1.** For a finite rational walk of total $\ell_1$ variation $V$ and any positive integer $s$, [totalVariation_piecewiseConst_rank_ceiling](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L727) represents arbitrary sampled columns by actual stations with rank at most $s+1$ and error at most $V/s$. Applying it to a boundary walk requires a visit for every requested column and a variation estimate.

[sanovHom_injective](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L822) and [sanovHom_entry_bound](../../../RhoFloor/Frontier/Track62L1VectorBrooksAndSanov.lean#L838) prove faithfulness over the integers and entry growth at most $3^{|w|}$. This covers the algebraic part of T62.B1b.

## Reversible circuits over binary fields

Take a finite field $K$ with a given $\mathbb F_2$-algebra structure, $|K|=2^N$, and any basis indexed by `Fin N`. The circuit has $N$ data wires and any number of initially zero ancillas. The data outputs must be correct on every input. Garbage is allowed on the other wires. The compiler [toffoliAncCircuit_to_mcCircuit](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L104) uses exactly one AND for each Toffoli.

| Power | Dimensions | Toffoli lower bound | Realization and parity |
|---|---|---|---|
| $2^N-2$ | $N\ge3$ | $2N-3$ | Odd, one ancilla suffices |
| $2^N-4$ | odd $N\ge5$ | $2N-3$ | Even, zero ancillas suffice |
| $3$ | odd $N\ge3$ | $(3N-3)/2$ | Odd, one ancilla suffices |

For cubing, [gold_half_rank](../../../RhoFloor/Frontier/Track62Gold.lean#L303) applies `BeyondDegreeMCFloor.mc_ge_half_symplectic_rank` to a Track 38 circuit translated without changing its AND count or evaluation. The [Boolean degree](PROOF_DRAFT.md#three-lower-bounds) of the scalar trace function is at most two. Its polar matrix has rank $N-1$ in odd dimension for every nonzero multiplier.

The parity statements hold for inversion from $N=2$ and for the other two powers in odd dimensions from $N=3$. On $N\ge4$ wires the legal gates generate exactly the even permutations. In particular, [gf2n_x_m4_ancillaFree](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L466) constructs a circuit witness satisfying the lower bound, and [gf2n_inv_and_cube_no_ancillaFree](../../../RhoFloor/Frontier/Track62AncillaFree.lean#L458) excludes the two odd cases in that range. The synthesis proof gives no size upper bound.

**Rim Wall 62-3.** For $N\ge3$ a Boolean function of degree at most $N-1$ has difference of degree at most $N-3$ along any direction annihilating its degree-$(N-1)$ form. See [deg_pred_top_annihilator_diff_drop](../../../RhoFloor/Frontier/Track62ToffoliMooreJacobiAndParity.lean#L231).

## Linear circuits and deletion estimates

Let $p$ be prime, $B\ge128$ and $2^B\le p<2^{B+1}$. Let $M$ be the binary Legendre Hankel or circulant Legendre Toeplitz matrix, with arbitrary independent permutations of rows and columns.

- [optimalPivot_PLU_legendreHankel_fillIn_gt_logSq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L87) shows that any two square factors have combined nonzero count **after subtracting $2p$** strictly above $pB^2/1150$. For triangular factors with full diagonals this measures the combined off-diagonal count.
- [twoSweepCnot_legendreHankel_gt_logSq](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L112) gives the same strict bound on total gates in two non-cascading sweeps. A target may never be a later control in the same sweep.
- For $p\equiv3\bmod8$, [parallelMatching_depth](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L175) gives depth at least $\lceil\log_2((p-1)/2)\rceil$ for disjoint parallel layers. Track 59 also gives invertibility in this congruence class. The two size implications do not require it.

**Rim Wall 62-2.** The real-valued diagonal profile with ratio $3/4$ has total mass $48p$. At every pair of positive cutoffs, [depth3_geometricProfile_beats_t57_and_sss](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L267) exceeds the T57.A3 and Friedman–SSS benchmarks in their respective ranges. The witness describes the relaxed inequalities. No depth-three circuit realizing that profile is asserted. Under the explicit matrix deletion certificates, [depth3_superlinear_of_rigidity](../../../RhoFloor/Frontier/Track62TwoSweepCnotAndDepth3Wall.lean#L348) turns $r^2R(r)=\omega(p^3)$ into superlinear size.

## Scope and open problems

The Stage 1 exponential-Dehn collapse examples, modular verification algorithms and the SBR, Lohrey and Žák complexity consequences remain outside this Lean package. The complementary-minor theorem includes three omitted coordinates. Track 43's existing three-slot target has $3m$ inputs and $m$ outputs, so it does not directly give a count for $x^{2^N-8}$ on $N$ bits.

- **WL62-B1 remains open.** Find an elementary explicit superpolynomial proof-DAG separation in an exponential-Dehn presentation, allowing arbitrary conjugators and extensions.
- **WL62-B2 remains open.** Obtain a superlinear depth-three or three-sweep bound for the intended explicit family, or exceed $2N-3$ Toffolis for an explicit $N$-bit permutation with ancillas.
