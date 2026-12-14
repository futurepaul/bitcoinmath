# Track 44 Stage 2 results

**Two changes to Stage 1 affect the conclusions.** The proposed quadratic-multiplier injectivity theorem fails at exterior degree two. The corrected theorem holds for every $k\ge3$. Also, three contractions settle the specific two-cubic question **WL2A.1** with constant 14. This proves single-quartic rigidity at partition rank 15. Arbitrary-depth matrix multiplication remains open.

The [sketch](SKETCH.md), [wish proofs](WISH_PROOFS.md) and [probe](probe_track44.py) are unchanged Stage 1 records. Their status labels predate these corrections. The [proof](PROOF_DRAFT.md) follows the Stage 2 derivations. The [Lean inventory](../../../RhoFloor/Frontier/TRACK44_LEAN_STATUS.md) gives the exact source locations, compilation procedure and audit transcript.

## Scope and notation

Work over $F=\mathbb F_2$ on finite-dimensional spaces $E$ unless a statement explicitly drops finite dimensionality. Forms live in $\Lambda^k E^*$. Products are exterior products. Write $A[c]=\sum_i c_i A_i$. A lower bound on a family means the bound holds for **every nonzero coefficient vector**, even when the combination could a priori vanish. A quadratic rank is the dimension of the range of its associated bilinear map.

For positive degree, $S$ is minimum killing codimension, equivalently the minimum number of linear-factor slices. $J$ is minimum common killing codimension. For degree at least two, $P$ is minimum length of a sum of wedges of two positive-degree factors. Rank witnesses allow zero terms. The minima are natural-number infima. Theorems about attainment only use the indicated degree ranges. Write $L_j(w)$ for multiplication by $w$ on degree $j$.

At $s=1,k=2$, the Stage 1 threshold $ks(s+1)/2+k+1$ is 5. Take the sum $A$ of five disjoint coordinate pairs on $F^{10}$. It has bilinear rank 10 and $P(A)=5$. Taking the multiplier equal to $A$ gives $A\wedge A=0$ with $A\ne0$. The same obstruction works at arbitrarily large ranks. For $k\ge3$ the double-contraction argument gives the smaller sufficient threshold $3s+1$.

## Capstone in source order

Each row corresponds to one conjunct of [track44_master_capstone](../../../RhoFloor/Frontier/Track44.lean#L28). The four sections together account for every public component theorem. Supporting lemmas and definitions appear in the Lean inventory. All quantified counts are natural numbers. Subtraction and division of natural numbers follow Lean's truncated conventions.

### Slice rank

| No. | Theorem | Statement |
|---|---|---|
| 1 | `hasSliceRankLe_iff_hasKillCodimLe` | For degree $1+m$, an $r$-slot slice decomposition exists iff some subspace of codimension at most $r$ kills the form. |
| 2 | `sliceRank_eq_minKillCodim` | The infimum over slice lengths equals minimum killing codimension for degree $1+m$. |
| 3 | `sliceRank_spec` | For $k>0$ there is a killing subspace of codimension at most $S(u)$. This statement also holds without finite dimensionality in the formal finrank convention. |
| 4 | `sliceRank_le_codim_add_restrict` | For $k>0$, $S(u)\le\operatorname{codim}U+S(u\vert_U)$, with the same finrank convention. |
| 5 | `sliceRank_le_codim_radical` | In degree $k+1$, $S(u)\le\dim E-\dim\ker(x\mapsto\iota_x u)$, again without a finiteness premise. |
| 6 | `single_quad_wedge_cubic_sliceRank_rigidity_4` | If $S(τ)\ge4$ for a cubic and $ωτ=0$ for a quadratic, then $ω=0$. |
| 7 | `multiform_lin_wedge_cubic_sliceRank_rigidity` | For $s$ cubics of minimum $S\ge s+1$, $\sum ℓ_iτ_i=0$ forces every linear $ℓ_i=0$. |
| 8 | `schur_complement_halving` | If every contraction of a cubic has rank at most $2r$, its slice rank is at most $4r-2$, including $r=0$. |
| 9 | `contraction_density` | With a finite enumeration of $E$, $R\ge1$ and $S(τ)\ge12R-1$, fewer than half the vectors contract to rank at most $2R$. Some $x,y,x+y$ all give rank at least $2R+2$. |
| 10 | `max_isotropic_vanish_collinear` | If $B$ vanishes on every maximal $A$-isotropic subspace, then $B=0$ or $B=A$ for alternating bilinear forms. |
| 11 | `alt3_fin6_sliceRank_le_2` | Every cubic in dimension six has $S\le2$. |
| 12 | `sharp_quad_wedge_cubic_witness_7` | In dimension seven a rank-6 quadratic annihilates a cubic of $S=3$. |

### Cubic families

Write $Q(s)=3s(s+1)/2+1$, $T(s)=6s(s+1)+1$ and $M(s)=2s^3+(9s^2+5s)/2+4$. The cubic kernel is for $(u_i)\mapsto\sum τ_i u_i$. A symmetric representation means $u_i=\sum_j C_{ij}τ_j$ with $C=C^t$.

| No. | Theorem | Statement |
|---|---|---|
| 13 | `quad_wedge_cubic_linear_bound` | Minimum $S(τ)\ge3s+1$ forces every quadratic multiplier in $\sum ω_iτ_i=0$ to vanish. |
| 14 | `multiform_quad_wedge_cubic_sliceRank_rigidity` | The same conclusion holds at $Q(s)$. |
| 15 | `multiform_wedge33_kill_bound` | A cubic kernel element $u\ne0$ gives some $c\ne0$ with $S(τ[c])\le J(u)+3s$. |
| 16 | `cubic_relation` | At minimum $S\ge T(s)$ every cubic kernel element has a symmetric representation. |
| 17 | `cubic_rigidity_quadratic_threshold` | Under the same bound this representation exists and the kernel dimension is $s(s+1)/2$. |
| 18 | `multiform_cubic_wedge_cubic_sliceRank_rigidity` | Both conclusions hold for $s\ge1$ at $M(s)$. In particular $T(1)=M(1)=13$. |
| 19 | `galois_det3_and_rimWall42A_sliceRank_witness` | For $1\le s\le m$, some $s$ cubics in dimension $3m$ have minimum $S\ge m$. Separately, a cubic in dimension $3+3m$ has $S\ge m$ and a nonzero direction of contraction rank 2. |
| 20 | `radical_extension` | Any cubic family extends to $E\times F$ preserving every combination's slice rank and sharing a nonzero radical vector. |
| 21 | `galois_lin_wedge_cubic_sharp_s` | For $s\ge1$, on $(\mathbb F_{2^s})^3$ all nonzero combinations have $S=s$ and a nonzero linear relation $\sum ℓ_iτ_i=0$ exists. |
| 22 | `galois_cubic_sliceRank_lower_bound_3s` | For $s\ge1$, in dimension $9s$ there is a family of minimum $S=3s$ with a cubic kernel element having no matrix representation, even without symmetry. Exactness applies to the minimum after possible restriction and pullback. |

### Mixed products and circuits

For rows 23 and 24, $ω$ has length $r$, and $τ$ has length $s$. In the circuit statements a good gate has an earlier-wire affine factorization with output and both operands of Boolean degree at most three. The predicate `IsDeg3OrArbitraryCubicCubicProgram t P` allows at most $t$ other gates. Each must have an earlier-wire affine factorization whose **two operands** have degree at most three, with no rank assumption. Set $B(t)=18t^3+t^2$ and $d_2=\mathrm{degQuotDim}(P,2)$, the dimension of the wire span modulo degree at most two. Write $R(n)$ for binary matrix multiplication tensor rank.

| No. | Theorem | Statement |
|---|---|---|
| 23 | `hybrid_quad_cubic_sliceRank_decoupling` | Given $\sum ω_iδ_i+\sum η_jτ_j=0$ of degree five, minimum quadratic rank of $ω$ at least $2r+2$ and minimum $S(τ)\ge3(r+s)+1$ imply every quadratic $η_j$ is a linear combination of $ω_i$. |
| 24 | `hybrid_lin_cubic_plus_quad_quad_sliceRank_decoupling` | Given $\sum ω_iβ_i+\sum L_jτ_j=0$ of degree four, minimum quadratic rank of $ω$ at least $4r+2s+2$ and minimum $S(τ)\ge r+s+1$ imply every $L_j=0$. |
| 25 | `cutBudget_le_stage1` | $B(t)\le8t^4+17t^3+12t^2+5t$. |
| 26 | `chronological_cubic_sliceRank_peeling` | In any linear space of functions of degree at most three, if the sum of $n$ pairwise products of members has degree at most three, it equals a member on a subspace of codimension at most $18n^2+n$. |
| 27 | `unstructured_deg6_cubic_cubic_collapse_to_deg3` | For a program satisfying the predicate, one subspace of codimension at most $B(t)$ and a program of the same input and gate counts suffice. Each new wire on it has degree at most three and equals the old wire or zero. The restricted quotient dimension is at most $d_2$. Every globally degree-at-most-three affine wire combination has an affine replacement there. |
| 28 | `track44_unstructured_deg6_mm` | If such a circuit $C$ computes `f2MM n`, then $R(n-\lfloor\sqrt{d_2+B(t)}\rfloor)\le3150\,C.\mathrm{mcSize}$. |
| 29 | `track44_unstructured_deg6_matsq_quarter_nsq` | If such a circuit computes `f2MatSq n`, then $R(\lfloor n/2\rfloor-\lfloor\sqrt{d_2+B(t)}\rfloor)\le3150\,C.\mathrm{mcSize}$. |

### Partition rank and quartic kernels

| No. | Theorem | Statement |
|---|---|---|
| 30 | `quad_wedge_partRank_linear` | For $k\ge3$, minimum $P(B)\ge3s+1$ implies $\sum A_i B_i=0$ forces all quadratic $A_i=0$. |
| 31 | `all_s_k_quad_wedge_kform_partRank_rigidity` | For $k\ge3$ this holds at $ks(s+1)/2+k+1$. |
| 32 | `quad_endpoint_counterexample` | For $r\ge1$, in dimension $2r$ some nonzero quadratic $A$ has $P(A)\ge r$ and square zero. |
| 33 | `quad_endpoint_rank10` | In dimension 10 there is a nonzero rank-10 quadratic of $P=5$ with square zero. |
| 34 | `rim_wall_44B_quartic_sliceRank_unbounded_nonrigid` | For $R\ge2$, a product $w=AB$ of quadratics in dimension $4R$ has $S(w)\ge2R-2$, $P(w)=1$ and $\dim\ker L_4(w)\ge\binom{4R}{2}-1$. |
| 35 | `cubic_quartic_partRank_bound` | A nonzero cubic annihilating a quartic $B$ implies $P(B)\le7$. |
| 36 | `cubic_wedge_quartic_partRank_rigidity` | $P(B)\ge8$ suffices for injectivity on cubics. |
| 37 | `two_cubic_quartic_eval` | For cubics $A,C$ and quartics $B,D$ with $AB+CD=0$, every triple $v$ satisfies $P(A(v)B+C(v)D)\le14$. |
| 38 | `wl2a1` | In row 37, $A\ne0$ alone suffices to obtain a nonzero coefficient pair $(a,b)$ with $P(aB+bD)\le14$. The resulting form can be zero. |
| 39 | `quartic_partition_rigidity` | $P(B)\ge15$ and $BD=0$ imply $D=0$ or $D=B$. |
| 40 | `quartic_wedge_kill_bound` | $D\ne0$ and $BD=0$ imply $P(B)\le\max(14,P(D))$. |
| 41 | `gammaTwo_rigidity` | If quadratic $A$ has rank at least 12, its four-variable Pfaffian $w=γ_2(A)$ is nonzero, $\ker L_2(w)=\ker L_3(w)=0$ and $\dim\ker L_4(w)=1$. |
| 42 | `quartic_wedge_quartic_exact_min_dim_12` | In dimensions 5–7 every quartic has fourth kernel dimension at least 5, and in 8–11 at least 69. In every dimension $2m$ with $m\ge6$ some full-rank $A$ gives row 41. Dimension four has a one-dimensional source and is excluded. |

## Remaining scope

The contribution from $B(t)$ is $o(n^2)$ when $t=o(n^{2/3})$. The extractor still charges $d_2$. No automatic bound on that term is asserted. The circuit assumption permits reuse and constrains each exceptional factorization. It does not cover unrestricted operands or arbitrary-depth matrix multiplication in general.

WL2A.1 as written in Stage 1 is settled in rows 37–38. The all-degree, all-family partition-rank program (WL2B.1), an unbounded-depth lower bound (WL2B.2), and optimal general cubic thresholds are outside these theorems. The nonlinear-fiber density discussion (44C) stays in Stage 1. No new Lean theorem about that density is claimed.
