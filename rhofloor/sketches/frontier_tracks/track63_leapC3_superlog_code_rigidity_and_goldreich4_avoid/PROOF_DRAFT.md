# Track 63 · Proof guide and boundaries

The four modules prove finite statements. The [verification record](TRACK63_LEAN_STATUS.md) indexes every declaration. The [sketch](SKETCH.md) and [wish proofs](WISH_PROOFS.md) are unchanged Stage 1 inputs. All dimensions, powers and budgets below are natural numbers unless otherwise indicated. Finite averages use the uniform distribution.

## A2 · Swapping the sums

Let R(A,r) denote the least Hamming distance to a matrix of rank at most r. For a binary N by N matrix, [IsEpsBiased2m](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L35) tests every nonzero vector u of weight at most 2m against the absolute mean sign of Aᵀu.

For a k-tuple a, form the binary sum of its coordinate vectors with multiplicity. Correlation is the row mean of the product of two resulting sign vectors. The moment is the mean of the 2m power of the correlation for two independent probes of A.

* [swappedSum_evenMoment_eq](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L52) needs no parity or size conditions. Expand the power over 2m row positions. The two column tuples are independent. Interchanging products gives the 2k power of the column mean of the row-sign product.
* [swappedSum_evenMoment_le](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L111) assumes N ≥ 4 and the bias condition. If the tuple vector vanishes, the first row label occurs again. Delete it and one partner. Counting insertions gives at most (2m N)^m such tuples. The rest have nonzero parity vectors supported on at most 2m positions. The upper bound is (2m/N)^m + ε^(2k).
* [evenK_jensen_signal_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L145) assumes N ≥ 4, even k, δ ≤ 1/8 and distance(A,L) ≤ δN². The joint mean of the entrywise sign products is at least 1−2δ. Averaging a k-tuple takes each row mean to its kth power. Even-power Jensen includes rows with more than half their coordinates changed.
* [even2m_rank_moment_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L213) assumes N ≥ 4 and rank(L) ≤ r. Tensor both sign vectors to order 2m. Group probes by the output of L, of which there are at most 2^r. Apply Cauchy on each group and then on the output set. The cross-group Gram terms are nonnegative even powers. The signal to power 4m is at most 2^r times the moment.

[epsBiased2m_rigidity_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L250) requires N ≥ 4, 1 ≤ m, 4m ≤ N, even k ≥ 2, 0 ≤ ε < 1, 0 < δ ≤ 1/8 and the bias condition. Put U = (2m/N)^m. The two tests ε^(2k) ≤ U and 2^(r+1) U < (1−2δ)^(4mk) rule out every rank-at-most-r candidate within δN² edits. The conclusion is δN² < R(A,r).

### Numerical parameters and code hypotheses

[dyadic_rigidity_product](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L271) uses positive integers h,a,t, m = th, r = mh, 2m·2^(4h) ≤ N ≤ 2^(4ah) and bias at most 2^(−h). Choose k = 2am and δ = 1/(32at). Bernoulli gives (1−2δ)^(8at) ≥ 1/2. The length bounds give both numerical tests. Hence h²N² < 32ar R(A,r).

[superlog_rank_band](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L540) assumes h ≥ 4, g ≥ 4, 2g < b, b ≤ 4a and N = 2^(bh). Set U = 2^((b−g)h). The bias requirement is 2^(−h) through moment parameter floor(2U/h). Then U² > N. For N < r² and r ≤ U take t = floor(r/h²)+1. The rounded rank th² lies between r and 2r. Monotonicity gives

    (bh)² N² < 64 a b² r R(A,r).

Thus U = N^(1−g/b). For b = 20, g = 4 and a = 5 the endpoint exponent is 4/5. A positive rational g/b ≤ γ below 1/2 covers ranks through N^(1−γ) on the stated lengths when the input hypotheses hold. The interval above √N is relevant for γ < 1/2.

* [zeroPad_code_bias_le](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L330) uses n > 0 and weight at least d. Padding by n zeroes gives bias 1−weight/n.
* [expanderWalk_twoStep_opNorm_le](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L344) uses a normed ring, ‖J‖, ‖D‖ ≤ 1, ‖P−J‖ ≤ λ and ‖JDJ‖ ≤ η. Expanding P = J + (P−J) bounds ‖PDP‖ by ρ = η + 2λ + λ².
* [bchExpanderMatrix_isEpsBiased2m](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L367) takes binary D by N matrices H,W. Every nonzero u of weight at most 2m must have Hu ≠ 0. For nonzero v the absolute bias of Wᵀv is bounded by ‖T(v)^t‖ and ‖T(v)‖ ≤ ρ in a normed ring with norm-one identity. Submultiplicativity gives bias at most ρ^t for HᵀW.
* [bchExpander_rigidity_band](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L604) combines the band with this distance condition at floor(2U/h). For all v, ‖S(v)‖ ≤ 1. The J, P and JS(v)J bounds above hold, with the last needed only for nonzero v. For those v, the signed mean of Wᵀv must equal φ(v,(PS(v)PS(v))^t), with |φ(v,X)| ≤ ‖X‖ for every v,X. The decay test is ρ^t ≤ 2^(−h).

The good-code family, operator representation, existence and parameter compatibility of the expander and truncated BCH check, and depth-two circuit asymptotics are outside Lean. The padding lemma by itself supplies no operator.

## A1 · Rim Wall 63-1 and collision tests

[macWilliams_krawtchouk_code_duality](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L404) allows any binary subspace V of length N and any nonempty finite sampler S. Write m = dim V. Square the character means and exchange sums. Outside V⊥ translation by a codeword with character −1 cancels the sum. Inside V⊥ it is 2^m. Removing the zero word gives 1 plus the sum over nonzero words, equal to 2^m times the dual-hit probability. Taking the inclusion of the weight-w sphere as S gives the normalized Krawtchouk character. [code_sphere_packing_lower](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L629) keeps identical sample indices and gives 2^m divided by the sampler size. The random-code ensemble estimate is separate.

[gamma_chi2_cp_master_ceiling](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L428) assumes finite weights wᵢ ≥ 0, a ≥ 0 with a + Σwᵢ = 1, |cᵢ| ≤ γ, γ ≥ 0 and cp > 0. Set u = Σwᵢcᵢ and D = max(a²+Σwᵢ²,cp). Triangle and Cauchy give |u| ≤ γ and u² ≤ Σwᵢ² Σcᵢ². The fourth-power inequality yields

    (a+u)^4 / D ≤ 8 + 8 min(γ^4/cp, γ² Σcᵢ²).

This estimate is independent of code dimension. Kernel applications must supply the normalized spectrum, biases and denominator bound. Typical high-rate ensembles and orbit distributions are outside this scalar theorem.

[fakeZeroMatrix_artifact](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L522) checks the identity of size 8 at rank zero, m = 8 and δ = 1/8. Eight edits suffice, yet the zero-noise atom gives (7/8)^256 / (1/2)^64 > 1. That score cannot be a valid rank bound against every fixed sparse perturbation. A general sparse matrix may have zero rows.

[ballIndicator_ttStar_rank_lb](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L498) assumes a nonempty finite probe family Vᵢ of N by m matrices, rank(L) ≤ r, and finite sets Bᵢ containing LVᵢ. Put aᵢ = 1/√|Bᵢ|. At most 2^(mr) low-rank outputs are possible. Sum the weighted indicators over these outputs, apply Cauchy, then extend the nonnegative sum over all outputs. This gives

    (Σaᵢ)² ≤ 2^(mr) Σᵢⱼ |Bᵢ ∩ Bⱼ| aᵢ aⱼ.

[sparse_ballIndicator_ttStar](../../../RhoFloor/Frontier/Track63SwappedSumAndMacWilliamsRigidity.lean#L651) derives membership from distance(A,L) ≤ s with Bᵢ = {AVᵢ + SVᵢ ∣ nnz(S) ≤ s}. Duplicate syndromes count once. The Stage 1 random-matrix argument estimates full-rank probe differences. The missing rank-deficient contribution matters because an additive exceptional probability of order 2^(−(N−m)) cannot simply be absorbed into a term of order 2^(−Ω(N²)). No random-matrix escape rate follows here.

## B1 and B2 · Rational tests for local generators

### Trace soundness and expectation

[degreeNormalized_trace_pureRat_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L198) allows a rational matrix W on finite types, q ≥ 1, natural weights rᵢ,cⱼ ≥ 1 and vectors x,y whose coordinates square to 1. Let D,C be the weight diagonals and M = D⁻¹ W C⁻¹ Wᵀ. The theorem bounds (xᵀWy)^(2q) by (Σrᵢ)^q (Σcⱼ)^q tr(M^q).

D and DM are symmetric positive semidefinite by diagonal positivity and congruence. Since MᵀD = DM, induction in steps of two gives the same property for DM^n. Testing a rational quadratic form on tx+y gives Cauchy by its discriminant. For f(n) = xᵀDM^n x this yields f(n+1)² ≤ f(n)f(n+2). The growth argument treats zero values separately. Cauchy against coordinate vectors and then against M^q x gives f(q) ≤ f(0) tr(M^q). The weighted inequality on y and C⁻¹Wᵀx finishes the proof.

[asymmetric_rect_normTrace_exp_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L400) assumes a nonempty finite sampler, q ≥ 1, signs squaring to 1 and vanishing product mean on each nonempty subset of at most 2q edge labels. Degrees are now actual endpoint multiplicities, with positive lower bounds D_L,D_R. Parallel edges have separate labels. With P = evenParts(2q,0,0), the bound is P min(n_L,n_R) / min(D_L,D_R)^q.

The recurrence [evenParts](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L238) counts completions with n steps remaining, a odd blocks and b positive even blocks. Start a block or join one of the existing blocks. In the walk proof it suffices to remember the odd labels. A step outside this set has total normalized weight ≤ 1. A step hitting one of its a members has weight at most 1/D per member, D = min(D_L,D_R). The inductive budget divides the pairing recurrence by D^floor((n+a)/2). The terminal odd product cancels by independence. The pairing recurrence is bounded by the even-partition recurrence. Trace cyclicity permits starting on the smaller side. [score](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L543) restricts both endpoints to their ranges before inverting degrees.

### Extraction

The literals are a XOR α and b XOR β. Their conjunction has sign (1+A+B−AB)/2 for literal signs A,B. Multiply by the sign of the linear part and the offset. [andXor_fourTerm_fourier_eq](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L30) and [goldreich4_fourTerm_fourier_eq](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L37) allow all Boolean arguments. [fourTerm_avoids](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L517) applies to any four-term expansion of the signed correlation whose last absolute value is at most half the output count and whose other three absolute values sum to strictly less than half, pointwise on all inputs.

[kCore_peeling_edgeLoss_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L459) assumes d ≥ 1 and 3m(d−1) below the edge count. Removing a deficient fiber loses at most d−1 edges and eliminates at least one live role-variable pair. The output is a nonempty subset with active degrees at least d and loss at most 3m(d−1). [greedy_bipartite_matchingColor_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L471) assumes d ≥ 2 and endpoint degrees strictly below d. Each new edge sees at most 2(d−2) conflicts, so 2d−3 colors suffice.

For AND+XOR, [TraceTests](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L681) uses three graphs joining c to a singleton, c to a, and c to b on the core. The latter two signs absorb the literal masks. Each test is 3^(2q) times its score strictly below 1. The first graph gives a trace estimate even for the linear term. [andXor_traceTests_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L742) needs q ≥ 1, a nonempty tested subset and the three inequalities. A hit forces the three unhalved contributions to sum to at least the number of tested edges.

[andXor_polyTime_mPow1PlusInvQ_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L765) assumes m ≥ 3, q ≥ 2, d ≥ 1, N ≥ 12md and d^q ≥ 3^(2q) P·3m, with a nonempty 2q-wise sign sampler on all outputs. Restriction to the core and deterministic masks preserve cancellation. Scaled expected scores sum to less than one since 1+2m < 3m. A seed below one passes all three tests. The target equals the sampled word XOR the offsets. Taking d = ceil(9(3Pm)^(1/q)) gives sufficient size 108(3P)^(1/q)m^(1+1/q)+12m. [andXor_certified_exists](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L789) uses [cubeIndependent](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L611) to discharge the sampler premise. This full cube has exponential size.

### All 256 truth tables

[all256_local3_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1151) assumes positive m,d,q, N ≥ 256·12md and d^q > 32^(2q) P·3m, with the same nonempty sampler condition. Each output may use a different truth table on an ordered triple with repetitions. Pick a table occurring at least 12md times and peel within its fiber. More than m edges survive.

For any table other than parity or its complement, [WalshTests](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L958) checks the three coordinate-pair graphs at scale 32^(2q). The trace bound permits constant signs, so these graphs control all seven proper Walsh characters. On a hit, expanding the indicator of pattern p shows that eight times its multiplicity differs from sign(f(p)) χ(p) C by less than 7N′/32, where χ is the triple parity sign, C the cubic correlation and N′ the core size. Some pattern occurs more than N′/16 times. Its predicted sign must agree with every other pattern since 14/32 < 1/2. This forces parity up to sign. Markov supplies a seed passing all three tests.

For a parity table, two distinct subsets of surviving equations have the same vector of incidence parities. The dimension count is on these signatures. The resulting product identity holds on every input. Flipping one bit of their symmetric difference from the constant offset violates it. [ParityCheck](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L1107) records both the universal product identity and the failed target identity. Both branches return structural witnesses.

### Goldreich4

[goldreich4_pairTests_sound](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L817) assumes N ≥ 1, q ≥ 1 and the three tests on (c,d), ((c,d),a) and ((c,d),b), including the literal masks. [goldreich4_pairCore_avoid](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L859) supplies a seed when d₀ ≥ 1 bounds every active c,d,a,b and ordered-pair (c,d) degree from below, d₀^q > 3^(2q) P·3m and the sampler has the stated 2q-wise independence. This is a high-codegree subclass. [matchingBucket_square_le](../../../RhoFloor/Frontier/Track63FourierTruncAndNormTraceAvoid.lean#L888) separately bounds the squared signed sum by the bucket count times the sum of the edge count and the ordered off-diagonal products within buckets. Only unit signs are required.

The proposed general Õ_q(m^(3/2+3/(2q))) algorithm still needs the high/low split, dependence analysis for the lifted walks, dyadic estimates and simultaneous tests. These are outside the formal Goldreich4 theorem. No Track 60 module is imported. The C4 mass 163/16 is a finite verifier check for four disjoint quadratic pairs. The BCH sampler family size and deterministic runtime estimates in the sketch are outside Lean.

## B3 · Entire kernel cosets over the binary field

[rectBlockRankCertifier_sound](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L39) uses embeddings of the row and column packings. More than s blocks of rank above r force more than s changes. Choosing one discrepancy on each such block is injective by the two embeddings.

For a linear projection P from any finite-dimensional parameter space K with dim K ≤ d, [quotientComplement_block_allCoset_fullRank](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L67) assumes (d+1)w ≤ h. The joint column space is the image of a linear map on w copies of K. Its dimension is at most dw, so an injection from w coordinates fits in the quotient. Lift it along the quotient map. Projecting the kernel equation for B+Pz into the quotient proves full column rank for all z simultaneously.

For h = d+r+2, w = r+1 and dim K ≤ d, [condExp_reducedHeight_block_exists](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L184) considers each nonzero vector x of width w. Evaluation B ↦ Bx is onto. Modulo the range of z ↦ (Pz)x it has rank at least w+1. Each bad kernel therefore has at most 2^(hw−w−1) elements. Even using 2^w possible tests gives a strict union bound. This proves existence. The verifier implements bitwise conditional expectation with binary elimination. Lean does not implement or time the elimination.

For a mixing matrix A with N² input coordinates, arbitrary output offset b, and dim ker(A) ≤ d, the exact size conditions are as follows.

| Theorem | Fit | Strict sparse budget |
| --- | --- | --- |
| [mixedRigidityGen_superlog_d_quotient_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L248) | (d+1)(r+1) ≤ N | s < floor(N/((d+1)(r+1))) floor(N/(r+1)) |
| [reducedHeight_coset_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L257) | d+r+2 ≤ N | s < floor(N/(d+r+2)) floor(N/(r+1)) |
| [pureSparse_r0_constantRate_coset_avoid](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L265) | r = 0, d < N² | s < floor(N²/(d+1)) |

The rank-zero construction packs arbitrary disjoint sets of d+1 coordinates. All three conclusions use [MixedWitness](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L224). It requires R(X+unvec Z,r) > s for every kernel vector and excludes A·vec(X)+b from all A·vec(L+S)+b with rank(L) ≤ r and nnz(S) ≤ s. Equality of those outputs would put vec(L+S−X) in the kernel. The construction never lists the shifts. The proofs use choice to lift maps and assemble the blocks.

[cosetAvoidRankLe_iff_not_mem_bilinearRange](../../../RhoFloor/Frontier/Track63SuperlogCosetQuotientAvoid.lean#L305) holds for all r, square X and binary linear maps H into a module. A rank-at-most-r matrix in X+ker H factors through r columns and has image H(X). Conversely a factorization with that image differs from X by a kernel element. This is Rim Wall 63-2.

## Open questions

**WL63.1 is open.** Prove the explicit ball-collision estimate or another rigidity mechanism beyond the log-squared product scale.

**WL63.2 is open.** The linear-stretch AND+XOR problem, the stronger Goldreich5 target and efficient dense bilinear avoidance for large kernels remain unresolved.
