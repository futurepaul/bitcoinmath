# Track 57 | Dyadic Weil rigidity, moment ceilings and binary range avoidance

## Scope and notation

All vector spaces in the avoidance arguments are binary. A word is a function on a finite set. Write $R_A(r)$ for the minimum Hamming distance from $A$ to any matrix of rank at most $r$. Thus $(r,s)$-rigidity means $s<R_A(r)$. For a square matrix indexed by $\mathrm{Fin}(n)$, [rigidity_bridge](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L307) gives the implication to the repository's factorization predicate. Indeed a product through $r$ coordinates has rank at most $r$. Conversely the imported rank factorization theorem gives such a product for any matrix of rank at most $r$.

For other row and column sets the rigidity statements use $R_A$ directly. The Legendre sign convention is $+1$ at zero and $\chi_2$ elsewhere. All matrix fractions refer to the actual rectangular area.

The formal conclusions are the 89 conjuncts of [track57_master_capstone](../../../RhoFloor/Frontier/Track57.lean#L13). The asymptotic interpretations, operation counts, and explanations of how to implement finite choices below are mathematical commentary. The Lean code proves correctness and finite inequalities. It does not supply a verified running-time model.

## 1. A dyadic rigidity estimate

### 1.1. Inputs and estimates

Let $p$ be prime, $n$ the number of columns and $p$ the number of rows. Assume $M\ge2$, $B\ge64M$, $p,n\ge2^B$, $d\ge1$. Define

$$
 K=\left\lfloor\frac{B(M-1)}{2M-1}\right\rfloor-3,
 \qquad E=2\left(\left\lfloor\frac B{32M}\right\rfloor+1\right).
$$

Take $k$ even with $B\le16Mk$ and $dk\le 2^K$. Put $δ=B/(128Mk)$, $s=2Mk$, $H=B-K$, $r\le\lfloor kB/16\rfloor$. Here $s$ is a moment order. Suppose the normalized sign vectors obtained by summing any two distinct sets of $k$ columns have absolute inner product at most $ε=2dk/\sqrt p$. The precise statement [polyRank_of_overlap](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L161) gives

$$ R_A(r)>δpn. $$

For the proof we use the existing binary overlap master theorem in the Alman floor. In addition to even $k$, $1\le k\le n$, $s>0$, $0\le δ<1/2$, and the overlap hypothesis, its two required inequalities are

$$
 k(k-1)<n(1-2δ)^k,
 \qquad 2^r\left(\binom nk^{-1}+ε^s\right)
 \le \left(\tfrac12(1-2δ)^k\right)^{2s}.
$$

The integer estimates proved in [width_budget](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L25) and [rank_budget](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L103) are
$$
 2K+E<B,\quad 2K+6\le B,\quad H+2(K+1)M\le BM,
 \qquad \lfloor kB/16\rfloor+1+(1+E)4Mk\le Hk.
$$
To check them, the quotient before subtracting three is at least three and $(2M-1)(K+3)\le B(M-1)$. Hence $2(K+3)\le B-B/(2M-1)$. Use $E\le B/(16M)+2$ for the first inequality. The third follows by expanding $(2M-1)K$. For the last inequality, $4M(1+E)\le12M+B/4\le7B/16$ and $H\ge B/2+3$. In particular $k\ge4$, $k\le n$, and $(2dk)^2\le p$ by [width_small](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L55).

Since $0<δ\le1/8$, $(1-2δ)^{-1}\le1+4δ\le\exp(4δ)$. Raising to $k$ gives the upper bound $\exp(B/(32M))\le 2^E$ because $e<4$. This proves [signal_budget](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L65) without logarithms or nonintegral powers in the certificate. Now $k(k-1)2^E\le2^{2K+E}<2^B\le n$.

For the other condition, bound the two summands **separately**. The product formula gives $\binom nk\ge(n/k)^k\ge2^{Hk}$. Also $ε^{2M}\le 2^{2(K+1)M-BM}\le2^{-H}$, so $ε^s\le2^{-Hk}$. This avoids inferring an ordering of two quantities from upper bounds by the same number. Thus the left side is at most $2^{r+1-Hk}\le2^{-(1+E)2s}$, bounded by the right side. This proves the claim.

### 1.2. Polynomial and Legendre matrices

For each of $n$ columns choose a distinct monic irreducible $P_y$ of degree $d$ over $\mathbb F_p$ and record the binary indicator of a nonsquare value at $x$. In a pair of distinct subsets only the symmetric difference $T$ survives. Its product $\prod_{y\in T}P_y$ is monic and nonsquare by unique factorization. Its degree $h$ satisfies $1\le h\le 2dk\le\sqrt p$. The imported polynomial overlap estimate uses the Weil bound $(h-1)\sqrt p$ and a correction of at most $h$ from roots. After division by $p$ the result is at most $2dk/\sqrt p$. Applying §1.1 proves [polyLegendreMatrix_polyRank_logSq_rigidity](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L196).

For $P_y=X+y$ indexed by $\mathbb F_p$, these are the Hankel columns. Replacing $y$ by $-y$ permutes columns and preserves rigidity at every rank. See [legendreHankelF2_polyRank_logSq_rigidity](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L208) and [circulantLegendreToeplitzF2_polyRank_logSq_rigidity](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L223). At $r_0=\lfloor kB/16\rfloor$ we have $128kB<2100r_0$. Indeed for $k=4$ the remainder is at most 12 and $r_0\ge32$. For $k\ge5$, $kB\ge640$ and the remainder is at most 15. Both cases give $128(kB-16r_0)<52r_0$. Therefore $δr_0>B^2/(2100M)$, as in [legendreHankelF2_polyRank_beats_sss_by_log](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L230). Merely using a remainder bound of 15 at $kB=512$ would be insufficient.

### 1.3. All integer ranks

Even probe counts alone leave gaps. If
$$
 B^2\le256Mr,\qquad d(16r+2B)\le2^K B,
$$
take $k=2(\lfloor8r/B\rfloor+1)$. Then $16r<kB\le16r+2B$, the lower bound gives $B\le16Mk$ and $B\le4r$, and the upper bound gives $dk\le2^K$. Thus $kB\le32r$. This is [even_probe_for_rank](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L253). Multiplying $δ$ by $r$ and applying [interpolation_bound](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L270) yields
$$
 R_A(r)>\frac{B^2}{4096M}\frac{pn}{r}.
$$
See [polyLegendre_entire_spectrum](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L296) and [legendre_entire_spectrum](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L286). For $n=p$ and the largest $B$ with $2^B\le p$, $2^K$ is within constant factors of $p^{(M-1)/(2M-1)}$. The upper rank endpoint for fixed $d$ has this order times $\log p$, with a factor $1/d$. The lower endpoint is of order $\log^2 p$. For any fixed exponent below $1/2$ one may choose $M$ sufficiently large. In this interval $\log(p/r)$ is of order $\log p$, so the product estimate improves the *expression* $(p^2/r)\log(p/r)$ by a logarithmic factor. This arithmetic comparison does not certify a literature priority claim.

## 2. Ceilings for a single-probe moment ratio

Let $μ$ be a probability distribution on a finite index set. Define $D_t(g)=\sum_{a,b}μ_aμ_b g(a,b)^{2t}$. The product weights sum to one. Jensen for $x^t$ on $[0,\infty)$ gives $D_1(g)^t\le D_t(g)$ for integer $t\ge1$, as in [moment_jensen](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L321). For a signal $b>0$ the ratio of interest is $b^{4t}/D_t(g)$.

### 2.1. Arbitrary probe distributions

Let $v_a\in\mathbb C^n$ be arbitrary unit vectors with $n\ge1$, and take $g(a,b)=|\langle v_a,v_b\rangle|$. The matrix with entries $G_{ij}=\sum_a μ_a\overline{v_a(i)}v_a(j)$ has nonnegative diagonal of sum one. Expanding and switching finite sums gives $D_1(g)=\sum_{ij}|G_{ij}|^2$. Cauchy–Schwarz on the diagonal gives $D_1(g)\ge1/n$. See [weighted_welch_second_moment_lb](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L356). A winning ratio requires $1/n<b^4$.

Assume a nonnegative integer weight $w$, $0\leρ\le1$, and the **signal envelope** $b\le\sum_a μ_aρ^{w(a)}$. This implies $b\le1$. For any $W$ with $ρ^{W+1}\le b/2$, split the sum over $S=\{a:w(a)\le W\}$ and its complement. The complement contributes at most $b/2$, so $μ(S)\ge b/2$. Dropping off-diagonal terms and applying Cauchy–Schwarz gives
$$
 b^2/4\le μ(S)^2\le |S|\sum_{a\in S}μ_a^2\le |S|D_t(g).
$$
Consequently the ratio is at most $4b^{4t-2}|S|\le4|S|$. See [diagonal_collision](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L383) and [arbitrary_dist_ttStar_weight_split_ceiling](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L397).

For probes on $n$ letters from a finite alphabet of size $q$ with distinguished zero, use Hamming weight. The ball of radius zero has one word. Any word of weight at most $W+1$ is obtained by writing a letter at a position of a word of weight at most $W$, including the zero word by a redundant write. Thus the ball has at most $(nq)^W$ elements at radius $W$ by [lightBall_bound](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L618). Choose $n\le2^L$ and $j(1-ρ)\ge1$. Since $ρ^j\le\exp(-1)\le1/2$, at $W=j(L+1)$ the tail is at most $1/(2n)\le b/2$. This proves [arbitrary_distribution_dyadic_ceiling](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L664). With $ρ=1-qδ/(q-1)$ in $[0,1)$, $q\ge2$ and minimal such integers, the base-$q$ logarithm of a winning ratio is $O((1+\log n)^2/δ)$.

A deterministic error budget does not automatically imply the envelope. With $n=2$, $δ=1/8$, the budget $\lfloor δn^2\rfloor$ is zero. A nonzero weight-one binary probe then retains perfect agreement while the independent-noise envelope gives $1-2δ=3/4$. The ceiling applies when the envelope has its own justification.

### 2.2. Shift-invariant positive kernels

Let $f$ be real on the binary $n$-cube, with $f(0)=1$, and suppose $\sum_{x,y}f(x+y)c_x c_y\ge0$ for every real $c$. This is [PositiveKernel](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L472). A shift-invariant unit Gram representation in a complex Hilbert space satisfies it since the quadratic form is a squared norm. Hermitian symmetry makes such a kernel real on a group of exponent two. No dimension enters the argument.

Write $χ_S(x)=(-1)^{\sum_{i\in S}x_i}$ and $w_S=2^{-n}\sum_x f(x)χ_S(x)$. Expanding $\prod_i(1+(-1)^{x_i+y_i})$ proves $\sum_Sχ_S(x)χ_S(y)=2^n[ x=y ]$. This gives [walsh_inversion](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L475). Testing positivity on $χ_S$ and translating one summation variable gives $2^{2n}w_S\ge0$. Evaluation at zero gives $\sum_S w_S=1$.

For arbitrary probe images $v_a$ in the cube put $g(a,b)=f(v_a+v_b)$. The diagonal bound [shiftInvariant_kernel_walsh_diag_lb](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L494) follows by expanding
$$
 D_1(g)=\sum_{S,T} w_S w_T\left(\sum_a μ_aχ_S(v_a)χ_T(v_a)\right)^2
 \ge\sum_S w_S^2 .
$$
For a noise law with moments $\mathbb Eχ_S(e)=η^{|S|}$, [expected_signal](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L543) identifies the signal with $b=\sum_S w_Sη^{|S|}$. Independent flipped bits of probability $(1-η)/2$ have these moments by multiplication.

Assume $n\ge4$, $η\ge0$, $nη^2\le1/4$. Then $η\le1/4$. Put $a=w_\varnothing$, $u=b-a$. We have $0\le u\le(1-a)/4$. The sum of squared noise factors over nonempty sets is $(1+η^2)^n-1\le e^{1/4}-1<1$. Cauchy–Schwarz therefore gives $u^2\le\sum_{S\ne\varnothing}w_S^2$, including $η=0$ without division.

If $a\ge1/9$, then $(a+u)^2\le(1+3a)^2/16\le a$ because $(1-a)(9a-1)\ge0$. Otherwise $a+u\le1/2$ and $(a+u)^2\le2(a^2+u^2)$. In both cases [two_case_ceiling](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L528) gives $(a+u)^4\le a^2+u^2\le D_1(g)$. Raising to $t$ and using Jensen proves [shiftInvariant_nonlinear_kernel_ceiling](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L574). For fixed weight $k$, $η=(1-2δ)^k$ with $0<δ\le1/2$, $4δ k\ge\ln(4n)$ suffices for this conclusion. The implication uses $1-2δ\le\exp(-2δ)$ and is only sufficient. Below that weight threshold the diagonal bound on the probe support limits the ratio to at most the support size. The argument does not assert a common noise parameter for arbitrary mixtures of weights.

For the three-point phase table $(1,-1,-1)$ on the nonzero field elements of $\mathbb F_4$, the normalized constant coefficient is $-1/3$. For each nontrivial character the two nonidentity values sum to $-1$, so each remaining coefficient is $2/3$. The numerical lemma [dft_three_l1](../../../RhoFloor/Frontier/Track57PolyRankWeilAndKernelWalls.lean#L438) checks $|-1/3|+2|2/3|=5/3>1$. Applying the triangle inequality independently to $2k$ such expansions incurs $(25/9)^k$. This observation alone imposes no lower bound on cancellation in a character sum.

## 3. Peeling and avoiding affine unions

### 3.1. Two-local gates

Let $G$ take $m$ inputs to $N>m$ outputs. [TwoLocal](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L202) allows each output to be an arbitrary affine function or any function of two distinct input bits. A gate on at most one bit is affine. The non-affine two-bit tables have odd weight and each has a unique input pair for its minority output. This dichotomy is checked by exhausting the four table entries in [binary_table](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L206). Select such a nonlinear pin, force its minority value and freeze the resulting two inputs. Delete the pin. Substitution preserves the gate class, and stretch increases by one. An avoided word on the restricted generator lifts by inserting the minority bit, since any preimage must give the prescribed pair. If all remaining pins are affine, their linear part has rank at most the number of free inputs, strictly less than the number of outputs. Choose a word outside its range and translate by the constant term. This proves [nc02_peeling_avoid](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L282) and [nc02_exact_threshold](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L722). Taking $N=m$ allows the identity.

### 3.2. Quadratic kernels

Translate a printer by its constant term to get $F(0)=0$. The polar function
$$ P(x,y)=F(x+y)-F(x)-F(y) $$
is additive in both inputs and alternating. For each coefficient of $x_i x_j$ the surviving term is $x_i y_j+y_i x_j$, as proved in [printer_quadratic](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L117). Additive maps are binary linear. In a basis of the input space $U$, the polar values on strictly increasing pairs span all polar values by symmetry and the vanishing diagonal.

Let $V$ be the current output space. Maintain both $\dim V>m=\dim U$ and $\dim V>\binom m2$. Then some nonzero $φ\in V^*$ vanishes on the span just described. Hence $L=φ\circ F$ is linear by [quadratic_kernel_step](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L51). If $L=0$, any word $y$ with $φ(y)=1$ is avoided. Otherwise restrict to $\ker L\to\ker φ$. A preimage of a word in the latter must belong to the former. Both dimensions fall by one, the polar identity persists by restriction, and for $m\ge2$ the quadratic threshold falls by $m-1\ge1$. At $m=1$ the stretch guard leaves a positive output dimension even after the restriction. Induction yields [dense_peel](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L78). Translate the avoided word back by the constant term to obtain [denseQuadPrinter_peeling_avoid_choose2_succ](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L135).

For $m\ge3$, $N=\binom m2+1$ already has positive stretch. At $m=2$ the same formula permits the identity, proved in [dense_two_counterexample](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L144). The four-bit printer [sharpSix](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L149) outputs the six pair products. Its quadratic map is an isomorphism, and its image contains zero and the six unit vectors. Thus there is no nonzero affine equation on that image by [sharpSix_no_kernel](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L154). This proves sharpness of the initial quadratic dependency criterion only. Many words are still avoided at six outputs.

These arguments use local linear equations, with no search for a global polynomial vanishing on the full image. Some instances do have affine relations, which the terminal steps can exploit. Neither the absence of such relations nor a bound on Gaussian-elimination cost is a premise.

### 3.3. Greedy selection

Suppose each pin has the form $x_{a_i}x_{b_i}+\ell_i(x)+c_i$ with $a_i\ne b_i$ and unrestricted linear part. This is [SingleAndQuadPrinter](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L578). Take $0\le t<m$ and
$$ N t(2m-t-1)>m^2(m-1). $$
The strict inequality forces $m\ge2$ and $t\ge1$. Treat pins as distinct edges even when their endpoints coincide with those of other pins. At step $j$ choose the least unused vertex of maximum degree in the uncovered multigraph. If $u_j$ edges remain before the step, their degree sum is $2u_j$ on $m-j$ vertices by [handshake](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L334). Consequently
$$ (m-j)u_{j+1}\le(m-j-2)u_j. $$
Inductively multiplying by positive factors and cancelling $m-j$ gives
$$ m(m-1)u_t\le (m-t)(m-t-1)N . $$
Writing $e=N-u_t$, [greedy_vertex_cover_telescoping_nat](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L396) gives $m(m-1)e\ge Nt(2m-t-1)$. In particular $e\ge m+1$.

The two-endpoint property matters. For example $x_1(x_2+x_3)$ becomes affine on fixing $x_1$, but fixing $x_2$ or $x_3$ alone leaves a quadratic term. A sole linearizing variable per gate does not justify the degree sum $2u_j$. The eight signed majority tables have no linearizing coordinate at all. For the standard polynomial $x_1x_2+x_1x_3+x_2x_3$ either value of any fixed variable leaves the product of the remaining two. See [maj3_no_one_variable_linearizer](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L676). Complementing inputs preserves this failure.

### 3.4. Exact counting and conditional expectation

Fix the selected set $S$. For each of the $2^t$ assignments $α$ on $S$, restrict to the $e$ hit pins. At least one endpoint of each product is fixed, so the resulting function is $M_α x+b_α$ on $m-t$ free bits. [branch_linear](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L589) proves additivity after subtracting the value at zero.

For a single branch $M,b$ and a set $J$ of already fixed output coordinates let $π$ restrict to $J$. For prescribed $y_J$, the surviving image is empty unless $π(y-b)\in\operatorname{im}(πM)$. Otherwise choose one surviving word $z$. Translation by $-z$ identifies the slice bijectively with $\ker(π|_{\operatorname{im}M})$. The map $π|_{\operatorname{im}M}$ has range $\operatorname{im}(πM)$. Rank-nullity therefore gives the exact number of **distinct surviving words**
$$ 2^{\operatorname{rank}M-\operatorname{rank}(πM)}. $$
The consistency test and both cases are in [affine_slice_by_rank](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L689). For a prefix $J$ the projected matrix is precisely the first $|J|$ rows.

Use the sum of these counts over the branches as the potential $Φ$. Initially it is at most $2^t 2^{m-t}=2^m<2^e$. With $l+1$ bits left, the two child potentials sum to the parent by [potential_split](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L504). Take zero if its potential is below $2^l$, otherwise take one. The strict invariant forces the final nonnegative integer potential below one, hence to zero. See [chooseBits_sound](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L536) and [pure_nat_cond_exp_affine_union_avoid](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L564). Extending by zero outside the hit pins proves [singleAndQuadPrinter_subquad_whitebox_avoid](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L627). The product endpoints in a Goldreich specification are distinct, and subtracting their product leaves the two linear pins and a constant. This proves [goldreich4_subquad_whitebox_avoid](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L669).

For $t=\lceil c\log_2 m\rceil$ with fixed $c>0$, the least sufficient integer output count is $\lfloor m^2(m-1)/(t(2m-t-1))\rfloor+1=\Theta(m^2/\log m)$. There are polynomially many branches. Maintaining echelon systems per branch gives a polynomial-time implementation. One can update the prefix by reducing one row per branch per bit, using $O(m^2)$ binary operations per row plus integer arithmetic on counts of $O(m)$ bits. The Lean definition [avoidSingleAndLinearizationUnion](../../../RhoFloor/Frontier/Track57SubquadWhiteBoxAvoid.lean#L622) uses finite images directly. Its count identity justifies replacing enumeration with the rank calculation.

## 4. Rigid spaces and mixed projections

### 4.1. Shifted Weil matrices

Take prime $p\ge3$, $1\le D<p$, columns $0\le y<p-D$, shifts $0\le a<D$. A coefficient word $c$ defines the sum of shifts of the Legendre matrix with indices in its support $C$ by [shiftMap_support](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L33). The map is binary linear. For distinct equal-size column sets let $T$ be their nonempty symmetric difference. Assume $C\ne\varnothing$. The product
$$
 F(X)=\prod_{(y,a)\in T\times C}(X+y+a)
$$
has a factor of multiplicity one. Every integer sum is at most $p-2$, and only $(\max T,\max C)$ attains the largest sum. So that factor occurs exactly once modulo $p$. In a square it would divide the square root and occur at least twice, contradicting primality and cancellation. This proves [nonWrapShiftedLegendre_not_isSquare](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L71).

For $|S_1|=|S_2|=k$ the degree $h=|T||C|$ is at most $2Dk$. Away from roots the sign product agrees pointwise with the quadratic character of $F$. At roots the discrepancy is one in absolute value. If $(2Dk)^2\le p$ the total is at most $(h-1)\sqrt p+h\le2Dk\sqrt p$. Hence the overlap is at most $2Dk/\sqrt p$ by [shiftedWeilSubspace_all_nonzero_overlap_le](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L92). No assumption that the shifted column polynomials are pairwise coprime is needed.

Use §1.1 with $d=D$, $n=p-D$ and $2^B\le p-D$. For any admissible even $k$, [shifted_polynomial_rank](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L214) gives the same positive lower bound for every nonzero coefficient vector. This proves injectivity, so the image has dimension $D$ and exactly $2^D-1$ nonzero words by [shiftedWeilSubspace_rigidity](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L229). The all-ranks statement [shifted_entire_spectrum](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L253) requires $B^2\le256Mr$ and $D(16r+2B)\le2^K B$. Under these guards the interpolating even probe also certifies injectivity.

For the explicit constant fraction use $M=2$, $B=96j$, $j\ge6$, $k=4j$, $2^{96j}\le p-D$, $p\le2^{96j+100}$ and $1\le D$, $D^4\le p$. Then $D\le2^{24j+25}$ and $4j\le2^{j+2}$ give $Dk\le2^{32j-3}$. The rank is $24j^2$ and the fraction is $3/32$ by [shifted_quarter_power](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L262). For this block choice, $2^K/D\ge2^{8j-28}$ still permits a polynomial rank range after allowing the constant overhead in §1.3. This gives simultaneous bounds on the same space. The rectangular area is $p(p-D)$ throughout.

### 4.2. Field-action codes

Let $k>0$ and let the $k\times n$ matrix $G$ have row-code distance at least $d$, meaning $\operatorname{wt}(x^TG)\ge d$ for every nonzero $x$. Choose a binary basis of $\mathbb F_{2^k}$. Write $R(a)$ for the multiplication matrix of $a$ in this basis. The map $a\mapsto R(a)G$ is linear and $R(a)R(a^{-1})=I$ when $a\ne0$. Thus $x^TR(a)$ is nonzero whenever $x$ is, proving [fieldAction_distance](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L308). For $d>0$ the product cannot vanish, proving dimension $k$ in [fieldAction_dimension](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L702).

Stack $\lfloor n/k\rfloor$ full copies and pad with zero rows. For $m\le k$, $t\ge1$, require
$$
 2^r<\sum_{i=0}^t\binom mi,\qquad
 2ts<\lfloor n/k\rfloor(k-m+1)d.
$$
The imported stacked-code theorem applies to every nonzero coefficient by the preceding distance bound. Rigidity excludes the zero matrix, so the stacked map is again injective. This proves [fieldAction_code_rigid_subspace](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L328). The hypotheses concern the actual distance and volume. They do not force an arbitrary input code to have constant rate.

### 4.3. Difference cancellation and pullback

For square $n\times n$ matrices write $\mathcal B_{r,s}=\{L+S:\operatorname{rank}L\le r,\ |S|\le s\}$ where $|S|$ counts nonzero entries. The rank of a difference is at most the sum of ranks because its image lies in the sum of the two images. The support of a difference lies in the union of the supports. Hence $\mathcal B_{r,s}-\mathcal B_{r,s}\subseteq\mathcal B_{2r,2s}$.

Let every nonzero element of a linear space $W$ be $(2r,2s)$-rigid. If $X+Z,Y+Z\in\mathcal B_{r,s}$ for $X,Y\in W$, their difference $X-Y$ is in $W\cap\mathcal B_{2r,2s}=\{0\}$. Thus $X=Y$ by [difference_cancellation](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L375). Assign each failing candidate in any finite subset of $W$ one witnessing shift $Z\in K$. This assignment is injective. By [winner_count](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L396) at most $2^{\dim K}$ fail, leaving at least $2^{\dim W}-2^{\dim K}$ successes on the whole space, positive when $\dim W>\dim K$. This is [rigid_subspace_difference_cancellation](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L415).

For a linear map $A$ and bias $b$, the mixed printer outputs $A(LR+S)+b$ with inner dimension $r$ and $|S|\le s$. Take $K=\ker A$. A collision with $A(X)+b$ puts $LR+S-X$ in $K$, so $X+K$ intersects the bad set. This proves [mixed_of_coset](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L431). Three consequences follow.

1. If the rank of $A$ is below its output dimension, choose a nonzero functional annihilating its range. A target on which the functional differs from its value at $b$ is avoided by [rank_deficient_avoid](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L452).
2. If every $Z\in K$ has rank at most $d$, a collision writes $X=(LR-Z)+S$ with rank at most $r+d$ in parentheses. An $(r+d,s)$-rigid $X$ therefore gives an avoided target. See [mixedRigidityGen_whitebox_pullback_avoid](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L439) and the matrix-vector version [mixed_matrix_pullback](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L695). This includes injective $A$ with $d=0$.
3. For any fixed nonzero $X$ the quotient by its span has a one-dimensional kernel and sends $X$ and zero to the same value. Zero factors and zero error print the proposed target for any bias by [fixed_target_kill](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L465). No rigidity of the target removes this obstruction.

### 4.4. Zero-error Gabidulin extraction

Let $n>0$, $l=n-2r$ with natural subtraction, and $E=\mathbb F_{2^n}$. In a binary basis consider the matrices of
$$ x\longmapsto\sum_{i=0}^{l-1} c_i x^{2^i},\qquad c\in E^l. $$
Frobenius additivity makes these maps binary linear. Dependence on the coefficients is also binary linear. A nonzero coefficient at $j$ is the coefficient of the distinct power $X^{2^j}$, so the polynomial is nonzero. Its degree is at most $2^{l-1}$. Its kernel has at most that many elements by the root bound, hence dimension below $l$ by [linearized_kernel_bound](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L496). Rank-nullity gives $n<\operatorname{rank}M_c+l$ for $c\ne0$, proving [gabidulin_rank](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L537). Thus the coefficient map is injective. For $l>0$ every nonzero rank exceeds $2r$, which is equivalent to doubled rigidity at zero error. The case $l=0$ gives the zero space. The dimension is $nl$ by [gabidulin_space](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L563).

Let $d=\dim\ker A<nl$. Any enumeration of $2^d+1$ distinct space elements contains a winner by the finite-subset count. Test $\operatorname{rank}(X+Z)>r$ for all $2^d$ kernel elements in turn. [gabidulin_mixed_avoid](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L589) proves existence of an enumeration, correctness of the first passing index for **every** such enumeration and avoidance of its biased projection. Given field and kernel bases, successive binary coefficient words suffice. There are at most $(2^d+1)2^d$ rank tests, polynomially many for $d=O(\log n)$. No rank bound on individual kernel elements is imposed here.

### 4.5. Quadratic printers as projected outer products

Use $u=(x,1)$ and Mathlib's column-major vectorization, indexed by (column, row). The linear map [projection](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L632) reads $u_i u_j=x_i x_j$ for $i<j<m$ and $u_i u_m=x_i$ from the last column, with coefficients given by the printer. Adding the constant vector gives
$$ G(x)=A_G\operatorname{vec}(uu^T)+b_G $$
at every input by [quadPrinter_eq_projected_rank1_bilinear](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L640). The last diagonal entry is one, so the outer product has rank exactly one by [augmented_rank_one](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L672). Rank-nullity gives $(m+1)^2-\operatorname{rank}A_G$ by [projection_nullity](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L650). For the zero printer at $m=N=1$ the nullity is four, whereas subtracting $N$ gives three, as checked by [projection_deficient_example](../../../RhoFloor/Frontier/Track57RigidSubspacesAndMixedAvoid.lean#L660). The input is a tied pair of factors with last coordinate one. This identity does not assert equality with the image of all unrestricted rank-one inputs.

## 5. Open questions

**WL57.1 is open.** The estimates above concern specific single-probe certificates and their noise assumptions. They leave open constant-fraction rigidity at rank $\omega(\log^2 n)$ and an explicit rank–sparsity product $n^{2+ε}$ for fixed $ε>0$.

**WL57.2 is open.** The greedy graph argument needs one product per pin. It leaves general quadratic and universal-generator avoidance at near-linear stretch unresolved. Difference cancellation gives a count. Efficient extraction for positive error and growing kernel dimension also remains open.
