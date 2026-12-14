# Track 52 · Proof of the two packages

The entry point is [`track52_master_capstone` · Track52.lean:22](../../../RhoFloor/Frontier/Track52.lean#L22). Throughout, averages are uniform finite sums divided by the cardinality of a nonempty set. Inequalities of natural numbers use truncated subtraction and floor division. A minimum degree means both a lower bound on every nonzero supported function and a witness attaining it.

## A. Binary rigidity

### A1. Two quadratic algebras

[`F4` · Track52Characters.lean:21](../../../RhoFloor/Frontier/Track52Characters.lean#L21) uses pairs over $\mathbf F_2$ in the basis $1,\omega$, with $\omega^2=1+\omega$. Neither binary scalar solves this equation, so the quadratic algebra is a field. The three nonzero elements are $1,\omega,1+\omega$ in order of exponent modulo three. Write $\psi(a+b\omega)=(-1)^b$. Its additivity in multiplicative notation and its phase sum follow by evaluating the two bits. Specifically
$$
\psi(x+y)=\psi(x)\psi(y),\qquad
\sum_{e\in\mathbf F_3}\psi(\omega^e z)=
\begin{cases}3&z=0,\\-1&z\ne0.\end{cases}
$$
See [`f4OmegaPow_units` · Track52SuperLogF2Rigidity.lean:206](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L206), [`psiF4_add` · Track52Characters.lean:45](../../../RhoFloor/Frontier/Track52Characters.lean#L45) and [`psiF4_unit_sum` · Track52Characters.lean:56](../../../RhoFloor/Frontier/Track52Characters.lean#L56).

[`EisensteinQ` · Track52Characters.lean:22](../../../RhoFloor/Frontier/Track52Characters.lean#L22) uses pairs over $\mathbf Q$ with $\zeta^2=-1-\zeta$. Conjugation sends $(a,b)$ to $(a-b,-b)$ and the norm is $a^2-ab+b^2$. On the order-three group the values of $\psi(\omega^v)$ are $1,-1,-1$. Thus
$$
\psi(\omega^v)=\sum_{u=0}^2 c_u\zeta^{uv},\qquad
(c_0,c_1,c_2)=(-1/3,2/3,2/3).
$$
The squared norms of the three summands are $1/9,4/9,4/9$. Both statements reduce to finite arithmetic in [`eisenstein_three_point_dft` · Track52Characters.lean:71](../../../RhoFloor/Frontier/Track52Characters.lean#L71) and [`dft_weights` · Track52Characters.lean:78](../../../RhoFloor/Frontier/Track52Characters.lean#L78).

**N52.A1.** In any 16-element field with a copy of $\mathbf F_4$, each subfield element satisfies $z^4=z$. Its absolute trace $z+z^2+z^4+z^8$ therefore vanishes in characteristic two. The algebra $t^2=t+\omega$ over $\mathbf F_4$ realizes such a field, since all four possible roots fail. At multiplier one the three phases give sign $+1$ and the normalized constant Fourier coefficient is one. This disproves the proposed uniform weight bound for that choice of phase. See [`trace16_subfield_collapse` · Track52Characters.lean:84](../../../RhoFloor/Frontier/Track52Characters.lean#L84), [`f16Irred` · Track52SuperLogF2Rigidity.lean:212](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L212), [`f16_card` · Track52SuperLogF2Rigidity.lean:219](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L219) and [`trace16_constant_phase` · Track52SuperLogF2Rigidity.lean:224](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L224).

### A2. The small-output inequality

Write $\langle f,g\rangle=\mathbb E_x f(x)g(x)$ as in [`normInnerG` · Track52Averages.lean:26](../../../RhoFloor/Frontier/Track52Averages.lean#L26). Let $p_i,q_i$ be rational vectors of normalized squared length one, with at most $M$ distinct $q_i$. For integer $s\ge1$, tensor each vector over $s$ independent coordinates. Inner products become their $s$th powers by [`avg_tensor` · Track52Averages.lean:44](../../../RhoFloor/Frontier/Track52Averages.lean#L44). In a fibre $I$ of a common tensorized output $q^{\otimes s}$, choose signs for $p_i^{\otimes s}$ making its inner product with the output nonnegative. Use the fibres of the original outputs so their number is at most $M$. Cauchy–Schwarz and expansion of the signed sum give
$$
\left(\sum_{i\in I}|\langle q_i,p_i\rangle|^s\right)^2
\le\sum_{i\in I}\sum_j|\langle p_i,p_j\rangle|^s .
$$
The last sum can include every $j$ because each summand is nonnegative. Apply Cauchy–Schwarz across the fibres, divide by the square of the number of indices, and bound the outer average on the right by a maximum. The inequality $|\mathbb E X|^s\le\mathbb E|X|^s$ follows from the triangle inequality and the nonnegative tangent estimate below. This proves [`small_output_overlap_rat` · Track52Averages.lean:151](../../../RhoFloor/Frontier/Track52Averages.lean#L151),
$$
|\mathbb E_i\langle q_i,p_i\rangle|^{2s}
\le M\max_i\mathbb E_j|\langle p_i,p_j\rangle|^s.
$$

### A3. Signed probes and conditioning

For $x,y\ge0$, put $D_s=x^s-y^s-sy^{s-1}(x-y)$ for $s\ge1$. Then $D_1=0$ and $D_{s+1}=xD_s+sy^{s-1}(x-y)^2$. The case $s=0$ is equality. For even $s=2q\ge2$, apply the estimate to $|x|,|y|$ and use $y^{s-1}x\le |y|^{s-1}|x|$. Averaging with $y=\mathbb E x$ cancels the linear term. See [`rat_even_pow_tangent` · Track52Averages.lean:63](../../../RhoFloor/Frontier/Track52Averages.lean#L63) and [`avg_even_pow` · Track52Averages.lean:85](../../../RhoFloor/Frontier/Track52Averages.lean#L85).

Write $V_j=\mathbf F_3^j$, $v=3^m$ and $D_{xy}=\omega^{x\cdot y}$ for $x,y\in V_m$. A frame $A:V_k\to V_m$ has columns $a_i$. A probe is an injective frame together with $e\in V_k$. Its vector on a matrix $H$ is
$$
p_H(A,e)(x)=\psi\left(\sum_i\omega^{e_i}H_{x,a_i}\right).
$$
It has squared length one. If $D=L+S$ then $p_Dp_L=p_S$ pointwise. Before conditioning, uniform frames give independent uniform columns. The row average of one random signed summand after applying $\psi$ is $b_x=1-\tfrac43\,|\{y:S_{xy}\ne0\}|/v$. Independence and additivity give average response $\mathbb E_x b_x^k$. For $k=2q$, $q\ge1$, this is at least $c^k$ whenever
$$
13/15\le c\le 1-\frac{4\,|\operatorname{supp} S|}{3v^2}.
$$
By A5 the bad frame probability is at most $\tfrac12 3^{-(m-k)}$. For $4k\le m$ this is below $c^k/10$ since $1/27<c/5$ and $k\ge1$. Bad frames contribute at most their probability. The remaining unnormalized contribution is positive, so dividing by the good probability can only increase it. Hence the mean correlation on probes exceeds $9c^k/10$. See [`dftF3F4` · Track52Characters.lean:93](../../../RhoFloor/Frontier/Track52Characters.lean#L93), [`probeVec` · Track52Characters.lean:117](../../../RhoFloor/Frontier/Track52Characters.lean#L117), [`probe_unit` · Track52Characters.lean:126](../../../RhoFloor/Frontier/Track52Characters.lean#L126) and [`correlation_lower_bound_f4` · Track52Signal.lean:79](../../../RhoFloor/Frontier/Track52Signal.lean#L79).

### A4. Fourier mass and overlap

Let $a(u)=\prod_i c_{u_i}$. The expansion of $p_D(A,e)$ in the quadratic algebra has terms
$$
a(u)\zeta^{u\cdot e+x\cdot Au}.
$$
For a subspace $W\le V_m$ put $U=A^{-1}(W)$. Injectivity gives $\dim U\le\dim W$. Choose a minimum set $J$ of coordinates separating points in $U$. Erasing any coordinate of $J$ leaves a nonzero vector invisible on the others. Rescale it to project to the corresponding coordinate unit. Thus projection to $J$ is surjective as well as injective and $|J|\le\dim U$. Outside $J$, each squared coefficient is at most $4/9$. On $J$, the squared product weights sum to one over all assignments. Consequently [`subspace_fourier_weight_f4` · Track52Fourier.lean:96](../../../RhoFloor/Frontier/Track52Fourier.lean#L96) gives
$$
\sum_{Au\in W}a(u)^2\le(4/9)^{\max(0,k-\dim W)} .
$$

Multiply the expansions for two probes and average over $x$. A nonzero frequency has a nonzero coordinate, whose three-character sum vanishes. Thus only $Au+Bv=0$ survives. Taking the first basis coordinate after summation recovers the rational inner product. Each residual root of unity has first coordinate of absolute value at most one. Use $2|a(u)a(v)|\le a(u)^2+a(v)^2$. Each fixed frequency on either side has at most one partner, by injectivity, and belongs up to sign to both images. Applying the preceding mass bound to their intersection proves [`overlap_bound_f4` · Track52Fourier.lean:207](../../../RhoFloor/Frontier/Track52Fourier.lean#L207),
$$
|\langle p_D(A,e),p_D(B,f)\rangle|\le (4/9)^{k-\dim(\mathrm{im}\,A\cap\mathrm{im}\,B)}.
$$

### A5. Tail and moment

Sample an unrestricted frame $B:V_k\to V_m$ and fix $W$ of dimension $w$ with $w+k\le m$. For any injection $E:V_t\to V_k$, $BE$ is uniform. Indeed a left inverse $G$ lets one translate $B$ by $CG$ to translate $BE$ by arbitrary $C$. All $t$ columns land in $W$ with probability $3^{-(m-w)t}$. There are at most $3^{kt}$ choices of $E$. If $\dim B^{-1}W\ge t>0$ there are at least two witnesses, $E$ and $-E$. Double counting gives [`raw_tail` · Track52Tail.lean:118](../../../RhoFloor/Frontier/Track52Tail.lean#L118),
$$
2\Pr(\dim B^{-1}W\ge t)\le 3^{-(m-w-k)t}.
$$
Taking $W=0,t=1$ gives [`bad_frames` · Track52Tail.lean:147](../../../RhoFloor/Frontier/Track52Tail.lean#L147). The good probability is at least $1/2$. For $W=\mathrm{im}\,A$ with $A$ injective, conditioning on good $B$ identifies the preimage dimension with $\dim(W\cap\mathrm{im}\,B)$. Thus for $g=m-2k>0$ the tail at $t$ is at most $3^{-gt}$, including $t=0$ by equality. Phases do not change the event. This is [`subspace_intersection_tail_f3` · Track52Tail.lean:194](../../../RhoFloor/Frontier/Track52Tail.lean#L194).

At $s=2g$ bound the contribution of intersection codimension $i$ by the tail at $k-i$ times $(4/9)^{2gi}$. Summing over $0\le i\le k$ gives at most
$$
3^{-gk}\sum_{i=0}^k (16/27)^{gi}
\le 3^{-gk}\sum_{i=0}^k (16/27)^i < 3\cdot 3^{-gk}.
$$
The geometric sum is below $27/11$. This proves [`high_moment_overlap_f4` · Track52Tail.lean:245](../../../RhoFloor/Frontier/Track52Tail.lean#L245), including $k=0$.

### A6. Rank, the binary lift and padding

A factorization $L=UV$ through $r$ coordinates gives at most $4^r$ outputs, since all weighted column sums first pass through a vector in $\mathbf F_4^r$. Conversely if the rank is at most $r$, embed the range into the $r$-dimensional coordinate space and compose with a left inverse and the range inclusion. See [`outputs_le` · Track52Signal.lean:114](../../../RhoFloor/Frontier/Track52Signal.lean#L114) and [`hasRectRankLe_iff_rank_le` · Track52SuperLogF2Rigidity.lean:175](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L175).

Put $q=\lfloor m/8\rfloor$, $k=2q$, $g=m-2k$. In both ranges $4k\le m$, $g>0$. A2, A3 and A5 contradict one another if
$$
3\cdot4^r 3^{-gk}\le(9c^k/10)^{4g}.
$$
Equivalently $3\cdot4^r((10/9)^4)^g\le(3c^4)^{gk}$. Raise to the positive integer $d$, use $(10/9)^4<2$, $3^d\le 2^b$, $2^a\le(3c^4)^d$, and compare $b+2rd+gd\le agk$.

| Lower limit | Error fraction | c | $r=\lfloor m^2/h\rfloor$ with h | $(a,d,b)$ |
| --- | --- | --- | --- | --- |
| 24 | 1/50 | 73/75 | 16 | (4,3,5) |
| 48 | 1/10 | 13/15 | 30 | (3,4,7) |

The scalar power inequalities follow by rational arithmetic. For the integer comparison write $m=8q+t$, $0\le t\le7$, $g=4q+t$. It suffices that $h(agk-dg-b)-2dm^2\ge0$. In the two rows respectively this expands to
$$
128q^2+32qt-192q-48t-80-6t^2,\qquad
208q^2+52qt-480q-120t-210-8t^2.
$$
Use $q^2\ge q_0 q$, $qt\ge q_0t$, $t^2\le7t$ with $q_0=3,6$ respectively. See [`dftF3F4_superlog_rigid_f4` · Track52Signal.lean:176](../../../RhoFloor/Frontier/Track52Signal.lean#L176) and [`dftF3F4_high_error` · Track52Signal.lean:193](../../../RhoFloor/Frontier/Track52Signal.lean#L193).

In the binary regular representation, $a+b\omega$ has columns $(a,b)$ and $(b,a+b)$. The decoders send $(x,y)$ to $(x,y)$ and $(x+y,x)$ respectively, interpreted in the field basis. Each recovers the entire original matrix from its own block column. For a binary factorization apply the decoder to pairs of rows of the left factor and take the corresponding columns of the right factor over the prime subfield. The decoded rank bound is still $r$. Each nonzero decoded error costs at least one changed bit in that column. If every field approximation has more than $s$ errors, the binary cost is at least $2s+2$. This proves [`fieldExtension_rigidity_lower` · Track52SuperLogF2Rigidity.lean:97](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L97) with radius $2s+1$ and handles rounding in [`regLiftDftF3F4_isRigidMatrix_f2` · Track52SuperLogF2Rigidity.lean:113](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L113) and [`regLiftDftF3F4_high_error` · Track52SuperLogF2Rigidity.lean:124](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L124).

For $N\ge2\cdot3^{24}$ take $m=\lfloor\log_3\lfloor N/2\rfloor\rfloor$. Then $m\ge24$ and $D=2\cdot3^m\le N<3D$. Restriction to the top left block cannot increase rank or error count and $\lfloor N^2/900\rfloor\le\lfloor D^2/100\rfloor$. This is [`paddedDft_isRigidMatrix_f2` · Track52SuperLogF2Rigidity.lean:158](../../../RhoFloor/Frontier/Track52SuperLogF2Rigidity.lean#L158).

## B. Determinantal degree over the binary field

### The square-free algebra and B1

For a commutative ring $R$, [`SFPoly` · Track52SquareFree.lean:21](../../../RhoFloor/Frontier/Track52SquareFree.lean#L21) is the coefficient space on subsets of the $m\times n$ positions. Products of basis terms $x_E x_F$ equal $x_{E\cup F}$ for disjoint sets and vanish otherwise. Bilinear extension gives a commutative ring with unit $x_\varnothing$. Indeed the two triple products survive exactly for pairwise disjoint sets. Each variable squares to zero. [`sfMinor` · Track52SquareFree.lean:137](../../../RhoFloor/Frontier/Track52SquareFree.lean#L137) is the signed determinant on embedded rows and columns of size $k+1$, and [`sfMinorIdeal` · Track52SquareFree.lean:140](../../../RhoFloor/Frontier/Track52SquareFree.lean#L140) is the ideal generated by them. [`SFTop` · Track52SquareFree.lean:143](../../../RhoFloor/Frontier/Track52SquareFree.lean#L143) requires membership for every monomial of degree strictly above $kn$. Membership at degree $kn+1$ implies the whole condition by taking a subset and multiplying by its disjoint complement, as in [`sf_upward` · Track52SquareFree.lean:146](../../../RhoFloor/Frontier/Track52SquareFree.lean#L146).

For the degree argument let $R=\mathbf F_2$, $k<m\le n$. The Boolean degree convention is that all differences of order $d+1$ vanish. A function with nonzero sum on a binary space has degree at least the dimension. In coordinates, pair points along the first axis. The sum is the sum of a first difference restricted to the remaining coordinates. This is zero for a constant, and otherwise the degree bound drops by one. Induction proves [`parity_degree_floor` · Track52SquareFreeDetMinDeg.lean:46](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L46).

Let $f$ be nonzero of degree at most $d$, supported on matrices of rank at most $k$. Define the moments in [`moment` · Track52SquareFreeDetMinDeg.lean:54](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L54) by
$$
M(E)=\sum_A f(A)\prod_{e\in E} A_e.
$$
A matrix of maximum support size among those where $f$ is nonzero gives a nonzero moment on its support. Only that matrix can contribute, because equal supports determine equal binary matrices. Choose a smallest nonzero moment $M(G)$, of size $l$. Pair the square-free ring with the functional taking $x_E$ to $M(E)$ in degree $l$ and zero elsewhere.

This functional kills the minor ideal. Expand a monomial times a minor. At total degree different from $l$ every surviving term pairs to zero. At degree $l$ any term with a repeated position vanishes in the square-free algebra and has Boolean moment of smaller degree, hence zero. Thus we may evaluate by ordinary Boolean multiplication, where repetitions are idempotent. The resulting sum contains $f(A)$ times a $(k+1)$-minor of $A$, always zero by the support restriction. Additivity and decomposition into coefficient terms handle all ideal multiples by [`annihilate` · Track52MinorIdeal.lean:33](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L33).

Consequently the degree-$kn+1$ hypothesis forces $l\le kn$. The Boolean product $f(A)\prod_{e\in G}A_e$ has nonzero sum and degree at most $d+l$, so $mn\le d+l$ and $d\ge n(m-k)$. Track 48’s `determinantal_upper` multiplies $1+A_{ij}$ over the last $m-k$ rows, supported on matrices vanishing on those rows and equal to one at zero. This proves the exact statement [`sfMinorIdeal_top_implies_detMinDeg` · Track52SquareFreeDetMinDeg.lean:150](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L150).

### B2. Homogeneous tests and rectangular lifting

Work in any commutative ring $S$ with entries $X_{ij}^2=0$ on a rectangle $A\times B$. A [`Reduction.Word` · Track52Reduction.lean:29](../../../RhoFloor/Frontier/Track52Reduction.lean#L29) of length $d$ is zero or a product on $d$ distinct positions. A test [`Reduction.Test` · Track52Reduction.lean:78](../../../RhoFloor/Frontier/Track52Reduction.lean#L78) with parameters $(k,d,p)$ asserts $pz\Delta=0$ for every word $z$ of length $q$ and minor $\Delta$ of size $k+1$ in that rectangle with $q+k+1=d$. The multiplier $p$ is arbitrary. [`Reduction.Top` · Track52Reduction.lean:83](../../../RhoFloor/Frontier/Track52Reduction.lean#L83) says that a test with $d>k|B|$ implies $px=0$ for every word $x$ of length $d$. Moving factors into $p$ lowers the degree by their number and allows restriction to any smaller rectangle.

To pass a smaller-ring identity to such a test, relabel the rectangle by finite indices and use the coefficient pairing [`pairing` · Track52MinorIdeal.lean:20](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L20). For a homomorphism $\varphi:R\to S$ send $c x_E$ to $\varphi(c)p\prod_{e\in E} X_e$ if $|E|=d$, and to zero otherwise. Repetitions vanish by square-zero multiplication. Expanding a minor shows the test annihilates all its multiples. Smaller `SFTop` therefore implies the test conclusion, by [`sf_restrict` · Track52MinorIdeal.lean:104](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L104). In the opposite direction take the quotient of the square-free ring by the minor ideal. Its entries [`qX` · Track52MinorIdeal.lean:143](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L143) square to zero, and [`q_minor` · Track52MinorIdeal.lean:151](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L151) covers every minor, including repeated rows or columns where the determinant already vanishes. Use $p=1$ and [`q_mem` · Track52MinorIdeal.lean:170](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L170) to recover membership.

For $m<n$ and $k<m$, choose a column of minimum degree in $E$, where $|E|>kn$. Its degree is at most $|E|/n$, so more than $k(n-1)$ positions remain. Move the removed factors into $p$ and use the narrower rectangle. This proves [`Reduction.low_col` · Track52Dense.lean:25](../../../RhoFloor/Frontier/Track52Dense.lean#L25), [`Reduction.lift_top` · Track52Dense.lean:82](../../../RhoFloor/Frontier/Track52Dense.lean#L82) and [`sfMinorIdeal_rect_lift` · Track52MinorIdeal.lean:189](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L189). Repeated restriction reaches a square.

### B3–B5. Row reduction, the swap and the two boundary families

Rank parameter zero is immediate from the one-entry minors. For parameter one, $|E|>n\ge m$ gives both a repeated row $i$ and a repeated column $j$. Modulo the two-by-two minors one can exchange column partners. If $(i,j)$ is present, exchange the two other edges of an L shape to create a repeated copy of $(i,j)$. If absent, exchange two disjoint pairs of edges incident to the row and column, producing two copies. Their square vanishes. See [`sfMinorIdeal_k_eq_0` · Track52SquareFreeDetMinDeg.lean:246](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L246), [`Reduction.rank_one_zero` · Track52Dense.lean:212](../../../RhoFloor/Frontier/Track52Dense.lean#L212) and [`sfMinorIdeal_k_eq_1` · Track52MinorIdeal.lean:206](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L206).

For a step from parameter $k$ to $k+1$, write $R_S=\prod_{c\in S} X_{ic}$. If $|S|>k+1$, any smaller minor of size $k+1$ on rows excluding $i$ and columns in $S$ misses some $c\in S$. Adjoin row $i$ and column $c$ first, multiply by $R_{S\setminus\{c\}}$ and expand along row $i$. Every term except the first contains a square. The test on size $k+2$ therefore yields the size-$k+1$ test with multiplier $pR_S$ and degree reduced by $|S|$. This proves [`Reduction.RowMinorReduction` · Track52Reduction.lean:132](../../../RhoFloor/Frontier/Track52Reduction.lean#L132). A full row in the rectangle now reduces immediately to the smaller row set.

Suppose the square has width $n>k+2$, some row $i$ misses at most one column, and $|E|>(k+1)n$. Choose a minimum column $j$ as above, put $D=B\setminus\{j\}$, $S$ the remaining neighbors of $i$, and $F$ the positions off row $i$ and column $j$. Then
$$
|F|+|S|>(k+1)|D|.
$$
If $S=D$, strip the column and use row reduction, then the smaller-square hypothesis at parameter $k$. Otherwise $j$ was present, $|S|=|D|-1$, and $d=|F|-1>k|D|$. Strip the rest of column $j$ into $p$. We need a test of degree $d+1$ on the smaller square with multiplier $pR_S X_{ij}$.

Given a test word $z$ of length $q$ with $q+k+1=d+1$, adjoin row $i$ and column $j$ to its smaller minor. Multiply by $pR_S z$ and expand along row $i$. The first term is the desired one. A remaining term can survive only at a column $v$ outside $S$, where $R_S X_{iv}=R_D$. Expand that cofactor into permutations. Each contains one lower-row entry $X_{aj}$ from the removed column, followed by $k$ entries inside the smaller square. Move $X_{aj}$ into $p$, apply row reduction with $D$, and use the smaller-square hypothesis on the word consisting of $z$ and those $k$ entries. Its length is $q+k=d>k|D|$. Every such term vanishes, also for repeated column indices. This proves [`Reduction.TwoTermSwap` · Track52Reduction.lean:163](../../../RhoFloor/Frontier/Track52Reduction.lean#L163). A further application of the smaller-square hypothesis kills the target word on $F$. Transposition exchanges row and column, preserving determinants. See [`Reduction.zrow_le_one_elimination` · Track52Dense.lean:103](../../../RhoFloor/Frontier/Track52Dense.lean#L103) and [`sfMinorIdeal_zrow_or_col` · Track52SquareFreeDetMinDeg.lean:228](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L228).

For $m\le n$, $k<m$ and $m\le k+2$, apply rectangular reduction to reach width $m$. A row has more than $k$ entries by the average. For $k=m-1$ it is full. Row reduction leaves an $(m-1)\times m$ rectangle at parameter $k-1$. For $k=m-2>0$ it misses at most one entry and the preceding argument reduces to the smaller square. Induction starts with $k=0$, covering $m=2,k=m-2$ as well. This is [`Reduction.top_near` · Track52Dense.lean:177](../../../RhoFloor/Frontier/Track52Dense.lean#L177). Hence [`sfMinorIdeal_k_eq_m_sub_1` · Track52MinorIdeal.lean:197](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L197) and [`sfMinorIdeal_k_eq_m_sub_2` · Track52MinorIdeal.lean:201](../../../RhoFloor/Frontier/Track52MinorIdeal.lean#L201) hold over any commutative ring. The binary consequences [`detMinDeg_m_sub_1` · Track52SquareFreeDetMinDeg.lean:249](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L249), [`detMinDeg_k_eq_1` · Track52SquareFreeDetMinDeg.lean:255](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L255) and [`detMinDeg_m_sub_2` · Track52SquareFreeDetMinDeg.lean:176](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L176) give $n$, $n(m-1)$ and $2n$ in their respective ranges.

### The matrix multiplication application

For $4\times4$ matrices, Track 48 gives parameters $0,1,3$ and the new $m-2$ case gives $2$. Together they give [`detMinDeg_four_all_k` · Track52SquareFreeDetMinDeg.lean:182](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L182). For nonempty $V$ cut out by $q_i=0$ of degrees at most $d_i$, the mask $\prod_i(1+q_i)$ is nonzero, supported in $V$ and has degree at most $\sum_i d_i$. Track 48 defines output dimension by adjoining the constant one to the restricted coordinate functions of $AB$ and subtracting one from the span dimension.

The imported `mm_support_floor` chooses a pair in the mask support of maximum first-matrix rank $j$. The first-factor support costs at least $4(4-j)$ degrees, with the trivial cost zero at $j=4$. On the remaining fibre the linear map $B\mapsto AB$ has rank $4j$, so its output dimension plus the remaining degree is at least $4j$. These two costs sum to 16. The smaller sizes use Track 48’s existing result. This proves [`variety_cut_mm_output_non_erasure_sharp_le4` · Track52SquareFreeDetMinDeg.lean:190](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L190) and [`variety_cut_mm_output_non_erasure_sharp_four` · Track52SquareFreeDetMinDeg.lean:205](../../../RhoFloor/Frontier/Track52SquareFreeDetMinDeg.lean#L205). No nonemptiness assumption is dropped.

### B6. Affine avoidance

[`AffineRankAvoid` · Track52Affine.lean:31](../../../RhoFloor/Frontier/Track52Affine.lean#L31) records the dimension of the parameter space, injectivity, the affine equation $A(x+y)+A(0)=A(x)+A(y)$, rank $r$ at zero, and uniqueness of that point at rank at most $r$. Over the binary field the affine equation suffices. Stack $T(W)$ over the arbitrary $s\times n$ bottom block $W$. This gives dimension $sn$ and injectivity. If $T$ has $r$ invertible pivot columns, the total rank is at least $r$. At rank at most $r$ projection of the row space to those columns is an isomorphism by rank-nullity. Hence any bottom row agrees with a predicted combination of top rows as soon as the pivots agree. See [`pivot_recover` · Track52Affine.lean:45](../../../RhoFloor/Frontier/Track52Affine.lean#L45) and [`stack_avoid` · Track52Affine.lean:71](../../../RhoFloor/Frontier/Track52Affine.lean#L71).

At $r=m-1$ select $r+1$ columns and write their bottom entries $(w,x)$. In the first $r$ columns take a unit upper triangular block with entry $w_j$ above the diagonal in column $j$. The last selected column is $x+w_i$ in row $i$. Additional columns have zero top entries and **free bottom entries**, giving dimension $n$ even when $m<n$. If $w$ has a first nonzero entry at $i$, the bottom pivot pattern equals that of top row $i$. Rank at most $r$ would imply $x=x+1$. If $w=0$, the bottom pivot pattern is zero, so the entire bottom row must vanish. In the square case $w=0,x=1$ gives an invertible upper triangular matrix. See [`affineAvoidCodim1` · Track52Affine.lean:155](../../../RhoFloor/Frontier/Track52Affine.lean#L155), [`affineAvoidCodim1_rank` · Track52Affine.lean:159](../../../RhoFloor/Frontier/Track52Affine.lean#L159) and [`affineAvoidCodim1_rect` · Track52Affine.lean:113](../../../RhoFloor/Frontier/Track52Affine.lean#L113).

At $r=1$ write the bottom block $[z\mid X]$ with $s=m-1\le n-1$. The top row begins with one, continues with $X_{ii}+z_i$ for the $s$ diagonal positions and has zeros elsewhere. At rank one, row $i$ must equal $z_i$ times the top row. If $z_i=1$ the diagonal position contradicts this, so all rows vanish. See [`affineAvoidRank1` · Track52Affine.lean:183](../../../RhoFloor/Frontier/Track52Affine.lean#L183) and [`affineAvoidRank1_rank` · Track52Affine.lean:185](../../../RhoFloor/Frontier/Track52Affine.lean#L185).

For [`ut44_avoid` · Track52Witnesses.lean:35](../../../RhoFloor/Frontier/Track52Witnesses.lean#L35), [`ut45_avoid` · Track52Witnesses.lean:75](../../../RhoFloor/Frontier/Track52Witnesses.lean#L75) and [`ut55_avoid` · Track52Witnesses.lean:118](../../../RhoFloor/Frontier/Track52Witnesses.lean#L118), the definitions [`ut44` · Track52Witnesses.lean:20](../../../RhoFloor/Frontier/Track52Witnesses.lean#L20), [`ut45` · Track52Witnesses.lean:59](../../../RhoFloor/Frontier/Track52Witnesses.lean#L59) and [`ut55` · Track52Witnesses.lean:100](../../../RhoFloor/Frontier/Track52Witnesses.lean#L100) specify all binary linear entries above the pivot diagonal and in the extra columns. Given the first $r$ entries $w_j$ of a bottom row, its predicted coefficients satisfy $\lambda_j=w_j+\sum_{i<j}\lambda_i T_{ij}$. Lean checks by finite reduction that both rows equal their predictions only at zero, for all $2^8,2^{10},2^{10}$ parameters respectively.

### N52.B1. A strict span deficit

A $k$-plane gives a function indicating containment of the row space, or of the column space. Equal rank yields an isomorphism of those two spaces extending to an ambient automorphism. Transport of containing planes gives equal sums of the two families, hence a dependence in characteristic two. The empty family has dimension zero. Otherwise the sum with all coefficients one witnesses dependence. Thus [`row_col_span_deficit` · Track52Span.lean:68](../../../RhoFloor/Frontier/Track52Span.lean#L68) bounds the dimension by $2{n\brack k}_2-1$ with truncated subtraction, where [`qBinom2` · Track52Span.lean:25](../../../RhoFloor/Frontier/Track52Span.lean#L25) counts the planes.

At $(3,3,2)$ the planes have distinct nonzero annihilators, giving at most seven. For each nonzero normal $v$ take $1_{Av=0}$ and take the transpose version for six normals, omitting the first coordinate vector. Each indicator is the product of three affine factors and vanishes on invertible matrices. Seven rank-two samples with first row zero isolate the seven right-kernel coefficients. Their transposes then isolate the other six. This gives dimension 13. A 39-term cubic, encoded by row-major index triples with repetitions, vanishes on all invertible matrices but distinguishes the binary codes 160 and 176 (least significant bit first). All thirteen indicators agree there. This gives strict inclusion in [`singularCubics` · Track52Span.lean:111](../../../RhoFloor/Frontier/Track52Span.lean#L111) and the lower bound 14 in [`indicator_gap_332` · Track52Deficit.lean:186](../../../RhoFloor/Frontier/Track52Deficit.lean#L186).

For the upper bound restrict a supported cubic to the fourteen sample codes
`34, 136, 160, 258, 264, 272, 274, 276, 278, 280, 290, 336, 344, 392`.
Assume these values vanish. The initial bit mask covers these codes and the 168 invertible matrices. A record $(x,a,b,c,d)$ certifies the value at $x$ using a fourth difference. The other fifteen vertices are obtained by bitwise exclusive-or with each nonempty subset sum of the four directions. If they all have known zero values, the difference equation forces the base value to vanish. The checker adds the base point only when the other values are known. Lean proves the invariant on the mask, reduces the 330 records to the mask $2^{512}-1$, and proves the binary unpacking map is onto. Restriction is therefore injective, giving the matching upper bound in [`indicator_gap_332_exact` · Track52CubicDimension.lean:264](../../../RhoFloor/Frontier/Track52CubicDimension.lean#L264). The independent verifier also computes the rank 116 of the invertible evaluation matrix on the 130 multilinear monomials of degree at most three.

### Scope

**WL52.1 is open** for balanced squares with $n\ge5$, $2\le k\le n-3$ and every row and column missing at least two positions. Dense elimination assumes the smaller-square result. **WL52.2 is open** for a uniform interior affine construction at $2\le r\le n-2$. Neither the optional $5\times5$ degree certificate nor the general Mersenne-prime family is asserted here.
