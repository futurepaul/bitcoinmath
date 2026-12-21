# Seam 86N | Negative spectrum under noise and selector parity

Finite inputs, binary logs except ln, sufficiently large parameters. PSD order is real PSD trace-factor size. Relative errors are entrywise.

## Loop 1. A robust quadratic test, including the cost of noise

Fix $0\le\epsilon<1$ and integer $z\ge1/(1-\epsilon)$. Use tolerance $1-1/z$ and
$$C=64z,\quad T=\lceil100\sqrt z\rceil,\quad m=1024T^2s+1,\quad b=(m-1)/2,\quad n=K_0s^2$$
with integers $s,K_0$, the latter a large constant depending on $z$. On $\{0,1,2,3\}^n$ squared take
$$F(x,y)=1+C(x\cdot y-b)(x\cdot y-b-1).$$
Its entries take polynomial time in index length. Ordinary rank $d=\binom{n+2}2$ follows from the nonzero diagonal monomial coupling and independence by interpolation in one coordinate at a time. **Every allowed approximant has PSD order above $2^s=2^{\Omega(d^{1/4})}$.**

Restrict rows to bits and columns to indicators of $m$-sets $S$. On uniform bits of $S$ use weight $w$, center $a=m/2$, $u=(w-a)^2$ and $f=1+C(u-1/4)$. Interpolate at zero in $u$ on
$$1/4,\quad H=9/4,\quad Y_j=(Tj+1/2)^2,\quad 1\le j\le s.$$
Split each weight $\lambda_v=\prod_{v'\ne v}v'/(v'-v)$ equally over the two uniform slices at that node. Write $D$ for this signed law's density. A monomial of degree $i$ averages to $(w)_i/(m)_i$ in falling factorials by sampling. Reflection kills odd centered powers. Thus through degree $2s+2$ the functional evaluates slice averages at $a$.

In particular $\mathbb E Dp^2\ge0$ for polynomials through degree $s$. Multilinearize on bits. At degree $j$ decompose coefficients into the kernel of summing over one-element extensions and the image of its transpose, orthogonal complements. On forms of degree $j-1$ this transpose acts by multiplication by $w-j+1$. Iteration writes $p$ as kernel forms times polynomials in $w$ of degree at most $s-j$. For kernel coefficients $h_J$ all sums over supersets of smaller sets vanish by iteration. Pair the form on a slice with a monomial on $I$, $|I|\le j$. Expand union averages in the triangular basis $\binom{|I\cap J|}i$. After summing against $h_J$ only $i=j$ can contribute, giving a scalar times $h_I$ at equal sizes. Testing $\prod_{i=1}^j(x_i-x_{i+j})$, a kernel form, against its first monomial gives scalar $(w)_j(m-w)_j/(m)_{2j}$ by prescribing ones and zeros. These identities extend to $a$ by polynomial degree at most $2s$ and $m+1$ samples. Hence distinct kernel degrees are orthogonal there and each contributes a positive scalar times a squared norm after evaluating its multipliers.

Inner weights have magnitude below two since outer multipliers cost at most $\exp(4H/T^2)$ using $\sum i^{-2}\le2$. For outer $j$ the absolute product over other outer nodes without the half shifts is
$$2(s!)^2/((s-j)!(s+j)!)\le2e^{-j^2/(2s)}$$
by multiplying $(s-i+1)/(s+i)$. The shift multiplies each factor by $(1+\beta/i)^2/(1+2\beta/(i+j))$, $\beta=1/(2T)$. The sum of natural logs is at most $2\beta(1+\ln j)+4\beta^2$ by telescoping reciprocal differences and $\ln(1+x)\ge x-x^2/2$. Including both inner factors gives
$$|\lambda_{Y_j}|\le4H j^{1/T}Y_j^{-2}e^{-j^2/(2s)}.$$
The upper mode has probability at least $1/(5\sqrt m)$ by variance $m/4$ and counting within $\sqrt m$. At distance $i+1/2$ from center for $1\le i\le Ts$, the ratio to that mode is
$\prod_{l=1}^i(1-2l/((m+1)/2+l))\ge e^{-8i^2/m}$
by $\ln(1-x)\ge-2x$ here. Thus $L=\max(1,\|D\|_\infty)=O(\sqrt m)$.

The positive mass against $f$ is below $2+24CH/T^2<3$ since the second node is negative and $\sum j^{-2+1/T}\le3$ by integration. Also $\mathbb E|D|\le5$. As $\mathbb E Df=1-C/4$, every allowed perturbation has signed mean at most $(1-C/4)/z+6<-8$.

Let $P_t$ independently flip bits with probability $(1-e^{-t})/2$. This self-adjoint averaging preserves PSD. On products of distinct signs $1-2x_i$ it multiplies degree $i$ by $e^{-it}$ (here $i$ is an integer index). Those products form an orthonormal basis by independence and counting. Thus
$$P_t f=f+C(1-e^{-2t})(m/4-u).$$
For any allowed column $\tilde f$, including dependence on outside bits, positivity bounds $P_t\tilde f$ between $(1\pm\epsilon')P_t f$, $\epsilon'=1-1/z$. Thus the signed upper bound increases by at most $2C(1-e^{-2t})\mathbb E |D|(m/4+u)\le10Cmt$ since $\mathbb E|D|u\le 5/4+(6+C/4)/C$. Hence at $t_*=1/(100Cm)$ it is below $-1$.

## Loop 2. Low Fourier compression forces heat dissipation

Suppose factors $B_x,A_S$ of order $r\le2^s$ work. Compress to the support of the column mean (it contains every column image by positivity), then conjugate inversely to get $\mathbb E_S A_S=I$ for uniform $S$. Use the reduced order as $r$. Averaging entries gives
$$\mathbb E_x\operatorname{tr}B_x\le H_0=4Cm,\qquad \max_x\operatorname{tr}B_x\le H_*=4Cm^2$$
by the variance of $w$. Zero columns with trace above $2r$, retaining at least half, and call the result $A'_S$. Put
$$Z(x)=\mathbb E_S D(x_S)A'_S,\quad Z_t=P_t Z.$$
Both have operator norm at most $L$ and degree at most $m$. Smoothing the actual row factors gives
$$\mathbb E\operatorname{tr}(B Z_{t_*})=\mathbb E\operatorname{tr}((P_{t_*}B)Z)\le-1/2.$$

Use matrix functions with inner product $\langle U,V\rangle=\mathbb E\operatorname{tr}U^TV$, norm $\|\cdot\|_2$. Let $N$ multiply Fourier level $i$ by $i$. Set $h=\lceil A s\rceil$, $D_0=hm$ with $A=2^{22}C$, $K_0=3072A(1024T^2+1)^2$. Every matrix polynomial $U$ through degree $D_0$ satisfies
$$\langle U,Z_t U\rangle\ge-\eta\|U\|_2^2,\qquad \eta=4rL2^{-5s}.$$
Indeed for $t=0$ drop terms meeting $S$ more than $s$ times to give $U_S$. By orthogonality, union over $s$ positions and $s!\ge(s/3)^s$ by integrating ln,
$$\mathbb E_S\|U-U_S\|_2^2\le(3D_0m/(sn))^s\|U\|_2^2\le2^{-10s}\|U\|_2^2$$
choosing $K_0$ last. Conditional on outside bits, $\operatorname{tr}U_S^TA'_S U_S$ is a sum of squares through root degree $s$ by diagonalization. Replacing $U_S$ by $U$ costs the claimed error by expanding into two products, Cauchy-Schwarz and $\|A'_S\|\le2r$. Bit flips preserve degrees and norm, so averaging proves all times.

**Localization estimate.** Group Fourier levels into blocks $[jm,(j+1)m)$ and multiply block $j$ by $l_j=(1-j/h)_+$ to define $J$. Multiplication $W$ by $Z_t$ has only the diagonal and two adjacent block diagonals since multiplying characters takes symmetric difference. Each diagonal separately has norm at most $L$ by disjoint inputs and outputs. Therefore
$$\left|\langle JU,WJU\rangle-\langle J^2 U,WU\rangle\right|\le Lh^{-2}\|U\|_2^2.$$
Indeed symmetrizing leaves coefficient $-(l_i-l_j)^2/2$ on block $(i,j)$.

Put $\delta=1/(4H_0)$. For large $s$, $\eta+L/h^2\le\delta/4$. If each column of $U(x)$ lies in the spectral space of $-Z_t(x)$ on $[a,4a]$, $a\ge\delta$, then
$$\langle U,NU\rangle\ge c D_0\|U\|_2^2,\qquad c=1/128.$$
In fact $\|WU\|_2\le4a\|U\|_2$ and $\langle U,WU\rangle\le-a\|U\|_2^2$. Apply low compression to $JU$ and localization to deduce
$4a\|(I-J^2)U\|_2\ge(3a/4)\|U\|_2$
for nonzero $U$. Now $(1-l_j^2)^2\le4j/h$ and $(3/16)^2/4>c$.

**Heat inequality.** Write $Y=-Z_t$, $q(a)=(a-\delta)_+$, $E(t)=\|q(Y)\|_2^2$. Then
$$E'(t)=-2\langle q(Y), NY\rangle\le-2\langle q(Y),Nq(Y)\rangle.$$
For symmetric $H,G$ with eigenvalues $a_i,b_j$ and orthonormal eigenvectors $u_i,v_j$, the squared Frobenius distance of scalar functions applied to them is the sum of squared scalar differences weighted by $(u_i^Tv_j)^2$, by expansion. The same holds for products of differences by polarization. These weights have row and column sums one. Taylor remainder for $q^2$ after its linear term $2q$ is bounded by squared distance since $q$ is 1-Lipschitz. Summing proves the trace derivative even at ties, using $Y'=-NY$. Also $N$ is half the sum of identity minus individual flips by its Fourier eigenvalues. Its bilinear form is one quarter the sum of expected products of flip differences. Use $(q(a)-q(b))(a-b)\ge(q(a)-q(b))^2$ on each edge.

For $j\ge0$ let $\psi_j$ be the linear hat in scalar $a$ peaked at $2^j\delta$ with height one and vanishing at both neighboring powers and beyond. Use $U_j=(q\psi_j)(Y)$. Above $\delta$ the hats sum to one with at most two positive, hence $\sum_j\|U_j\|_2^2\ge E(t)/2$. Each $q\psi_j$ is 3-Lipschitz as a function of $q$ by the slopes on the two intervals. At two arguments at most four differences matter. Thus the same edge formula gives
$$36\langle q(Y),Nq(Y)\rangle\ge\sum_j\langle U_j,NU_j\rangle\ge cD_0 E(t)/2$$
by localization (for $j=0$ the lower endpoint after clipping is $\delta$). Only finitely many terms occur. Consequently
$$E(t_*)\le rL^2\exp(-cD_0t_*/36)<1/(16H_*^2)$$
by an integrating factor since $cD_0t_*/36>9s$. But $-Z_{t_*}\preceq\delta I+q(-Z_{t_*})$ gives negative pairing magnitude at most $\delta H_0+H_*\sqrt{E(t_*)}<1/2$, a contradiction.

## Loop 3. Limits of this trade

For the exact column signed mean is $1-C/4+C(1-e^{-2t})m/4$, negative iff $m(1-e^{-2t})<1-4/C$. Even growing $C$ allows only $O(1/m)$ time, attained in order at fixed parameters. Conversely at error $\epsilon=(C-4)/(C+4)$ use $(1-\epsilon)C(x\cdot y-m/2)^2$ by squared distance at least $1/4$, of PSD order at most $n+1$ by outer products.

The squared tail beyond level $k<n$ after smoothing is at most $e^{-2t(k+1)}$ times initial squared norm by orthogonality. A level $k+1$ character attains equality, one plus it attains half with PSD scalars. Truncation can lose positivity. The smoothed indicator of $00$ truncated to degree one takes value $(1-2e^{-t})/4$ at $11$.

Paying the full $r$ in the initial energy and using only decay $\exp(-O(D_0t))$ requires $D_0=\Omega(m\log r)$ to beat that cost. Requiring uniform squared restriction loss $\le2^{-c'\log r}$ for all degree-$D_0$ tests also forces, with $s+1\le m$ and $D_0\ge2(s+1)$,
$$n\ge(D_0/2)2^{c'\log r/(s+1)}.$$
Indeed $D_0\ge n$ loses one. Otherwise a random $D_0$-support contains the first $s+1$ positions of any sampled $S$ with probability at least $(D_0/(2n))^{s+1}$. Thus $n=\Omega((\log r)^2)$ even retuning $m,s$ by $2^x\ge x$ for $x\ge0$. Faster decay or different kernels remain possible.

## Loop 4. Vanishing directions of arbitrary codimension

Fix Euclidean dimension. Let $F$ be a nonnegative homogeneous polynomial of degree $2l$. Suppose on the sphere a vector $g$ of homogeneous polynomials of common degree $e<l$ satisfies
$$c_1|g|^2\le F\le c_2|g|^2,\qquad c_1>0,$$
and at every common zero the differential of $g$ on the tangent space has full row rank. Then $F(x-y)$ on arbitrary point sets has bounded PSD order at every fixed positive relative tolerance. Ordinary rank is bounded by the number of row monomials through degree $2l$. Adding an arbitrary positive constant gives strictly positive examples with just one more order by direct sum.

**Local reduction.** Approximate $F$ on the sphere by $\sum_i (b_i(\theta)^Tg(\theta))^2$ with continuous fields to error $\xi|g|^2$. Near a zero $p$ use a chart $\theta=(p+u)/|p+u|$ for tangent $u$. Supplement $g$ by linear coordinates $w$ giving invertible derivative. Indeed after affine changes this map is $I+R$, $R(0)=0$, $\|DR\|<1/2$ on a small ball. For targets inside half its radius iterating $u\mapsto target-R(u)$ converges uniquely by geometric differences. The inverse is 2-Lipschitz by subtraction, differentiable by linearizing with that bound, then twice continuously differentiable by the inverse matrix formula.

In a smaller product neighborhood $F$ and its first derivatives vanish on $g=0$ by nonnegativity. Integrating twice along the first coordinates gives $F=g^THg$ with $H$ the continuous integral of the corresponding Hessian at $(tg,w)$ against $(1-t)\,dt$ from zero to one. At the center $H\ge c_1 I$ by testing all directions. Thus its frozen value suffices to accuracy $\xi|g|^2$ on a smaller neighborhood. Away from zeros freeze $(F/|g|^2)I$ likewise. Take a finite subcover by compactness, weighting each matrix by distance to the complement of its neighborhood divided by the sum of these distances (use one for empty complement). Factoring the constant matrices and absorbing square roots of weights gives the stated fields.

**Scale lemma.** For continuous even real $b$ on the sphere and $\alpha>0$, the kernel $|t|^\alpha b(t/|t|)$, $t=x-y$, zero at zero, admits bounded ordinary rank within $\eta |t|^\alpha$ for any $\eta>0$.

Call the target $G(t)$. Let $\chi$ equal one through radius one, fall linearly to zero at two and stay zero. Put $B(t)=(\chi(|t|)-\chi(2|t|))G(t)$. Then
$$G(t)=\sum_{j\in\mathbb Z}2^{j\alpha}B(2^{-j}t)$$
by telescoping. Periodize $B$ in a centered cube of side $P>8$ with $\omega=2\pi/P$. Copies cost $O((2/P)^\alpha)|t|^\alpha$ by summing where $2^j\le2|t|/P$. Choose an integer $M>\alpha$. Divide the extension by $\sum_l|e^{i\omega t_l}-1|^{2M}$, setting zero near lattice centers. The continuous quotient admits uniform trigonometric approximation within $\nu$. Indeed convolve in each coordinate against uniform probability weighted by $|\sum_{h=0}^{n-1}e^{ih\omega t_l}|^2/n$. Integral one follows by orthogonality, mass outside any neighborhood of zero tends to zero by geometric summation, and uniform continuity concludes. Multiply back. Error is at most $O(\nu)\min(1,|t|^{2M})$ and weighted summation costs $O(\nu)|t|^\alpha$ by splitting at $2^j=|t|$.

Only even angular functions are needed (symmetrize the neighborhood weights under antipodes since $F$ and $gg^T$ are even). Thus we may use only cosines. By $2(1-\cos A)=|e^{iA}-1|^2$, each cosine times the restored divisor expands into products of $p>\alpha$ exponential increments with total frequency zero. For one product with frequencies $\lambda_i$ put $\beta=\alpha/p$ and
$$d_{ji}=2^{j\beta}(e^{i2^{-j}\lambda_i\cdot x}-e^{i2^{-j}\lambda_i\cdot y}).$$
Its scale term is $\prod_i d_{ji}$ by cancellation of column phases. With $J=\lfloor\log|t|\rfloor$ and $\sigma=\min(\beta,1-\beta)$, bounding exponential differences by two or by phase distance gives
$|d_{ji}|\le C' |t|^\beta 2^{-\sigma|j-J|}$.
Replace the sum of products by
$$\sum_{h\bmod H}\prod_i\left(\sum_{j\equiv h\bmod H} d_{ji}\right).$$
Each inner sum separates as row minus column by subtracting one from both exponentials for individual absolute convergence. Complex rank is at most $H2^p$. In each cross term some index is at least $H/2$ from $J$ since two differ by at least $H$. Even summing absolute products over all tuples with such an index costs $O(2^{-\sigma H/2})|t|^\alpha$ by geometric sums. Choose $P$, then $\nu$, then $H$ for the finitely many terms, and take real parts, at most doubling rank. At coincidence all increments vanish.

Apply the lemma componentwise to the fields with $\alpha=l-e$. Multiply by $g(x-y)$ and sum within each root. Ranks multiply under entrywise products by expanding separated sums. Root errors are $O(\eta)|t|^l|g(\theta)|$ and root magnitudes obey the same bound without $\eta$. Squaring and summing now costs $O(\eta+\xi)|t|^{2l}|g(\theta)|^2$, sufficient by the lower bound. A separated root $u_x^Tv_y$ costs its rank in PSD order by outer products.

**Scope.** Bounded-rank masks on roots preserve the bound. For example the determinant $x_1y_2-x_2y_1$ costs at most two as a mask, including at noncoincident zeros. The regular-system criterion also permits nonlinear cones such as $g=t_1^2+t_2^2-t_3^2$ in three dimensions (gradient nonzero and tangent at sphere zeros).

Write $X=(a,b,c)$, $P=a^4b^2+a^2b^4+c^6-3a^2b^2c^2\ge0$ by the three cubes identity on cube roots. In a cubic SOS, pure powers kill $a^3,b^3$, then $a^4c^2,b^4c^2$ kill $a^2c,b^2c$, then $a^2c^4,b^2c^4$ kill $ac^2,bc^2$. The central coefficient would be nonnegative. Extreme degrees force homogeneous roots. The SOS cone here is closed since squared evaluations summed over an interpolating grid dominate squared coefficient norm up to constants by compactness. Thus for converging forms PSD Gram matrices have bounded trace and a convergent subsequence. For small $\lambda>0$
$$P(X)+\lambda |X|^6+|X|^2w^4$$
remains non-SOS by restriction to $w=0$, yet qualifies with $g=X$ on the four-variable sphere since $|X|^4+w^4\ge1/2$. Degenerate zero sets without such presentations and general constant-rank divergence remain open here.

## Loop 5. Two comparisons on selector parity

Let $v$ be a large power of two, $1\le k\le v$. There are loopless multigraphs on $v$ vertices with $K\le16v$ labeled edges, degree at most 32, and at least $s$ exits from each set of $s\le v/2$ vertices. Take 16 independent uniform permutations as undirected edges, dropping loops. A bad set has at least $15s$ internal images. Sampling without replacement and union bound cost at most
$$\binom vs\binom{16s}s(s/v)^{15s}\le[16e^2(s/v)^{14}]^s$$
per size, summable below one (here $e$ is Euler's number). The graph is connected. After at most $2\tau$ edge deletions, $\tau=\lfloor v/16\rfloor$, some component exceeds half, called the giant, since otherwise summing original exits gives at least $v$ against at most $4\tau$.

Each edge has $n_0=2048kd$ Alice bits mapped linearly mod two to $d=5120\log v$ address bits. Bob supplies a bit per address per edge. The selected bit is the edge output. Prescribe XOR of incident outputs equal to one at a single vertex and zero elsewhere. For each incident Alice pattern forbid by clauses every violating assignment to the selected bits. Summing equations proves contradiction. Clause count is $v2^{O(k\log v)}$, polynomial for fixed $k$.

Orient a semantic DAG from contradiction to used clauses. At each internal line its falsifier set is covered by those of at most two children. Count all vertices. Allow a disjunction of an arbitrary DNF (at most $k$ Alice and $v$ Bob literals per term) with a part whose falsity is the intersection of

* an Alice filter and one unrestricted comparison $h(x)\le g(y)$,
* a second comparison with at most $v^v$ distinct Alice cutoffs,
* a bank of $v$ ordered comparisons.

Allow $v$ Bob advice bits choosing tests, ranges per setting. In an ordered comparison the Bob score is given by a finite tree with nondecreasing leaf scores left to right. Each node chooses its child by any function of a node-specific list of at most $v$ Bob bits. Allow arbitrary Alice cutoffs. This includes split real inequalities under these restrictions.

**Claim.** At any depth $V>v^v$. More generally with second range $v^{bv}$ we get $V>v^{av}$ for fixed $a,b\ge1$ with $3a+b<63.5$.

**Restriction.** Assume $V\le2^T$, $T=\lceil av\log v\rceil$. Independently leave bits live with rates $p_A=1/(256k)$ and $p=p_B=v^{-4096}$, freezing the rest fairly. Choose the selector matrix with probability of nonspanning live columns at most $2^{-2d}$. Indeed sum $(1-p_A)^{\mathrm{wt}(u^T M_0)}$ over nonzero binary $u$ for matrix $M_0$. This bounds failure since a proper span has an annihilator. For random columns the mean is below $2^d e^{-4d}<2^{-2d}$. Choose columns successively minimizing conditional expectation by trying all $d$-bit vectors, averaging future factors as $1-p_A/2$. Upon spanning choose one representative per address per edge using only Alice restrictions.

For each DNF, query all fresh bits of the first consistent term until truth or blockage, dropping contradictory terms. Set $D=\lceil 2T/3\rceil$. For existence of a path reaching $D$ choose one canonically through the crossing batch, with $u\ge D$ readings. Freeze them to their respective terms' prescriptions. Record batch breaks, types, positions among same-type literals and actual path answers. Recover each charging term as the first fully true one since earlier conflicts persist after restoring previous path answers. Each old over new probability ratio is $2p_i/(1-p_i)$ per bit. Summing records bounds failure per vertex by
$$\sum_{u\ge D}(8kp_A/(1-p_A)+8vp/(1-p))^u=o(2^{-T}),$$
the base below $1/16$ (so $2^T 16^{-D}=2^{T-4D}=o(1)$).

**Bank decoder.** Fix line, advice and row. Each cutoff accepts a suffix. Stop a test at a subtree uniform for this cutoff. At a mixed node at most one child is mixed. If the child is forced by frozen and cached bits, follow it for free. Otherwise charge a batch, reading all fresh listed bits with actual fair answers and caching across tests. Run every test. Call the row's $K$ selected Bob bits self bits.

Require all self bits live, paying $p^K$. If $6v$ other readings are reached, stop after the crossing batch, with $6v\le u<7v$ other readings. In each charged batch two children were possible, so some setting gave a decisive (uniform) child. Freeze only fresh other bits to their part of that setting. Record list positions and old answers. Encode numbers of charges per test and other lengths per batch in unary, costing $O(v)$ bits since there are at most $u+K$ charges.

Decode with the row through the specified charges. Earlier forced steps still go to mixed children under extra freezing. Locate the first node where all listed other bits are known and some setting of unknown self bits gives a decisive child. The charge qualifies by construction, including a self-only batch. Restore the charged other positions to live and cache actual answers there and on fresh self positions. The old over new probability ratio including actual live values is $(p/(1-p))^u$. Condition on Alice restrictions. Union over all rows, lines and advice costs at most
$$2^{T+O(v)}v^{5120K}p^K\sum_{u=6v}^{7v}(2vp/(1-p))^u=o(1)$$
since $a+16\cdot1024-6\cdot4095<0$.

All edges retain at least $M=v^{1023}$ addresses with high probability by mean $v^{1024}$ and variance at most mean. Keep that many by flags alone. By averaging fix good restrictions and discarded values so conditional bank success on independent uniform kept colors is at least $3/4$. Use the original flags for simulation, including live discarded positions. Alice now picks one retained address per edge, giving $M^K$ rows.

**Splitting and orders.** Copy each internal line by false paths of its DNF tree, requiring the path in its falsifier set. Root stays trivial. Below a copy branch through both child trees in succession retaining the copy conditions and accumulated path literals. At the end point to the corresponding false copies or clauses, omitting true paths. Any covering child has false DNF, preserving coverage. Empty states may point to any clause. Clauses stay intact. The total $V'$ is at most $O(V\,2^D 2^{2D})\le 2^{T+3D+O(1)}\le 2^{3T+O(1)}\le2^{5T}$ by $V\le 2^T$ lines, at most $2^D$ false-path copies per line, and two binary trees of combined path depth at most $2D$ per copy.

A section consists of falsifying rows for fixed Bob. Each internal vertex admits $U\le v^{bv}2^{O(v)}$ fixed orders such that on bank success each section member has some order with the prefix through it contained in the section. Specify advice, the second accepted cut, charge counts per bank test and concatenated actual bank answers. There are at most $K+6v$ answers, counts encodable in unary. With flags fixed, recover the assignment read **without knowing the row**. Traverse to the specified number of charges in each tree, ignoring cutoff stopping, following forced children and using answers whenever a child is unforced. Put first all rows meeting Alice path conditions, filter and second cut and passing the bank for every completion of this assignment with advice held fixed, sorted by unrestricted Alice cutoff. Bob path conditions hold for an actual member. Its transcript certifies such universal bank passage by decisive stopping. This proves prefix coverage. Give root just one full order. Each vertex including leaves has at most $2^C$ sections for $C=v^3$, since advice and $v+2$ cuts among $M^K$ rows suffice with a path compatibility bit, and a clause gives a rectangle.

**Validity and sampling.** A core is a partial row. On fewer than $\tau$ edges call it valid if its colors extend to outputs solving all equations with one charge toggled in the giant after deleting its edges. Empty is valid by solving a spanning tree from leaves, setting off-tree bits zero. The defect moves by flipping a path within the giant. Validity restricts by nesting of giants. A falsified clause's incident core is invalid since deleting incident edges isolates its vertex.

From now on sample Bob colors independently and uniformly before testing success. Set $J=v^4$, $R=128KJ<v^6$. Fix a core of size below $\tau$ and a distribution on extending rows with inclusion probability at most $2R^{-i}$ for any $i\ge1$ specified additional addresses (edge labels included). Designate a subrow of size below $\tau$ on each row. Conditional on any fixed valid core colors, the probability no designation is valid is at most $2^{-J}$.

Indeed on each row prescribe all $h$ free colors by moving the core defect to the giant after deleting the union of core and designation. This ensures validity of the designation by nesting. Label each free address independently uniformly in $[J]$. For one label let $X$ be the distribution mass of rows whose free addresses all have that label and match prescriptions, divided by $(2J)^{-h}$. Mean is one. In the second moment incompatible pairs contribute zero, others cost $(2J)^i$ at overlap $i$. Expanding over subsets of the first row gives
$$\mathbb E X^2-1\le2((1+2J/R)^K-1)<1/8.$$
Thus failure probability is below $1/8$ by squared deviation. Some fixed labeling has sum of failure probabilities at most $J/8$, so at least half have failure at most $1/4$ each. These events use disjoint colors, giving the claim.

**Sweep.** Process children first. Independently per order scan rows still present at the vertex's start. Cap selections extending any size-$j$ subset at $a_j=R^{K-j}$. Select unless a proper subset is saturated, in which case record such a core and its preceding $a_j$ witnesses. After all scans here globally delete extensions of every saturated subset of size at least $\tau$, including full rows. There are at most $a_0\binom Kj/a_j$ such subsets per size per order by counting selections. Thus deleted fraction is at most
$$V'U\sum_{j\ge\tau}\binom Kj(R/M)^j
\le v^{(3a+b)v-1016\tau+o(v)}=o(1)$$
using $K\le16v$ (absorb $2^K$ in the slack). In particular with $a=b=1$ even the $2^{5T}$ budget gives exponent $6v-1016\tau+o(v)$. Surviving records have size below $\tau$. Uniform witnesses satisfy inclusion bounds by cap ratios. Leaves delete nothing, recording incident cores.

For each possible successful section choose a canonical covering order per member surviving that vertex, ensuring witnesses are in the section. Fix parent, surviving member and three possible sections (repeat a lone child) with witnesses covered by the child sections. Witnesses survived both children. Assign each to one covering child and designate its recorded child core. Without conditioning on occurrence of sections, sampling bounds the event of valid parent core and no valid designation by $2^{-J}$. Union over at most $V'M^K2^{3C}$ choices. Outside these events on success, induction from leaves excludes every valid recorded core of a surviving actual member at its processing step. But the uniform law on global survivors meets the inclusion bounds at empty core by density and $M\ge R$. Root records are fixed independently of colors. Sampling forces some valid root record except with probability $2^{-J}$. Since $(1+V'M^K2^{3C})2^{-J}<1/2$, this contradicts success probability at least $3/4$.

## Loop 6. Collision lists after restriction

Even a polynomial family of **linear** opposite pairs can obstruct the sweep simultaneously under every restriction above. Let $N=M^K$, $\mu=v^{2K}$ and $P=N/\mu$. Count both parties' original bits by $B=\mathrm{poly}(v)$. Choose integer linear scores $h,g$ independently with coefficients uniform in $[0,P-1]$. On any fixed product of representative sets and any fixed Bob subcube with $KM$ free bits, both score laws modulo $P$ under uniform inputs have summed absolute deviation from uniform below $.001$ simultaneously with probability above half. Indeed distinct binary vectors collide with probability $1/P$ by one differing coordinate. For domain size $D$ expected sum of squared deviations is at most $1/D$ by expanding collisions. Cauchy-Schwarz bounds expected absolute sum by $\sqrt{P/D}$, and $D\ge N$. There are at most $2^{BKM+2B}$ choices by listing representatives and restrictions. Thus some polynomial list of independent pairs works for every choice by union bound. Include for each pair all faces
$$h(x)-g(y)=jP,\qquad |j|\le B,$$
each enforced by two opposite comparisons.

Fix any such restriction, delete up to half the rows globally and retain any Bob success set of probability at least $3/4$. Use the good pair. Bins originally above $2\mu$ contain at most $.002N$ rows by deviation. Bins now below $\mu/10$ contain at most $.1N$. The remaining bins thus occupy over $.39P$ residues by deviation again. Successful Bob inputs hitting these bins have probability above $.13$. Their matching rows split among $2B+1$ faces. Hence one face has sections of size between $\mu/(10(2B+1))$ and $2\mu$ on at least $.13P/(2B+1)$ distinct residues. These sections are disjoint.

Even allowing fewer than the lower size in exceptional rows per section, prefix coverage needs a distinct order per such residue since its first row must belong. The same applies to chains of nested masks, including sublevel sets of any fixed maximum of affine functions. And no distribution inside such a section can supply the sampling bound at any core smaller than $\tau$. Each atom would be at most $2R^{-(K-\tau)}$, impossible since $4\mu<R^{K-\tau}$ by $K\ge v-1$. This only obstructs the method. Two unrestricted comparisons on selectors and one on raw XOR remain unresolved.
