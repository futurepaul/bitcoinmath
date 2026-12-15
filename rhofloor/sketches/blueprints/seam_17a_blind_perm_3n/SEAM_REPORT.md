# Seam 17A · Interpolation on successive block projections

## Entry compatibility ledger

1. **Upstream model.** A permutation of the binary $N$-cube, free affine wiring, unrestricted clean zero ancillas restored to zero and one debit per Toffoli. Both directions of the permutation must be uniform polynomial-time algorithms. The permutation must be even.
2. **Downstream contract.** Separate all nonconstant scalar signals from two ends with respective binary AND budgets $j,k$ and arbitrary affine masks. For the degree route use input moments of degree **at most** $r$, with $j=N-r-2$. Prove separation directly. Exact-degree-only testing and recovery of every exterior coefficient are stronger requirements than needed here.
3. **Composed budget.** The clean bound is $N+j+k=2N+k-r-2$. Charge the entire support, return edges, rank and unrank, parity and all searches. Starting points are 16E's $2.2611N-3$, the referee's proposed $2.26643N-3$ and Track 87's existential $3N-2\lceil\log_2 N\rceil-11$.
4. **Concrete adversaries.** A cheap scalar invariant of all cycles, coordinate cylinders, arbitrary affine flats concentrated on a few blocks or spread by dense linear maps, low-rank marginals, repeated local samples, and a prefix occupied by a rare point indicator. Test all of them before inferring anything from rank or randomness.

## Result

**Escalate for independent proof review.** For all sufficiently large $N$ I get a uniform polynomial-time even permutation, with polynomial-time inverse, satisfying
$$
 T_{\rm clean}(P_N)\ \ge\ (7/3-o(1))N .
$$
In particular every fixed rate strictly below $7/3$ is attainable eventually. The construction below uses a **single interpolating input set with a blockwise degree budget**. It dispenses with the paired-flip samples, the cost clique and the weight clique. The price is still far from the existential cubic result. The block sizes needed for useful numerical rates are impractical.

The exact limitations matter. Section 6.1 proves $7/3$ is tight for the projection strategy that spends sublinear grade on the first almost-free blocks. Sections 7–8 give a separate polynomial-key family of even involutions. With high probability it attains the cubic benchmark and, for longer keys, superlinear separation. Efficient deterministic key selection remains open.

The important case is a flat that is the graph of many dense linear maps. Early projections can be completely free and later ones can be singletons. On free blocks we need nearly free interpolation. On dependent blocks we need to pay about half a block even though a full cube requires the whole block degree. We first omit a sparse set spanning the dual Reed–Muller code. We then sample the early projections so that the later marginals see approximately the right probability of landing in this exceptional set. The approximation only needs to hold for a finite list of affine preimages. It does **not** require a small sample to approximate uniform in total variation.

## 1. The common chain and the actual clean implication

Write $\mathcal A_s$ for all affine readouts using at most $s$ binary ANDs with free affine operands and reuse. For any $h\in\mathcal A_k$,

* $\deg h\le k+1$. A product of $b$ available signals has degree at most $b+k$ by expanding in the last helper, using idempotence and replacing its single remaining copy by two factors.
* Through every word there is a flat of codimension at most $k+1$ on which $h$ is constant. Successively fix one currently affine operand to its value there, then fix the final affine readout.

We use 16E's chain lemma. Let $H,X$ be disjoint, $S\subseteq X$, $|S|\ge |H|-1\ge1$ and $X\setminus S\ne\varnothing$. Require $H$ to hit every affine flat of codimension at most $k+1$, and every such flat through a center $x\in S$ to meet $X\setminus S$. Degree-$\le r$ polynomials zero on $H$ must interpolate $X$, and $r+k+1<N$.

Order $H=(y_0,\ldots,y_{m-1})$ and assign the first $m-1$ centers $x_i$ to $y_i$ for $i\ge1$. List the unassigned members of $X$ as $B$. Cycle
$$
 B,\ y_0,\ x_1,\ y_1,\ldots,x_{m-1},\ y_{m-1}.
$$
For even length make the last two entries their own cycle and close the rest separately. This gives even sign in both cases. Only two edges out of $H$ can change. Everything outside the list is fixed.

If all degree-$\le r$ moments of $h\circ P$ vanish, test against any interpolant $f$ above. The identity term $\sum f h$ vanishes by degree and all return terms vanish by $f|_H=0$. Thus
$$
 0=\sum_{x\in X} f(x)(h(x)+h(Px)).
$$
Consequently every edge out of $X$ preserves $h$. The main chain and $y_0$ have one value. The constant flat through each assigned center gives that same value there, hence at every $y_i$. Global hitting finishes. A cheap invariant such as one obtained by cycling the two level sets of $Y_1Y_2+Y_3Y_4$ separately is ruled out by this propagation step.

All input signals from budget $j=N-r-2$ annihilate the tests by degree. In a clean circuit let $W$ be the span of one and all historical wires. It is generated by one, the inputs and the toggling products, and equally from the output end since the controls are unchanged and scratch is restored. With $D=\dim W$, discarding dependent products gives two prefix spaces of dimensions $\min(D,N+1+j)$ and $\min(D,N+1+k)$. Their intersection is constants. Neither saturates since the other contains at least $N+1>1$ dimensions. Thus
$$
 N+1+T\ge D\ge 2N+1+j+k.
$$
This is the Track 67 two-end theorem. The coefficient of $j+k$ in the bound is one and the base is **$N$**.

## 2. The local interpolation table

Take $L=\lfloor(\log_2\log_2 N)/2\rfloor$, $t=\lceil\sqrt L\rceil$, $a=\lceil L^{3/4}\rceil$, $\eta=L^{-6}$ and $D_0=\lceil 4\log_2(L+1)\rceil$. All local claims below hold for sufficiently large $L$. All probabilities used by the construction are rational. A block is $V=\mathbb F_2^L$.

We build the following table.

1. A cost $c=L-z$, where $z$ counts leading zeros in a list of $L$ degree-$\le D_0$ Boolean polynomials. The set $c\le j$ has size at most $2^{j+t}$, and every codimension-$j$ flat has a point of cost at most $j+t$. Put $U=\{z>t\}$.
2. A sparse exceptional set $T$ and a marker set $R$. On every flat of dimension $\ge a$ each of $T,U,R$ has density at most $\eta$. On $V$, $R$ has density at least $\eta/4$. We will take $T,U$ much sparser on $V$ than $R$.
3. A grade $g:V\to\{0,\ldots,L\}$. For every $v$ there is a degree-$\le g(v)$ polynomial equal to one at $v$ and zero at all other $w$ with $g(w)\le g(v)$. Off $T$, $g\le \lceil L/2\rceil+a$.
4. For every codimension-$j$ affine flat $F$ with $j\le L-3a$, there is a distribution $\nu_F$ on $F$ supported on grades $\le j/2+2a$. For every affine map $A:V\to V$ and $E\in\{T,U,R\}$,
$$
 \left|\Pr_{v\sim\nu_F}[Av\in E]-\Pr_{v\sim\mathrm{unif}(F)}[Av\in E]\right|\le L^{-4}. \tag{1}
$$
For the center count we will also ensure directly a large marked population at a specified grade.

### 2.1 A sparse exceptional set

Use the elementary centered-moment estimate for independent or $m$-wise independent Bernoulli indicators of common mean $q$, with even $m=2L^2$. For $Z$ their sum of mean $\mu$,
$$
 \mathbb E(Z-\mu)^m\le m^m\max(1,\mu^{m/2}).
$$
Terms with a singleton vanish. A pattern with $b\le m/2$ distinct indices contributes at most $\mu^b$ after summing those indices, by bounding each centered absolute power of order at least two by its second moment. There are at most $m^m$ patterns. In particular errors of size $L^{-C}$ times a reference mean $\mu_0\ge 2^{\Omega(\sqrt L)}$, for any fixed $C$ and $\mu\le\mu_0$, have probability $2^{-\omega(L^2)}$. This also works for a count on a specified subset of a reference set, including a tiny subset. There are only $2^{O(L^2)}$ affine systems and maps.

As in 16E, independent uniform degree-$\le D_0$ polynomials give independent uniform value words on any $m$ distinct points. To isolate one of them multiply affine factors that retain it and at most half the other surviving points, by averaging. The degree needed is $\lceil\log_2 m\rceil$. For the size tests on $c$ use Markov and sum over $j$. For hitting use the moment estimate with mean $2^t$ when $j+t<L$, and the automatic bound otherwise. For the density of $U$ on a flat of dimension at least $a$ use the same estimate with reference mean the size of the flat and point probability $2^{-t-1}$.

Let $d_*=\lceil L/2\rceil+a$. The binary dual of $\mathrm{RM}(d_*,L)$ is $\mathrm{RM}(L-d_*-1,L)$ by monomial orthogonality and complementary dimensions. Its dimension $b$ satisfies $b/2^L\le\exp(-2a^2/L)$ by the fair-binomial tail bound (apply the exponential moment and $\cosh u\le e^{u^2/2}$). We want the columns of a generator of this dual indexed by $T$ to span $b$ dimensions. Then every prescription on $V\setminus T$ extends to degree $d_*$, since a dependence would be a dual word supported off $T$.

Here is a direct proof of existence with sparsity. Fix any column basis of size $b$. Its translate by any word is another basis by translation invariance. If the sampled columns have rank $b-i$, every translated basis has at least $i$ columns outside their span. Averaging translations gives probability at least $i/b$ of a rank increase on the next independent uniform point. Thus after $L^2 b$ draws the expected deficit is at most $b e^{-L^2}$. Take $T$ to be the distinct points drawn. Its density on $V$ is $o(L^{-C})$ for every fixed $C$. On any flat $F$ of dimension at least $a$, the draw count has mean $L^2 b |F|/2^L$. The moment estimate with reference mean $|F|$ gives the required sparsity simultaneously. Take $R$ by independent inclusion with probability $\eta/2$, using the same estimate for its densities. We can and do enforce densities $\le L^{-16}$ for $T,U$ on all these flats, and density between $\eta/4$ and $3\eta/4$ for $R$. No disjointness is needed.

### 2.2 Low grades by random graphs

Fix the sets just constructed. For each integer $0\le j\le L-3a$ allow $L^4$ separate labels, and use $q=2^b$ possible labels in all, with $b=\lceil\log_2((L+1)L^4)\rceil$ (here $b$ denotes a bit count). Give each word a label using $b$ additional degree-$\le D_0$ polynomials. For every flat $F$ of dimension at least $3a$, every label $\ell$, and every $Z$ equal to $V$ or an affine preimage of $T,U,R$, require
$$
 \left| |F\cap Z\cap\{\mathrm{label}=\ell\}|-|F\cap Z|/q\right|\le L^{-16}|F|/q.
$$
The moment estimate with reference mean $|F|/q$ proves simultaneous feasibility. Fix such labels. The indicator of any one label has degree at most $bD_0=o(a)$.

A chart with a label assigned to $j$ uses $d=j+a$ prefix bits. Choose a uniform shift $s\in\mathbb F_2^d$ and independently choose one uniform suffix of length $L-d$ for each prefix. Retain the resulting graph points with the assigned label, outside $T$, and with shifted prefix weight $\le\lfloor d/2+a/2\rfloor$. For a fixed $F$ of codimension $j$ the expected fraction lost to the weight test among its labeled points, over $s$, is at most $\exp(-a^2/(2d))$. This holds even if the prefix is constant on $F$. With probability tending to one the lost fraction is at most $L^{-16}$ by Markov. Loss from $T$ is at most $2L^{-16}|F|/q$ by the label tests. Conditional on a good shift, the count of surviving graph points in $F\cap Z$ has expectation differing from
$$
 \mu_0\, |F\cap Z|/|F|,\qquad \mu_0=2^{d-L}|F|/q=2^a/q,
$$
by at most $5L^{-16}\mu_0$. It is a sum of independent indicators over prefixes, possibly of different means. The centered estimate still applies with $\mu$ the sum of the means since summing products over distinct indices costs at most $(\sum_i q_i)^b$ for $b$ indices. Use reference mean $2\mu_0$ to allow the small upward deviation of the expectation. With probability tending to one all these counts differ from the displayed targets by at most $6L^{-16}\mu_0$. In particular the uniform distribution on the surviving graph in $F$ satisfies (1).

Each chart therefore succeeds for a given $F$ with probability at least $1/2$ eventually. The $L^4$ independent trials per $j$ beat a union bound over the flats. For any designated $j_c\le L-3a$, additionally require one chart of this index to pass the same count tests on $F=V$ with $\mu_0=2^{j_c+a}/q$. The argument is identical since the reference mean only increases. It supplies at least $\eta 2^{j_c+a}/(8q)$ retained points in $R\setminus U$, by subtracting the $U$ count. All tests use the actual final labels.

Give the retained points in each chart grade
$$
 \min\{d_*,\ \lfloor d/2+a/2\rfloor+bD_0\}.
$$
Give all other points outside $T$ grade $d_*$ and all of $T$ grade $L$. For a grade strictly below $d_*$ multiply the label indicator by the delta polynomial on the shifted prefix weight ball. For support $I$ in a weight-$\le w$ ball the latter is $\sum_{I\subseteq J,\ |J|\le w}\prod_{i\in J}u_i$, with $u$ the shifted prefix. Uniqueness of the graph suffix isolates the point in its label among the low grades. For grade $d_*$ use the dual construction and for grade $L$ use a point indicator. This proves all the table claims.

### 2.3 Uniformity of the local search

Choose the first tables passing the finite conditions, by exhaustive search. Bit lengths for descriptions of polynomial lists, sets, shifts and graphs combined are $2^L\operatorname{poly}(L)$. Specifying **all** graphs uses only polynomially many such tables. All tests including generator rank, all padded linear systems, maps, labels, chart populations and empirical frequencies cost at most $2^{O(L^2)}\operatorname{poly}(2^L)$ per description. Thus even full enumeration costs $2^{2^L\operatorname{poly}(L)}=N^{o(1)}$. The sampler is a proof of a property of the table. It is never called on a global flat by either evaluator.

## 3. Tensoring the grades and escaping every center

Put $\delta=a/L$, $p=2/3-12\delta$, $\tau=p+\delta$, $j_c=\lceil(p+2\delta)L\rceil$, $k=\lfloor pN\rfloor$ and $r=\lfloor N/3\rfloor$. Split into $n=\lfloor N/L\rfloor$ complete blocks and a tail of length $e<L$. Define
$$
 C(w)=\sum_{i=1}^n c(w_i),\qquad G(w)=e+\sum_{i=1}^n g(w_i),
$$
$$
 H=\{C\le\lfloor\tau N\rfloor\},\qquad
 X=\{G\le\lfloor(p/2+5\delta)N\rfloor\}\setminus H .
$$
Take the local centers to be the marked points outside $U$ on the designated successful chart of index $j_c$ in §2.2. Take their product, with tail zero, for $S$. Each center block has grade at most $pL/2+3a+1$ and cost at least $L-t$. These are members of $X$ eventually.

Successive block projection and restriction to one fiber of a flat decreases the remaining codimension by the projected codimension, exactly by dimension subtraction. The tail needs no payment in $C$. Thus $H$ hits all the required flats since $k+1+nt<\tau N$. Counting the cost vectors gives
$$
 2^{k+1}\le |H|\le (L+1)^n2^{\tau N+nt+e}<|S| ,
$$
where the lower bound uses coordinate fibers and the strict comparison uses $|S|\ge(\eta 2^{j_c+a}/(8q))^n$. The $\delta N$ gaps dominate $nt+n\log L+L$.

**Interpolation.** Tensor the local point tests for $x\in X$ with a delta on the tail. On any different $w$ of no greater total grade, either the tail differs or at least one differing block has no greater grade. The product vanishes there. Multiply by 16E's separator, namely the product, on each positive-cost block, of the first local polynomial with value one at $x_i$. Wherever this product is one, each block cost is at least its cost at $x$, so it vanishes on $H$. Its extra degree is at most $nD_0$. Since $p/2+5\delta=1/3-\delta$, total degree is at most $r$ eventually. The evaluation matrix on $X$ ordered by total grade is triangular with diagonal one.

### 3.1 Fixing low-rank marginals

Let $F$ be any flat through a center $x$ of codimension $\le k+1$. First fix its tail to the center tail. As long as some remaining block has **marginal** projection of dimension $<a$, fix the block to its center value and remove it. Each deletion loses less than $a$ free dimensions. Iterate since fixing one block can lower the ranks of others. Write $f$ for the number fixed, $m=n-f$ for the number remaining and $D$ for the dimension left. Then
$$
 D\ge nL-k-1-fa,\qquad mL\ge D=\Omega(N).
$$
In the residual flat all $m$ marginal ranks are at least $a$. Their **conditional** ranks as we successively sample may be zero.

### 3.2 Why accumulated errors are small

Project in order on the $m$ remaining blocks, conditioning on earlier choices. The feasible set for block $i$ is a translate of a fixed subspace of codimension $j_i$, with $\sum j_i=mL-D$. At $j_i\le L-3a$ use the distribution in (1) on that translate. Otherwise choose uniformly from the feasible set. These choices always extend.

For any remaining block $b$ and $E\in\{T,U,R\}$, its final probability of membership in $E$ differs from the uniform-flat probability by at most $L\cdot L^{-4}$. To see this, parameterize the residual flat bijectively by independent free coordinates $v_i$ for the successive projections, via linear sections of their direction maps. Then block $b$ is
$$
 w_b=w_b^0+\sum_{i\le b} A_i v_i.
$$
Block $i$ at fixed past is an affine injection of $v_i$ into its projection. Compare hybrids with the first $i$ choices sampled and all later choices uniform, and the one with just the first $i-1$ sampled. The past has the same distribution. Given it, the uniform future contributes a uniform translate on $W_i=\sum_{i<h\le b}\mathrm{im}(A_h)$. If $\mathrm{im}(A_i)\subseteq W_i$ the change is exactly zero by translation invariance. Otherwise fix the future free coordinates and apply (1) to the resulting affine function of block $i$, extending from its projection to $V$. This costs at most $L^{-4}$. There are at most $L$ nonzero charges since each increases the suffix dimension when scanning backwards. This argument allows arbitrary nonlinear dependence of the sampling rule on the past.

Consequently every such event on a remaining block has probability at most $\eta+L^{-3}$. With positive probability each of the three counts among the remaining blocks is at most $m/L$, by Markov and a union bound. Fix such an outcome. At least one of the remaining blocks is outside $R$, so the word is not a center. Its total cost is at least $(n-m/L)(L-t)>\tau N$, since fixed blocks were outside $U$.

### 3.3 Grade accounting

For low conditional codimension the sampled grade is at most $j_i/2+2a$. For $j_i>L-3a$ and outside $T$ the grade is at most $d_*\le j_i/2+3a$. Charge another $L$ for each exceptional block. On the frozen blocks use the center bound, which is at most $L/2$ eventually. Then
$$
 \begin{aligned}
 G&\le e+fL/2+(mL-D)/2+3am+m\\
  &\le e+(k+1)/2+fa/2+3am+m
  < (p/2+5\delta)N .
 \end{aligned}
$$
Thus the outcome belongs to $X\setminus S$. This proves escape. Fixing the thin marginal projections was essential. A later singleton projection can be a translate depending on all previous choices, and charging it full degree unconditionally would destroy the gain.

## 4. Full composition and implementation

All list memberships and completion counts use the local tables and a dynamic program over blocks with indices for total cost, total grade, and whether every center requirement still holds. Enumerate at most $2^L$ completions of a partial block or the tail. Counts have at most $N+1$ bits. Intersect the center prefix-rank interval with the initial interval of $|H|-1$ assigned centers and subtract its length from the count for $X$ to count $B$. This ranks and unranks all lists by testing the next bit. Use the positions $|B|$ for $y_0$, $|B|+2i-1$ for $x_i$ and $|B|+2i$ for $y_i$. Add or subtract one cyclically in the appropriate interval after the parity decision. All other words are fixed. Take the identity at widths with undefined or invalid parameters, failed finite table tests or failed list-size checks. Every such fallback disappears eventually. Integer roots and bit lengths suffice to implement the rounding rules.

The moved volume is exactly $|H|+|X|$, inside the original cube. The independent row count is $|X|\le\sum_{i\le r}\binom Ni$ by interpolation. There is no physical register for the chart, rank or moment label. The two polynomial-time algorithms also give finite clean synthesis by reversible evaluation, copying and undoing, swapping registers and erasing the old input via the inverse. Since $r+k+1<N$ eventually, §1 gives
$$
 \boxed{\displaystyle
 T_{\rm clean}\ge 2N+\lfloor(2/3-12\delta)N\rfloor-\lfloor N/3\rfloor-2
 \ge (7/3-12\delta)N-3 .}
$$
This is a paper proof. In particular it provides no feasible starting width, and does not assert exact-degree-only detection or the optional lower-column calibration of 16E.

## 5. Independent referee audit

### 5.1 Sample-centered pruning and the three inequalities

**Accept at paper level.** Use $u=1-2s$, $\beta=s+u h_2(b)$ and $\gamma>\beta$. In this section the bracketed numbers refer to the referee's equations. The same local random-polynomial experiment as 16E supplies independent value words at $M^2$ distinct points once $L$ is sufficiently large, for fixed $M$. For a fixed candidate center and fixed local sample $a_0$, any witnessing set of at most $M$ samples containing $a_0$ of affine rank $e\ge1$ is described by $e$ more samples and a subset of their affine span with $a_0$. This costs at most $2^{(\beta+o(1))eL+O_M(1)}$ choices. Sum the joint geometric tails over at most $(L+1)^{M^2}$ possible leading-zero tuples of the **distinct nonzero** differences. The violation probability per choice is at most $(L+1)^{M^2}2^{-\gamma eL}$. The rank-zero case has no violation. Two applications of averaging give at least half the samples at at least half the centers, together with the previous high-probability local requirements. A bad set made entirely of retained samples would have caused the removal of each member. This proves [4] for every such set. The loss is at most one sample bit per block. No union over all centers is being taken.

Put $d(0)=0$, $d(v)=z(x+v)/(\gamma L)$ otherwise. On a set $T$ of $n$ distinct retained samples of affine rank $e$, [4] gives $\sum_{v\in(T+T)\setminus\{0\}} d(v)\le e$. In particular $0\le d(v)\le1$ on realized differences. A given nonzero difference occurs in a matching of size $m$. Removing one endpoint from each matched pair leaves $n-m$ points whose affine span plus the difference direction contains $T$. Thus $m\le n-e$. The unordered sum of edge costs is at most $e(n-e)\le n^2/4$, also valid with zero sum for the empty set.

For a distribution $q$ on at most $M$ samples put $\alpha=\max q_i$, $\sigma=\sum q_i^2$, $E=\mathbb E d(S+S')$ with independent draws. Thin the support by independent inclusion with probabilities $q_i/\alpha$. The expected unordered cost is $E/(2\alpha^2)$ and the expected squared cardinality is $(1+\alpha-\sigma)/\alpha^2$. Hence
$$
 E\le (1+\alpha-\sigma)/2. \qquad [5]
$$
Four independent draws have six unordered index pairs. For an affinely independent quadruple all six differences are distinct and [4] charges at most three. For four distinct dependent points each nonzero difference occurs twice and the total is at most four. With three distinct points the three costs have sum at most two and multiplicities at most two. With at most two distinct points at most four pairs pay. The union of six collision events costs at most $6\sigma$. The remaining exception is covered by the four-term zero sum, of probability $\sum_v(q*q)(v)^2\le\sigma$ since each mass is at most $\sigma$ by Cauchy–Schwarz and the masses sum to one. Overlap is harmless. Therefore
$$
 6E\le3+7\sigma,\qquad E\le1/2+7\alpha/20. \qquad [6],[7]
$$
The second inequality is the convex combination of [5] and [6] with weights $7/10,3/10$.

Maximize the continuous quadratic form on the simplex of this fixed support, allowing boundary faces. On the positive support, transfers between any two coordinates have zero derivative. Hence every positive coordinate has expected incident cost $E$. At a largest atom $a_0$ the remaining block of the ordered cost sum is $(1-2\alpha)E$. For $E>0$ this forces $\alpha\le1/2$. With $B,C$ independent conditional on avoiding $a_0$, the triangle **sum** is at most two, including $B=C$ by the pair bound. Thus
$$
 \frac{2E}{1-\alpha}+\frac{(1-2\alpha)E}{(1-\alpha)^2}\le 2,
 \qquad E\le\frac{2(1-\alpha)^2}{3-4\alpha}. \qquad [8]
$$
Only the maximizer needs [8]. The right side decreases up to $1/2$. Its crossing with [7] gives the exact optimized envelope of these inequalities
$$
 \alpha_*=(61-\sqrt{1001})/136,\qquad
 E\le 1/2+7\alpha_*/20=0.5755624675464\ldots <0.576 .
$$
This does not establish sharpness over all realizable tables. Locally repeated samples have been included, and the cost of the zero difference omitted from $d$ is bounded separately by $t$ per block. Only the global diagonal contributes exactly $1/M$. The weight identity and escape property are inherited by every subset of samples. These facts justify the two separate clique exclusions and the fixed-threshold Ramsey step of 16E. The proposed rational parameters pass the probe, including the distinct-pair multiplier on the **increment** in weight. The referee's $2.26643N-3$ follows. In the original toy pairing test there were $4(1+4)=20$ samples per center, as the referee observed.

### 5.2 Exact optimization of that rate

Here is a global optimization for the referee's symmetric paired-flip parameter inequalities, allowing arbitrarily large **fixed** clique thresholds. Write $h=h_2$, use its increasing inverse, and define
$$
 s_p=h^{-1}(p),\quad b_p=h^{-1}((p-s_p)/(1-2s_p)),\quad
 A(p)=s_p+2(1-2s_p)b_p(1-b_p).
$$
The supremum is $1+2p_*$ where $p_*+A(p_*)=1$,
$$
 p_*=0.633218066962878\ldots,\qquad
 1+2p_*=\mathbf{2.266436133925757\ldots}.
$$
Indeed for fixed $p$ and $s\le p$ minimize $b\le1/2$ by taking $\beta=p$. Values $s>p$ give no positive gain. Put $G(z)=2h^{-1}(z)(1-h^{-1}(z))$. Then $s+(1-2s)G((p-s)/(1-2s))$ is jointly convex in $(p,s)$ by the perspective rule (normalize the weights in a convex combination by their positive factors $1-2s$). For $d=1-2b$, $G'(h(b))=d\ln 2/\operatorname{atanh} d$ increases with $b$ by the positive power series for $\operatorname{atanh}(d)/d$. The partial derivative in $s$ at fixed $p$ is
$$
 d\left[d+2(2h(b)-1)/h'(b)\right]\ge0.
$$
For its sign multiply the bracket by $h'(b)$ and use $h(b)\ge 2b$, $h'(b)\ge2d/\ln 2$. The resulting quadratic $2d^2/\ln 2+2-4d$ has minimum $2-2\ln 2>0$. Endpoints follow by continuity. Thus $s=s_p$ minimizes the radius whenever feasible. If the inverse argument exceeds one at $s_p$, no larger $s$ helps since $\beta\le1-s$.

On $[0,.64]$, $A$ is increasing and convex by the same perspective argument and the convexity of $s_p$. In detail, interpolation of two $(p,s_p)$ gives an $s$ above the graph, still feasible there, and decreasing it to $s_p$ can only help. The secant from $p_*$ to $.64$ has slope less than one ($A(.64)<.373$). Thus $p-A(p)$ increases up to $p_*$. Larger $p$ violate $p+A(p)\le1$ since the minimized radius increases. At $p_*$ the other limiting constraint $p+.576p<1$ is slack. Approximate from below and perturb $s,b,\gamma,\tau$, the radii and fixed clique sizes to make every inequality strict. The degree complement is binding here. The probe brackets the root and secant with rational entropy intervals.

## 6. What full interpolation can buy

Write $D_r=\sum_{i\le r}\binom Ni$. In the stated chain contract, for $k+1\le N$, coordinate fibers force $2^{k+1}\le |H|\le |X|+1$. The interpolating polynomials vanish on the nonempty return set, costing at least one dimension. Hence
$$
 2^{k+1}\le D_r,\qquad
 2^{k+1-r}\le 2^{-r}D_r\le\sum_i\binom Ni 2^{-i}=(3/2)^N .
$$
This finite inequality gives a ceiling of $(2+\log_2(3/2))N-3$ on the **certificate**. The entropy relaxation has its unique maximum at $\rho=1/3$, by $h'(\rho)=1$. The leading constant $2.584962500721\ldots$ is exact for this relaxation. It does not prove achievability. For $\rho>1/2$ use the trivial $D_r\le2^N$.

With the identity-vanishing condition of §1 there is a stricter relaxation $p\le\min(h(\rho),1-\rho)$ on the increasing entropy half. It peaks at the crossing $h(\rho_0)=1-\rho_0$, giving $3-2\rho_0=2.54581560956\ldots$. In particular the formal optimum $p=h(1/3)$ cannot be used with identity cancellation. Neither argument imposes this ceiling on an arbitrary permutation detector. The next construction uses parity of whole matchings and no point interpolation.

### 6.1 A tight obstruction for the new sampling rule

Fix $k/N\to p\in(0,1)$ and any center $x$. Suppose a proof of escape uses additive local grades with the triangular interpolation property, $L\to\infty$, $L=o(N)$, and requires the following. In some ordering of the complete blocks, the first $h=\lfloor (N-k-1)/L\rfloor$ blocks of the escape word must have total grade $o(N)$ whenever the sum of their successive projection codimensions is $o(N)$. Here all little-oh allowances are uniform in the flat and order. **Even adaptive reordering cannot guarantee escape at total grade below $(p/2-o(1))N$.**

Fix the tail at its center value. Choose the flat by adding to $x$ a uniform $D=N-k-1$ dimensional subspace on the $nL$ other coordinates. With high probability every set $I$ of $h$ blocks has projection rank at least $hL-u$ for $u=\lceil N^{3/4}\rceil$. Indeed, generate the subspace by $D$ random independent draws of vectors, conditioning on full column rank, an event of probability $1-o(1)$ by a union bound over nonzero combinations. A deficiency of at least $u$ requires a fixed $u$-dimensional left kernel among at most $2^{u(hL-u)+u}$ choices (count ordered generators and divide by at least $2^{u(u-1)}$ bases per space). Each candidate costs probability $2^{-Du}$. A union over at most $2^n$ choices of $I$ succeeds. The summed codimensions on that prefix are $hL$ minus its projection rank, regardless of feasible choices. In §3 put the frozen blocks first. Then every low conditional codimension costs at most half that codimension plus $2a$, and all other blocks, including the frozen ones, cost at most $L$ against codimension $\ge L-3a$. Thus the hypothesis really applies to §3.

For fixed $I$, triangular tensor interpolation bounds the number of possible first parts of grade $o(N)$ by $2^{o(N)}$ via the binomial sum. The remaining blocks have $pN+o(N)$ bits. At total grade $\le (p/2-\epsilon)N$, with $0<\epsilon<p/2$, they have at most
$$
 2^{p h_2(1/2-\epsilon/p)N+o(N)}
$$
possible values by the same interpolation bound. Each resulting word different from $x$ belongs to the random flat with probability $(2^D-1)/(2^{nL}-1)=2^{-pN+o(N)}$. A union bound over the words and all $2^{o(N)}$ possible prefix sets tends to zero. Hence some flat has no permitted escape. The argument uses the requirement that the proof actually find a word of the stated grade. It places no restriction on strategies that pay linear grade early or use additional points outside the grading.

Combining $\rho\ge p/2$ and $p+\rho\le1$ yields $2+p-\rho\le7/3$ for this strategy. Reaching $2.4$ by additive grades would therefore require a different distribution of the grade budget, even after optimizing all local overhead.

## 7. A partial derandomization of Track 87

**Separate result with a random key.** There is a uniform polynomial-time sampler of keys for even involutions with efficient evaluation in both directions. With probability $1-2^{-\Omega(N^2)}$ a key gives Track 87's exact asymptotic cubic guarantee. With polynomially longer keys one can simultaneously obtain superlinear two-end separation as in §8. This supplies polynomial advice and efficient sampling. I have no deterministic polynomial-time good-key selector.

An adversary to naive limited independence is the parity of **all** pair orientations. Even $(m-1)$-wise uniform bits can have prescribed total parity on $m$ slots. We separate the randomness used for finding witnesses from the randomness used for the full parity sum.

### 7.1 A permutation with a lower bound on each short transcript

Let $U_0=2^N$. Fix polynomially bounded positive integers $l,B$. We need a random permutation $Q$ such that for every specification of at most $l$ distinct input-output pairs, with no repetition on either side, its probability is at least $1-2^{-B}$ times its probability under a uniform permutation. All statements are for sufficiently large $N$.

Split words into left and right halves, lengths differing by at most one. Perform three invertible shears, adding a fresh random function of the right half into the left, then of the left into the right, then of the right into the left. Each function is $l$-wise independent with uniform values. This takes polynomially many bits by evaluating an independent uniform polynomial of degree below $l$ on injected field points, then projecting the field value onto the required output bits. Vandermonde interpolation gives independence. Use fields of power-of-two binary degree by the Track 67 tower. Concretely start with $a=1$ in the binary field and at each step adjoin $z$ with $z^2+z=a$ and update $a$ to $az$. The relative trace of $z$ is one, so the absolute trace of each seed stays one, ruling out a root in the preceding field. Polynomial-time multiplication follows recursively with a constant number of half-size operations. Take the first tower width sufficient for each application.

On a tuple of $u\le l$ distinct inputs the first updated left halves are distinct except with probability at most $\xi=\binom{l}{2}2^{-\lfloor N/2\rfloor}$. Equal starting right halves already have distinct left halves. Conditional on success the second updated right halves are independent uniforms. For every target tuple with distinct right halves the last update then makes all left halves independent uniforms. Its transition probability is at least $(1-\xi)U_0^{-u}$.

Compose such a triple with the inverse of an independent triple. Sum over intermediate tuples with distinct right halves. From **any** source to **any** target of distinct words this gives probability at least $(1-\xi)^3 U_0^{-u}$, by applying the preceding lower bound from both ends. This is at least half the uniform distinct-tuple probability eventually. The transition kernel is doubly stochastic, hence it is half the uniform kernel plus half a doubly stochastic remainder. After $B$ independent repetitions the uniform component has weight at least $1-2^{-B}$. This proves the transcript bound even though the random family need not be uniform on the full symmetric group.

Index the standard adjacent pairs by $0\le i<m=2^{N-1}$. Pair $Q(2i)$ with $Q(2i+1)$. The transcript bound transfers to a deterministic adaptive inspection of at most $l/2$ partners. Whenever a new partner of $x$ is needed reveal $Q^{-1}(x)$ and the image of its paired index. A completed transcript specifies at most $l$ pairs of $Q$ and the transcripts are disjoint. Thus any bad event determined by such an inspection has probability at most its uniform-matching probability plus $2^{-B}$, by applying the lower bound to its complement. The same additive error applies to expectations in $[0,1]$.

### 7.2 Even orientations with small parity bias

Choose independent uniform $z,v$ in a tower field of binary dimension at least $N+B+1$, and a fixed nonzero binary linear functional $\lambda$. In slots $i<m-1$ flip the pair iff $b_i=\lambda(vz^i)=1$. In the last slot use $b_{m-1}=\sum_{i<m-1} b_i$. This last bit is polynomial-time computable by binary powering with a geometric sum, including $z=0,1$. For any nonempty proper set of slots the orientation parity has sign expectation of absolute value at most $2^{-B}$. After eliminating the last bit one obtains a nonzero polynomial in $z$ of degree less than $m$. Except at its roots the random $v$ gives exact cancellation.

The permutation $P$ is precisely this collection of disjoint transpositions on the paired words. Evaluate by $Q^{-1}$, the index bit toggle, and $Q$. It is even, is its own inverse, and requires polynomial time and key length. No full matching is ever stored.

### 7.3 Cubic parity

Let $b_N(s)=s(2N+s+1)+N+s+1$ be the Track 72 description bound (two affine masks per product and one readout). Put
$$
 k_0=N-2\lceil\log_2 N\rceil-6.
$$
Fix a nonconstant $h\in\mathcal A_{k_0}$ and any nonzero combination $f$ of squarefree cubic monomials. The smaller side of $h$ has size at least $32N^2$ by its constant flats and each side of $f$ has size at least $U_0/8$ by the degree weight bound. For the latter, difference in a relevant coordinate lowers degree and has support no larger than twice the original support. Apply induction also to the complement.

Call a pair active if both $h$ and $f$ change on it. Conditional on the matching, the parity $\sum_x f(x)h(Px)$ equals its identity value plus the orientation parity over active slots. We require a nonempty proper set of active slots. Here are explicit uniform-matching estimates. Use $B\ge 10N^2$ and $l\ge 4096N^2$.

* If the smaller side of $h$ has size $\le U_0/100$, mark $32N^2$ members of it. For each unpaired marked word inspected, the chance its partner changes both bits is at least $1/8-1/100-o(1)>.11$. The chance to consume another mark is at most $.001$ eventually. With $a$ marks left, the chance of no success is at most $.9^a$ by induction, since $.89/.9+.001/.9^2<1$. For one mark the double removal is impossible. The estimates hold after deleting any previously inspected polynomial number of pairs.
* Otherwise there are two opposite cells of the $(h,f)$ table each of size at least $U_0/200$. Indeed, choose a cell of at least that size in the smaller $h$ row. If its opposite is too small, the other two cells meet the threshold by the $f$ column and larger $h$ row totals. Mark $2048N^2$ points in one favorable cell. At each inspection success probability is at least $.004$, and double removal has probability at most $.0001$. Now $.996/.998+.0001/.998^2<1$ gives failure at most $.998^{2048N^2}$.
* For an inactive slot, mark $32N^2$ words in the larger $h$ class and seek a partner in the same class. The first recurrence suffices.

All three bounds are below $2^{-4N^2}$. Each inspection separately transfers by §7.1. Thus the absolute expectation of the parity sign for every such $f,h$ is at most $2\cdot 2^{-4N^2}+3\cdot 2^{-B}$. By binary character orthogonality the probability that **all** $\binom N3$ moments vanish for fixed $h$ is at most
$$
 2^{-\binom N3}+2\cdot 2^{-4N^2}+3\cdot 2^{-B}.
$$
Indeed the indicator of the zero moment vector is the average sign over every linear combination, including the zero combination. This is an average, so there is no union loss over $f$. Union over at most $2^{b_N(k_0)}\le 2^{3N^2+O(N)}$ signals proves the promised high probability. Constants always vanish. The clean conclusion is
$$
 T_{\rm clean}\ge 2N+k_0-5=3N-2\lceil\log_2 N\rceil-11 .
$$
This counts parities on the entire cube with only polynomially many random bits. It avoids both the full-interpolation dimension charge and the assumption that a bounded number of random images determines a dense parity.

## 8. Beyond three, and what actually stops

### 8.1 The same polynomial-key family against superlinear budgets

For any fixed polynomially bounded integer $s\ge N$ choose
$$
 A=b_N(s)+b_N(N)+1,\quad B=10A,\quad
 l=\max(128A,4096N^2),\quad k=N-1-\lceil\log_2(32A)\rceil.
$$
For sufficiently large $N$ these parameters also meet §7.3. For each nonconstant $h\in\mathcal A_k$, mark $32A$ words on its smaller side. This is possible by the constant-flat bound. For fixed $g\in\mathcal A_s$, equality $h\circ P=g$ prescribes the orientation of every inspected pair on which $h$ changes. If $J$ such pairs are found, the probability of satisfying the prescriptions is at most $2^{-J}+2^{-B}$ by expanding the indicator as an average of signs. The inspected set is a proper subset of slots.

Under uniform matching, the expected $2^{-J}$ with $a$ marks left is at most $.8^a$. At each step a crossing has probability at least $.49$ and consumes one mark, while double removal has probability at most $.001$. The induction uses $(1-.49/2)/.8+.001/.8^2<1$, with no double term for the final mark. Transfer by §7.1 and union over the pairs of programs. Failure probability is at most
$$
 2^{A-1}(.8^{32A}+2\cdot 2^{-B})=2^{-\Omega(A)}.
$$
Therefore with high probability **the same key** gives the cubic result and
$$
 \mathrm{Separated}(P,s,k),\qquad
 T_{\rm clean}\ge N+s+k=s+2N-O(\log s),\qquad
 \mathrm{MC}(P)>s.
$$
The last assertion already holds for every nonconstant affine output mask by taking $h$ affine. For instance $s=3N$ gives $5N-O(\log N)$ clean, and $s=N^2$ gives a quadratic lower bound. The polynomial evaluation exponent and advice length depend on the chosen budget. The conclusion requires a good fixed key as advice. Track 87 already proves far larger existential separation by counting over unrestricted permutations. The additional property here is efficient sampling and evaluation of an even involution from a polynomial key. Brute-force verification by enumerating programs or inputs is not a polynomial-time way to choose the key.

### 8.2 Three different ceilings

* **Two ends.** There is no $j+k\le N$ hypothesis. Even the uniform §4 has $j+k>N$ eventually. Track 87's balanced count permits $k=0$ and $j$ of order $2^{N/2}$. The property of an arbitrary $T$-gate clean computation surviving beyond $T=4N$ is a nonconstant common signal whenever $T<N+j+k$, with no degree condition. This follows by contraposition of §1 and the witness is cheap in the two specified AND models. Section 8.1 tests this property directly.
* **Linear annihilation of the whole forward class.** Its linear span is exactly $\mathrm{RM}(\min(j+1,N),N)$ since every monomial of that degree budget is individually affordable. Any linear test annihilating all forward signals therefore belongs to $\mathrm{RM}(N-j-2,N)$, zero if $j\ge N-1$. This is an exact restriction on this test class even if the row formula uses nonlinear features of the inputs. At $k\ge N-1$ point indicators are cheap on the other side too. Both budgets at least $N-1$ can never separate, by transporting a point. The degree/constant-flat route with $j,k\le N-2$ caps at $3N-4$. Scalar restriction waists alone cannot keep charging arbitrary budgets either, since fixing $N-2$ coordinates leaves every function quadratic.
* **Fixed moment degree $r$.** For any permutation take an input flat of dimension $r+1<N$. Its indicator annihilates every degree-$\le r$ row by summation on that flat. The image indicator has support $2^{r+1}$ and costs at most $N+2^{r+1}-4$ by Track 87's decision tree. Briefly, split the selected points one leaf at a time on a distinguishing coordinate, keeping all leaf indicators. The first split is free and each further split costs one AND. The representative at the selected leaf has the first split bit correct, so testing the other $N-1$ coordinates costs $N-2$ more. Consequently detection forces $k\le N+2^{r+1}-5$, bounding the certificate by $3N+2^{r+1}-r-7$. For cubic moments this is $3N+6$ even allowing budgets $k>N$. A linear gain over three by this mechanism would require growing $r$. The estimate does not rule out that regime.

### 8.3 Testing extra cuts, pair tests and history

**Intermediate wires.** At consecutive cuts the live affine wire spaces $V_i$ contain one and have dimension at least $N+1$ by injectivity on the clean slice. A segment of $t_i$ Toffolis satisfies
$$
 t_i\ge\dim(V_i+V_{i+1})-\min(\dim V_i,\dim V_{i+1})
$$
by taking the segment history from either end. Segment budgets add. This remains true for three, four or arbitrarily many cuts. Setting all internal spaces equal to the first endpoint defeats this particular relaxation over unconstrained intermediates. The resulting sum is just the two-space deficit, at most $N$ for equal endpoint ranks. The relaxation need not be realizable by an actual trace. Similarly an intermediate live bit has a forward and reverse description at costs $t$ and $T-t$ by replay. For $T=4N$ the middle cut has both budgets $2N$, where the two cheap classes already share all point indicators. To use simultaneous live bits one would need to rule out a **jointly computed separating register**.

**Pairs and collapse.** A joint $b$-wire product at cost $t$ has degree at most $t+b$ by the same idempotence induction. Requiring orthogonality by this degree estimate spends extra degree. In the two-wire test class allowing a constant coordinate, the scalar annihilator obstruction remains verbatim. On two independent copies, applying the same trace twice spends $2T$, and a simple tensor of point indicators is again a shared witness once both sides can afford two point tests. For fiber collapse, linear tests are allowed among the rank-one and triangular tests of Track 80. After $N$ independent linear tests fibers may be singletons, even on an identity computation padded by affine observations. A universal positive-dimensional conclusion based only on that many tests is false. These countertests do not preclude a more restrictive invariant tied to actual controls.

**Splitting into many hard copies.** For $b$ equal blocks of width $n_0$, one-copy AND price $c$, output dimension $\rho$ modulo affine and historical mixed dimension $\mu$, 16A §C gives $T\ge(b-l)c+l(\rho+1)$ for some $l\le\min(\mu,b-1)$. With $c>\rho+1$ the result alone permits $l=b-1$, giving just $c+(b-1)(\rho+1)$. In particular a route using a slowly growing block with $c=o(N)$ and $\rho\le n_0$, $N=bn_0$, cannot force a superlinear bound from this inequality without new control over $\mu$. The allowance $T=4N$ does not force $\mu<b-1$. Explicitly, for $b\ge2$ and one chosen bit $v_i$ per block, compute $v_1v_i$ for $2\le i\le b$ into clean ancillas and undo them. This identity trace has $b-1$ independent historical mixed directions in $2(b-1)$ gates. Reuse one ancilla immediately to keep the live mixed dimension at most one. This is a counterexample to deducing small history merely from small live width or the stated gate budget. It does not establish large history in a shortest trace.

**Uniformity.** A deterministic poly-time good-key selector for §8.1 at $s=N^2$ would itself supply a uniform efficiently computable scalar with more than $N^2$ AND gates required, e.g. its first output bit. No such selector is inferred from a small bad fraction. The argument uses no conjectural natural-proofs barrier. It establishes the specific algebraic and dimensional ceilings above and leaves the stronger explicit problem open.

## 9. Probe, references and exit compatibility ledger

Run in the report directory with assertions enabled.

~~~sh
nice -n 10 taskset -c 4 python3 -W error -B probe_seam17a.py
~~~

The [probe](probe_seam17a.py) uses rational logarithm enclosures for the referee witness, optimum and entropy crossing. It checks 255 nonempty binary three-cube subsets and all 4,096 ordered four-draw patterns. A five-bit example has 6, 20 and 6 points at grades 2, 3 and 5. Two-block evaluation ranks at thresholds 4, 5 and 6 are 36, 276 and 676, equal to their respective set sizes. The example discards graph points falling in the exceptional set. An exact adaptive 15-step example charges only three changes on a three-bit marginal. The matching checks include a four-bit two-word transition ratio of at least $45/64$ against uniform and 256 field parameter pairs with maximum proper orientation bias $3/8$. These small instances check individual steps. They do not instantiate the asymptotic permutation at a useful width.

The read-only starting points were the 16E [report](/home/futurepaul/dev/bitcoinmath-wt-leap16e/rhofloor/sketches/blueprints/leap_16e_blind_permutation/LEAP_REPORT.md) and [probe](/home/futurepaul/dev/bitcoinmath-wt-leap16e/rhofloor/sketches/blueprints/leap_16e_blind_permutation/probe_leap16e.py) at `d5711965fe12`, the [referee return](/home/futurepaul/.t3/userdata/providers/antigravity/ac0a3dfd6dddb20962cecff6ee5fe65e19d3923be20e52c5ab52ff877f7e4c32/antigravity-acp/brain/9e9f407d-f229-4ca0-8f79-3715af90ddcf/.system_generated/steps/14449/output.txt) (JSON summary §5), [Track 87](/home/futurepaul/dev/bitcoinmath/rhofloor/sketches/frontier_tracks/track87_alien14b_expander_vgrn_wall_moore_3n_and_bijection_deg_s1/BRIEF.md) and [Track 67](/home/futurepaul/dev/bitcoinmath/rhofloor/sketches/frontier_tracks/track67_uniform_2n_clean_toffoli/PROOF_DRAFT.md). For the comparison arguments see [Track 87 §2](../../frontier_tracks/track87_alien14b_expander_vgrn_wall_moore_3n_and_bijection_deg_s1/PROOF_DRAFT.md), [Track 80](../../frontier_tracks/track80_alien5b4b_gromov_waists_massey_cat0_autopsies/BRIEF.md) and [16A §C](/home/futurepaul/dev/bitcoinmath-wt-leap16a/rhofloor/sketches/blueprints/leap_16a_return_fare/LEAP_REPORT.md) at `003035647e6b`.

| Ledger item | Exit finding |
|---|---|
| Upstream model | Unchanged clean semantics, arbitrary restored scratch. The §4 family is deterministic and even. The §§7–8 family is an even involution for every key. |
| Downstream contract | §4 detects every nonconstant $k$-AND scalar by degree-$\le r$ moments. §7 gives exact cubic detection with high probability. §8 directly separates AND programs without a forward degree cutoff. |
| Composed budget | §4 gives $(7/3-12\lceil L^{3/4}\rceil/L)N-3$ with uniform polynomial forward and inverse algorithms. The other family gives $3N-2\lceil\log_2 N\rceil-11$ and $N+s+k$ with polynomial advice, $O(BlN+N+B)$ bits using the two field widths of §7. Both directions use the same key. |
| Adversaries | The chain excludes cheap invariants. Frozen marginals and suffix dimension control handle dense dependencies. Section 6.1 gives a matching obstruction for the early low-grade strategy. Full-parity dependence is handled explicitly, and transported small sets obstruct fixed-degree gains beyond three. |

**Kill** the claimed universal three-times-width limit on two ends, and further constant optimization of the paired flips as a path to $2.3$. **Mutate** the grade allocation if pursuing $2.4$ or higher, and the random-key construction if pursuing uniformity at three. **Escalate** §§2–4 for independent attack, especially the conditional versus marginal rank distinction in §3. Separately review the transcript and parity steps of §§7–8. The uniform $(3-\epsilon)N$ target for arbitrarily small $\epsilon$, and uniform superlinear clean or irreversible bounds, remain open here.
