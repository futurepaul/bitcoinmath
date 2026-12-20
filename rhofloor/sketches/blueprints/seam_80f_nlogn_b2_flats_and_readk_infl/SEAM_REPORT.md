# Seam 80F · Nonlinear gates, repeated reads and disjoint freezing

Logs are base two unless marked $\ln$. All formula sizes count variable leaves with repetitions after unfolding. Constants and negations are free. $B_2$ allows all binary gates. De Morgan trees have AND, OR and negations at leaves. Flats and squarefree polynomial degrees use $\mathbb F_2$. The squarefree expansion exists by point indicators and is unique by successive evaluation on subsets.

All structural results and method obstructions below are unconditional. Only the addressing application assumes cut and mixing bounds. The universal polynomial-dimensional flat result reaches a small constant times $N\log N$. Its extension to arbitrarily large constants or $N^{1+\epsilon}$ and the pure-power read-two question remain open.

## Loop 1 · Half-retention with a nonlinear gate count

**Theorem 1.** For any $L$-leaf formula on $N$ variables, independently retain each variable with probability $p_j=2^{-j}$ and give the rest independent fair values. Let $\mu$ be the minimum number of nonlinear gates computing the restricted function in $B_2$ (no leaf bound in the minimum). Then
$$
 \sum_{j\ge0}p_j^{-1}\mathbb E\mu(f|_{\rho_j})\le28 L. \tag{1}
$$
This also holds for the actual counts in the successive simplifications below. For every positive integer $J$ and $L\le NJ/28$ there is a constant flat of dimension at least
$$
 2^{1-J}(N-28L/J)-1. \tag{2}
$$
Taking $J=\max(1,\lceil56L/N\rceil)$, $L=o(N\log N)$ gives $N^{1-o(1)}$ dimensions. For $L\le cN\log N$, $28c<a<1$, take $J=\lceil a\log N\rceil$ to get $\Omega_c(N^{1-a})$ with $a$ fixed. More precisely the bound holds on any interval of $J$ consecutive scales with $2^{1-J}$ replaced by its smallest retention.

**Proof.** Propagate constants and projections. Essential binary gates are XOR or AND up to input and output flips, by inspecting tables of weight two or one and three respectively. Call the latter nonlinear. Collapse single-variable subtrees to constants or literals. If a nonlinear gate has a literal child on $x$, substitute the value of $x$ propagating through this gate throughout the opposite subtree. This preserves the result since the other value blocks. Repeat size-decreasing cleanups until stable. They remove gates without turning an affine gate nonlinear.

Let $\ell,m,h$ count leaves, nonlinear gates and nonlinear gates with a literal child. Orient the latter with a literal on the left. Thin by another fair half. Let $D=\ell/2-\mathbb E\ell'$ be the mean number of retained leaves removed. Assign each of the $h$ gates the leftmost leaf of its right subtree. These occurrences are distinct since after the first right step the path goes only left. Its variable differs from the left literal's. With probability $1/8$ the literal is fixed blocking and this leaf is retained. All such occurrences disappear, taking constant propagation before other cleanups. Hence $D\ge h/8$.

In the tree induced by retained leaves, suppress unary vertices without yet exploiting blocking values. For either child with at least two distinct variables its chance to be present is at least $3/4$. For two children the probability both are present is at least the product since the probability both are absent is $2^{-|U\cup V|}\ge 2^{-|U|-|V|}$ for their variable sets $U,V$. For the $h$ gates use $1/4$. Among these provisional binary vertices at most the number of deleted retained leaves disappear, by the binary tree identity (also if nothing survives). Each surviving nonlinear vertex keeps its type. Thus
$$
 \mathbb E m'\ge(9m-5h)/16-D,\qquad
 \mathbb E(\ell'-2m'/7)\le(\ell-2m/7)/2-m/56 .
$$
Use zero counts for constants. Multiply the second inequality at step $j$ by $2^{j+1}$ and telescope the nonnegative potential to prove (1).

At some indicated scale $p$, $\mathbb E m\le28pL/J$ and $\mathbb E n=pN$ for surviving coordinates $n$, unused ones included. On each outcome choose any surviving base point. Process nonlinear gates bottom up, imposing one linear equation to hold the first, now affine, input at its base value. The gate becomes affine. One last equation freezes the output. This is an affine substitution in the surviving coordinates, costing at most $m+1$ dimensions. Taking expectations proves (2). No base was prescribed on the original fixed coordinates. For a forest sum the potentials and charge one last equation per output. $\square$

**Explicit obstruction to improving (1) by scale counting.** For $N=2^h$ order bits at the leaves of a perfect binary tree. XOR the products of the two child parities at every internal vertex of even height (leaves have height zero). Size is $N\lfloor h/2\rfloor$. For each $p=2^{-j}$ with $0\le j\le h-2$ use blocks of size $4/p$ and look for a retained point in each quarter. The chance per block is at least $1/16$ by independence and $(1-p)^{1/p}\le e^{-1}$. On one chosen point per quarter, cross-coefficients between halves equal the parity indicator for an even block height, and within halves equal its opposite. In each successful block take the two differences of unit vectors on quarters $(1,3)$ and $(1,2)$. Their polar pairing is one, and pairings across blocks vanish by even weight and constant cross-coefficients. Thus polar rank is at least twice the number of successes. Each pairing is computed from the symmetric matrix of cross-coefficients with zero diagonal. A quadratic with polar rank $2r$ needs at least $r$ nonlinear gates since the preceding procedure makes it affine in codimension at most $m$, and deleting $m$ basis rows and columns lowers rank by at most $2m$. Hence $\mathbb E\mu\ge pN/64$ on every such scale, irrespective of the fixed bits. This saturates the order of (1), even semantically. It still has large constant flats.

## Loop 2 · What survives for larger unrestricted sizes

Even for $L=N^{1+\epsilon}$, (1) in a band of $\Theta(\log N)$ scales saves a logarithm relative to $pL$ in expected nonlinear complexity at some scale. For instance take $0\le j<\lfloor(\log N)/2\rfloor$. One can simultaneously have $n\ge pN/2$ and $m\le 112pL/J$ at the chosen scale for large $N$, by variance $\le pN$ and Markov. The following refinement can turn that restriction into a large flat even when $m\gg n$.

Leave the top nonlinear gates (those without nonlinear ancestors) intact and perform the bottom-up substitutions only on the other $b$ nonlinear gates. In a forest of $s$ outputs the remaining maps are quadratic on at least $n-b$ dimensions. Loop 6 freezes them through the chosen surviving point in at least
$$
 \max(0,\lfloor(n-b-s)/(s+1)\rfloor) \tag{3}
$$
dimensions. This holds for *any* codimension-$\le b$ affine subspace containing the chosen point (or picking a point inside it) on which all outputs have degree $\le2$; for cubics any witness direction works everywhere. Cutting into 1-hole transfers, count both fixed-hole tables per transfer in $s$ to fix the recomposition.

**Sharp order for the cost of quadratic reduction.** For even $h$, use every dyadic block of height $2,4,\ldots,h$ and XOR the products of the first three quarter parities, one factor per quarter. The size is $3Nh/8$. At $p=2^{-j}$, $0\le j\le h-2$, use the smallest included block size at least $4/p$ (at most $8/p$). Let $r$ count blocks with a survivor in all four quarters. Then $\mathbb E r$ is at least $pN/128$. Choose one survivor per quarter and form, within each successful block, three directions $e_i+e_4$ for $i=1,2,3$ in this local numbering.

On the $3r$-space so obtained, through **any** base, coarser products are constant since a block is inside one coarser quarter and its variation has even weight. Finer products vary in at most one bit each. The cubic part is exactly a sum of $r$ disjoint triple products. If an affine restriction in the surviving cube of codimension $b$ reduces degree to two, intersect its direction with this $3r$-space to get $W$ of dimension $\ge3r-b$. The trilinear third difference vanishes on $W^3$. Take a vector of $W$ equal to one on all pivot coordinates of a reduced basis. It hits at least $\dim W/3$ blocks. Contracting the third difference with it gives an alternating matrix of rank twice the number hit, since each nonzero contraction of the three-bit determinant has rank two (change basis to the first unit vector). It vanishes on $W\times W$, hence has rank at most $2b$. Thus $b\ge 3r/4$. Its expected minimum is $\Omega(pN)$, also $O(pN)$ trivially. This rules out a uniform little-oh cost in the two-stage test at the logarithmic threshold. It does **not** exclude polynomial flats. Indeed one can kill these products on a linear space of dimension $N/2$ by fixing the first bit of each smallest block to zero and imposing zero parity on each such block.

Both examples also give simultaneous lower bounds of the same orders with high probability on scales $pN\ge\log N$. Each success count has variance at most its mean by block independence. Chebyshev for half its mean and a geometric sum of $O(1/(pN))$ suffice.

There is no Boolean counterexample with bounded maximum constant-flat dimension. Start with a color of density $\alpha\ge1/2$ and a zero-dimensional direction. If the current set is a union of cosets of a $j$-space, intersect it with a translate outside that space. The mean intersection density over all shifts is $\alpha^2$, with contribution $2^{j-N}\alpha$ from inside shifts. When $2^{j-N}\le\alpha/2$ some outside shift gives density at least $\alpha^2/2$ and one more invariant direction. After $j$ extensions the guaranteed density is $2^{1-2^{j+1}}$, enough for $\lfloor\log N\rfloor-2$ steps for large $N$.

## Loop 3 · Explicit separation from the flat test

**Proposition 2.** For $m$ auxiliary bits $z$, take $b$ fresh bits per block in $a=\lfloor m/b\rfloor$ blocks. Choose $m$ distinct nonempty subsets $U_i\subseteq[b]$ of size at most $d$ in size then lexicographic order, assuming enough exist. On $N=m+ab$ bits use
$$
 H=\bigoplus_{j=1}^a\bigoplus_{i=1}^m z_i\prod_{u\in U_i} x_{ju}.
$$
It has a constant flat of dimension $ab$, yet needs $\Omega(am/\log(2b))$ leaves in unrestricted $B_2$. Indeed fix all other blocks to zero and vary $z$. The $2^m$ distinct functions on a given block follow from monomial independence. If its leaf charge is $l$, all restrictions simplify to formulas of size at most $l$ on that block. There are $\le 2+\sum_{s=1}^l(128b)^s$ such functions by preorder shape bits, gate tables and signed leaf labels. Sum the resulting lower bounds on disjoint charges. For fixed $d\ge2$ take $b=\Theta_d(m^{1/d})$ sufficiently large, giving $\Omega_d(N^{2-1/d}/\log N)$ at degree $\le d+1$. Taking $d=b=\lceil\log(m+1)\rceil$ gives $\Omega(N^2/(\log N\log\log N))$. This is a direct subfunction count. Neither density of cubic coefficients nor absence of flats is required.

## Loop 4 · Moment inequalities with uniform constants

Let independent bits have biases $p_i$, possibly deterministic. For nonnegative weights $w_i$ put $v(x)=x(1-x)$ and
$$
 W_f(x)=\sum_i w_i\Pr[X_i\ne x_i]\,[f(x)\ne f(x+e_i)],\quad
 I_w(f)=\sum_i w_i v(p_i)\Pr_{X_{-i}}[f(0)\ne f(1)]
$$
where the last arguments specify bit $i$. Conditioning gives $\mathbb E[W_f[f=c]]=I_w(f)$ for either output $c$. Write $I$ for unit weights.

Set $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $q=1/(1-\beta)$, $\eta=\varphi/\sqrt5$, $a=q\eta,b=q(1-\eta),s=a-b$. Then $0<\beta<1/2$, $1/2<\eta<3/4$, $0<b<1<a$ and $\beta+\eta>1$ (use $\sqrt5/\varphi<7/5$ and $\varphi^7=8+13\varphi<32$).

We need
$$
 y^b(1-x)^a+x^b(1-y)^a\le(1-xy)^a. \tag{4}
$$
For $xy<1$ substitute $u=(1-x)/(1-xy),v_0=(1-y)/(1-xy)$. Writing $v_0=z$, it suffices to bound $H=u^s(1-z)^b+z^s(1-u)^b$ by one on the square. This holds on the boundary. At an interior maximum multiply the two critical equations to get $uz/((1-u)(1-z))=(s/b)^2=\varphi^2$. Parametrize by odds $\varphi e^t,\varphi e^{-t}$, $t\ge0$ by symmetry. The positive/negative term ratios in the two partial derivatives multiply to one on this curve. Hence the sign of $dH/dt$ is that of the log ratio for $H_u$, equal to
$$
 (2s-1)t-(s-b)\ln((1+\varphi e^t)/(1+\varphi e^{-t})).
$$
Divided by $t>0$ this strictly increases, since the logarithm starts at zero and its derivative $u+z$ decreases by $(u-z)(1-u-z)<0$. No positive $t$ is a local maximum. At zero $u=z=\varphi^{-1}$ and $H=2\varphi^{-q}=1$. The excluded corner is immediate.

**Lemma 3.** Assemble pieces with independent private variable sets by bare AND/OR and unary substitution, each used once. Each piece has at most one hole and is nondecreasing in it. Suppose each fixed-hole version $T$ of piece $i$ (including hole-free pieces) satisfies for every integer $j\ge1$
$$
 \mathbb E W_T^j\le (j!)^D K_i^j v(\mathbb ET)^\eta .\tag{5}
$$
For an absolute sufficiently large integer $D$ the assembly satisfies (5) with
$K=b^{-1/q}(\sum K_i^{1/\beta})^\beta$. Bare binary gates alone need no factor $b^{-1/q}$. In particular read-once trees satisfy (5) with $K=2(\sum w_i^{1/\beta})^\beta$ since literals have moments $\le2w_i^j v(p_i)$.

**Proof.** At a binary AND on independent children $A,B$ with means $x,y$, $W=B W_A+A W_B$. Complementing inputs and output handles OR. At a unary piece $T(Y)$ write $p=\mathbb EY$, $\alpha=\mathbb ET(0)$, $\delta=\mathbb E[T(1)-T(0)]$, $z=\alpha+p\delta$. Here
$$
 W=W_{T(Y\ {\rm fixed})}+(T(1)-T(0))W_Y
$$
where the first term counts private bits. Ignore zero output variance, when all moments vanish almost surely.

Charge each piece mass $(b^{-1/q}K_i)^{1/\beta}$ and add masses under composition. Use mass to power $\beta$ as the inductive $K$. Let $t$ be first mass fraction, smaller first at binary gates and private first at unary ones. Zero total mass is trivial. Relative to (5) the pure terms cost at most
$U t^{j\beta}+V(1-t)^{j\beta}$. At AND
$$
 (U,V)=(y v(x)^\eta,x v(y)^\eta)/v(xy)^\eta,
$$
so $U^q+V^q\le1$ by (4). At unary nodes use
$$
 U=b^{1/q}((1-p)v(\alpha)^\eta+p v(\alpha+\delta)^\eta)/v(z)^\eta,\qquad
 V=\delta v(p)^\eta/v(z)^\eta .
$$
For $h=\delta^2v(p)/v(z)$, concavity gives $v(z)\ge\delta v(p)$ by mixing $p$ with $\alpha/(1-\delta)$ when $\delta<1$. Thus $h\le\delta$, $V\le h^{1-\eta}$ (use $V=\delta^{1-2\eta}h^\eta$ for $\delta>0$) and $V\le\delta^{1-\eta}$. Total variance and Jensen give $U\le b^{1/q}(1-h)^\eta$. Hence $U^q+V^q\le b(1-h)+h^b\le1$. Hölder proves $j=1$.

For $j\ge2$ the pure-term slack is at least $c(t+1-V)$ for an absolute $c>0$. For $t\le1/2,V\ge1/2$, Young gives
$Ut^{2\beta}\le2^{-\beta}(U^q/q+\beta t)\le2^{-\beta}(1-V+\beta t)$
and $V(1-t)^{2\beta}\le V-\beta t$. Else use compactness with exponent $2\beta$. The pure sum is at most $(t^2+(1-t)^2)^\beta<1$ inside, at $t=0$ in the remaining region $V\le1/2$, and at $t=1$ only unary is allowed with $U\le b^{1/q}<1$.

For each mixed term of orders $i,j-i>0$ remove indicators and use independence at AND. After normalization, including its binomial coefficient, its cost is at most
$$
 \binom ji^{1-D} t^\beta ((1-x)(1-y)/(1-xy))^\eta
 \le\binom ji^{1-D}(t+1-x).
$$
Here $\beta+\eta>1$ and $V\le x^{1-\eta}$. At a unary piece condition on $Y=e$ in the private term, bound $v(\alpha+e\delta)\le1-\delta$, and sum the child moments with their output indicators. The cost is at most
$\binom ji^{1-D} t^\beta(1-\delta)^\eta v(p)^\eta/v(z)^\eta$.
For $\delta\ge1/2$ this is $\le 2^\eta\binom ji^{1-D}(t+1-\delta)$. For smaller $\delta$ use a different bound as follows.
Retain the variance for each $e$ separately and bound the child's indicated moment by its full moment. Since $v(z)\ge\Pr[Y=e]v(\alpha+e\delta)$ and $v(p)\le\Pr[Y=e]$, their normalized variance product is at most one for each possible $e$. Also $1-V\ge1-2^{\eta-1}$. In every case the bound is at most $C\binom ji^{1-D}(t+1-V)$, using $1-u^{1-\eta}\ge(1-\eta)(1-u)$. The sum of the binomial powers is $\le j^{2-D}$. Choose $D$ large enough to absorb them into the slack. This closes induction on assembly size for all orders simultaneously. $\square$

## Loop 5 · All read bounds, and the cost of grouping

**Theorem 4.** On any binary read-$k$ De Morgan tree with $S\ge1$ literal occurrences, let $H=\lceil\log_{3/2}S\rceil$ and
$G(k,H)=\sum_{i=0}^{k-1}\binom Hi$ (out-of-range terms zero). For every integer $k\ge1$, (5) holds with
$$
 K=C^k G(k,H)^{1-\beta}\left(\sum_{\text{distinct }i} w_i^{1/\beta}\right)^\beta \tag{6}
$$
for absolute $C,D$. In particular the unit-weight maximum of $I$ has exponent $\beta$ for each fixed $k$ and even $k=o(\log S)$. For fixed $k$ an explicit pure upper exponent below $1/2$ is $(\beta+1/2)/2$ with constant depending on $k$. The more precise loss in (6) is $O_k((1+\log S)^{(k-1)(1-\beta)})$.

**Proof.** Split a piece with $s\ge2$ ordinary leaves (an existing hole counts zero) by descending toward a heavier child until the first subtree with at most $2s/3$ leaves. It has at least $s/3$. Cutting it leaves another hole. If two holes remain in the remainder isolate their least common ancestor as a bare gate with its two child pieces and the portion above. Empty identities may be dropped. At most four children with at most one positive hole each and at most $2s/3$ leaves result. Recurse down to single leaves. The cut hierarchy has depth at most $H$ and recomposes by the operations of Lemma 3. Keep the hierarchy even when leaves are conditioned to constants.

Induct on $k$ with any available hierarchy depth bound $H$, using Lemma 3 for $k=1$. Group singletons together. Group all other variables by depth $d$ of the first split placing occurrences in distinct children. Fix every variable outside one group. Its variables now belong to disjoint private sets of the parent pieces just before that split. In each such parent, of distinct-variable mass $M=\sum w_i^{1/\beta}$, every child with hole fixed is read at most $k-1$ on this group, with remaining depth at most $H-d-1$. Its coefficient in (5) is at most
$$
 B=C^{k-1}G(k-1,H-d-1)^{1-\beta}M^\beta .
$$
For a fixed parent hole, $W$ is pointwise bounded by the sum of child $W$'s for both hole settings, at most eight terms. For any flip changing the parent descend to a changing piece whose substituted inputs stayed unchanged. A bare connector cannot be the last change. Thus by the norm triangle inequality
$\|W\|_{4j}\le 8B ((4j)!)^{D/(4j)}=:R$.
No independence of children is used.

Let $u$ be the smaller parent output probability. The two equal directed first moments give $\mathbb E W\le2R u^{1-1/(4j)}$ by Hölder. Interpolate the first and $4j$-th moments, using exponents $3j/(4j-1)$ and $(j-1)/(4j-1)$ on the expectations. This gives $\mathbb E W^j\le2R^j u^{3/4}$. Since $u\le2v(\mathbb ET)$ and $(4j)!\le 4^{4j}(j!)^4$ by the multinomial theorem, (5) holds for the parent with coefficient at most $32\cdot4^D B$. This factorial estimate keeps $D$ unchanged for the next induction.

Lemma 3 on the independent parents therefore gives coefficient at most
$C^k G(k-1,H-d-1)^{1-\beta} M_d^\beta$ for the group of total mass $M_d$, enlarging $C$ once. Singletons give the same estimate with the $G$ factor one. Averaging the conditional moments bounds the corresponding group's contribution to $W$ in $L^j$, since $\mathbb E v(\mathbb E[f\mid\text{outside}])^\eta\le v(\mathbb Ef)^\eta$. Sum the norms and apply Hölder to the masses and factors. Pascal's identity gives
$1+\sum_{d=0}^{H-1}G(k-1,H-d-1)=G(k,H)$.
This proves (6). For $r=k-1\in[1,H]$, $G\le(eH/r)^r$ by evaluating $(1+r/H)^H$ and using $1+x\le e^x$. Thus $C^k G^{1-\beta}=S^{o(1)}$ for $k=o(\log S)$.

For the lower power iterate $(A\land B)\lor(C\land D)$ on disjoint copies with leaf probability $p=1/\varphi$. Since $1-p^2=p$, the bias persists and influence multiplies by $4p^2=4^\beta$. Use the largest power of four below or equal to $S$. XOR two such disjoint trees by $(A\land\neg B)\lor(\neg A\land B)$ for an exact read-two version with constant-factor overhead. $\square$

**Read-two barrier.** One may instead group variables by *any* antichains of separating nodes of this fixed cut hierarchy. In each group stop on its antichain, conditioning outside it. The same independent-parent proof charges $O(n_g^\beta)$ for $n_g$ variables in group $g$. In particular the pure power follows if these counts sorted decreasingly decay geometrically from $O(S)$.

This charge has sharp worst case even optimizing the antichains. Let $d=2^s$, use a perfect binary tree with leaves indexed by $(x,j)\in\{0,1\}^d\times[d]$ in binary order, and pair $(x,j)$ with $(x+e_j,j)$ as one variable. Use alternating AND and OR levels. Use the hierarchy halving the leaf intervals (a cut above a half leaves the other half with a hole, separating two holes by the connector rule as needed). At depth $i<d$ each separating node has $2^{d-i-1}$ pairs, those for $j=i+1$. In an antichain the sum of $2^{-i}$ is at most one by disjoint prefix intervals. Hence $n_g\le2^{d-1}$ and $\sum n_g=d2^{d-1}$. Therefore $\sum n_g^\beta\ge d(2^{d-1})^\beta$, attained by depth groups. This equals $\Theta(S^\beta(\log S)^{1-\beta})$. This is a lower bound on that summation rule only. Neither a logarithmic influence example nor a pure-power proof for all read-two trees follows.

## Loop 6 · TRY 79X.cwquad → 80F.b2flats · SPLIT PORT

**PORT through a point.** For $s$ quadratics inside an affine $n$-space translate the prescribed point to zero and subtract values there. Their polars $Q(x+y)+Q(x)+Q(y)+Q(0)$ are alternating bilinear by expansion. Given a common zero $j$-space take a complement to it in its common polar orthogonal, of dimension at least $n-(s+1)j$. If this exceeds $2s$, the product $\prod(1+Q)$ has degree less than that dimension. Its sum is even since every monomial misses a variable. Zero contributes one, so another zero extends the space by polarization. This proves (3) with $b=0$, and proves the general case after the affine substitutions. Prior linear checks of rank $r$ simply subtract $r$ from $n$. The old method first builds an isotropic space by extending while $n-sj>j$, then kills $s$ linear parts. It gives $\max(0,\lceil n/(s+1)\rceil-s)$, zero at $(100,10)$ versus eight here. OR on disjoint pairs shows the one-direction threshold $n>2s$ is exact through zero. With $s$ cubics that become quadratic upon killing $r$ common linear parts (e.g. sums of affine times quadratic terms), the same guarantee holds with $n-r$. For unrestricted cubics, vanishing third differences on a direction of dimension $t$ imply degree at most two on every coset by expansion, hence freezing of $s$ such outputs in dimension $\max(0,\lfloor(t-s)/(s+1)\rfloor)$ through every prescribed point.

**Stronger port for disjoint directions.** For fixed $d\ge2$ and $s\ge1$, put $R=N/s$. As $R\to\infty$, the worst-case maximum number of disjoint nonempty support directions through a prescribed point freezing $s$ polynomials of degree $\le d$ has order
$$
 \Theta_d((R\log R)^{1/d}). \tag{7}
$$
Here the directions have pairwise disjoint coordinate supports and their whole affine span must be constant for every output. The upper examples work even with free base. In particular the previously separated $\sqrt N$ and $\sqrt{N\log N}$ bounds match at the latter order for one quadratic. Disjointness preserves literal substitution in every De Morgan core.

**Proof.** With $j$ disjoint directions already chosen, a new vector $z$ on unused coordinates must satisfy
$$
 \Delta_z\prod_{i\in A}\Delta_{u_i} Q(x_0)=0,\qquad
 A\subseteq[j],\quad |A|<d ,
$$
where $\Delta_u Q(x)=Q(x+u)+Q(x)$ and the product means composition. These are exactly the new coefficients by subset expansion. They vanish at $z=0$ and have degree at most $d-|A|$. Separate $\ell=s\binom j{d-1}$ linear tests. The rest have total degree at most $D_j=s\sum_{i=0}^{d-2}(d-i)\binom ji$. On $m$ unused coordinates write $B(m,w)=\sum_{i=0}^{\min(w,m)}\binom mi$. The following suffices for a new support of size at most $2w$:
$$
 B(m,w)>2^{\ell+1} B(m,\lfloor D_j/2\rfloor). \tag{8}
$$
Indeed among weight-at-most-$w$ vectors one linear syndrome fiber has more than $2B(m,\lfloor D_j/2\rfloor)$ members. Evaluate the product of one plus each remaining test on every pairwise sum in this fiber. The matrix has diagonal one. Its rank is at most $2B(m,\lfloor D_j/2\rfloor)$ by expanding in the two sets of variables and grouping rows or columns by the monomial on a side of degree at most $\lfloor D_j/2\rfloor$. Hence it is not the identity. An off-diagonal one gives the desired nonzero sum.

For comparison, allowing overlapping directions, apply all these tests on a complement of the existing span. The same parity proof as for quadratics extends whenever
$N-j>\ell+D_j$.
This gives $\Omega_d(R^{1/(d-1)})$ dimensions through every point. The order is optimal since on each fixed $t$-flat constancy costs at least $s\binom td$ independent coefficients for uniform polynomials, versus at most $N(t+1)$ bits for arbitrary bases and translations. In particular cubic overlays admit extension while $N-j>s(3+2j+\binom j2)$.

To prove (7) take $t=\lfloor c_d(R\log R)^{1/d}\rfloor$ with $c_d>0$ sufficiently small and $w=\lfloor N/(4t)\rfloor$. Throughout $j<t$, $m\ge N/2$. Thus $\log B(m,w)\ge w\log(m/w)\ge (N/(8t))\log t$ for large $R$ by the binomial product. Meanwhile $\ell\le st^{d-1}$, and $\log B(m,\lfloor D_j/2\rfloor)=O_d(st^{d-2}\log R)$ using $B(m,r)\le(em/r)^r$ for positive $r\le m$ as above, increasing the cutoff to $\lceil C_d s t^{d-2}\rceil=o(N)$. The latter log is $o(st^{d-1})$. Since $\log t\sim(\log R)/d$, choosing $c_d^d<1/(32d)$ suffices. This proves the lower bound. For $s$ independent uniform polynomials, on each fixed flat the restrictions are uniform by extending affine coordinates. Constancy kills at least $\binom td$ coefficients per polynomial. There are at most $2^N(t+1)^N$ ordered disjoint choices including base, by assigning each coordinate to a direction or none. Thus $s\binom td>N(1+\log(t+1))$ gives the upper bound by a union bound for a sufficiently large constant multiple of the scale in (7). $\square$

**STOP for a direct substitution in the shell argument.** A dense affine basis can turn one literal into parity of all direction bits. For example take columns $e_1,e_1+e_2,\ldots,e_1+e_N$ and output the first coordinate. Thus preserving leaf counts needs extra work. Also the quadratic argument cannot simply count cubic outputs as quadratics. For one uniform cubic, the probability of any degree-two $t$-flat is at most $2^{Nt-\binom t3}$ by counting direction bases and using translation invariance of the top coefficients. Take $t=\lceil3\sqrt N\rceil$. Even degree-one tags depending on the address can encode the entire payload jointly, as $P_{c(X)}$ for an onto $c$ demonstrates.

**Shell application (conditional for addressing).** Here is a gain from (6) that needs no simultaneous flat. Suppose pieces $F_v(X,P;y)$, $1\le v\le Q$, $y\in\{0,1\}^2$, are arbitrary functions of $X,y$, a common tag of at most $2^b$ values on $P\in\mathbb F_2^N$, and Boolean cores depending on $X,P,y$. Charge the full joint tag, allowing arbitrary common cubic overlays. For fixed $v,X,y$ suppose the cores have summed uniform total flip probability $\le B$ (sum over cores and coordinates). If for every distinct $P,P'$
$$
 \sum_{v,y}\Pr_X[F_v(X,P;y)\ne F_v(X,P';y)]\ge1/6 ,
$$
then for any integer $1\le r\le N$ with $\binom Nr>2^{b+1}$ one has $Q>N/(96Br)$ when $B>0$ and impossibility when $B=0$. Indeed sum the core disagreement probabilities to form a pseudometric. From a random uniform center flip $r$ uniformly distinct bits in order. Each step starts uniform conditional on the ordered mask, so mean distance is at most $4QrB/N$. If this is $\le1/24$, some center has at least half its shell at distance $<1/12$. Two of those neighbors share a tag and have mutual distance $<1/6$, impossible.

For clarity let $N=2^l$ and assume an exact tree for $P_{c(X)}$ with all address fibers of positive probability admits, at the scale below, a cut into such pieces used once with at most two holes,
$$
 Q\le\max(1,C_0 L_f l^2/(NS)),\quad S=N2^{-h},\quad Q_0=c_0 2^{2h}/l^{42}
$$
for fixed positive constants. In the branch $Q\le Q_0$ require the tag and core budgets and mixing
$\Pr(E_v\mid c(X)=i)\le3\Pr(E_v)+1/(2Q_0)$
for all pairs and $i$, where $E_v$ means disagreement for some hole settings at the same $X$. On a fiber of a differing bit a deepest changing piece has unchanged hole inputs, so the events cover the fiber. Summing proves the $1/6$ condition.

Put $T=N/(96Br)\ge4c_0 l^2$ and $h=\min(l-1,\lfloor\log(l^{21}\sqrt{T/c_0})\rfloor)$. Then $h\ge\lceil22\log l\rceil$ for large $l$ and $Q\le Q_0\le T$ is excluded. Since $Q_0\gg1$, the cut bound yields
$$
 L_f=\Omega\left(\min\{N^3/l^{44},\,N^2\sqrt{N/(Br)}/l^{23}\}\right).
$$
For constantly many read-$k$ cores per piece of size $O(N)$, (6) gives $B=O_k(N^\beta l^{(k-1)(1-\beta)})$ for fixed $k$, since uniform total flip probability equals $4I$. With $O(l)$ common bits use sufficiently large constant $r$ to obtain
$$
 \Omega_k(N^{(5-\beta)/2}/l^{23+(k-1)(1-\beta)/2}).
$$
The power exceeds the earlier $9/4$ for unrestricted De Morgan cores of linear size. The improvement uses the read bound. No claim that arbitrary $B_2$ cuts have these properties is used.

### Finite replay

The accompanying probe checks the thinning potential, both multiscale witnesses, subfunction counts, weighted influence and moment identities, hierarchy charges, and freezing on small instances. For four bits, modulo constants, the counts by largest disjoint dimension $0,\ldots,4$ through zero are $(0,188,730,105,1)$ at degree at most two and $(0,2443,12890,1050,1)$ at degree at most three. Enumerate every nonconstant-monomial coefficient vector and append nonempty disjoint masks in increasing order whenever all new span points have value zero. Translation permutes the classes modulo constants. The universal claims above rely on the proofs.
