# Seam 84F · Multiplicity, cubic images and restricted communication

Logs binary except ln. Size counts variable leaves with repetitions. $B_2$ permits any binary Boolean table. Bit polynomials are squarefree over $\mathbb F_2$, uniquely by evaluation on subsets.

## 1 · All read bounds, one power of size

Let $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $p=1/\beta$, $q=1/(1-\beta)$, $\eta=\varphi/\sqrt5$, $v(x)=x(1-x)$, $F=v^\eta$. Thus $2/7<\beta<1/2$, $5/7<\eta<3/4$, $1<q<2$, $a=q\eta>1$ by $\varphi^7<32$ and direct algebra. Use independent input bits of arbitrary means $p_i$ and write
$$ d_i(f)=v(p_i)\Pr_{-i}[f(0)\ne f(1)],\qquad I^{\mathbb P}=\sum_i d_i $$
where the arguments fix bit $i$. Use AND, OR and literals of either sign. Keep syntactic multiplicities $m_i$ even in dead branches. Ignore absent variables.

**Theorem.** For every integer $k\ge1$ and every such tree with $m_i\le k$,
$$ \sum_i r_k^{m_i-1}d_i^q\le F(Ef)^q,\qquad r_k=c k^{-240} \tag{1} $$
for one absolute $0<c<1$. In particular
$$ \sum w_i d_i\le F(Ef)
 \left(\sum w_i^p r_k^{-(m_i-1)p/q}\right)^{1/p}
 \le F(Ef)r_k^{-(k-1)/q}\|w\|_p $$
for nonnegative weights by Hölder. Thus $I^{\mathbb P}=O_k(S^\beta)$ for size $S$, and $S^{\beta+o(1)}$ as an upper bound if $k\log(2k)=o(\log S)$. At $k\asymp\log S$ the prefactor is superpolynomial, consistent with a lower bound $S^\beta k^{1-2\beta}$. The size exponent is sharp. On $2^h$ independent bits of mean $1/\varphi$, complete binary NAND levels preserve the mean and multiply summed influence by $2/\varphi=2^\beta$ per level by independence. Negations push to leaves.

### A moment estimate uniform in the discounts

Fix $k$ and for now any $1=\rho_1\ge\cdots\ge\rho_k>0$. Let $K=K_n$ be the larger of one and the supremum for size at most $n$ of the norm $(\sum\rho_{m_i}d_i^q)^{1/q}$ divided by $F(Ef)$ at nondeterministic outputs. It is finite since $d_i\le\min(Ef,1-Ef)$ by charging either end of a changing edge. Deterministic outputs have zero charges. In $K_n,B$ count also constant leaves, of mass zero. For an independent copy $X'$ set
$$ W_f=\sum_i c_i\Pr[X_i'\ne X_i\mid X]\,[f(X)\ne f(X+e_i)],
 \qquad 0\le c_i\le\rho_{m_i}^{1/q}w_i,\quad M=\sum m_iw_i^p . $$
Conditioning off $i$ gives $E(W_f[f=e])=\sum c_i d_i$ for either bit $e$. Hence $EW_f\le2KM^\beta$. In every fragment obtained by plugging constants the coefficient constraints only relax.

For nonnegative functions $Y_l$ of independent bits, with each bit used in at most $k$ functions, put $\mu=\sum EY_l$. Then
$$ \|\sum Y_l\|_8\le 2e\mu+16k(\sum E Y_l^8)^{1/8}. \tag{2} $$
Indeed $E\prod g_l\le\prod(Eg_l^k)^{1/k}$ for nonnegative functions on these supports by integrating one bit at a time with Hölder, filling unused places with ones. Successive conditional $k$-norms compose. At level $t\ge e\mu>0$ truncate each summand to $Z_l=\min(Y_l,L)$, $L=t/(16k)$. Convexity on $[0,1]$ gives
$$ E\exp(\lambda\sum Z_l/(kL))
 \le \exp((e^\lambda-1)\mu/(kL)). $$
With $\lambda=\ln(t/\mu)$, the chance of reaching $t$ is at most $(e\mu/t)^{16}$ for the truncated sum. Add $\sum\Pr(Y_l>L)$, integrate against $8t^7$ (use one below $e\mu$ for the first tail) and take roots. Zero mean is immediate.

Let $B$ be the larger of one and the supremum of $\|W_f\|_8/(KM^\beta)$ in the same size range, ignoring zero mass. This is finite by the pointwise bound $\sum c_i\le n^{1-\beta}M^\beta$. Normalize $M=1$ and put $m=(4096k)^7$. Mark vertices bottom up when accumulated occurrence mass reaches $1/m$, resetting at each mark. Include the root and close under least common ancestors. At most $m$ marks were paid for and at most $2m+2$ vertices are included since extra branching vertices have at least two compressed children.

Isolate the included vertices. At most $6m$ components remain by counting outgoing edges, each of mass $M_l<1/m$ by the marking rule at its top. Each has at most one hole below it, since two holes would have an included common ancestor inside. Sum the two fragment sensitivities $W$ for the two constant hole settings to form $Y_l$ (one term without a hole). These sums plus included leaf charges dominate $W_f$ pointwise. For each changing bit descend through changed children. At a changing component follow the hole if it changes, else the component changes with the actual constant setting. This finds a charge even for simultaneous changes at many leaves. Included leaves cost at most $(2m+2)^{1-\beta}$ by Hölder.

Each bit enters at most $k$ different $Y_l$. We have $EY_l\le4KM_l^\beta$, $\|Y_l\|_8\le2BK M_l^\beta$. Since $\sum M_l\le1$, (2) gives
$$ B\le 128m^{1-\beta}+32k m^{1/8-\beta} B,\qquad
 B\le B_*=256(4096k)^5 $$
using $\beta-1/8>1/7$.

Alternatively at order $r=4k$, $B$ defined analogously, terms on $\le k$ indices in the expansion cost $O_k(m^{k-r\beta})(BK)^r$ by Hölder, absorbable for large $m$. For larger supports use $\alpha_l=h_l/r+1/(kr)$ for multiplicities $h_l$. Any $k$ sum to at most one, so bitwise Hölder with exponents $1/\alpha_l$ bounds the term by $\prod\|Y_l\|_{h_l/\alpha_l}^{h_l}$. All orders lie in $[1,r)$, saving a positive power of $B$ by interpolation with first norms.

For $u=\min(Ef,1-Ef)$ use the directed identity on the rarer event and Hölder. Taking maximal coefficients and the supremum over $\|w\|_p\le1$ (so $M\le k$) bounds the discounted norm by $K B_* k^\beta u^{7/8}$. Thus for
$$ 0<u<\epsilon=(8k B_*)^{-8} $$
it is at most $KF(Ef)/2$, since $F(Ef)\ge u^\eta/2$ and $7/8-\eta>1/8$. Crucially $\epsilon$ precedes the choice of discounts.

## 2 · Stability with polynomial dependence on the cutoff

For $0<t=xy<1$ write $u=(1-x)/(1-t), w=(1-y)/(1-t)$ and $P=(yF(x),xF(y))/F(t)$. Put $b=q(1-\eta)$ and $s=a-b=\varphi b$. Since $1-w=yu,1-u=xw$,
$$ \|P\|_q^q=H(u,w)=u^s(1-w)^b+w^s(1-u)^b\le1. \tag{3} $$
Use the displayed summands as the powers of $P$ on the whole square. The boundary gives equality only at $(1,0),(0,1)$. Multiplying the interior stationary equations gives odds product $\varphi^2$. Parametrize the odds by $\varphi e^l,\varphi e^{-l}$ with $l\ge0$ by symmetry. The ratios of positive to negative terms in the partials are reciprocal along this curve. Since $u$ increases and $w$ decreases, the derivative has the sign of the first log ratio
$$ (2s-1)l-(s-b)\ln((1+\varphi e^l)/(1+\varphi e^{-l})). $$
Dividing by $l>0$ gives a strictly increasing function since the logarithm starts at zero and its derivative $u+w$ decreases with derivative $(u-w)(1-u-w)<0$. Thus no positive $l$ yields a local maximum. At zero $u=w=\theta=1/\varphi$ and $H=2\varphi^{-q}=1$.

At this center the Hessian has negative off-diagonal entry and larger eigenvalue
$$ ((s/u+b/(1-u))^2-s/u^2-b/(1-u)^2)/2
 =b\varphi^4(4b-\varphi)/2<0 $$
by $\varphi^{16}>2048$ and $b<16/(11(\varphi+2))<\varphi/4$. Thus $1-H$ locally controls squared distance to the center. At $(1,0)$ put $h=1-u+w$. The first term is $1-s(1-u)-bw+O(h^2)$ and the second $O(h^a)$, so the deficit controls $h$ linearly. The other corner is symmetric. Constants in (4) are absolute.

**Lemma.** For any jointly distributed $x,y\in[0,1]$, $z=E(xy)\in[\epsilon,1-\epsilon]$, $0<\epsilon\le1/4$, $0\le A\le F(x)$ and $0\le D\le F(y)$, put $T=(yA,xD)$ and $\Delta=F(z)^q-\|ET\|_q^q$. Then $\Delta\ge0$ and
$$ F(Ex)^q-(EA)^q+F(Ey)^q-(ED)^q\le C\epsilon^{-5}\Delta . \tag{4} $$

Take a fixed nonnegative unit $\ell_p$ functional $\lambda$ norming $ET$ (any if zero). The expected sum of the nonnegative deficits
$$ F(z)+F'(z)(t-z)-F(t),\qquad F(t)-\lambda\cdot T $$
equals $F(z)-\|ET\|_q\le\Delta/F(z)^{q-1}=O(\Delta/\epsilon)$ by concavity, (3) and $T=0$ at deterministic products. The first controls $(t-z)^2$ since $-F''\ge2\eta v^{\eta-1}$. Discard $t$ outside $[\epsilon/2,1-\epsilon/2]$ at cost $O(\Delta/\epsilon^3)$ in probability. On the retained set $R$, $Q=T/F(t)\le P$ coordinatewise and
$$ E[1_R(1-\lambda\cdot Q)]=O(\Delta/\epsilon^2). $$
The integrand without the indicator dominates $(1-H)/q$ and each $(P_i^q-Q_i^q)/q$ by the power inequality. Since $x,y\ge\epsilon/2$, this gives
$$ E[1_R(F(x)^q-A^q+F(y)^q-D^q)]=O(\Delta/\epsilon^4). $$

Fix small absolute neighborhoods of the three equality points, paired with disjoint neighborhoods of their unique nonnegative norming functionals (axes and diagonal). Off the union of these paired products $1-\lambda\cdot P$ has an absolute positive minimum by compactness. Hence except at probability $O(\Delta/\epsilon^3)$ only one neighborhood is needed, since $\lambda$ is fixed. If none is selected the claim follows by boundedness.

In the center case $x=(1-u)/w,y=(1-w)/u$ stay in a fixed interior interval on the good set, with expected squared deviations from $\theta$ including discarded points $O(\Delta/\epsilon^3)$. The power deficits thus give $E(F(x)-A)+E(F(y)-D)=O(\Delta/\epsilon^4)$ by dividing by $F(x)^{q-1},F(y)^{q-1}$ on the good set. Tangents at $\theta$ bound the Jensen gaps by the squared deviations up to constants (bounded error away from the neighborhood). This proves (4) by bounded derivative of the outer power.

Near $(1,0)$ we get $E(1-y)=O(\Delta/\epsilon^3)$ since $1-y=w(1-t)$. Thus $F(Ey)^q\le(1-Ey)^a\le1-Ey$. Also $E(x-z)^2=O(\Delta/\epsilon^3)$ since $|x-t|\le1-y$. On the good set $x\ge\epsilon/2$ and $1-x=u(1-t)\ge\epsilon/4$, so $E(F(x)-A)=O(\Delta/\epsilon^5)$ including discarded points. Use the tangent at $z$ for the Jensen gap, with second derivative bounded by $O(\epsilon^{-2})$ on the good segments and tangent error $O(\epsilon^{-1})$ elsewhere. This proves (4), with interchanged roles at the last corner.

## 3 · An induction at every split

Use $\rho_m=r_k^{m-1}$ with $r_k=\epsilon^5/(4\max(1,C))$, exactly the form in (1). Plugging a hole never increases leaf count. $K_1=1$ by $v\le F$.

At AND with children $G,J$ condition on all shared bits $Z$. Write $x=E(G\mid Z),y=E(J\mid Z)$, so $z=E(xy)$ by conditional independence. OR follows by complementing inputs and output. For each unshared group fix a nonnegative unit $\ell_p$ functional norming its **parent** vector $(\rho_{m_i}^{1/q} d_i)$. Evaluate it on the corresponding conditional discounted child vector divided by $K_{n-1}$ to obtain $A,D$ (zero for empty groups). Unshared multiplicities never change since fixing $Z$ needs no pruning. Thus $A\le F(x),D\le F(y)$.

For an unshared bit of $G$, independence gives $d_i(GJ)=E[y\,d_i(G\mid Z)]$, irrespective of repetitions. Also $d_i(G)=E d_i(G\mid Z)$. Consequently the normalized unshared parent power equals $\|ET\|_q^q$ exactly, and the two normalized unconditioned child norms on unshared bits are at least $EA,ED$. Averaging conditional norms instead could reverse the needed comparison.

For shared bits put $a_i=m_i(G), b_i=m_i(J)$. Subtract the unshared powers from the two unconditioned child bounds. At interior outputs (4) gives
$$ \sum_{i\in Z}(\rho_{a_i}d_i(G)^q+\rho_{b_i}d_i(J)^q)
 \le K_{n-1}^q C\epsilon^{-5}\Delta . $$
A changing flip changes at least one child even with both signs repeated, hence $d_i(GJ)\le d_i(G)+d_i(J)$. Since both multiplicities are positive, $\rho_{a_i+b_i}\le r_k\min(\rho_{a_i},\rho_{b_i})$. The parent shared power therefore costs at most $K_{n-1}^q\Delta$ by $2^{q-1}r_k C\epsilon^{-5}\le1$. Adding proves the interior bound. The rare estimate now gives $K_n\le\max(K_{n-1},K_n/2)$, proving (1) for all sizes. The eighth moment bound survives with these same discounts.

## 4 · Cubic images also fail

**Theorem (existence).** For large $N$ put $l=\lceil\log N\rceil$, $J=\lfloor(\log l)/6\rfloor$, $R=\lceil(l+1)/J\rceil$. Some XOR of products of $d=32l$ parities has size $N2^{O(R)}$ and satisfies
$$ \deg(f\circ P)\ge d\quad\text{whenever}\quad
 \deg P\le3,\quad \log|\operatorname{im}P|\ge2^{C R} $$
for an absolute $C$, with arbitrarily many parameter bits. Thus even for size $N^{1+o(1)}$ a constant cubic image of log size $N^\alpha$ need not exist for any fixed $\alpha>0$. This concerns existence within that class, leaving arbitrary cubic zero sets open.

### Two elementary tools

If $A$ has density $\delta\ge2^{-h}$ in a binary vector space, $h\ge1$ integral, a subspace of codimension at most $8h$ consists of sums of $2h+4$ members of $A$. Indeed take a maximal independent set of characters with absolute mean on $A$ above $1/2$. On a uniform point of $A$ each selected bit has entropy at most $h_2(1/4)<7/8$ where $h_2$ is binary entropy. Complete them to independent coordinates. Subadditivity of entropy (chain rule and concavity) bounds the selected count by $8h$ since total entropy is at least dimension minus $h$. On the common kernel of those characters, Fourier inversion of the sum distribution gives positive mass. The trivial character contributes one in units of uniform mass, large characters contribute nonnegatively and the rest cost at most $2^{-2h-2}/\delta$ by the square sum. Both inversion and the square sum follow by summing binary signs over all linear functionals, zero on each nonzero vector.

If scalar combinations of a map have disjoint leading monomials of degree $j$ in graded lex order, $r$ such monomials, every fiber has density at most $(1-2^{-j})^r$. On that fiber each is a combination of smaller terms by the specified scalar value. Multiplying by any disjoint monomial preserves the leading comparison after squarefree reduction (overlap drops degree). Thus the monomials containing none of the leading sets span all functions on the fiber by descending reduction. Count them and use point indicators. With $r=16m$, $j\le3$, this density is below $2^{-2m}$. A uniform affine map from $m$ bits now gives an injective restriction with positive probability since any two distinct arguments give independent uniform points and a union bound applies.

### Extracting an injective domain at polynomial cost

For degree at most $j$ the $j$-fold additive difference is a constant vector, symmetric alternating multilinear in its directions, by expansion (only bijections assigning all slots to a degree-$j$ monomial contribute). Its values on distinct basis directions are the top coefficients. Denote the single difference by $D_x$. All subspaces and ranks below are binary.

First, for degree two, log image larger than $10m^2+2m$ suffices. With polar $B$, if some $m$-space has $\operatorname{rank}B(x,\cdot)\ge2m$ on every nonzero direction, a random translate works by the pair collision bound $2^{-2m}$ from the affine difference. Otherwise the low directions span a space of codimension below $m$ even inside any current subspace (take a complement, using ranks on the full domain). Select $m$ pairs of low directions with independent polar values, imposing kernels of both maps on later choices, costing at most $4m$ dimensions per pair. On failure the polar on the current low span takes values in the previous output span. Restrict to a coset retaining at least the image size divided by the number of cosets and project modulo the previous values. This leaves an affine map of rank at least $m$. On success take one direction per pair as variable and translate by a combination of the partners with coefficients $c_i$. The map is affine there by cross vanishing. Project the independent pair values to unit columns. Column $i$ is fixed plus $c_i e_i$, so the determinant has full coefficient one in $c$ and is nonzero somewhere.

For degree three write $T$ for the third difference. We show that log image exceeding a polynomial in $m$ suffices. Call $x$ good when $\Pr_z[D_xP(z)=0]>2^{-2m}$ under uniform $z$. If some $m$-space avoids nonzero good points use a random translate as before. Otherwise good points have density at least $2^{-m}$ by averaging the number of nonzero hits on a random $m$-space (domain dimension is at least $m$).

For good $x$, two independent evaluations of $D_xP$ agree with probability above $2^{-4m}$. Writing the arguments $z,z+y$, the difference is affine in $z$ with linear part $T(x,y,\cdot)$. Hence a fraction at least $2^{-4m-1}$ of $y$ have rank at most $4m+1$. The short-sum lemma gives a subspace of codimension $\le8(4m+1)$ where all those ranks are at most $(8m+6)(4m+1)$ by subadditivity. Apply the lemma also to the good $x$'s. On a space $U$ of codimension at most $8m$, every $x$ has a space $V_x$ of codimension at most
$D=(2m+4)8(4m+1)$ on which $\operatorname{rank}T(x,y,\cdot)\le D'=(2m+4)(8m+6)(4m+1)$, by intersecting the spaces for its summands.

Put $r=16m$, $a=4(10m^2+2m+1)$, $L=8m+aD+a^2D'+a$. If **any** pair $x,y$ has $\operatorname{rank}M>L$ for $M=T(x,y,\cdot)$, choose $a$ directions in $U$ with independent $M$-images. After choosing $v$, impose $V_v$ on future directions, and after each pair $v,w$ impose $\ker T(v,w,\cdot)$ on future directions. The latter costs at most $D'$ since $w\in V_v$. The total codimension is at most $L-a$, so the choices exist. On their span all third differences vanish. The four restrictions translated by $0,x,y,x+y$ are therefore quadratic, and their sum is affine with rank $a$. Since image size of the sum is at most the product of image sizes, one quadratic has log image at least $a/4$, as required.

Otherwise every pair has rank at most $L$. For fixed $x$, the alternating bilinear map $B=T(x,\cdot,\cdot)$ on any current space has image span of dimension at most $L$ after passing to additional codimension at most $2L^2$. Indeed greedily select pairs with independent values, imposing kernels of both directions for later pairs. More than $L$ pairs are impossible since the sum of the first directions paired against the individual second directions gives all independent values. At termination all values on the remaining space lie in their span.

Choose up to $r$ successive triples in nested spaces, initially the whole domain, maintaining an output space $W$ initially zero. Require the new triple value outside $W$, then add it to $W$. For each of its three directions apply the preceding bilinear reduction on the current space, adding the resulting image span to $W$. Also impose on future directions the three kernels for pairs within this triple. Each step costs at most $6L^2+3L$ dimensions and adds at most $1+3L$ output dimensions. If stuck, on a largest-image coset of the current space, modulo $W$, the map is quadratic. Thus initial log image above
$$ r(6L^2+6L+1)+10m^2+2m $$
suffices. On success use all $3r$ directions as formal parameters. For each triple take a functional killing the preceding $W$ and detecting its value. Every cubic meeting an earlier triple vanishes under this functional by the reductions at its earliest triple (two directions from the same earliest triple and one later give zero; one from it and two later land in the recorded output span). Ordered by triples, the leading cubic is exactly this triple. Apply the fiber lemma.

### Compression on the extracted domain

Set $b=64d$, $H=b^3+2$, $m_0=b$, $m_{i+1}=10^5 H^2(m_i+1)^2$, $m=m_{3J}$ and $D_0=2^{R+10} H m^3$. Then $\log m=O(2^{3J}\log l)=o(R)$, so the preceding injection applies. Starting on that $m$-space, seek a linear substitution by $b$ parameters for which at degree $j\in\{1,2,3\}$, the current maximum degree before substitution, at most $2s$ coordinate rows of top coefficients are nonzero and every nonzero functional on the $\binom bj$ positions hits at least $s/D_0$ rows, for some dyadic $1\le s\le N$.

At dimension $m_{i+1}$ let $s\le n<2s$ for the number $n$ of nonzero top rows before substitution. Sample $b$ independent uniform directions. If no substitution works some nonempty sum of new coefficient vectors is light (weight below $s/D_0$) with probability at least $2^{-H}$. Fix all draws except those of one participating $j$-set preserving this lower bound. On an independent two-choice grid in each remaining slot all $2^j$ evaluations are light with probability at least $2^{-2^j H}$. Indeed duplicate one argument at a time, squaring the lower bound by conditional Jensen on the product of indicators. Adding the evaluations cancels every term missing a slot and gives the top alternating form $T_j$ on the uniform independent differences. Thus
$$ \Pr[|T_j(x_1,\ldots,x_j)|\le8s/D_0]\ge2^{-8H} . $$

For cubics a fraction at least $2^{-8H-1}$ of $x$ have conditional probability at least $2^{-8H-1}$. For each such $x$ a fraction at least $2^{-8H-2}$ of $y$ have last-slot success density at least $2^{-8H-2}$. For such a pair, the span of good last arguments has codimension at most $8H+2$, and on it the joint coordinate support is at most $8ms/D_0$ by a basis of good arguments. Apply the short-sum lemma to the good second arguments for each good $x$. This supplies $V_x$ of codimension at most $8(8H+2)$ such that for every $y\in V_x$ there is a last-slot subspace of codimension at most $(16H+8)(8H+2)$ with joint support at most $(16H+8)8ms/D_0$, by intersection and multilinearity.

Choose $m_i$ independent directions successively, each a difference of two good first arguments. Impose both their $V_x$'s on later choices. After each ordered-in-time pair impose both last-slot spaces for the first direction's two summands and the actual second direction on all later choices. Before any choice the codimension is at most
$$ 16(8H+2)m_i+2(16H+8)(8H+2)m_i^2 . $$
Some coset of the constraints has more than $2^{m_i}$ good first arguments by density and the recurrence, so their differences escape the preceding span. On the chosen space the joint support of all cubic values is bounded by $2m_i^2(16H+8)8ms/D_0<2^{-R}n$, using alternation and the joint support per pair.

For quadratics use good first arguments of density at least $2^{-8H-1}$ with last-slot success density as large. Their last-slot spans cost at most $8H+1$ each and have support at most $8ms/D_0$. Choose differences as above imposing both spans after each choice, costing at most $2m_i(8H+1)$ and leaving joint support at most $16m_i ms/D_0$. For degree one take any $m_i$-space in the good span of codimension at most $8H$ and support at most $8ms/D_0$. Both bounds are below $2^{-R}n$. Thus each failure uses one dimension step, preserving injection. At most $J$ failures per degree are possible since $N2^{-RJ}<1$ and a constant map cannot remain injective.

### Simultaneous escape

Use the algebra where subset monomials multiply by disjoint union and give zero on overlap. This computes degree $jd$ of a product of $d$ polynomials of degree at most $j$ from their top forms. Positive homogeneous forms square to zero by characteristic two. With independent uniform degree-$j$ forms, a nonzero prefix of degree $h$ dies at the next step with probability at most $2^{-\binom{b-h}j}$. Multiplication by the prefix has rank at least that binomial since multiplying its lex leading set by disjoint $j$-sets gives distinct leading terms.

For a space of degree-$jd$ forms of dimension at most $N^2$ intersect it successively with kernels of multiplication by the random factors. At each step some coordinate monomial of degree $j$ has multiplication rank at least $3/4$ of the current dimension. Indeed a uniform $j$-set avoids each leading set of an echelon basis with probability at least $1-j^2d/b\ge3/4$. Use distinct leading terms again. The ranks for a uniform form and its translate by this monomial sum to at least that rank. Thus expected remaining dimension contracts by $5/8$. A nonzero product lying in the original space survives every kernel, with probability at most $N^2(5/8)^d$. Including prefix deaths, escape has probability above $3/4$ for large $N$.

At each dyadic scale $s$ sample each parity by drawing $\lceil8H D_0 N/s\rceil$ coordinates independently with replacement and including each independently with probability a half. For an eligible top array the sampled rows span except with probability $\le2^H e^{-8H}$ by testing functionals. Given spanning, the parity has uniform top form. Therefore each product escapes any fixed space as above with probability at least a half. Take $256sH$ independent products per scale and XOR with independent fair inclusion bits. Until rank reaches $r'=16sH<N^2$ each draw increases rank with probability at least a half. Continue with artificial successes thereafter. Markov on two to minus the success count bounds failure by $2^{r'}(3/4)^{256sH}$. Given rank, cancellation with all other scales fixed costs at most $2^{-r'}$. For each $j,s$ at most $(2s+1)(N2^H)^{2s}$ arrays need testing by listing active rows. The sum of both failure probabilities over these choices is below one for large $N$. Size is $O(N(l+1)dH^2D_0)=N2^{O(R)}$. Affine substitution cannot increase degree, completing the proof.

## 5 · Interactive limits and topology

In the KW game on one-inputs versus zero-inputs find a differing coordinate. For any real matrix $A$ on this rectangle put $A_i=A[x_i\ne y_i]$ entrywise. A deterministic interactive protocol with $L$ leaves satisfies
$$ \|A\|^2\le L\max_i\|A_i\|^2 $$
in spectral norm. At each message concatenate child rectangles vertically or horizontally, adding squared norm bounds by Cauchy or transposition. Each leaf is a submatrix of its mask. Yet this ratio never exceeds $N^2$. Split by first differing index. Each piece is a direct sum over equal prefixes of submatrices of $A_i$, then use triangle inequality. Parity attains the ceiling with cube adjacency across the cut (degree $N$, masks perfect matchings). This limits this signed matrix method even with unlimited rounds.

Essential binary gates are AND or XOR up to signs by inspection. A tree gives at most $\sum_{\rm leaves}2^{a}$ protocol leaves where $a$ counts XOR ancestors. Track the two distinct outputs publicly. At AND the zero side selects a zero child, dually at OR. At XOR Alice sends her left value and Bob selects left if it differs, right otherwise. Both child values at the selected position are inferred. Hence $S\,\mathrm{avg}_{\rm leaves}2^a\ge N^2$ for parity, so bounded average $2^a$ forces quadratic size. Unrestricted XOR computes parity linearly.

For a superquadratic example split $2n$ bits into two sides. Count on each path only nonlinear gates with two children each touching both sides. If the maximum is $h$, binary matrix rank of the output is at most $(4S)^{2^h}$ after simplification. A local subtree has rank at most one. At a gate with a local child the other matrix undergoes row or column scaling plus a local term. Affine gates add ranks plus one. More precisely induct on rank plus one, bounded by $(4S)^{2^h}$, using subadditivity for affine gates and bounding rank plus one at a nonlinear double merge by twice the product of child bounds (expand $a+bX+cY+dXY$, multiply rank-one summands). The factor two fits by $4S_1S_2\le S^2$. Equality has identity matrix, so $S\ge2^{n/2^h}/4$, superquadratic even for $2^h\le n/(3\log n)$. XOR of point rectangles ensures universality.

## 6 · TRY 83W.fixedslope to 84F.b2unate · SPLIT PORT

Use a fair $u=2^t$ bit table addressed by parities of $t$ independent fair blocks of $b=\lceil u/t\rceil$ bits. XOR terms of at most $k$ ($1\le k\le t/8$) parity or unate occurrences joined by arbitrary binary gates. Unate means monotone after individual input flips. Charge $W$ distinct dependencies summed per occurrence. Fix $\gamma>0$ and assume for each unate occurrence, live-index choice, and nonlive address assignment, at most $2^{Ct^2}$ live truth tables occur as data vary. Absolute joint-uniform sign correlation $\ge\gamma$ requires
$$ W=\Omega_{C,\gamma}(u^{5/2}/(\sqrt k\,t^3)). $$
With at most $2^{Ct}$ such tables, the denominator uses $t^2$. Real thresholds qualify since fixed slopes give at most $u+1$ cuts.

Leave one random live index per block, fixing others fairly. Conditional on data, an oriented unate test of block support $f$ survives with probability $O(\sqrt f/b)$. Survival equals expected high minus low endpoint value. Forced laws on support have densities $\prod_j(1\pm S_j/b)$ with $S_j$ oriented fair sign sums over its $f_j$ positions in block $j$, by mixing the chosen index. Variance is $\prod(1+f_j/b^2)-1=O(f/b^2)$, so apply Cauchy.

Call a term heavy when surviving unates together touch more than $h=\lfloor t/8\rfloor$ live positions. For total unate support $F<cu$ in a term, this costs probability at most $(F/b)^{h+1}/(h+1)!\le(8ec)^{h+1}\le u^{-4}$ for small $c$, by summing block hit products. Otherwise expected survivors are $O(\sqrt{kF}/b)=O(\sqrt k\,tF/u^{3/2})$. Thus expected total surviving unates in heavy terms is $O(\sqrt k\,tW/u^{3/2})$ after dropping constants.

Fix the restriction except data. Light terms together cost $o(u)$ bits as one polynomial of degree $\le h+k$ by treating parities as affine, since $\sum_{i\le t/4}\binom ti\le(4/3)^t3^{t/4}$. Assume $W\le u^3$ or done. Each heavy term costs its name and constant settings and parity shifts in $O(t+k)$ bits plus $O_C(t^2)$ per surviving unate ($O_C(t)$ under fixed cuts), including positions. The target is a uniform string by address permutation. Against each string absolute correlation above fixed $\delta>0$ costs probability $\le2e^{-u\delta^2/2}$ by exponential Markov on independent signs and $\cosh x\le e^{x^2/2}$. Union over descriptions shorter than $c_\delta u$ makes this negligible. Taking $\delta$ half the required correlation forces expected length $\Omega_\delta(u)$ by averaging, proving both claims.

The cut hypothesis is extra. OR over $i<j$ of $y_{ij}x_ix_j$ on $t$ designated live bits realizes $2^{\binom t2}$ tables by testing pairs. All restrictions to any $t$ bits still cost $O(t^2)$ bits by listing each pair's constant or data label (live data labels require only $O(t\log t)$ bits total) and address settings or labels. The full log saving for general unates and unrestricted explicit superquadratic $B_2$ bounds remain open.

**Finite replay.** The probe tests 1,936 joins with trial $r=1/4$ using $q>10/7,\eta<3/4$, plus fragment, cubic, KW and restriction identities. It does not determine the universal discount.
