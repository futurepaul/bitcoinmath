# Seam 83F · Shared variables, polynomial images and address restrictions

Logs are binary except ln. A formula is a tree. Size counts variable leaves with multiplicity. Constants, projections and unary chains may be simplified. A $B_2$ gate has any binary Boolean table. Bit polynomials are squarefree over $\mathbb F_2$ unless specified. They exist by point indicators and are unique by successive evaluation on subsets.

§§1–3 settle the read-two exponent. §4 rules out a quadratic-image guarantee at mildly superlinear size. §§5–6 give a communication ceiling and a structured superquadratic bound. The unrestricted superquadratic problem remains open.

## 1 · Read two, with a discount only when the copies meet

Let $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $q=1/(1-\beta)$, $p=1/\beta$, $\eta=\varphi/\sqrt5$, $v(x)=x(1-x)$, $F=v^\eta$. In particular $1<q<2$, $\beta>1/4$, $\eta<3/4$ and $a=q\eta>1$. Indeed $\varphi^4<8$, $\varphi^7<32$, $\eta>5/7$. Use independent input bits of means $p_i$, either literal sign and binary AND/OR. Write
$$
 d_i(f)=v(p_i)\Pr_{-i}[f(0)\ne f(1)]
$$
with the arguments fixing bit $i$. Retain syntactic occurrence counts even in constant branches.

**Theorem.** For some absolute $0<\rho<1$ every tree with at most two reads satisfies
$$
 \sum_{i\ {\rm single}}d_i^q+\rho\sum_{i\ {\rm double}}d_i^q
 \le F(Ef)^q. \tag{1}
$$
Thus for arbitrary $w_i\ge0$, $\sum w_i d_i\le\rho^{-1/q}F(Ef)(\sum_i w_i^p)^{1/p}$ by Hölder. This implies $O(S^\beta)$ at size $S$, including a tree sharing pairs at every split with no size or bias hypotheses. The exponent is sharp. On $2^h$ independent bits of bias $1/\varphi$, perfect NAND levels preserve the bias and multiply summed influence by $2/\varphi=2^\beta$ at each level by independence. Negations push to literals.

Fix $n\ge1$ and an arbitrary discount $\rho$ as above. Let $K=K_n$ be the larger of one and the supremum of the left norm (the $q$-th root in (1)) divided by $F(Ef)$ for sizes at most $n$ and nondeterministic output. It is finite since $d_i\le\min(Ef,1-Ef)$ by counting either end of changing edges. Deterministic outputs have zero influences even when some input bits are fixed.

Take coefficients $c_i\ge0$ with $c_i\le w_i$ for singles and $c_i\le\rho^{1/q}w_i$ for doubles. For an independent copy $X'$ put
$$
 W_f=\sum_i c_i\Pr[X_i'\ne X_i\mid X]\,[f(X)\ne f(X+e_i)],\qquad
 M=\sum_{\rm occurrences}w_i^p .
$$
Conditioning off $i$ gives $E W_f[f=e]=\sum c_i d_i$ for either bit $e$. In particular $EW_f\le 2K M^\beta$. The same coefficient constraints hold in any piece obtained by cutting out subtrees and plugging constants, since a double becoming a single relaxes the constraint.

**Moment comparison.** Uniformly in $n,\rho$,
$$ \|W_f\|_8\le C K M^\beta. \tag{2} $$
Take $B$ to be the larger of one and the supremum of $\|W_f\|_8/(KM^\beta)$ for sizes at most $n$ with this discount. Ignore zero mass. This number is finite by the pointwise bound $\sum c_i\le n^{1-\beta}M^\beta$. Normalize $M=1$. Fix a large absolute integer $m$. Mark vertices bottom up when the weight mass below them, excluding already marked subtrees, reaches $1/m$. Reset that mass to zero. There are at most $m$ marks. Include the root and close under least common ancestors. The resulting set has at most $2m+2$ vertices since each added branching vertex has at least two children in the compressed tree.

Isolate those vertices. Each remaining connected component is a formula fragment with at most one hole below it (two would have an included common ancestor in the fragment). It has mass below $1/m$ by the marking rule at its top. There are at most $4m+5$ such components by counting outgoing edges. Included internal gates have no local inputs. The included leaves contribute at most $2m+2$ to $W_f$ since $w_i\le1$.

For a component $l$ let $Y_l$ sum its $W$ for the two constant settings of the hole, using just one term without a hole. These and the leaf charges dominate $W_f$ pointwise. For a changing bit descend from the root through changed inputs. In a changed component descend into its hole if that output changed, otherwise the component with the actual hole setting changes. This works even for two simultaneous occurrence changes. Thus
$$ EY_l\le4K,\qquad \|Y_l\|_8\le2BK m^{-\beta}. $$
Each underlying independent bit enters at most two **different** $Y_l$.

Expand $E(\sum Y_l)^8$. Terms supported on one or two indices cost in total at most $C_0 m^{2-8\beta}(BK)^8$ by Hölder, with absolute $C_0$. For a term on at least three indices with positive multiplicities $h_l$ summing to eight, put $\alpha_l=h_l/8+1/32$. Any two $\alpha$'s sum to at most one. Then
$$ E\prod_l Y_l^{h_l}\le\prod_l\|Y_l\|_{h_l/\alpha_l}^{h_l}. $$
Indeed integrate one bit at a time with Hölder exponents $1/\alpha_l$ on its incident factors, filling any remainder by a unit factor. Successive power means with the same exponent compose by averaging. All orders on the right are in $[1,8)$, so interpolation between first and eighth norms bounds this by $C_1 K^8 B^{8-\gamma}$ for some absolute $\gamma>0$ (only finitely many multiplicities). Using $(u+v)^8\le 2^7(u^8+v^8)$ for the leaf charges and taking suprema yields
$$ B^8\le 2^7 C_0 m^{2-8\beta}B^8+C_m(1+B^{8-\gamma}). $$
Fix $m$ so the first coefficient is below a half. This proves (2). The strict inequality $8\beta>2$ is useful here even on a completely unbalanced tree.

Apply the directed identity on the rarer outcome of probability $u$ and Hölder with (2). Taking the supremum over $\sum_i w_i^p\le1$ with maximal allowed $c_i$ gives the left norm in (1) at most
$$ 2^\beta C K_n u^{7/8} $$
since $M\le2$. Fix once and for all $\epsilon>0$ small enough that for $0<u<\epsilon$ this is at most $K_n F(Ef)/2$. This choice precedes the choice of $\rho$.

## 2 · Quantitative stability at an interior output

For $0<t=xy<1$ define
$$ P=(yF(x),xF(y))/F(t),\quad
 u=(1-x)/(1-t),\quad w=(1-y)/(1-t).
$$
With $b=q(1-\eta)$, $s=a-b=\varphi b$, one has
$$ \|P\|_q^q=H(u,w)=u^s(1-w)^b+w^s(1-u)^b\le1. \tag{3} $$
Here $1-w=yu$, $1-u=xw$. The square boundary gives equality only at $(1,0),(0,1)$. Multiplying the two interior stationary equations gives odds product $\varphi^2$. Parametrize the odds by $\varphi e^l,\varphi e^{-l}$, $l\ge0$ by symmetry. The ratios of the positive and negative terms in the two partials are reciprocal along this curve. Since $u$ increases and $w$ decreases, the derivative along it has the sign of the first log ratio
$$
 (2s-1)l-(s-b)\ln((1+\varphi e^l)/(1+\varphi e^{-l})).
$$
Dividing by $l>0$ gives a strictly increasing function. The logarithm starts at zero and its derivative $u+w$ decreases with derivative $(u-w)(1-u-w)<0$. Thus no positive $l$ yields an interior maximum. At zero $u=w=1/\varphi$ and $H=2\varphi^{-q}=1$.

At this center the Hessian is negative definite. By symmetry the larger eigenvalue is
$$ ((s/u+b/(1-u))^2-s/u^2-b/(1-u)^2)/2
 = b\varphi^4(4b-\varphi)/2<0. $$
Indeed $\varphi^{16}>2048$ gives $b<16/(11(\varphi+2))<\varphi/4$. Hence locally $1-H$ bounds squared distance to the center from below up to a positive factor. At $(1,0)$ put $h=1-u+w$. The first term is $1-s(1-u)-bw+O(h^2)$ and the second is $O(h^a)$ with $a>1$. Thus the deficit controls $h$ linearly. The other corner is symmetric.

**Stability lemma.** Let $x,y$ now be arbitrary jointly distributed numbers in $[0,1]$, $z=E(xy)\in[\epsilon,1-\epsilon]$. Suppose $0\le A\le F(x)$ and $0\le D\le F(y)$ pointwise. Write
$$
 \Delta= F(z)^q-\|(E[yA],E[xD])\|_q^q .
$$
Then $\Delta\ge0$ and
$$
 F(Ex)^q-(EA)^q+F(Ey)^q-(ED)^q\le C_\epsilon\Delta. \tag{4}
$$
For the proof take a nonnegative unit $\ell_p$ functional $\lambda$ attaining the norm in $\Delta$ (any if zero). Let $T=(yA,xD)$. The norm deficit before taking powers is the expectation of the sum of the nonnegative quantities
$$
 F(z)+F'(z)(t-z)-F(t),\quad F(t)-\|T\|_q,\quad
 \|T\|_q-\lambda\cdot T .
$$
Use (3), with $T=0$ at deterministic products, and concavity. Their expected sum is $O_\epsilon(\Delta)$ since $F(z)$ is bounded below. The first controls $(t-z)^2$ since $-F''\ge2\eta v^{\eta-1}$ on the open interval. Discarding $t$ outside $[\epsilon/2,1-\epsilon/2]$ therefore costs probability $O_\epsilon(\Delta)$. On the retained compact set the second controls both $1-H$ and
$$ y^q(F(x)^q-A^q)+x^q(F(y)^q-D^q) $$
by factoring the difference of powers, with $x,y\ge\epsilon/2$.

Except on probability $O_\epsilon(\Delta)$ a **single** one of the three neighborhoods above suffices, chosen small and fixed. Indeed vanishing of the last two deficits forces equality in (3), saturation of both components and a norming functional of $P$. The three functionals are distinct, for the two axes and the positive diagonal. Take disjoint open neighborhoods of them paired with the respective $(u,w)$ neighborhoods. Outside their union the sum of the last two deficits has a positive minimum by compactness, and $\lambda$ is fixed. If none is selected then $1=O_\epsilon(\Delta)$ and (4) is immediate.

In the center neighborhood $x,y$ are bounded away from zero and one, and their expected squared deviations from $1/\varphi$ are $O_\epsilon(\Delta)$ by the local estimate and $x=(1-u)/w$, $y=(1-w)/u$. Also $E(F(x)-A)+E(F(y)-D)=O_\epsilon(\Delta)$ by the power deficits, since the larger base in each power difference is bounded below there. Bounded errors on the discarded set are included. The Jensen gaps $F(Ex)-EF(x)$ and its analogue for $y$ are $O_\epsilon(\Delta)$ by the tangent at $1/\varphi$ and Taylor's theorem on the neighborhood. This gives (4) by bounded derivative of the outer power.

Near $(1,0)$, $E(1-y)=O_\epsilon(\Delta)$ by the linear bound and $1-y=w(1-t)$. Thus $F(Ey)^q\le(1-Ey)^a=O_\epsilon(\Delta)$. Also $E(x-z)^2=O_\epsilon(\Delta)$ since $|x-t|\le1-y$. Choose the neighborhood small enough that $x$ stays in $[\epsilon/2,1-\epsilon/4]$ on the retained part there. The power deficit for $A$ and the tangent at $z$ give the same conclusion for $x$ as before. Interchange the children at the other corner. This completes (4).

## 3 · Closing the induction without a depth loss

At an AND with children $G,J$ condition on the entire vector $Z$ of bits shared between them. Each such bit is single in each child and double here. All remaining coordinates are disjoint across the split. Put $x=E[G\mid Z]$, $y=E[J\mid Z]$, so the output mean is $z=E(xy)$. OR is handled by complementing both inputs and output, pushing flips to leaves.

For size $n\ge2$ use $K_{n-1}$ on the children. In each unshared group take a fixed nonnegative unit $\ell_p$ functional norming its **parent** vector of influences with doubles scaled by $\rho^{1/q}$. Let $A,D$ be its scalar evaluations on the respective conditional discounted child vectors divided by $K_{n-1}$ (zero for empty groups). They satisfy the pointwise bounds in (4) by induction. For each unshared coordinate the parent influence is exactly the average conditional child influence times the other conditional mean inside that average. Multiplicities agree. Hence the normalized unshared parent power is exactly $F(z)^q-\Delta$, and the unconditioned child norms on those groups are at least $EA,ED$ in normalized units. Using fixed functionals matters since averaging conditional norms would give the wrong direction here. Applying the child bounds before conditioning gives
$$
 \sum_{i\in Z}(d_i(G)^q+d_i(J)^q)
 \le K_{n-1}^q C_\epsilon\Delta
$$
for interior $z$. Every changing flip changes a child, so $d_i(GJ)\le d_i(G)+d_i(J)$. Choose $\rho$ so that $\rho\,2^{q-1} C_\epsilon\le1$. Adding the double charges proves the parent bound with $K_{n-1}$ throughout the interior.

We have $K_1=1$ since $v\le F$. For each $n$ the rare-output estimate and the interior estimate give $K_n\le\max(K_n/2,K_{n-1})$. Thus $K_n=1$ for all $n$. Equation (2) also gives a uniform eighth moment with the sharp size exponent by scaling away the fixed discount.

## 4 · Quadratic images can also fail

**Theorem (existence).** Put $l=\lceil\log N\rceil$, $R=\lceil\sqrt{l\log l}\rceil$ for large $N$. Some XOR of products of $d=32l$ parities, size $N2^{O(R)}$, has the following property. If a degree-at-most-two vector polynomial $P$ in any number of bits has $\log|\operatorname{im}P|\ge 2^{C R}$ for a sufficiently large absolute $C$, the composition has degree at least $d$. In particular even size $O(N^{1+\delta})$ for any fixed $\delta>0$ need not admit a constant quadratic image of size $2^{N^\alpha}$ for any fixed $\alpha>0$. This includes affine domain restrictions and unions of $2^{o(N^\alpha)}$ such images for the constant conclusion (apply the bound separately, taking the largest part). Arbitrary quadratic zero sets need not be given with such parametrizations.

We work with the polar $T(x,y)=P(x+y)+P(x)+P(y)+P(0)$, alternating bilinear by expansion. Translation leaves it unchanged.

**Injection extraction.** If $\log|\operatorname{im}P|>10m^2+2m$, there is an affine restriction to $m$ bits on which $P$ is injective. If some $m$-space of directions has every nonzero direction $x$ of rank $\operatorname{rank}T(x,\cdot)\ge 2m$, a random translate works. Each pair collides with probability at most $2^{-2m}$ by the difference formula. Otherwise the directions of rank below $2m$ span a space of codimension less than $m$ (use a complement).

Try to choose $m$ pairs $x_i,y_i$ with both directions of rank below $2m$, with cross-pair polar values zero and with $T(x_i,y_i)$ linearly independent. After $j$ pairs intersect the kernels of all their polar maps, of total codimension at most $4mj$. Within this intersection the low-rank directions still span a subspace $U$ of additional codimension less than $m$, by the same complement argument using ranks on the original domain. If the next pair cannot be chosen, $T(U,U)$ lies in the span of the $j$ previous values by bilinearity. On a coset of $U$ retaining at least a $2^{-(4mj+m)}$ fraction of the image, projection modulo that span is affine and still has image size at least $2^m$. Take an injective $m$-section of this projection.

If all pairs were chosen, on $\sum c_i y_i+\sum t_i x_i$ for fixed $c$ the map is affine in $t$, with columns $P(x_i)+P(0)+c_i T(x_i,y_i)$. Project the independent polar values to standard basis columns. The determinant has full squarefree coefficient one in $c$, hence is nonzero for some choice.

**Compression on an injective domain.** Set $b=16d$, $H=b^2+2$, $J=\lceil l/R\rceil+2$. Define integers $m_0=b$, $m_{i+1}=20H(m_i+1)$, $m=m_{2J}$, $D_0=2^{R+4}m^2$. All are $2^{O(R)}$ or smaller since $J\log l=O(R)$. Start with the extracted $m$-space. We will find a $b$-parameter linear restriction in current coordinates of degree $j=1$ or $2$ with the following properties. At most $2s$ of its degree-$j$ coordinate rows are nonzero, and every nonzero linear functional of the $\binom bj$ coefficient positions hits at least $s/D_0$ rows, for some dyadic $1\le s\le N$. Lower coefficients are immaterial.

At a quadratic stage let $n$ be the number of nonzero polar rows, $s\le n<2s$. Choose $b$ independent random draws $v_i$ from the parameter space (linear independence is unnecessary). The new rows have entries $T(v_i,v_k)$ for $i<k$, written vectorwise. If no such restriction works then some nonzero sum of these vectors has Hamming weight below $s/D_0$ with probability at least $2^{-\binom b2}$. Fix all draws except the endpoints of one selected pair, preserving this probability. The sum has the form $T(x,y)+L(x)+M(y)+c$ for linear maps $L,M$. Four evaluations on a random two-by-two grid are simultaneously light with probability at least the fourth power of the single probability, by Cauchy twice (square common-neighbor densities, then square the one-side densities). Adding them cancels the affine terms. Thus
$$ \Pr[|T(x,y)|\le 4s/D_0]\ge 2^{-4H} $$
for fresh uniform independent arguments, since the grid differences are uniform independent. Here and below bars on vectors count ones.

A set of $x$ of density at least $2^{-4H-1}$ therefore has conditional probability at least $2^{-4H-1}$. For each such $x$ take the span $U_x$ of the good $y$'s. Its codimension is at most $4H+1$. On it **all** vectors $T(x,y)$ together have support at most $4ms/D_0$, since a basis of at most $m$ good $y$'s suffices.

From a current dimension $m_{i+1}$ choose $m_i$ independent directions successively. Each is the difference of two good $x$'s and belongs to the intersection of the previously imposed subspaces. For each such direction impose both $U_x$'s of its summands on all future directions. The total codimension before a choice is at most $(8H+2)m_i$. Some coset of the intersection contains at least $2^{m_{i+1}-(8H+2)m_i-4H-1}$ good points, whose differences escape the span already chosen. On the resulting space the support of all pair values together is at most $8m_i m s/D_0$, below $2^{-R}n$. The restriction stays injective.

When the map becomes affine, use $n$ varying rows, again with $s\le n<2s$. If no $b$-direction projection works, some nonzero combination of $b$ independent uniform draws gives weight below $s/D_0$ under the linear part with probability at least $2^{-b}$. That combination is uniform. As above the span of good directions has codimension at most $b$ and joint output support at most $ms/D_0<2^{-R}n$. Pass to any $m_i$-space inside it.

Use up to $J$ failures **per degree**, starting at dimension $m_{2J}$ and decrementing the index once per failure. Since $N2^{-RJ}<1$, the quadratic stage terminates in success or an affine map. The latter cannot lose every varying row by injectivity. This proves compression.

**Top-degree escape.** In the square-zero algebra on $b$ variables, basis subsets multiply by disjoint union and give zero on overlap. The degree-$jd$ coefficient vector of a product of $d$ degree-at-most-$j$ polynomials is the product of their top forms in this algebra. All positive homogeneous elements square to zero in characteristic two. First take independent uniform degree-$j$ forms $Q$. For a nonzero prefix product of degree $h$, multiplication by a uniform next form gives zero with probability at most $2^{-\binom{b-h}j}$. Indeed take its leading monomial in lex order, and multiply by each disjoint $j$-set. The resulting leading monomials are distinct since lex order is preserved on surviving terms.

For a degree-$jd$ space $W$ of dimension at most $N^2$, intersect it successively with the kernels of multiplication by the forms drawn. For any current subspace $U$ take a row echelon basis. A uniform coordinate $j$-set misses each leading set with probability at least $1-j^2d/b\ge3/4$ by the union bound. For some monomial $e$, multiplication on $U$ thus has rank at least $3\dim U/4$ by the same leading argument. The ranks for $Q$ and $Q+e$ sum to at least this rank. Uniform translation implies expected kernel dimension at most $(5/8)\dim U$. A nonzero final product in $W$ survives every intersection. Its probability is at most $N^2(5/8)^d$ by expectation. Including prefix failures, escape probability exceeds $3/4$ for large $N$.

At scale $s$ generate a parity by sampling $\lceil 8H D_0 N/s\rceil$ coordinates independently with replacement and independently including each with probability a half. On an eligible array the sampled top rows span except with probability at most $2^H e^{-8H}$ by testing functionals. Conditional on spanning the parity has uniform top form. Hence $d$ independent parities give escape probability at least a half. This works for either degree and ignores all lower rows.

Take $M_s=256sH$ independent products per scale and XOR with independent fair inclusion bits. For a fixed eligible array their rank reaches $r=16sH<N^2$ except with probability at most $2^r(3/4)^{M_s}$, since until then each trial escapes the current span with probability at least a half. Continue with artificial successes thereafter and use Markov on two to minus the success count. Given this rank the chance of zero total top vector after all other scales are fixed is at most $2^{-r}$. For each $j,s$ there are at most $(2s+1)(N2^H)^{2s}$ arrays by listing the active rows. Summing both failure bounds gives less than one for large $N$. Total size is $O(N(l+1)dH^2 D_0)=N2^{O(R)}$. Affine precomposition cannot increase degree, proving the claim.

One parity equation per summand need not leave positive dimension when the list is long. Nor does the argument simply iterate to cubics. A dense set of good second arguments above gave linear subspaces because fixing one slot left a linear map. Fixing one slot of a trilinear map leaves a bilinear map.

## 5 · Adaptive communication with arbitrary nonlinear local queries

In experiment $j$, from a random seed on at most $2^N$ possibilities Alice chooses $U\subseteq[N]$ and substitutes arbitrary functions of Bob's argument there and constants elsewhere. Choices may be correlated. Given the descriptor $D$ (support and active functions) and the formula, Bob wants the whole response table $T$.

Use nonnegative experiment weights $\lambda_j$ with
$\sum_j\lambda_j\Pr_j(i\in U)\le1$ for every coordinate. With entropies in bits, every size-$L$ binary Boolean formula satisfies
$$
 \sum_j\lambda_j E_{D}\big[(H(T\mid D=d')-1)_+\big]\le 4L, \tag{5}
$$
where $d'$ is the realized value of $D$. In fact conditional on each descriptor there is a single program tree with at most $2L_U-1$ two-bit instructions when $L_U>0$ leaves are active. Keep the induced tree on these leaves, with the original branching tables. Every path above a kept node up to the next branch (including the output path) specializes to a unary table. Alice sends the images of zero and one at each slot. With no active leaf send one bit. This proves (5) by the range bound for entropy and summing leaf charges. Charging descriptors separately is necessary since a projection can relay an arbitrary substituted table.

For an ordinary fixed block, flipping outside bit $i$ changes at most its occurrence count many slots, since each discarded side subtree feeds just one. This bounds cumulative code changes even on adaptive walks. One slot can still complement every decoded bit.

**Exact limit for (5).** At support size $k$ the conditional log range is at most $\min(N,2^k)$ because the table factors through the fixed $k$ local bits. At $k=0$ the excess is zero. For positive $k$ this is $O(kN/\log N)$ by splitting at half log. The total is $O(N^2/\log N)$ even for variable supports, arbitrary argument domains and nonuniform seed laws. The same proof applies to conditional log range in place of entropy, and to fixed descriptors with adaptive querying of their table entries by Bob using his own previous answers. It does not bound a model allowing a new Alice-dependent substitution after each Bob query without charging that information.

**Separation and robustness.** Use $m=2^b$ data bits $y$ and $\lfloor m/b\rfloor$ address blocks $x_j$ of $b$ bits. Output $\bigoplus_j y_{x_j}$. In each experiment vary one block, all other bits uniform. The table is a uniform string of length $m$ up to a common complement depending on the seed. Its entropy is at least $m-1$ since the string and one bit recover $y$. Thus (5) is sharp in order. Even for a formula of uniform error $\delta<1/2$, each computed response has entropy at least $m-1-m h_2(\delta)$, where $h_2$ is binary entropy. The XOR error string together with the computed table determines the correct table, and the error entropy is bounded by the sum of single-coordinate entropies and concavity. These entropy facts follow from the chain rule and concavity of $-x\log x$. This gives $\Omega_\delta(N^2/\log N)$ for constant $\delta<1/2$ on $N=\Theta(m)$ inputs.

Consequently for every size-$L$ tree there is an address block, possibly depending on the tree, whose conditional response entropy is $O(1+Lb/N)$, which is $o(m)$ at $L=O(N^{2-\epsilon})$ for fixed $\epsilon>0$. This separates both the original affine obstruction and §4 from the hard example even though the latter itself has degree at most $b+1$ by address indicators. Counting here makes no assertion of a general lower-bound ceiling for communication methods that exploit program topology or update costs.

## 6 · TRY 82W.likvar to 83F.b2restrict · SPLIT PORT

**PORT.** There is a structured superquadratic leaf bound even permitting long parity inputs at the bottom. Let $u=2^t$, $b=\lceil u/t\rceil$. Use a table of $u$ data bits and $t$ disjoint blocks of $b$ bits. Output the entry at their parity address. Consider an XOR of terms, each an arbitrary $B_2$ formula on at most $k$ occurrences of parity or unate tests, $1\le k\le\lfloor t/8\rfloor$. Unate means monotone after a fixed choice of input complements per test. Fix the permitted test family in advance. Require that on restriction to any $t$ variables its unate tests range over at most $2^{C t^2}$ tables for a fixed $C$ (including all choices of the live coordinates with their relabeling in block order). Real thresholds are an example. Count all distinct input dependencies per test, summed with multiplicity across occurrences. Any implementation by separate formula subtrees costs at least this many leaves. Then exact computation needs
$$
 \Omega_C\left({u^{5/2}\over k^{3/2}t^3}\right)
 \tag{6}
$$
such input incidences. For example, the family of all real thresholds satisfies the hypothesis and permits every truth table by XOR of disjoint point indicators. The bound applies when implementing tests by separate binary formula trees.

To verify the threshold count, include a bias coordinate. Perturb for strict signs on the finite domain, scale to signed margins at least one and retain independent feature columns spanning the others. Until tight rows span, move along a nonzero direction annihilating them with sign chosen to reduce some slack, possible by full column rank. Stop at first new equality, raising the tight rank. Thus at most $t+1$ chosen rows and signs determine the coefficients, giving $2^{O(t^2)}$ possibilities. Restriction and coordinate complements preserve the class.

Fix $h=\lfloor t/8\rfloor$. On $t$ bits a restricted term has at most $2^{O_C(kt^2)}$ possible tables by encoding the ordered binary tree with a traversal, the binary gates and the tests (parities include a shift). All polynomials of degree at most $2h$ together require at most
$\sum_{i\le t/4}\binom ti\le (4/3)^t3^{t/4}=o(u)$ bits by binomial expansion. Thus some table cannot be the XOR of $\lfloor c_C u/(kt^2)\rfloor$ or fewer such terms and an arbitrary such polynomial, even allowing $2^t$ coordinate complements of the result, by counting with small $c_C>0$. Fix the data bits to this table. Its existence suffices because they are inputs.

Independently leave one uniform index live per block and assign the rest fair independent bits. Every outcome gives a coordinate-complemented copy of the chosen table. In a term count the union of live positions touched by its **nonconstant unate** tests, treating parity leaves separately. If this union has size at most $h$, the term has degree at most $h+k\le2h$. Indeed first expand in these live bits and the formal parity outputs, then substitute affine forms. Thus each outcome has more than $\lfloor c_C u/(kt^2)\rfloor$ terms with larger union.

For a single unate test depending on $f$ remaining block positions orient its inputs to monotonicity. Nonconstancy is the difference between its two values with live oriented bits forced high and low. Relative to uniform on its support, the two laws have densities
$$
 R_\pm=\prod_{j=1}^t(1\pm S_j/b),
 \qquad E(R_\pm-1)^2=\prod_j(1+f_j/b^2)-1 ,
$$
where $S_j$ sums the oriented fair signs of its $f_j$ positions in block $j$. In that block the chosen index misses with probability $1-f_j/b$, otherwise forcing a specified sign doubles its density there. Independence gives the variance. Since $f=\sum f_j\le tb$ and $t/b=o(1)$, this is $O(f/b^2)$. Cauchy against the test therefore gives survival probability $O(\sqrt f/b)$.

Write $F_*$ for total support cost of unate occurrences in a term after the data fixing. For $F_*\ge c_0u$, summing survival bounds and applying Cauchy gives at most
$$ O(\sqrt{k F_*}/b)=O(\sqrt{k}\,t F_*/u^{3/2}) $$
for the large-union event. For smaller positive $F_*$ even the union of all their supports hits $h+1$ live positions with probability at most
$$ (F_*/b)^{h+1}/(h+1)!\le(8e c_0)^{h+1}\le u^{-3} $$
for sufficiently small absolute $c_0$. Sum products of block hit probabilities and use the factorial bound from integrating ln. Zero cost cannot contribute. Sum over terms and compare to the deterministic requirement to obtain (6).

**STOP at unrestricted survival.** For a parity of a whole block the survivor probability is one, although the same two forced-sign densities for its support have variance $1/b$. With one free position the two endpoint values always differ, but their signed difference averages to zero for $b>1$. On the parity of two whole blocks both endpoints even agree pointwise, while the restricted table is always nonconstant. Allowing $t$ parity leaves per term together with one data leaf gives an explicit small formula for this very target. XOR over all addresses the corresponding data bit AND the $t$ appropriate parity literals. Each term costs $1+tb$, giving $O(u^2)$ leaves. This rules out extending (6) unchanged to arbitrary trees.

**Replay.** The probe uses rational bounds $q>10/7,\eta<3/4$ for 6,400 four-leaf trees at sample biases with trial discount $1/4$. It checks 2,304 conditioned joins, hole charges, moment exponents, quadratic products, grid cancellation, slots and restriction densities. These finite checks do not determine the universal discount.
