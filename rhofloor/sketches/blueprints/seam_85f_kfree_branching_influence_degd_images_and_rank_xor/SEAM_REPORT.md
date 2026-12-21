# Seam 85F · Polynomial images, communication rank and repeated leaves

Logs binary except ln. Formulas are trees, size $S$ counts variable leaves with repetition. Simplify constants and projections, push complements through gates, and use AND, OR, XOR up to signs for the essential binary tables (classify by the number and locations of ones). In restrictions we can keep dead leaves and constant placeholders. All vector polynomials use the unique squarefree representation over the binary field, obtained by triangular inversion on subsets.

The lower bounds concern restricted trees. The image obstruction holds for the full basis.

## Loop 1 · Injective affine domains in all degrees

Let $P:V\to Z$ be a map of finite binary vector spaces. For degree at most $j$, its $j$-fold difference $T$ is constant in the base point, alternating symmetric multilinear in the directions. Indeed expand the sum on the cube of translates. Each direction must occur, so only degree $j$ and bijections to the slots survive. Repetition of a direction cancels in pairs. The values on basis tuples are the top coefficients.

**Extraction.** There are thresholds $A_j(m)$ polynomial in $m\ge1$ for each $j\ge1$ such that
$$
 \log|\mathrm{im}\,P|>A_j(m),\quad \deg P\le j
 \quad\Longrightarrow\quad P\text{ injective on some affine }m\text{-space}.
$$
One can take $\log(2+A_j(m))\le (Cj)^{Cj}\log(2+m)$ with absolute $C$. The number of parameters is unrestricted.

### Dense tuples to a common space

For a subset of density $\delta\ge2^{-h}$, integer $h\ge1$, some subspace of codimension $\le8h$ consists of sums of $2h+4$ members. To see this take a maximal independent family of characters with absolute mean on the set above $1/2$, oriented positively. If there are $r$, the exponential of half their sum has expectation at most $\exp(r/8)$ under the uniform law by independence and $\cosh t\le\exp(t^2/2)$ by series. On the set its conditional expectation is at least $\exp(r/4)$ by convexity. Hence $r\le8h$. On the common kernel of the underlying linear forms, the density relative to uniform of the sum of $2h+4$ independent samples from the set is positive. In the character expansion the trivial term gives one, all large characters contribute nonnegatively and the others cost at most $2^{-2h-2}/\delta$. This uses that the squared means sum to $1/\delta$, and that convolution multiplies means, both immediate by summing signs over the dual.

Suppose at least $2^{-h}$ of the ordered $j$-tuples have $|T|\le w$ in Hamming weight. Write
$$
 B=16(h+j+1),\qquad L_j(h,a)=a+ B^j(a+1)^j.
$$
Given a linear map $M$ of rank at least $L_j(h,a)$, there are $a$ directions with independent $M$-images on whose span all $T$-values together use at most $a^j B^j w$ coordinates.

Here are details of the nested choices. Call a prefix of length $i$ good if its completion probability is at least $2^{-h-i}$. Each good prefix has good extensions of density at least $2^{-h-i-1}$ by averaging. Apply the sum lemma at each prefix of this kind of length below $j$. The next direction can be taken in a space of codimension at most $B$ and written as a sum of at most $B$ good extensions. For each increasing tuple of chosen directions of length $i<j$, store an expansion into at most $B^i$ good prefixes by distributing these sums slot by slot. Impose all their next spaces on future directions, starting with the empty tuple. Before each choice the total codimension is at most $\sum_{i<j}\binom ai B^{i+1}\le B^j(a+1)^j$. Thus the next image can escape the preceding span. At length $j$ the expansion bounds support by $B^jw$ per tuple. Alternation and symmetry finish the claim. In particular $w=0$ gives complete vanishing.

### Bounded contractions to bounded output

Suppose an alternating symmetric $j$-linear $T$ has every last-slot map of rank at most $D\ge1$, with all preceding arguments arbitrary. On a subspace of codimension at most $C_j$, all values lie in a space of dimension at most $C_j$, where
$$ C_1=D,\qquad C_j=2^{j-1}D(1+2^j C_{j-1}). $$
Start with the whole domain and output space $W=0$. Select a tuple of $j$ directions in the current domain with value outside $W$. Record a functional killing $W$ and detecting that value, then add the value to $W$. For every nonempty proper subset of the tuple fix those slots and apply the lower-order assertion to the remaining slots on the current domain, intersecting the resulting domains and adding the output spaces to $W$. The rank hypotheses persist. A mixed tuple using some slots from this tuple and the rest from later tuples now has value in the updated $W$.

To bound the number $r$ selected, draw $j-1$ independent random directions, each a sum with independent fair coefficients of the selected directions in its own slot. Form an $r$ by $r$ matrix with rows the recorded functionals, columns the selected last directions, evaluating $T$ with this common random prefix. Below the diagonal entries vanish. Indeed in each expanded term the earliest tuple has index at most the column index, and its pure or mixed value was recorded by then. Each diagonal entry is a nonzero polynomial of degree $j-1$ in the coefficients, by the monomial choosing its own tuple throughout. Its chance of being one is at least $2^{1-j}$, since fixing the other bits leaves a full monomial on those slots, hence odd truth-table weight. Rank dominates the number of nonzero diagonal entries by taking their principal minor, yet is always at most $D$. Thus $r\le2^{j-1}D$. The stopping condition and costs give the assertion. This diagonal argument avoids assuming mixed terms vanish on their own row.

### Proof of extraction

Take $A_1=m$. For $j\ge2$ put
$$
 a=2^{j-1}(A_{j-1}+1),\quad h=m+2^j m,\quad
 D=L_j(h,a),\quad A_j=A_{j-1}+2C_j(D).
$$
Call $x$ good if $\Pr_z[P(z+x)=P(z)]>2^{-2m}$. If an $m$-space avoids nonzero good directions, a random translate is injective with positive probability by the union bound over pairs. Otherwise good directions have density at least $2^{-m}$, by averaging nonzero hits on a random $m$-space (zero itself is good). For each good $x$, the zero set of the first difference contains a random affine $(j-1)$-cube with probability at least $2^{-2m\,2^{j-1}}$ allowing degeneracies. Indeed the probability for one more direction is the mean square of the fraction of successful base points given the preceding directions, since the shifted base is independently uniform. Summing differences gives $T=0$ with density at least $2^{-h}$.

If any last-slot map $M$ has rank at least $D$, apply the dense tuple result with $w=0$. On the resulting $a$-space and all translates the degree drops. The sum of the $2^{j-1}$ translates indexed by subsets of the fixed directions of $M$ is affine of rank $a$, by differencing once more. Its image size is at most the product of the individual image sizes. One translate therefore suffices by induction. Otherwise use bounded contractions. On a coset of the resulting domain retaining at least the original image size divided by $2^{C_j}$, quotient by the recorded output space. This costs at most another $C_j$ log units and drops the degree. Injection after projection implies injection before it. This proves the recurrence. Indeed $\log(2+C_j)=O(j^2+j\log(2+D))$ and $\log(2+D)=O(j(j+\log(2+A_{j-1})))$, giving the stated growth by iteration.

## Loop 2 · Simultaneous escape after degree reduction

Let $l=\lceil\log N\rceil$, $d\ge1$ with $d\log(2d)=o(\log l)$,
$J=\lfloor\log l/(4d\log(2d))\rfloor$, $R=\lceil(l+1)/J\rceil$, $D=32l$.
For all sufficiently large $N$ there exists a size $N2^{O(R)}$ full-basis formula $f$ such that
$$
 \deg(f\circ P)\ge D\quad\text{for every}\quad
 \deg P\le d,\quad \log|\mathrm{im}\,P|\ge2^R
$$
for $P$ with $N$ output bits. Thus size $N^{1+o(1)}$ can preclude constancy on all such images of log size $N^\alpha$ for every fixed $\alpha>0$. This is existential and does not cover general polynomial zero sets.

Put $b=16d^2D$, $H=b^d+2$, $h=2^dH$, $B=16(h+d+1)$,
$m_0=b$, $m_{i+1}=m_i+B^d(m_i+1)^d$, $m=m_{dJ}$,
$K=2^{R+d+2}(Bm)^d$.
Then $\log m=O((2d)^{dJ}d\log B)=l^{1/4+o(1)}$ as an upper bound by the recurrence. Hence $\log(2+A_d(m))=o(R)$ and $\log K=O(R)$. Start with an injective affine $m$-domain from Loop 1.

At dimension $m_{i+1}$ with current degree $j\ge1$, let $s$ be dyadic with $s\le n<2s$ for the number $n$ of nonzero top coordinate forms. Seek a linear substitution from $b$ bits such that every nonempty sum of degree-$j$ coefficient vectors has weight at least $s/K$. There are at most $2^H$ tests. On failure, for uniform independent directions some test is light with probability at least $2^{-H}$. Fix all but the slots of one participating $j$-set retaining this density. Duplicate each remaining slot independently to a pair of choices. All grid vertices succeed with probability at least $2^{-2^j H}$, by squaring the lower bound at each duplication via conditional Jensen. Summing cancels all other sets and leaves $T$ evaluated on the independent uniform pair differences. Thus $|T|\le2^j s/K$ with probability at least $2^{-h}$. Apply Loop 1's dense tuple lemma with identity map and $a=m_i$. Top support drops below $2^{-R}n$ on this subspace, preserving injection. At each degree $J$ failures force a drop since $2^{-RJ}N<1$. Even after $dJ$ failures injection would preclude degree zero. Thus a successful array exists, with at most $2s$ active rows.

Use subset monomials with product disjoint union, zero on overlap, to compute degree $jD$ of a product of $D$ degree-at-most-$j$ polynomials. Each positive homogeneous form squares to zero in this algebra. For independent uniform degree-$j$ factors the chance a nonzero prefix of degree $a$ dies next is at most $2^{-\binom{b-a}j}$ by multiplying its lex leading monomial by disjoint sets, which give distinct leading terms. Their order is preserved on adjoining the same disjoint set to surviving terms.

Starting with any space of degree-$jD$ forms of dimension at most $N^2$, successively intersect with kernels of multiplication by the factors. Some degree-$j$ monomial acts with rank at least $3/4$ of the current dimension, since a random one avoids each echelon leading set with probability at least $1-j^2D/b$, and the surviving leading sets remain distinct. Ranks for a uniform factor and its translate by this monomial sum to at least this rank. Expected dimension thus contracts by $5/8$. A nonzero product in the starting space survives every kernel, so this costs probability at most $N^2(5/8)^D$. Including prefix deaths, the chance of escaping exceeds $3/4$.

At every dyadic $s\le N$ sample each factor as a parity of $\lceil8HKN/s\rceil$ independent uniform coordinates with replacement and independent fair inclusion. On any successful array the draws span the coefficient space except with probability $\le2^H e^{-8H}$ by testing functionals. Given spanning, inclusion gives a uniform form. Thus a product escapes any such space with probability at least $1/2$. Draw $256sH$ independent products per scale and XOR them all with independent fair inclusion. Until rank reaches $r=16sH<N^2$, each product increases it with probability at least half. Counting automatic successes thereafter and averaging $2^{-\#\mathrm{successes}}$ bounds failure by $2^r(3/4)^{256sH}$. Given rank at least $r$, cancellation against other scales costs at most $2^{-r}$. For each $j,s$ list active rows in at most $(2s+1)(N2^H)^{2s}$ ways. Summing both failure bounds over these lists and scales gives less than one. Size is $O(N(l+1)DH^2K)$ and affine substitution cannot increase degree.

## Loop 3 · Rank with XOR and an adaptable cut

For a real matrix $A$ on one-inputs versus zero-inputs, mask to $x_i\ne y_i$ to get $A_i$. The KW spectral ratio $\|A\|^2/\max_i\|A_i\|^2$ is at most $N^2$ for $A\ne0$ because the first differing index partitions the matrix into $N$ pieces, each a direct sum over equal prefixes of submatrices of one mask. Instead use binary rank on a partition of the **inputs**. For a truth matrix put $R$ equal to the dimension of its row span augmented by the all-ones row. Complement preserves $R$. XOR gives $R\le R_1+R_2-1$ and AND gives $R\le R_1R_2$ by taking entrywise products of bases. OR follows by signs.

Here is a syntactic certificate with optional rank charges. A local tree (one side only) has width one and charge zero. At XOR take componentwise maxima of widths and charges. At nonlinear gates with a local child inherit both parameters of the other child. At a nonlinear gate with both children mixed, either add widths and charges or keep one child's parameters and pay an additional $\log R$ for the discarded child. The latter can be bounded just by the smaller side's distinct variable count plus one in bits, by counting rows or columns. Write $w,e$ for width and charge. For $S=0$ use $R=1$; for $S\ge1$,
$$ R\le 2^e (4S/w)^w . \tag{1} $$
Indeed $1\le w\le S$ (constant children with $S_i=0$ keep or reduce rank to one under the same rules). The expression $(4S/w)^w$ increases with $w$ up to $S$ by differentiation. At XOR, for each child of width $v\le w$, its uncharged bound divided by $S_i$ is $4^v S_i^{v-1}/v^v\le4^w S^{w-1}/w^w$ by first raising size to $S$. This pays for addition. A local multiplier increases $R$ by at most one, since it either selects rows or scales every row by the same vector before augmenting. This fits the size increment. At added widths use weighted geometric versus arithmetic means. A charged step follows by multiplication.

With no charges, $w\le2^h$ for depth $h$ counting nonlinear gates with both children mixed, and a comb can have depth $w-1$. Arbitrarily many such combs can enter via XOR at no further width cost. A mixed subtree touching few variables on one side can be discarded cheaply. For equality on $n$ pairs separated by the cut, (1) gives
$$ S\ge (w/4)2^{(n-e)/w}. $$
At zero charge and integer width budget $1\le W\le n$, the order $W2^{n/W}$ is sharp. For the lower bound minimize $w2^{n/w}$ over $w\le W$ (minimum at $n\ln2$ if available, within a constant factor of the endpoint). Partition into $W$ balanced blocks and AND their equality tests. Within each block branch recursively on the next left bit by XOR of two branches gated by complementary literals, gating also by the matching right literal. This costs $O(2^{\lceil n/W\rceil})$ leaves at width one. In particular $W\le n/((1+\delta)\log n)$ forces $\Omega_\delta(n^{2+\delta}/\log n)$ for fixed $\delta>0$. Equality itself has linear unrestricted size.

For a formula allowed to choose **any** balanced cut, take $n$ a power of two, two arrays of $n$ bits and $\log n$ bits choosing a cyclic shift. Test equality after shifting. In every balanced partition of the $2n$ array bits, if $a$ first-array bits are on the left, the expected number of separated pairs over shifts is $(a^2+(n-a)^2)/n\ge n/2$. Fix the shift and all unseparated pairs consistently. The resulting identity up to permutation is a submatrix, regardless of where controls lie. Thus (1) holds with lower rank $2^{n/2}$ simultaneously for all these cuts. For example $e\le n/8$, $w\le n/(4\log n)$ force $\Omega(n^{5/2}/\log n)$ by the same minimization. This is a restriction on tree structure, independent of the number of KW rounds. The unrestricted XOR of $n$ shift tests gated by their control patterns costs $O(n^2)$.

## Loop 4 · A moment bound without a read parameter

Write $\varphi=(1+\sqrt5)/2$, $\beta=1-\log\varphi$, $p=1/\beta$, $q=1/(1-\beta)$, $\eta=\varphi/\sqrt5$, $v(x)=x(1-x)$, $F=v^\eta$. Thus $2/7<\beta<1/2$, $5/7<\eta<3/4$, $1<q<2$, $q\eta>1$ by $\varphi^7<32$ and algebra. Use independent bits of arbitrary means $p_i$, and put $d_i=v(p_i)\Pr_{-i}[f(0)\ne f(1)]$, specifying bit $i$ in the arguments.

For a leaf $l$ labeled $i$ let $h_l$ count ancestors that are XOR or have $i$ in both children, counting the union once. Define
$$ V_i=\sum_{l:i} C^{h_l},\qquad
 D_f=\left(\sum_i V_i^{-q/p}d_i^q\right)^{1/q} . $$
Ignore absent variables. We prove $D_f\le F(Ef)$ for one absolute $C$. Costs are syntactic with no pruning needed. Keep binary gate types under plugging, and constant leaves have no weight. For trees of at most $n$ leaves including constants let $K$ be the larger of one and the supremum of $D_f/F(Ef)$ at nondeterministic outputs. This is finite since $d_i\le\min(Ef,1-Ef)$ by charging either endpoint of a changing edge. Deterministic outputs have zero charges.

For $0\le c_i\le V_i^{-1/p}w_i$, $M=\sum_i w_i^p$, define with an independent copy
$$ W_f=\sum_i c_i\Pr[X'_i\ne X_i\mid X]\,[f(X)\ne f(X+e_i)]. $$
Then $E(W_f[f=e])=\sum_i c_i d_i$ for either bit $e$ by conditioning off each bit. Thus $EW_f\le2KM^\beta$ by Hölder. Write $B$ for the larger of one and the supremum of $\|W_f\|_8/(KM^\beta)$ in the same range for $M>0$, finite by the pointwise coefficient sum. We show $B$ is absolutely bounded for all sufficiently large $C$.

Normalize $M=1$. Assign leaf $l$ mass $w_i^p C^{h_l}/V_i$. Mark vertices bottom up when accumulated mass reaches $1/m$, resetting at marks, for a large absolute integer $m$. Include root and close marks and root under least common ancestors. There are at most $2m+2$ included vertices, since at most $m$ marks were paid for and extra branching vertices have at least two compressed children. On isolating these vertices there are at most $6m$ remaining components by counting outgoing edges. Each has mass $M_j<1/m$ and at most one hole below, since two holes would have an included common ancestor inside.

Sum the fragment sensitivities for both constant settings of the hole (one without a hole), plus included leaf charges. This dominates $W_f$ pointwise. For a changing flip descend via a changed child at isolated gates. In a changed component follow its hole if that changes, else the component changes with the actual constant setting. This finds a charge even for simultaneous changes. Included leaves cost at most $(2m+2)^{1-\beta}$ by Hölder since $c_i$ is at most the leaf mass to power $\beta$.

Visit components and included leaves with ancestors first, revealing each bit on its first visit. Split each component's sum into new-bit charges $Y_j$ and old-bit charges $Z_j$. If $V_{ij}$ is the fragment cost, its leaf terms are bounded by the original terms. For **old** bits they are smaller by at least a factor $C$. Indeed an earlier occurrence lies outside the component top subtree, since descendants are visited later. The common ancestor with it is a lost branching gate on every corresponding path. Thus using weights $c_i V_{ij}^{1/p}$ costs total $p$-mass at most $M_j/C$ for old bits. Consequently $\|Z_j\|_8\le2BK(M_j/C)^\beta$ unconditionally.

Conditional on the history, new bits are independent with original laws. Substitute all old bits. Costs for new bits do not grow and the same weights cost at most $M_j$. Therefore
$$ E(Y_j\mid\mathrm{past})\le4KM_j^\beta,\qquad
 E Y_j^8\le(2BK M_j^\beta)^8 . $$
These bounds suffice even with dependence on the past. Put $U=\|\sum Y_j\|_8$. For nonnegative $x,y$, $(x+y)^8\le x^8+256(x^7y+y^8)$ by binomial expansion. Telescope over partial sums, conditioning the linear term on the past. Then
$$ U^8\le1024 K(6m)^{1-\beta}U^7+256(2BK)^8m^{1-8\beta}. $$
One term is at least half the left side. By triangle inequality and the old-bit bound,
$$ B\le O(m^{1-\beta})+
 (2\cdot512^{1/8}m^{1/8-\beta}+2(6m)^{1-\beta}C^{-\beta})B . $$
Fix $m$ then a lower bound for $C$ making the coefficient at most half. This proves $B\le B_*$ absolutely. Taking the rarer output in the directed identity and dualizing over $M=1$ gives $D_f\le KB_*u^{7/8}$ for $u=\min(Ef,1-Ef)$. Hence $D_f\le KF(Ef)/2$ when $u<\epsilon$ for an absolute $\epsilon>0$ chosen before the final increase of $C$.

## Loop 5 · Closing the induction and testing its loss

Here is the required fixed-cutoff stability argument. Let $0\le x,y\le1$, $t=xy$. For $0<t<1$ put $u=(1-x)/(1-t)$, $w=(1-y)/(1-t)$ and $P=(yF(x),xF(y))/F(t)$. With $a=q\eta$, $b=q(1-\eta)$, $s=a-b=\varphi b$,
$$ \|P\|_q^q=H=u^s(1-w)^b+w^s(1-u)^b\le1. $$
Use the summands as the powers of $P$ on the whole square. Boundary equality occurs only at $(1,0),(0,1)$. Multiplying interior stationary equations gives odds product $\varphi^2$. On the curve of odds $\varphi e^l,\varphi e^{-l}$, $l\ge0$ by symmetry, the ratios of positive to negative terms in the partials are reciprocal. Thus the derivative has sign of the first log ratio
$$ (2s-1)l-(s-b)\ln((1+\varphi e^l)/(1+\varphi e^{-l})). $$
Divided by $l>0$ this strictly increases since the logarithm starts at zero and its derivative $u+w$ decreases with derivative $(u-w)(1-u-w)<0$. No positive $l$ gives a maximum. At zero $u=w=\theta=1/\varphi$, $H=2\varphi^{-q}=1$. The Hessian there has negative off-diagonal entry and larger eigenvalue $b\varphi^4(4b-\varphi)/2<0$ by differentiation and $\varphi^{16}>2048$, $b<16/(11(\varphi+2))<\varphi/4$. Hence the deficit controls squared center distance locally. At $(1,0)$ it controls $1-u+w$ linearly by expansion since the second term has order $a>1$. Interchange roles at the other corner.

For jointly random $x,y$, $z=Et\in[\epsilon,1-\epsilon]$, $0\le A\le F(x),0\le D\le F(y)$, $T=(yA,xD)$ put $\Delta=F(z)^q-\|ET\|_q^q$. Then
$$ F(Ex)^q-(EA)^q+F(Ey)^q-(ED)^q\le C_0\Delta . \tag{2} $$
Indeed for a fixed nonnegative unit $\ell_p$ functional $\lambda$ norming $ET$, the two nonnegative gaps
$F(z)+F'(z)(t-z)-F(t)$ and $F(t)-\lambda\cdot T$
have expected sum $F(z)-\|ET\|_q=O_\epsilon(\Delta)$. Here $T=0$ for deterministic products. The first controls $(t-z)^2$ since $-F''\ge2\eta v^{\eta-1}$. Discard $t$ outside $[\epsilon/2,1-\epsilon/2]$ at probability $O_\epsilon(\Delta)$. On the rest the second controls $1-H$ and $F(x)^q-A^q+F(y)^q-D^q$ by $1-r^q\le q(1-r)$ for $r=\|T\|_q/F(t)$ and the lower bounds on $x,y$.

Except at further probability $O_\epsilon(\Delta)$ only one small equality neighborhood is needed. Pair the three points with disjoint neighborhoods of their unique nonnegative norming functionals. Off these paired neighborhoods $1-\lambda\cdot P$ has a positive minimum by compactness, and $\lambda$ is fixed. If no neighborhood is selected use boundedness. Near the center $x=(1-u)/w,y=(1-w)/u$ stay interior and have expected squared deviations from $\theta$ of order $O_\epsilon(\Delta)$ including discarded points. Thus the Jensen gaps for $F$ have this order by tangency at $\theta$ and bounded error elsewhere. The power deficits bound $E(F(x)-A)+E(F(y)-D)$ to this order by division by the interior powers $F(x)^{q-1},F(y)^{q-1}$ on the retained set. This proves (2) by bounded derivative of the outer power. Near $(1,0)$, $E(1-y)=O_\epsilon(\Delta)$ since $1-y=w(1-t)$, so $F(Ey)^q\le1-Ey$. Also $E(x-z)^2=O_\epsilon(\Delta)$ since $|x-t|\le1-y$. Now $x$ stays interior on the good set by $1-x=u(1-t)$, so use the tangent at $z$ and the same power argument. The last case is symmetric.

Let $K_n$ denote Loop 4's $K$, $K_1=1$ by $v\le F$. At AND with children $G,J$ condition on the shared bits. Set $x,y$ to the conditional means, so $z=E(xy)$ is the parent mean. For each unshared group take a nonnegative unit $\ell_p$ functional norming the **parent** vector $(V_i^{-1/p}d_i)$ on that group. Apply it to the corresponding conditional child vector divided by $K_{n-1}$ to obtain $A,D$ (zero for empty groups). Unshared costs are unchanged. Conditional independence gives $d_i(GJ)=E[y\,d_i(G\mid\text{shared})]$ for the first group and analogously for the other. Hence the normalized unshared parent power equals $\|ET\|_q^q$. Unconditioned unshared child norms after normalization are at least $EA,ED$ by averaging with those same functionals.

At interior outputs subtract these unshared contributions from the two child budgets. By (2) their remaining normalized powers sum to at most $C_0\Delta$. For shared bits the parent cost is $C(V_i(G)+V_i(J))$ and $d_i(GJ)\le d_i(G)+d_i(J)$. Hölder thus bounds the normalized shared parent power by $C^{-q/p} C_0\Delta$. Increase $C$ to fit. OR follows by complements. At XOR all bits get this cost multiplier, so the entire normalized power is at most $2C^{-q/p}$, fitting $F(z)^q$ on the interior after a final absolute increase. Loop 4 handles rare outputs, yielding $K_n\le\max(K_{n-1},K_n/2)$ and proving the theorem.

In particular
$$ I^{\mathbb P}=\sum d_i\le F(Ef)(\sum_l C^{h_l})^\beta . $$
For read $k$, $h_l\le k-1+a_l$ with $a_l$ XOR ancestors. Thus bounded average $C^{a_l}$ gives pure power for fixed $k$, and $S^{\beta+o(1)}$ for $k=o(\log S)$. When each variable's branching depth is $O(\log(2k))$ the prefactor is polynomial in $k$ under the same average condition. Complete NAND levels on fresh bits of mean $\theta$ preserve the mean and multiply influence by $2\theta=2^\beta$ by independence, proving sharpness in size.

For De Morgan, $V_i\le m_i C^{m_i-1}\le(2C)^{m_i-1}$, giving the requested single discount $r=(2C)^{-q/p}$. Conversely any such unit-budget theorem for read at most $k\ge4$ requires $4r^3\le4^{q(1-\eta)}$ by fair parity on four bits (expand each balanced XOR as two ANDs under OR, read four). Thus conversion using just the smallest geometric weight loses an exponential factor. This obstruction concerns that conversion only. A polynomial bound for unrestricted repetition patterns at logarithmic read remains open.

## Loop 6 · TRY 84X.shortrel to 85F.b2pack · SPLIT PORT

Use $u=2^t$ independent fair data bits addressed by $t$ blocks of $m=\lceil u/t\rceil$ independent fair triples each. Address bit $j$ is $\bigoplus_i x_i y_i z_i$ in its block. Give the predictor $k\le m^{1/3}$ free common bits affine in all $x$ for fixed $y,z$, with each column of the coefficient matrix affine in its own pair $(y_i,z_i)$ with coefficients depending only on earlier pairs. Offsets can depend on all pairs. No data enter these bits.

XOR together terms of at most $a\le t/8$ parity or real threshold occurrences on the inputs ($a\ge1$), with any fixed Boolean combining table per term selectable by the common bits. Charge $W$ total distinct dependencies summed per occurrence. At fixed positive absolute sign correlation under uniform inputs,
$$ W=\Omega\left(\frac{u^{5/2}}{\sqrt a\, t^2 r^{3/2}}\right),
 \qquad r=\lceil4(k+1)/\log m\rceil . $$
Thus $k\le m^{1/3-\delta}$ still gives a superquadratic bound for fixed $0<\delta<1/3$.

In each block append the row $(y_i z_i)_i$ to its coefficient matrix. The four options per column sum to the last unit $e$. On any subset missing at most $m/1024$ columns, expose in order, freezing all omitted and outside pairs first. An outcome is new if it cannot be written as a sum of at most $2r$ earlier retained columns. Fewer than $m/32$ are new since their $r$-subset sums are distinct by the last index of a collision, but $\binom nr\ge(n/r)^r$ for $n\ge r$ and $(m/(32r))^r>2^{k+1}$ for large $m$. Until $e$ is represented by at most $8r$ columns the conditional probability of new is at least $1/4$, else all four options could be represented. Counting automatic successes afterwards gives failure probability at most $2^{m/32}(7/8)^{m-m/1024}$ by averaging $2^{-\#\mathrm{successes}}$. Union over at most $2^{10m/1024}(1+2^{-10})^m$ subsets and all blocks costs exponentially little. Repeated deletion therefore supplies $b=\lfloor m/(8192r)\rfloor$ disjoint representations per block.

Condition on pairs and a uniform coset of the span in $x$ of these disjoint directions. In their independent fair coordinates the common bits are frozen, address bits are block parities up to shifts and each threshold remains a threshold since each original bit is constant or a signed literal. Keep one random live coordinate per block, fixing others fairly. A threshold touching $f$ direction coordinates survives with probability $O(\sqrt f/b)$ given data. Survival means nonconstancy on the live coordinates. Orient to monotonicity and compare all-high and all-low endpoints. Their laws on its support have densities $\prod_j(1\pm S_j/b)$ with $S_j$ sums of oriented fair signs on the $f_j$ touched positions per block, by mixing the live position. Variances are $\prod_j(1+f_j/b^2)-1=O(f/b^2)$ since $t/b=o(1)$. Apply Cauchy.

Heavy terms have surviving thresholds jointly touching more than $h=\lfloor t/8\rfloor$ live positions. For total threshold support $F<ctb$ per term this costs at most $(F/b)^{h+1}/(h+1)!\le u^{-4}$ by summing block hit products for small absolute $c$. Otherwise expected survivors are $O(\sqrt{aF}/b)=O(\sqrt a F/(b\sqrt{tb}))$. Thus expected survivors in heavy terms total $O(\sqrt a W/(b\sqrt{tb}))$, dropping constants.

Assume $W\le u^3$ or done. Given the restriction except data, light terms together cost $o(u)$ bits as one polynomial of degree $\le h+a$ since $\sum_{i\le t/4}\binom ti\le(4/3)^t3^{t/4}$. Each heavy term costs $O(t)$ bits for name, statuses and parity shifts plus $O(t)$ per survivor since fixed slopes give at most $u+1$ cuts. Target tables are uniform by address permutation. Each description attains absolute correlation above fixed $\gamma>0$ with probability at most $2e^{-u\gamma^2/2}$ by exponential Markov and the cosh bound. Union over lengths below $c_\gamma u$ makes this negligible. Taking $\gamma$ half the required correlation forces expected length $\Omega(u)$, proving the bound.

General unates can lose unateness. On two complementary pairs $(s,1-s),(v,1-v)$ the OR of corresponding pairwise ANDs computes equality.


**Finite replay.** The probe checks quartic contractions, exterior products, all 70 small balanced cuts, fragment costs, 432 joins at trial $C=16$ and 4,096 exposure histories. It does not certify the universal constant.
