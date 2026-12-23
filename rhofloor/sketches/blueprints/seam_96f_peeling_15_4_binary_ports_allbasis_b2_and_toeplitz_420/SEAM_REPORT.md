# 96F | Two product prices, binary exterior forms and reversed Fourier flags

**PROVED.** Logs are binary except ln. Bounds are asymptotic. Bits add by XOR. A binary gate has polynomial $a+bx+cy+dxy$ by its truth table, hence is affine or a signed product of signed inputs by completing the product. Signs cost nothing. Size counts literal leaves with repetition. Correlation means absolute uniform mean sign of the sum.

## 1. A faster unrestricted clock and a class beyond it

**PROVED.** For $0<\beta<1$, $H=\Theta(n^{1-\beta})$, and
$$L\le cn\ln n,\qquad c<\beta/\ln(15/4),$$
adaptive affine queries leave dimension at least H and make any such tree constant except on mass $\exp(-\Omega(H/\ln^2 n))$. This improves $1/\ln4$ by coupling two prices to 000151-style bands.

Call products bottom if neither input contains a product, internal otherwise. Write B,I for their counts and
$$C=B+I/2,\quad d=4/11,\quad W=L-dC.$$
Constants have zero size. Normalize by pruning constants and projections, cancelling repeated literals in XOR sums, and at any literal-fed product substituting the passing value of its variable throughout its sibling. Iterate whenever size falls. These operations never turn a surviving bottom into an internal product. Each lost leaf pays for at most one deleted gate on average by the binary tree identity, so W cannot increase.

Stop at $C\le h-3H-\epsilon h$ on h remaining bits for fixed small $\epsilon>0$. Linearize recursively, treating affine gates by linearizing their inputs. At an internal product put a side containing a product on the right. Linearize the left, then query its affine value if nonconstant. Absorption skips the right, passage linearizes it recursively. Bottom products use at most one query. Keep the original syntax for this accounting. Each skipped or constant-test internal node saves its own query. Each actual internal query absorbs fairly, saving at least one distinct bottom query on absorption in disjoint skipped right subtrees. Thus total queries before the final output test are at most C plus the sum of centered passage indicators, padded to $I\le2h$. A new independent query is conditionally fair since a transcript fixes precisely its answers.

Here and below centered successive increments bounded absolutely by deterministic $b_i$ have either tail beyond t at most $\exp(-t^2/(2\sum b_i^2))$. By the chord bound each conditional exponential moment is at most $\cosh(ub_i)\le\exp(u^2b_i^2/2)$ by series. Multiply successively and use Markov at $|u|=t/\sum b_i^2$. Thus the finish fails with probability $\le\exp(-\Omega(\epsilon^2 h))$.

Before stopping query a most frequent coordinate with m occurrences. Of these a feed products, A absorb, and D of the absorptions have a single literal sibling. Normalization makes the a products incomparable with siblings free of this coordinate. Prune constants first. If b leaves, X XORs and J internal products disappear and z indicates a constant result, then
$$b\ge m+2A-D,\quad X\ge m-a,\quad X+2J+z\ge m-a+D.$$
Indeed mark the direct XOR occurrences and the D entire absorbed cherries. In each maximal XOR sum with t inputs, u marked inputs force deletion of at least $\min(u,t-1)$ XORs. At most one direct queried literal occurs there. If all inputs are marked the sum becomes constant and contains a cherry. Charge its deficit to the parent product, necessarily internal and deleted, or to z at the root. A marked cherry outside such sums charges the same way. Each parent has just two input slots. The singleton literal tree is outside this step.

Since $b-z$ gates disappear, further normalization only helps, and
$$W-W'\ge(1-d)b+d(X+z)+(d/2)J
\ge m-da+(8/11)A=m+d(2A-a).$$
Here $d/4=1/11$ pays each extra cherry mark. Since each of the a literal occurrences absorbs on exactly one answer, $2A-a$ is conditionally centered.

Run down to $h_0=\lceil H\ln n\rceil$. Put $U=W/h$. For large n,
$m\ge j=\lceil U+d-2\epsilon\rceil$ by $L/h$. Thus
$$U-U'\ge(j-U)/(h-1)+\xi_h,$$
with $\xi_h=d(2A-a)/(h-1)$, set to zero when $m>4(U+1)$ since then $(1-d)m\ge j$. Stop also above $U=(c+1)\ln n$ and pad by zeros. Bounds $O(\ln n/(h-1))$ have squared sum $O(\ln^2 n/H)$. Except on the claimed mass all prefix sums have magnitude at most $\epsilon$ by the tail bound and a union bound. Adding previous noise to U gives V dropping by at least
$$(\lceil V+d-3\epsilon\rceil-V-\epsilon)/(h-1).$$
This precludes the extra stop. For fixed ceiling j the gap $j-V-\epsilon$ starts at least $a_0=d-4\epsilon$, stays below $1+a_0$ before exit and grows by factor at least $h/(h-1)$. Including exit each band costs at most $\ln((1+a_0)/a_0)+O(1/h_0)$ in log time. At most $c\ln n+O(1)$ bands since $V\ge-\epsilon$ cannot cover $\ln(n/h_0)=(\beta-o(1))\ln n$ for small enough $\epsilon$.

**PROVED.** The clock freezes up to H shared trees of the same total leaf budget. Sum over components, discarding constants and using $X+\sum z\ge m-a$ for singleton deletions. Query all final affine outputs from the reserve.

Above these trees allow leaves of degree at most b on each final flat, including frozen signals. Assign leaves level zero, XOR the maximum, and product the maximum increased by one on a tie. A size M tree at level l has a probabilistic polynomial of degree $\le b t^l$ with pointwise error $\le 4M^2 2^{-t}$ for integer $t\ge1$. At positive level expand through XORs and through the unique same-level input of a product, accumulating the opposite factors along each path. Push the input sign of a same-level child into its output sign (free at level $\ge1$); output signs then contribute constants. Stop also on entering a lower-level XOR child, taking that child as a factor. At tied products stop with the two lower factors. This gives at most $4M$ terms, each a conjunction of lower-level subtrees or constants. Approximate all lower boundary subtrees recursively once each. Replace each conjunction by t independent random parity checks that all deviations from one are zero, multiplying the t acceptance bits. On correct inputs a false conjunction passes with probability $2^{-t}$. Expansion regions are disjoint, charging constants to their nodes and boundary terms to boundary roots or tied products, so union bound suffices. Degree follows by induction. Level zero is affine in the leaves. This permits arbitrarily long product chains and unbounded XOR nesting.

**OPEN.** Super-$n\log n$ correlation for arbitrary trees without a level or forest condition.

## 2. Semantic tensor powers and an exterior obstruction

**PROVED.** Fix a nonzero binary direction space U of dimension u in N bits and one linear complement. Regard restrictions to its cosets in these charts as vectors f of $2^u$ values. Take the span of $(1,f)^{\otimes j}$ for all restrictions, their complements and both constants, for any $j\ge1$. Let a be dimension minus two. For a binary combination of functions with parameters a,b the result has parameter at most $a+b+2ab$. Indeed the augmented gate map is bilinear on augmented inputs by the gate polynomial, hence its tensor power acts linearly on pairs of powers. Choose input bases of actual powers including both constants. Pairs involving a constant land in the sum of the input spaces since unary maps are signed projections or constants. The other ab pairs give at most two vectors each including output complementation.

Thus $\log(1+2a)$ is subadditive and invariant under all semantic rewrites including parity wrappers. A varying literal costs at most $\log 5$, an invariant one zero. Take any nonnegative weighted sum over charts and tensor orders with total weight on charts varying each coordinate at most one, then divide by $\log 5$. This lower bounds leaf count.

**EXACT OBSTRUCTION.** Even optimizing all these fractional packings gives $O(N^2/\log N)$. Each log charge is $O(\min(N,2^u))$ by counting available cosets and possible truth tables. This is $O(uN/\log N)$ by splitting at $u=(\log N)/2$, and weighted dimensions sum to at most N since U varies at least u coordinates. The ceiling is attained. For $m=2^b$ use m pairs $(u_i,v_i)$, m table entries T and a selector s, all individual words b bits. Output $[T(u_s)=v_s]$ ($N=3mb+b$). Each pair chart sees $m^m$ distinct restrictions. At order $j=2^{2b}$ all distinct truth tables have independent augmented powers since their individual point indicators are products of one signed coordinate per entry. Unit weights give $\Omega(m^2b)$. Binary table selection costs $O(m)$ leaves per bit by branching with two selector literals per join, then select among m comparisons for total $O(m^2 b)$.

**PROVED.** In characteristic two let $\rho(P)$ be rank of multiplication by a homogeneous degree-R form in the square-zero variable algebra on h symbols divided by $2^h$, $R>0$. The square-zero operator splits into pairs and zero singletons by lifting an image basis and extending it in the kernel. Defect $D=1-2\rho$ is the singleton fraction. For disjoint products ranks multiply by tensoring. For disjoint sums defects multiply since on any tensor block with a pair, reversing that pair by H gives $MH+HM=1$ for the sum M, hence kernel equals image. Field extension preserves rank by minors. Linear substitution cannot increase normalized rank by basis change and projection (order discarded-symbol subsets by size, obtaining triangular multiplication with repeated restricted diagonal). Extra variables tensor with identity.

For a Boolean polynomial of degree at most R with top part P, absolute bias is at most D as in 000198. Boolean multiplication with idempotent variables has rank equal to support by evaluation, invertible by increasingly sized subsets. From degree i to $i+R$ it acts by exterior multiplication with no higher outputs. Independent images at these degrees lift together by taking highest degree in a relation. Apply also to the complement.

**EXACT OBSTRUCTION.** With $R\ge2$,
$$D\ge\cos(\pi/(2R))^h,\qquad R^2\ln(1/D)=O(h).$$
Choose graded pairs as above. At $z=\exp(\pi i/R)$ all pair contributions to $(1+z)^h$ cancel, leaving at most the singleton count in modulus. The estimate follows from $1-\cos x\le x^2/2$ and $\cos x\ge1/2$ here. Thus even the degree-rescaled logarithmic defect cannot exceed linear size. This scale is attained up to constants at $h=\Omega(R^2)$ (powers of two $R$) by repeating Loop 3 forms of constant defect on disjoint blocks. No formula-size upper bound for unfolding their circuits is assumed.

**OPEN.** A semantic charge beyond counting order on an explicit polynomial-time family.

## 3. Binary port recovery at the quadratic scale

**PROVED.** A good invariant direct summand for m port multiplications is the square-zero algebra on m symbols tensored with a multiplicity space, with actions by these symbols. Independent linear combinations retain this property by basis change. Leaves with distinct variables are good. At a join of two good lists of length w pair corresponding ports by products. Each four-dimensional pair of symbols splits into one live operator pair and two dead singletons. Under dimension weighting the live columns are independent fair bits. Any binary matrix mixing down to m outputs works on summands where its live columns span the output space. Failure fractions add over nodes by tensoring direct decompositions, keeping discarded summands invariant. A good fraction $1-\eta$ gives $D\le\eta$ for the first port.

**PROVED — S to F.** Take $l=16\lceil\log n\rceil$, $a=l^{-1/4}$, $k=\lfloor(1/2-a)l\rfloor$. For a random binary $k\times l$ matrix charge one if fewer than $(1-a)l/2$ columns survive, otherwise charge the number of nonzero row combinations vanishing there. Expected charge is at most
$\exp(-a^2l/2)+2^{-al/2}$ by Loop 1 and independence. Fix entries in order minimizing conditional expectation. Enumerate masks and combinations, multiplying probabilities zero, one or half for each column according to the fixed bits and remaining active bits. This is polynomial time and bounds rank failure by $\exp(-\Omega(\sqrt l))$.

To supply m outputs take $b=\lceil m/(k(1-2a))\rceil$ blocks. After the inner maps identify each k-tuple with a field symbol and apply a $\lceil m/k\rceil$ by b Vandermonde matrix on distinct points, expanding back to bits and keeping m rows. The composite matrix is binary. Any $\lceil m/k\rceil$ good blocks suffice by polynomial root count. For $m\ge l^4$, failure requires at least ab bad blocks and costs at most $2^b\exp(-\Omega(ab\sqrt l))$. Use exhaustive irreducible search (the roots of $X^{2^k}-X$ form a field, and elements of degree below k occupy at most $\sum_{i\le k/2}2^i$ places by the tower law). Starting with $m_0=l^4$ and iterating $m_{i+1}=bl$ down a balanced $R=2^s\le n$ leaf tree gives widths growing by $2+O(a)$, hence $b<2^k$ throughout by induction. Loss is negligible even summed over R joins. Variables number $R^2 l^4\exp(O(a\log R))=R^{2+o(1)}$ for $R=n^{\Theta(1)}$.

**PROVED — stronger, without any extension in the mixer.** For independent live probability $p=1/2$ or $1/4$, width w supports $pw-O(w^{1-c})$ binary outputs with failure $O(w^{-5})$ for an absolute $c>0$. First take $w=2^j$. Start with one uncoded bit. The virtual erasure probabilities from z are $2z-z^2,z^2$. Take two independent copies of the previous code, feeding corresponding bits $(u,v)$ as $(u+v,v)$ before encoding, and decode **interleaved** in previous bit order, first u then v at each position. Given previous true bits the two old observations are independent erasures determined by their masks. Both are needed for u and either suffices for v given u. This gives the displayed recursion for guaranteed decoding, starting at $z=1-p$. Freeze unused information bits to zero. If every selected bit has a successful mask, decoding is injective, giving the required generator rows.

On a random path z is a martingale and expected $\sqrt{z(1-z)}$ contracts per step by at most $\sqrt3/2$. The ratio is
$(\sqrt{z(1+z)}+\sqrt{(1-z)(2-z)})/2$,
maximal at the midpoint by concavity (twice differentiate). With $b=\lfloor j/32\rfloor$ steps remaining, mass at $z\le2^{-j/16}$ is at least $p-2^{j/32}(\sqrt3/2)^{j-b}$ by bounding the omitted expectation of $1-z$. Except on $2^{-b}\sum_{i<10}\binom bi$ paths there are ten or more remaining squarings. Other steps at most double z, worst before squaring, so final $z\le2^{-32j}$. Take all paths with $z\le w^{-16}$ and union bound. For general w split by binary expansion, ignoring pieces below $\sqrt w$ (total below $2\sqrt w$). Sum the losses by geometric series and failures by union bound. All probabilities have polynomial bit length. Larger live rates only help by coupling.

Take $m_0=A$ sufficiently large and each child width the first $w\ge2m_i$ supplying $m_i$ rows at half rate. Then $m_{i+1}=2m_i(1+O(m_i^{-c}))$. Relative overheads multiply to $O(1)$ by geometric summation, and total failure is $O(\sum_i 2^i(2^i A)^{-5})=O(A^{-5})$. Thus $O(AR^2)$ variables suffice, with polynomial-time binary circuits. Any slowly diverging A gives vanishing defect, requiring $h/R^2\to\infty$ by Loop 2 for $R\ge2$. Use efficiently computable A.

## 4. Uniform correlation after the new clock

**PROVED.** For rational $0<\beta<1/6$ and every fixed $\epsilon>0$, explicit polynomial-time targets and all their nonzero first differences have correlation
$$\le 2^{-\Omega(n^{1-6\beta-\epsilon})}$$
at the unrestricted density of Loop 1, in every binary basis, even adding arbitrary lower-degree polynomials below the respective designated degrees. Thus exponents .20 and .58 work at $n\ln n/10$ and $n\ln n/19$ using $\beta=.133,.0699$ respectively ($\ln(15/4)<1.322$ by ten exponential terms). Binary ports alone preserve the powers. The density improvement comes from the clock.

Choose a prime $n<D\le16n$. Indeed $\sum_{p\le n}\log p\le4n$ over primes by summing to the next power of two since primes in $(m,2m]$ divide $\binom{2m}m\le2^{2m}$. But $\binom{16n}{8n}\ge2^{16n}/(16n+1)$ and its log is at most $\sum_{p\le16n}\log p+O(\sqrt n\log n)$ by factorial floor sums (each prime power contributes at most once). Trial division suffices.

Construct $F$ of size $2^D$ deterministically. In a splitting field (adjoin irreducible roots successively) roots of $X^{2^j}-X$ form a field of that size $2^j$ by powering and separability. Factor squarefree polynomials over binary extensions by solving $u^2=u$ in the quotient by binary elimination. Coprimality identifies it with a product of fields, so a nontrivial solution for reducible inputs splits by gcd. An irreducible factor of $1+\cdots+X^{D-1}$ gives w of order D in degree $d<D$. Take D-th roots there while possible by factoring $X^D-w$. Order gains a factor D each time. At termination a root has degree D over this field since powering by $2^d$ multiplies it by a fixed nonidentity D-th root of unity. Orbit length equals degree since vanishing polynomials contain the orbit and its orbit polynomial has fixed coefficients by root count. All factoring inputs are separable. Extract F by solving $x^{2^D}=x$ in degree dD where all roots lie by iteration. These steps use polynomial bit cost.

Put $T=\lfloor n^\beta\rfloor$, $H=\lceil3D/T\rceil$, R the least power of two at least $128T^2$, $g=\lfloor D/(R+12)\rfloor$. Use Loop 3's stronger tree with $A=\lceil\log n\rceil$. In each of R classes supply its leaf width m from $M=8m$ gadgets using the quarter-rate mixer. A gadget is
$$\sum_{j<T}v_j D_j.$$
It has T second symbols $v_j$ and two banks of first symbols per address bit, padding j to B bits, B the least power of two at least $\lceil\log T\rceil$. $D_j$ is the first output of a B-leaf Loop 3 tree using the bank selected by each bit, with the same A. First symbols per gadget number $K=O(AB^2)$. Retain only the banks of any chosen j, killing all other terms. On independent symbols each retained gadget has live fraction $2\rho\ge1/3$ by the product rule. The losses at these M-input mixers total $O(RM^{-5})$. Thus the first outer output P of degree $R(B+1)$ has $2\rho\ge1-o(1)$ uniformly after choices.

Set $\lambda=RMK$, $s=\lfloor g/\lambda\rfloor\ge n^{1-6\beta}/\log^{O(1)} n$. We have $MT\le\lambda$ and $R+12<g$. Index symbols modulo D, first symbols consecutively from $4g$, seconds in class b consecutively from $(5+b)g$, $0\le b<R$. Define
$$f(x)=\operatorname{Tr}(y_0y_1y_3P),\quad y_i=x^{2^i},\quad e=3+R(B+1),$$
embedding n bits linearly injectively in F. Trace sums D conjugates and is binary by squaring. Enumerating j and sharing circuit outputs is polynomial time. Ignore finitely many small sizes.

On a flat of dimension $h\ge H$ let $p_i(v)=v^{2^i}$ on directions, extended linearly over F. In degree e the exterior form sums cyclic shifts of the displayed product using $p_i$. In degree $e-1$ for a difference replace one factor at a time by its value on the nonzero displacement and sum. This follows by expansion, since offsets cancel there and repeated variables lower degree. Any h consecutive indices with step u coprime to D give independent forms. Indeed $\sigma:x\mapsto x^{2^u}$ fixes just bits by Bezout. A nonzero $\sum_{i=0}^j a_i\sigma^i$ has binary nullity at most j. For a nonzero root w substitute wz, making coefficients sum to zero, then factor through $\sigma-I$ on the right by telescoping and induct from order zero.

Put $\Gamma=D-(R+5)g\in[7g,8g)$, $J=[-\Gamma,5g)$ and $G=[5g,D-\Gamma)$. For $1\le t\le T$ the indices i with centered residue of ti of magnitude at most $(h-1)/2$ are independent by step $t^{-1}$ and contain J since $8gT\le(h-1)/2$. They cover the circle by taking the smallest cyclic gap among $0,i,\ldots,Ti$, at most $D/(T+1)$. Thus subsets of G have rank modulo J at least their size divided by T.

Keep shifts $Z=\{0,\lambda,\ldots,(s-1)\lambda\}$. First indices across them are distinct in $[4g,5g)$ and candidate seconds distinct in G. Select one second per shifted gadget independently modulo J since every u lists have rank at least u. For this representative lemma induct on list count. Solve any proper nonempty tight subfamily and quotient by its span, using the inequalities for unions with it. Otherwise select any nonzero element and quotient by its line, using strict surplus for every remaining subfamily. Singleton and empty cases are immediate.

Project away J except selected banks and $Z+\{0,1,3\}$ ($Z+\{0,1\}$ for differences), extending the independent forms to a basis. For unwanted shifts in $[-\Gamma,4g-3)$ at most one marker survives by distinct positive marker differences and $\lambda>6$. For $4g-3\le j<D-\Gamma$, two consecutive shifted class intervals $j+[(5+b)g,(6+b)g)$ lie inside $[D-\Gamma,D)$. The first start is below $D-\Gamma+5g$ and the penultimate reaches $D-\Gamma$. Take the first reaching it and use $\Gamma\ge7g$. Each monomial uses a second in every class by induction over joins, so these shifts lose two factors before differentiation. Kept differences survive only by differentiating marker 3 with nonzero coefficient. The resulting s disjoint summands each have $\rho\ge1/32$ including marker costs. Loop 2 gives bias at most $(15/16)^s$. Average over Loop 1 to conclude.

**PROVED.** For the forest extension, at fixed positive level l take $t=\lceil n^\gamma\rceil$, $0<\gamma<2\beta/l$, $b=1$ and $\log M=o(n^\gamma)$. The approximants have degree below $e-1$. Averaging their signs costs twice the approximation error, giving any positive exponent below $\min(\gamma,1-6\beta)$. This includes $n^{100}$ leaves above the forest and all multiscale XORs of parity products.

**OPEN.** Exponent tending to one at fixed positive density.

## 5. Opposite Fourier flags

**PROVED.** For every binary $r\times8r$ matrix $C_{ij}=s_{i+j}$ there is a seed-independent allowed support of size $O(r^{2-\delta})$ outside which C equals a matrix of rank $O(r^{1-\delta})$, with $\delta=1/420$. A second trade gives support exponent saving $1/50$ and rank saving $1/2400$. Moreover in the second split C can be read from $r+O(r^{1-1/2400})$ linear features of the input with **total possible input positions** $O(r^{2-1/50})$, including the residual. Coefficients and decoder may depend on the seed.

Let M be the product of the first 256 odd primes, $B=(M+1)/2$, $d=\lceil\log_B(8r)\rceil$, $N=M^d=O(2^d r)$, $a=256d$. Write both indices in base B. In $(\mathbb Z/M)^d$ digit sums never wrap. Reading summed representatives with weights $B^i$ and using the corresponding seed bit (zero beyond range) embeds C in a group sum matrix. By coprimality split into $a$ prime cyclic factors with repetitions. Over a fixed finite binary extension splitting $X^M-1$, each p has a primitive root w by separability. The Fourier matrix is the tensor of $(w^{ij})_{0\le i,j<p}$. Its columns are a basis by polynomial interpolation and multiply as characters, so the sum matrix is $F\Delta F^t$ for diagonal $\Delta$.

Order the frequency columns increasingly on the left and **decreasingly** on the right, pairing complementary positions via $\Delta$. Each local transform has an LU decomposition by elimination since leading minors are Vandermonde up to row scalings. A pivot index x contributes only to physical indices $i\ge x$ and frequency positions $z\ge x$. Score each index by $(i+1/2)/p$, using letters also for scores. Thus a left pivot tuple x and right tuple y can interact only if $x+y\le1$ coordinatewise. Delete pivot tuples on either side of score sum below ta. This costs rank at most twice their number by telescoping. Remaining physical pairs i,j require
$$\sum(1-i-j)_+\le(1-2t)a$$
by summing $x+y\le\min(1,i+j)$.

For input features restore first the low left pivots paired with high right ones, one feature per low left pivot x. Its input j requires $\sum\min(1-x,j)\ge ta$. Restore all low right pivots by taking their fixed triangular input columns, supported on $j\ge y$. Project by a binary linear functional fixing one. Use r projected physical rows for the high-high term. Each remaining extension feature splits into constantly many binary coordinates with the same allowed positions, also bounding projected rank by a constant times extension rank.

**PROVED — counts.** Uniform independent midpoint scores have centered exponential moment at u at most $\sinh(u/2)/(u/2)\le\exp(u^2/24)$ by convexity and series. Thus low pivots cost at most $N\exp(-6(1/2-t)^2a)$ by Markov. Low right positions cost at most $N^2(2/3)^a$ by counting ordered pairs per digit.

For independent continuous uniforms X,Y, integration gives
$$E e^{-u(1-X-Y)_+}=1/2+(u-1+e^{-u})/u^2,\quad
E e^{u\min(1-X,Y)}=2(e^u-u-1)/u^2.$$
Midpoints increase these bounds by factors at most $\exp(u/p^2)$ and $\exp(u e^u/p^2)$ respectively. Off the p crossing cells Jensen applies. On them the discrepancy is at most the Lipschitz constant divided by p, with total mass $1/p$ (for the first use mean absolute deviation at most $1/(2p)$ and expectation at least half).

Use $(t,u)=(.44,1),(.47,3)$ for physical pairs. The negative natural logs of the first moments minus $u(1-2t)$ exceed .0215 and .137 respectively. For left features at $.47$ use $u=2$, with $ut$ minus ln of the second moment above .154. These inequalities follow by exponentiating and bounding $e^x$ for $0\le x\le4$ by its sum through term 32 plus at most twice the next term. Trial division through 1621 gives the 256 primes, $\sum p^{-2}<.21$ and $M<2^{2300}<e^{1600}$ (same series). Multiply independent digit bounds and apply exponential Markov to the two support tests. Thus per d the physical savings in natural logs after embedding exceed
$256(.0215)-.21-1.4>1600/420$
and $256(.137)-.63-1.4>1600/50$. Left feature savings exceed $256(.154)-.21(2e^2)-1.4>32$ (low-right: $256\ln(3/2)-1.4>102>32$). Rank savings exceed $256\cdot6(.5-t)^2-.7$, respectively above $1600/420,1600/2400$. Since $d\ge\ln r/1600$, all bounds follow.

**OPEN.** Simultaneous $1/100$ saving.

## 6. Routing and the price of direct assignment

**PROVED.** Use the 95F router. For $n=2^b$ let r be the largest power of two at most $b/64$, $k=r^2$, $m=\lfloor n/b\rfloor$. Each address picks a $32k$-bit bucket of the n table bits, r of its $4r$ chunks by subset bits (default first r), and a $9r-1$ bit seed. Concatenate C applied to those chunks in order. XOR across m addresses the coordinate c given by first mismatch of two length $k-1$ controls over $2^{64bk}$ letters, k on equality. Put $k\le p\le7k$, $q=p-k+1$. For
$$(\alpha,\sigma)=(1/420,1/420),(1/2400,1/50)$$
and $q\ge C_0kr^{-\alpha}$ with sufficiently large constant, size
$$O(mn r^{1-\sigma}\ln(ep/q))$$
suffices with p mask groups (here e is Euler's number).

Use w features per chunk from Loop 5, padding to $w=r+O(r^{1-\alpha})$, with $Q=p-rw+1\ge q/2$. For the first pair use sparse rows and dense residual basis. Match all features of any r chunks to distinct slots. A graph exists with weighted edge cost $O(\ln(ep/Q)+r/Q)$ times total feature weight (possible input positions).

Indeed give each feature 16 independent uniform slots. For $j\le rw/2$ failure of expansion has probability at most
$\binom{4rw}j\binom pj(j/p)^{16j}\le[4e^2(j/p)^{14}]^j\le2^{-8j}$
using $\binom uv\le(eu/v)^v$ by binomial expansion. Also give each slot $D=\lceil100(\ln(ep/Q)+r/Q)\rceil$ independent uniform features. For larger j from r chunks failure leaves $z=p-j+1\ge Q$ slots avoiding them. Probability is at most
$2^{4r}(ep/z)^{2z}e^{-Dz/8}\le e^{-8z}$
by choosing chunks, $rw-j<z$ omissions and z slots, since $(ep/x)^x$ increases up to p. Summing gives less than one. Apply Loop 4's representative lemma to unit vectors. Permuting chunks and features within chunks equalizes expected degrees, proving the weight bound.

Hardwire matchings. Each edge XORs bucket lookups of its positions gated by address-only coefficients including assignment. XOR per slot and multiply once by its decoder bit depending on address and c. Each lookup costs $O(n/k)$ by binary selection. Enumerating subsets and seeds and testing prefixes costs $\mathrm{poly}(b)2^{13r}=o(n)$ per address including polynomial repetition. This proves the size since $r/Q=o(1)$.

For each tested address use empty exceptions, one group per slot. Isolate lookup sites by address tautologies as needed. Only lookup maps vary with table. In any hybrid switching individual unary maps between reference and comparison tables, the change is the slot decoder mask times a row-only bit (rank at most one on the control grid even with row-dependent addresses and tables). Both unary values for every column are jointly decoded from the looked-up table positions across buckets, costing in log support at most their number, $O(v)$ summed over groups for v address leaves by selector size. This verifies the mask conditions on any subalphabet, including after pinning other addresses to zero seed and a zero bucket.

**EXACT OBSTRUCTION.** For direct assignment of r unit features per chunk the average slot degree D (whether counting features or chunks, as chunk-degree $\le$ feature-degree) must be $\Omega(\ln(ep/q)+r/q)$. Any q slots jointly meet over $3r$ chunks, giving the second term by averaging. At least half have degree at most $2D$. If $2D\le r$, each is missed by a uniform r-subset with probability at least $2^{-2D}$ by excluding its neighbors successively. At most $q-1$ are missed, giving the log term with $D\ge k/p$. Larger D suffices automatically. This proves sharpness only for this graph model.

**EXACT OBSTRUCTION.** W's decoder works above. N's averaging fails for aliases. For independent fair table signs the squared RMS of an average of L reads with multiplicities $a_i$ is $\sum a_i^2/L^2$ by expansion, ranging from $1/L$ for distinct positions to one for a single repeated position.

**OPEN.** General mask optimum, including fixed ratios above one. The assignment obstruction does not apply to arbitrary hybrid masks.
