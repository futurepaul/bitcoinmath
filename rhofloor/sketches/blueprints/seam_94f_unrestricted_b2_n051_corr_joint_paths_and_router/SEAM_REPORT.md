# 94F | Formula restrictions, joint paths and routing

Logs are binary except ln. Work over the bits unless stated. A binary gate has polynomial $c+ax+by+dxy$ by its four values. For $d=1$ use $(x+b)(y+a)+c+ab$, otherwise a signed sum, projection or constant. Signs cost nothing. L counts literal occurrences with repetitions. Bias is absolute mean sign, correlation the bias of a sum on uniform inputs.

## 1. Unrestricted trees | PROVED

For fixed $0<\beta<1$, $H=\Theta(n^{1-\beta})$, and
$$L\le c n\ln n,\qquad c<\beta/\ln4,$$
adaptive linear queries make the tree constant on uniform flats of dimension at least H except with probability $\exp(-\Omega(H/\ln^2 n))$. Across all tests there are $2^{O(n\log^2 n)}$ possible success directions.

Prune constants. Collapse XORs of two literals on the same variable. At a product with literal child substitute the passing value in its sibling wherever present. The other value kills the product. Repeat while L drops. Let S count products and $W=L-S/3$ (zero on constants). Dropping b leaves loses at most b binary gates by tree size, so simplification never increases W.

At h free coordinates, stop peeling if $S\le h-H-1$. Query one affine input of a lowest product and prune, repeating until only one affine output remains to query. Use fixed orders throughout, so directions are specified by the original signed tree (prefix shape, gate and literal labels) and at most n answer bits. Dependent tests cost nothing. The answers alone define each transcript, hence conditional uniformity.

Otherwise, down to $h_0=\lceil H\ln n\rceil$, query a variable of maximum multiplicity m. Of its occurrences let a feed products, A of them absorbing on this answer. Those siblings omit that variable by normalization, excluding nesting and hence overlap. Thus leaf loss $b\ge m+A$. At least $m-a$ distinct XOR parents disappear, counting gates before renormalization. Hence
$$W-W'\ge(2b+m-a)/3\ge Z=m+(2A-a)/3.$$
Conditionally $\mathbb EZ=m$ by fairness, $|Z-m|\le m/3$.

Write $U=W/h$. Fix sufficiently small constant $\eta>0$. Then
$m\ge\lceil U+1/3-\eta\rceil$ by $m\ge L/h$ and $S>h-H-1$.
$$U-U'\ge [\lceil U+1/3-\eta\rceil-U]/(h-1)+\xi_h.$$
Use $\xi_h=(Z-m)/(h-1)$ unless $m>2(U+1)$, when $Z\ge2m/3\ge\lceil U+1/3-\eta\rceil$ permits zero noise (check $m=3$ directly). Stop also at $U>(c+1)\ln n$, padding noise by zero. Each centered increment is bounded by $B_h=O(\ln n/(h-1))$. A centered variable bounded by B has exponential moment at t at most $\cosh(tB)\le e^{t^2B^2/2}$ by the chord and power series. Iterating conditional expectations and applying Markov with $t=\pm\eta/\sum B_h^2$ bounds each two-sided prefix tail by $2\exp(-\eta^2/(2\sum B_h^2))$. Since $\sum B_h^2=O(\ln^2 n/H)$, union over n prefixes costs only the claimed failure probability.

On the good event set $V_h=U_h+\sum_{r>h}\xi_r$ (prior-step noise). It decreases by at least
$[\lceil V+1/3-2\eta\rceil-V-\eta]/(h-1)$, so the extra stop is impossible. In a band with ceiling j, $j-V-\eta$ starts at least $a=1/3-3\eta$ and stays below $1+a$ before exit. Each step multiplies it by at least $h/(h-1)$. Thus each visited band consumes at most $\ln((1+a)/a)+O(1/h_0)$ of log time, including exit. Since $V\ge-\eta$, there are at most $c\ln n+O(1)$ bands. Taking $\eta$ small makes this insufficient for $\ln(n/h_0)=(\beta-o(1))\ln n$.

## 2. Scope of coordinate peeling | EXACT OBSTRUCTION

For $W_\alpha=L-\alpha S$, $0\le\alpha\le1$, the sharp guaranteed expected loss per occurrence of the queried variable is
$$\min(1,3(1-\alpha)/2).$$
Indeed the same count gives $(1-\alpha)(m+a/2)+\alpha(m-a)$ in expectation. A product of two disjoint parities of length at least three loses just one leaf. In $(1+xy)(1+zt)$ every query loses one leaf and one product on passage, two of each on absorption. At $\alpha=1/3$, normalized drift $S/(3h(h-1))$ is attained when all variables have equal multiplicity and feed only long parities in products joined by XOR, with no further simplification. This follows by subtracting $(W-m)/(h-1)$ from $W/h$.

For fixed $\epsilon>0$ some $O(n\log^2 n)$ leaf trees retain $\Omega(h\log n)$ products after **every** coordinate restriction to $h\ge n^\epsilon$ free bits under these syntactic rules, even pooling each parity. For each dyadic d from 4 through n take $C d\ln n$ independent products rounded up. Assign each variable independently to the left parity with probability $1/d$, right with $1/d$, otherwise neither. XOR the products. For $d\le h<2d$ a given product has exactly two survivors per side with probability
$$\binom h2\binom{h-2}2 d^{-4}(1-2/d)^{h-4}\ge c_0>0$$
by the four descending factors and $\ln(1-u)\ge-2u$ for $u\le1/2$. Such a product survives all settings, since no rule descends into it from the outer sum. For M trials the probability of fewer than $c_0M/2$ hits is at most $\exp[-(1/2-1/e)c_0M]$ by Markov on the negative exponential. Union over at most $2d n^{2d}$ sets per scale works for large C. Expected size is $O(n\log^2 n)$ by summation, so twice this expectation suffices by Markov. Degree is at most two. Algebraic cancellation is outside these rules.

## 3. Two correlation regimes | PROVED

* Explicit polynomial time, unrestricted tests of Loop 1. For fixed rational $0<\beta<1/(3+2\log10)$ the decay is
$2^{-\Omega(n^{1-(3+2\log10)\beta})}$.
Thus $\beta=1/20$ allows $n\ln n/28$ leaves and exponent above .51. Smaller constants allow exponents approaching one.
* Original 92F parameters, almost every input basis, decay $2^{-\Omega(n^{.13})}$ at $n\ln n/11$ leaves. This choice of basis is nonuniform. For **every** basis the same decay holds at $c_0 n$ leaves for a positive constant, since the initial affine finish leaves at least $n-L-1$ dimensions.

Both cover nonzero differences $f(x+d)+f(x)$ and lower-degree perturbations; for a difference of two test formulas count both copies.

### Rank and fields

For positive homogeneous degree e in the commutative square-zero algebra on h symbols let $\rho$ be multiplication rank divided by $2^h$. For a Boolean polynomial of degree at most e with leading e-part P, bias is at most $1-2\rho(P)$. Indeed Boolean multiplication ($x^2=x$) has rank equal to support by evaluation, an isomorphism by solving coefficients on subsets in increasing order. Its blocks from i to $i+e$ are square-zero multiplication by P with higher blocks zero. Independent images at these degrees lift together by taking highest degree in any relation. Apply to the complement too. Scalar extension preserves rank by minors. Linear changes respect squares. Restriction cannot increase normalized rank since ordering by discarded-variable subsets by size gives triangular multiplication with identical restricted diagonal blocks. Unused variables have no effect.

On disjoint coordinates product fractions multiply by tensoring. For sums the defects $1-2\rho$ multiply. Each operator squares to zero, splitting into pairs $u\mapsto v\mapsto0$ and singleton zeros by extending an image basis in the kernel and lifting. On any tensor block with a pair, reversing it and killing u gives H satisfying $MH+HM=I$ for the sum M by cancellation, so kernel equals image. Only all-singleton blocks contribute. Nonzero scaling is immaterial.

Use a prime $n<D\le16n$ in the explicit regime. Indeed $\sum_{p\le n}\log p\le4n$ over primes by dyadic summation to the next power of two, since primes in $(m,2m]$ divide $\binom{2m}m\le2^{2m}$. But $\binom{16n}{8n}\ge 2^{16n}/(16n+1)$ by maximality and its log is at most $\sum_{p\le16n}\log p+O(\sqrt n\log n)$ by factorial floor sums (each prime power contributes at most once). Trial division suffices.

Take F the roots of $Z^{2^D}-Z$ in a splitting field, distinct and closed under field operations by powering (splitting fields follow by successively adjoining roots via irreducible factors). For prime D proceed as follows. Factor squarefree polynomials over binary extensions by solving $u^2=u$ by binary elimination in the quotient. Reduction modulo each irreducible identifies the quotient with the product of fields by coprimality and equal dimensions, so nonconstant solutions split reducible inputs by gcd. Start with an irreducible factor of $1+\cdots+Z^{D-1}$ (odd prime $D>n\ge2$) giving w of order D in degree $d<D$. While possible replace w by a D-th root there by factoring $Z^D-w$. Its order gains a factor D, hence at most d times. Now a root generates degree D over this field, since powering by $2^d$ multiplies it by a nonidentity D-th root of unity fixed by that powering. Orbit length equals degree since every vanishing polynomial contains the orbit and the orbit polynomial has fixed coefficients (fixed field by root count). All these inputs are separable by differentiation. Extract F by solving $z^{2^D}=z$ in degree dD, where all roots lie by iterating the equation and root count. This uses polynomially many bit operations with fixed elimination orders.

### Slice

In the prime case take $T=\lfloor n^\beta\rfloor$, R the least power of two at least $128T^2$, $H=\lceil3D/T\rceil$. In 92F use $D=29^a31^b\in[n,2n]$ for $n\ge29^{51}$ (replace factors of the largest power of 29 below n by 31 until reaching n), $T=16$, R the largest power of two at most $n^{1/5}$. Put
$$g=\lfloor D/(R+12)\rfloor,\quad \ell=10^{\log R},\quad\lambda=3T\ell,\quad s=\lfloor g/\lambda\rfloor.$$
Thus s has the stated prime-case exponent, or exponent $1-(1+\log10)/5>.13$ since $10^3<2^{10}$. Pad input bits by zeros in F. Start $\Psi_1$ at a variable. Form $\Psi_{2a}$ as the sum of five products of two fresh copies of $\Psi_a$ each, assigning the first a classes to the left and the next a to the right. Every monomial uses every class once. For its $\ell$ leaves i numbered from zero with classes $b_i\in[0,R)$ put
$$Q_i=\sum_{3Ti\le c<3T(i+1)}y_{4g+c}y_{(5+b_i)g+c},\qquad
P=y_0y_1y_3\Psi_R(Q),\qquad f(x)=\mathrm{Tr}(\alpha P((x^{2^j})_j))$$
for fixed nonzero $\alpha$. Trace sums D successive conjugates starting with the argument, binary by squaring. Size is polynomial.

On a flat of dimension $h\ge3D/T$ let $p_j(v)=v^{2^j}$ on its direction space, extending these linear forms to F, indices modulo D. The leading form at $2R+3$ is the sum of rotations $y_i=p_{j+i}$ scaled by $\alpha^{2^j}$. At $2R+2$ for $f(x+d)+f(x)$, $d\ne0$, use the formal derivative replacing one factor in turn by $d^{2^{j+i}}$. Expansion cancels the common top and all terms using offsets at that next degree. Coordinate repetitions lower degree, exactly the square-zero rule.

Any h consecutive indices of step u coprime to D give independent forms. The automorphism $\sigma:z\mapsto z^{2^u}$ fixes only bits by Bezout. A nonzero operator $\sum_{i=0}^j a_i\sigma^i$ of order j has binary kernel dimension at most j. For a nonzero root w substitute wz. Coefficients now sum to zero so the operator factors on the right through $\sigma-I$ by telescoping. Induct from order zero since this factor has nullity one. Apply on a basis after the initial shift.

Write $\Gamma=D-(R+5)g\in[7g,8g)$ since $R+12<g$, $J=[-\Gamma,5g)$ and $G=[5g,(R+5)g)$. For $1\le t\le T$ indices with centered residue of tj of magnitude at most $(h-1)/2$ are independent by step $t^{-1}$ and include J since $8gT\le(h-1)/2$. They cover the circle since among $0,j,\ldots,Tj$ two cyclic neighbors have gap at most $D/(T+1)$, duplicates giving zero. Thus each subset K of G has rank modulo J at least $|K|/T$ by its largest intersection.

Keep shifts $A=\{0,\lambda,\ldots,(s-1)\lambda\}$. Across their Q copies all first indices are distinct in $[4g,5g)$ and seconds distinct in G. Choose three pairs per copy with seconds independent modulo J since any m copies supply rank at least $3m$. Indeed repeat each list three times. If every subfamily has union rank at least its size, choose independent representatives by induction. Solve a proper nonempty tight subfamily and quotient by its span, where the remaining inequalities follow by adjoining it. If none is tight, choose any nonzero representative and quotient, using strict surplus for the rest. Empty and singleton cases are immediate.

Kill J except selected first indices and $A+\{0,1,3\}$ (only $A+\{0,1\}$ for differences). The retained forms and chosen seconds stay independent by basis extension. For unwanted shifts represented in $[-\Gamma,4g-3)$ at most one marker survives since the three positive differences are distinct and $\lambda>6$. For $4g-3\le j<D-\Gamma$, two consecutive shifted class intervals $j+[(5+b)g,(6+b)g)$ lie in $[D-\Gamma,D)$. The first start is below $D-\Gamma+5g$ and the penultimate reaches $D-\Gamma$ since $j\ge3g$. Take the first reaching it and use $\Gamma\ge7g$. Thus each unwanted monomial loses two factors before differentiation.

The result is s disjoint blocks. In each, only differentiation at marker 3 survives for differences. Three fresh pairs summed have fraction $7/16$, and $\Psi_R$ then has fraction at least $2/5$ by induction since $(1-2(2/5)^2)^5<1/5$. With markers the fractions are at least $1/20$ or $1/10$ respectively. The defect rule gives bias at most $(9/10)^s$ or $(4/5)^s$. Averaging over Loop 1 proves the prime case, since its failure probability is smaller.

### Bases

For 92F first do the slice on the entire n-space. List the $m=O(g)$ independent forms consisting of J and the selected seconds, for both slices (independent of d). For any further binary restriction on which their rank drops by at most b, imposing the same zeros leaves an image of codimension at most b in the retained coordinates over F. Indeed intersecting with a coordinate subspace cannot increase codimension relative to it.

Write the image equations as a matrix. Greedily take independent columns from distinct blocks until no more can be added. Every column in an untouched block is in their span. Set all other coordinates in touched blocks to zero and solve for the chosen columns, leaving every untouched block free. Each touched summand vanishes since its degree exceeds one and only one coordinate remains there. Thus at least $s-b$ blocks still give the defect bound.

Take $\beta=13/100$, $H=\lceil n^{1-\beta}\rceil$ in Loop 1, and $b=\lceil n^{.132}\rceil=o(s)$ (use $10^3<2^{10}$). Change basis uniformly in the original n-dimensional binary space. A fixed successful direction of dimension h becomes a uniform h-space. Expose its random ordered basis one vector at a time. Until the form rank reaches $m-b$, the probability of no rank gain at each draw is at most $2^{-b}$, since the preimage of the current span has binary codimension at least b (independent binary vectors stay independent over F), and earlier draws removed only failures. Hence failure probability is at most $2^h2^{-b(h-m)}$ by choosing gain times. Here $m=O(n^{.8})=o(H)$ and $bH\gg n\log^2 n$. Union over both lists and Loop 1 directions suffices. Finally $1/11<.13/\ln4$ (for example $e^{.7}>2$ by its series). Average the slice bounds as before.

**OPEN.** Arbitrary prescribed bases for the logarithmic 92F result, a uniform algorithm finding a good one, and unrestricted super-$n\log n$ correlation by these methods.

## 4. A joint path charge | PROVED

Partition some of the inputs into blocks, with the rest fixed. Take any sets X,Y of zero and one inputs of the restricted function and any set E of Hamming-distance-one pairs from X to Y. Label each pair by its changed variable. Follow both evaluations from the root to a leaf. At XOR exactly one child differs. At a product choose the first zero child on the endpoint with raw product zero. All pairs reaching that gate sharing this endpoint take the same child, regardless of edge signs. At a leaf the pair label must equal its variable.

For each x in X form a graph on the labels of its incident pairs. Join two if their paths first split at XOR. This records common path vertices across **different** block layouts, as well as within blocks. Let $w_x$ be its maximum clique size (zero for no pairs). Then the number of leaves on the chosen variables satisfies
$$L_{\rm chosen}\ge |E|^2/(|Y|\sum_x w_x)$$
for nonempty E. Each $w_x$ is bounded by the clique number of the syntactic graph joining distinct variables on opposite sides of any XOR.

For any subcollection at v let A sum over x the induced clique sizes on labels routed there, and B count distinct y present. We prove the Euclidean norm of the vector of final pair counts per physical leaf below v is at most $\sqrt{AB}$. A leaf sees a matching along its coordinate, giving equality. At XOR the two child A's sum to at most A since at each x the child labels are disjoint and completely joined across, and each child B is at most B. At a product first suppose the raw zero endpoint is always on the same side X or Y. On that side the child endpoint sets are disjoint so the corresponding charges add to at most the parent charge, and on the other side each is bounded by its parent. In either case square the induction bounds and add on disjoint child leaves. For mixed product orientations split the pairs at this vertex by orientation. Both endpoint sets partition, since each endpoint determines its own gate value. Thus even with leaf reuse the triangle inequality and $\sum_i\sqrt{A_iB_i}\le\sqrt{AB}$ give the result. Finally Cauchy on used leaves proves the claim.

For parity on t unfixed bits all $2^{t-1}$ vertices on each side have degree t, giving $t^2/\bar w$ leaves with mean clique size $\bar w$.

## 5. Simultaneous saturation and collapse | PROVED

Use a selector bit choosing between parity of a table and storage. Put $m=2^b$. Use a b-bit address a, m pairs of b-bit words $(u_j,v_j)$ and m table words $T(u)$ of b bits each. Storage outputs $[T(u_a)=v_a]$. Total $N=3mb+b+1$. For $1\le w\le mb$ require only that on the parity branch with all other inputs zero, the mean path clique size on table bits be at most w. The optimum leaf count up to absolute factors is
$$\Theta(m^2b+(mb)^2/w).$$
This also holds bounding the syntactic table clique by w. Thus $w=o(\log N)$ beats counting even with unlimited XOR depth.

Indeed for each pair block keep its v leaves and their binary joins. On each of the $2v-1$ paths from these vertices to the next join or output excluding the join, the outside assignment specifies a unary Boolean map, four choices. If absent only constant rows occur. Setting a to this block, the table gives $m^m$ distinct subfunctions, differing on a queried word and its proposed value. Thus $v\ge mb/4$. Sum and add Loop 4 on the disjoint table leaves. For an upper bound lookup each bit by a binary selector with m leaves for data and two selector literals per join via signed products for OR, compare by signed XOR to its proposed bit, AND the b results, and select by a. This costs $O(m^2b)$ and separates no two table variables by XOR. For parity, split into $\lceil mb/w\rceil$ groups of size at most w, XOR within, then compute parity of the groups by balanced De Morgan XOR expansion $(x\land\neg y)\lor(\neg x\land y)$. Padding group count to a power of two gives at most four times the squared group count in group copies by fourfold recursion. Join the branches by a De Morgan selector. This proves both bounds.

**EXACT OBSTRUCTION.** Without the path condition, one XOR tree on the table suffices, giving counting order here. Each two distinct directions at an even table input split at XOR so the clique penalty t on t bits is necessary already for parity alone. Every parity block sees at most two distinct rows.

**OPEN.** Beating counting for unrestricted trees on an explicit P family.

## 6. Intermediate masks | PROVED

Take $n=2^b$, r the largest power of two at most $b/64$, $k=r^2$, $m=\lfloor n/b\rfloor$. Split n table bits into $32k$-bit buckets of $4r$ chunks of $8r$ bits. Each of m addresses chooses a bucket, r chunks by subset bits (default first r), and a seed of $9r-1$ bits. Concatenate $Cz$ on those chunks z in order, $C_{ij}=s_{i+j}$ for zero-based indices, r rows. XOR coordinate c across addresses, where c is the first mismatch starting at one of two length $k-1$ controls x,y over $2^{64bk}$ symbols, or k on equality.

Use the 93F experiment. For each tested address pin others to bucket zero with zero seed and pin that bucket to zero, leaving $n'=n-32k$ bits. On a common control subalphabet of size $U=2^{32bk}$ each row x has signatures of the Loop 5 path maps for this address, both unary outputs on every y. Partition sites into exceptions B and p groups. In any experiment choosing per row an address value, a reference table and k comparisons agreeing on B, switch reference maps to each comparison in fixed order. Each single switch in group j must change output by $g_j(x,y)Q(x,y)$ with one experiment mask across sites and comparisons in j, individual binary matrix ranks of Q at most $n^4$. Write e for log signature support per row, bars for row averages. Require $\bar e(B)\le n'/8$ and $\sum_j\bar e(G_j)=O(v)$ for v address leaves on a constant fraction of addresses.

Put $k\le p\le7k$, $q=p-k+1$. We obtain
$$\Omega(mn p/q)\le L_{\rm opt}\le O(mn r(\ln(ep/q)+r/q)),$$
matching for $q\le r/\ln r$. Also for some absolute $a>0$, if
$q/k\ge\exp(-a\log r/\log\log r)$ then
$$L_{\rm opt}\le mn r\exp(-\Omega(\log r/\log\log r)).$$
In particular this saves an unbounded factor at every fixed ratio above one. Both use empty B. In logs e denotes Euler's number.

### Fiber cutoff

Assume $L<n^3$ else the lower bound holds. Fix B and any q groups as J. Except on $o(1)$ of rows every $(B\cup J)$-fiber has log size at most $(11/32+o(1))n'$. Indeed take cutoff
$$\frac{n'}{32k}[(r-1)8r+(3r+1)(r+2\log r)].$$
Above it, differences from a reference span dimension above cutoff. In a left-to-right echelon basis some bucket has more than the bracketed number of pivots, so r chunks have at least $r+2\log r$ each. On each such chunk its pivot vectors project to that dimension or more. Every nonzero row combination of C is uniform by solving successive seed bits at its last active offset. Thus failure of surjectivity on any of the r spaces has probability at most $r(2^r-1)2^{-r-2\log r}<1$. Later pivots vanish earlier, so a common good seed gives full k-dimensional image. Select k actual differences with invertible projected row matrix.

Use those experiments on violating rows and trivial ones elsewhere. Sum residuals per comparison and group, and left multiply by the inverse per violating row. By telescoping, unit vector $E_c$ lies pointwise in the span of $k-1$ columns with entry grid ranks at most $R=2kn^7$ (row scaling, k comparisons and at most $2L$ sites). In common-prefix squares of depth $i-1$ adjoin $E_i$ successively for $i=1,\ldots,k-1$. Maintain rank below k before each step on surviving squares, using only violating rows. Off matching next-letter blocks this column was already spanned. Every full minor therefore vanishes there and has grid rank at most $k!R^{k-1}$ by expansion since entrywise products multiply rank bounds by distributing rank-one sums. Ranks add on disjoint diagonal blocks. Delete matching blocks with any nonzero full minor, at most $2^{2k}k!R^{k-1}$ per square. A surviving violating diagonal would span every unit, impossible. Counting ambient rows per deletion bounds the violating fraction by $(k-1)2^{2k}k!R^{k-1}/U=o(1)$ since $R\le n^9$, $k!\le n^k$. Thus averaging over q-subsets by subadditivity of log support gives
$$(q/p)\sum_j\bar e(G_j)\ge(17/32-o(1))n'.$$
Sum over disjoint address leaves.

### Slots

For $1\le w\le 2r$, $wr\le P\le 7k$, $Q=P-wr+1$, there is a graph assigning w distinct slots to each of any r selected chunks, all slots disjoint, among P slots, with
$$O(P(\ln(eP/Q)+r/Q))$$
edges. For each chunk sample $16w$ uniform slots independently. Failure on j chunks, $1\le j\le r/2$, to reach wj slots has probability at most
$\binom{4r}j\binom P{wj}(wj/P)^{16wj}\le[4e^2(j/r)^{14}]^{wj}$
using $\binom uv\le(eu/v)^v$ from expanding $(1+v/u)^u$. For larger j independently give each slot $D=\lceil 100(\ln(eP/Q)+r/Q)\rceil$ random chunk neighbors. Failure leaves $z=P-wj+1\ge Q$ slots avoiding the j chunks, probability at most $2^{4r}(eP/z)^z e^{-Dz/8}$ for any such failure at j. The small-j terms are at most $2^{-8j}$ since $e<3$, the larger at most $e^{-8z}$ by $z\ge Q$. Their sum is below one. Discard repetitions. Expansion gives assignment by the independent representatives proof of Loop 3 applied to w copies of each list of neighboring unit vectors.

Take $w=r,P=p$, one group per slot. Hardwire assignments including which output row the slot supplies. Per incident chunk compute the assigned row dot product using all $8r$ position lookups gated individually by address-only coefficients (zero if unassigned). XOR within the slot and multiply once by the bit testing whether c requests this slot's answer. Each edge uses $8r$ lookups, yielding the first bound.

### Toeplitz split

Put $d=\lfloor\log r/(16\log\log r)\rfloor$. We show C is a sum of a binary matrix of rank $O(r e^{-\Omega(d)})$ and one supported on a **fixed** set of $O(r^2 e^{-\Omega(d)})$ entries.

Pair 2d primes without repetition between 5 and $(\log r)^2$ into products $q_i$. There are enough by the central binomial estimate of Loop 3, which gives $\Omega(x/\log x)$ primes up to x. Their product A is at most $r^{1/4}$. Choose $M=A t$ between $9r$ and $10r$ with $t=1\bmod 2A$, possible by spacing. Then C is a submatrix of cyclic convolution of length M by the zero-padded seed, taking inputs at indices $-j$ and outputs at i. Reduction modulo the pairwise coprime factors identifies indices with tuples by injectivity and equal sizes.

Over a splitting field use Fourier entries $\zeta^{ij}$ in each factor with a root of full order. Such roots exist since each $X^l-1$ for odd length l has distinct roots and a finite multiplicative subgroup is cyclic (combine maximal prime-power orders by powering and multiplying, then use the root count for their product exponent). Inverse entries are $\zeta^{-ij}$ by geometric summation since odd lengths equal one in the field. Thus convolution is $F\Delta G$ with diagonal $\Delta$ by summing translates, F inverse and G forward tensor transforms. Squaring permutes frequencies by doubling, including diagonal values.

In each paired factor mark a doubling-invariant frequency set of size $a_i$ between $q_i/4$ and $3q_i/4$. Each orbit has size at most half the modulus since on units its length divides the least common multiple of the two even orders of the prime unit groups (cosets partition a group), and on nonunits at most the larger prime. Accumulate orbits until reaching a quarter. Mark also the last $a_i$ physical indices. In either F or the transpose of G locally, the unmarked square minor is invertible by consecutive powers at distinct roots (polynomial root count). Write the matrix as $B+E$ by retaining the unmarked columns and interpolating marked columns from them on unmarked rows. Then B has rank $q_i-a_i$ and E is supported on marked rows times marked columns. This split respects squaring with frequency permutation by uniqueness.

Let $\mu=\sum_i a_i/q_i$, $\eta=1/40$. In each transform expand the d factors, leaving t intact. Terms with fewer than $\mu-\eta d$ E's together have rank $O(Me^{-\Omega(d)})$. Indeed use a physical basis per factor consisting of the unmarked columns and the marked unit vectors, independent by the minor. Such terms land in the span of basis tuples with fewer than that many marked choices. Their fraction is exponentially small by the Loop 1 exponential estimate on independent centered indicators. In the remaining sum discard rows or columns with more than $\mu+\eta d$ marks, costing the same rank by counting indices. Thus on the support of either remaining transform, physical and frequency mark strings differ in at most $4\eta d$ places because they share at least $\mu-\eta d$ marks. Their product through $\Delta$ requires physical strings differing in at most $8\eta d$. For two independent uniform tuples expected distance is at least $3d/8$ by the mark fractions, so the same tail estimate gives the claimed sparse support. All discarded pieces cost at most the sum of the two rank errors by telescoping. The sparse product is binary since squaring only permutes the summed frequencies, preserving all cutoffs. Hence the remainder is binary too and minors preserve its rank.

### Implementation

Take $u=\lfloor r\exp(-\gamma d)\rfloor$ with $\gamma$ sufficiently small so the two costs above are at most u and ru. Per chunk use r scalar features for sparse rows and u for a basis of the residual row space, padding zeros. These jointly require at most $9ru$ position lookups in total, because the sparse support is fixed. Put $w=r+u$. Use $P'=\lfloor p/w\rfloor$ banks of w slots, matching each selected chunk to one bank. Taking $a$ sufficiently small gives $P'-r=\Omega(r\exp(-\gamma d/2))$. Unit demand in the graph lemma gives $O(r\exp(\gamma d/2))$ edges. Gate each feature by assignment, XOR per slot and multiply once by its actual output coefficient for c's color, zero if idle. The per-edge $9ru$ lookup cost gives the claimed saving.

In both constructions a position lookup is a bucket selector tree of $O(n/k)$ leaves. Enumerating subset and seed strings and testing colors by prefix equalities costs only $\mathrm{poly}(b)2^{13r}=o(n)$ per address even with polynomial repetition. Include address literals on both sides of joins by tautologies if necessary. Only lookup paths change under table switches. Even in hybrids each single change is the slot coefficient times a row-only bit, of rank at most one before masking. Other addresses stay zero. Column-independent lookup signatures cost at most their table bits, $O(v)$ by selector size.

**OPEN.** General-mask optimum above the matching range through ratio seven.

**PROVED (finite checks only).** The standalone probe tests small witnesses and identities. The asymptotic conclusions use the proofs above.
