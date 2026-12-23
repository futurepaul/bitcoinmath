# 96W | Disjoint collisions and polynomial search

**PROVED | Conventions.** Logs are binary, exp is natural. Thresholds accept ties, have arbitrary real coefficients, and can be made strict by a bias shift on a finite domain. Count wires with multiplicity. Asymptotics fix depth and size exponent and take sufficiently large n. The results below are independent of external asymptotic claims in the drop notes. For the particular IP target I isolate one hypothesis, the comparison conclusion of 95W §1. The reductions themselves and a table-target version need no certificate theorem.

## 1. EXACT OBSTRUCTION | The cost of the multiway count identity

Let r words have k matched blocks each of length b. On each match take the product of the r parity bits, then XOR the k products. For each fixed r this has linear gate cost at depth three.

**PROVED.** Write $c_i$ for the local counts on one match and $c_S=\sum_{i\in S}c_i$. There is an identity
$$F(c)=\prod_i(c_i\bmod 2)=2^{-r}\sum_{S\subseteq[r]}(-1)^{|S|}(-1)^{c_S}.$$
Each character is one plus twice the alternating sum of all positive count cuts on its union (first sign negative). Form the k positive cuts on the sum of the k products directly from these features and alternate again at the output. This costs $kbr2^{r-1}+k+1$ gates, since each index lies in half the unions. Negations of individual input bits can be folded into affine cuts.

**PROVED | Exact optimum.** For $b\ge4r$, $r\ge2$, the minimum number of union count cuts for real linear decoding of F on one match is exactly
$$\sum_{S\ne\varnothing}\lfloor b|S|/2\rfloor=br2^{r-2}-[b\text{ odd}]2^{r-2}.$$
Indeed add $2^{1-r}(-1)^{|S|} c_S$ to each summand including its coefficient. These drifts sum to zero by cancellation over subsets containing each fixed i. The new first differences vanish at all odd cut levels and are nonzero at even levels. For r=1 every cut is needed. Use k copies for the improved upper bound.

For necessity write the decoded sum as a constant plus $\sum g_S(c_S)$ and subtract the displayed character solution to get functions $h_S$. For nonempty I apply a positive number of forward differences in each variable of I at zero, d differences in all, at most b per variable. This gives
$$\sum_{S\supseteq I}\Delta^d h_S(0)=0.$$
For every $r\le d\le b|I|$ the same d works for every superset of I (give each variable one, then distribute the rest). Descending induction gives $\Delta^d h_I(0)=0$. Since translation is $1+\Delta$, binomial expansion shows $h_I$ is a polynomial of degree below r on its entire interval. A missing cut means a zero first difference of $g_I$. For $r>1$ these zeros solve one of two equations for a polynomial of degree at most $r-2$ with opposite nonzero constant right sides. A nonconstant polynomial thus has at most $2(r-2)$ zeros of the required kind, at most $\lceil b|I|/2\rceil$. A constant can cancel at most one parity class. Each nonzero difference requires a cut at precisely that level. Summing and counting odd-sized subsets proves optimality.

**OPEN.** Superlinear gates with independent dense normals. The exact price is for linear decoding on block unions. Three parties still give linear size.

## 2. PROVED | A quadratic pencil at one Boolean zero per block

Here and in §4 let f be a Boolean table on two k-bit words. Its comparison cost is the least number of arbitrary $[a(x)\ge b(y)]$ votes under a real threshold computing f. Independent bit complements, permutations within sides and output flips preserve this cost by substitution and strictness. Give the two n-bit words k consecutive length-$b=\lfloor n/k\rfloor$ blocks on each side, ignoring tails. Apply f to their parity bits. In this section each data bit is first ANDed with its own input mask. A selector can choose k and be fixed before the argument.

**PROVED | Choice of target.** Assume comparison cost above $n^s$, fixed $s\ge1$. For a self-contained example take $k=\lceil(s+3)\log(2n)\rceil$ and the lexicographically first qualifying truth table. Indeed for $m=2^k$ there are at most $(2m)!$ comparisons by sorting, putting the right side first on ties. For $u=\lfloor n^s\rfloor$ votes, top functions admit integer weights and bias bounded by $(u+1)!$. Make the inequalities on all vote patterns strict and rescale to slack one. If tight normals fail to span, move perpendicular to them to the first new tight constraint in a finite direction (one exists since all augmented patterns span). Repeat and clear the absolute determinant in the resulting square system. Determinant expansion gives the stated bound. With dummy votes the log count is at most
$$2um\log(2m)+(u+1)\log(2(u+1)!+1)<m^2$$
for large n. Exhaustive search defines f but gives no polynomial-time claim. For IP use instead the explicit hypothesis that its comparison cost is at least $2^{c k^{1/4}}$ for some fixed $c>0$ at all sufficiently large k. Then $k=\lceil C\log^4(2n)\rceil$, $c C^{1/4}>s$, works. All IP conclusions using this input are implications.

**PROVED | Gate theorem.** For each prime p in a fixed finite list of distinct primes allow $t_p$ common polynomials of degree at most two over its field in all data bits. Each bottom vote may be an arbitrary function of all their values, the masks and selector, and at most d additional data bits in fixed positions depending on that vote ($d\ge1$). Thus both residue pencils and dense real threshold combinations of their lifted features with arbitrary local errors are allowed. Allow two threshold layers above them with skips. The number of middle gates plus distinct extra votes at the top is at most $n^s$. Index the list by $i=1,\dots,l$, set $B_{l+1}=1$ and backwards
$$a_i=1+(p_i-1)t_{p_i}(2kB_{i+1}+1),\qquad B_i=a_i B_{i+1},\qquad B=B_1.$$
If $B\le b$, the number of bottoms is at least $b^2/(d^2 B^2)$. More precisely $\sum_g d_{g,L} d_{g,R}\ge (b/B)^2$ for the two residual support sizes. This includes mixed binary and ternary families. A single ternary pencil takes only $1+(4k+2)t_3$ positions per block.

Sample B positions uniformly without replacement independently in each block. The expected number of gates with residual hits on both sides is at most $(B/b)^2\sum d_{g,L}d_{g,R}$ by side independence and union bounds. If below one choose samples with no such gate.

Initially each sampled position is a separate Boolean variable, all other data zero. Process primes in order. At stage i pack the $B_i$ variables per block into $B_{i+1}$ bundles of $a_i$ each, with $p=p_i$.
For a current pulled-back quadratic Q use $q=Q-Q(0)$, with bilinear polar $P(v,w)=q(v+w)-q(v)-q(w)$. Process bundles in any order. In each choose a nonempty Boolean support vector v with $q(v)=0$ for every current q and $P(v,w)=0$ for each q and each earlier vector w of this stage. These equations vanish at zero and have total degree at most $t_p(2+2kB_{i+1}-1)$. For their left sides $\ell$, the polynomial $\prod(1-\ell^{p-1})$ is the common-zero indicator (multiplication by a nonzero field element permutes nonzeros). Its degree is below $a_i$. If only zero solved them on the Boolean cube, its multilinear reduction would equal $\prod_j(1-x_j)$, impossible by degree. Multilinear uniqueness follows by evaluating successively on increasing supports. This also works for an empty equation list.

Switch v on or off as one new bit. Every selected vector has disjoint support and all pair cross terms vanish, hence all p-forms become constant simultaneously. Earlier fields stay constant under further substitution and later forms remain quadratic. Finally mask one surviving original position per block. Fixing masks now creates no new data dependence. Every bottom is local to one side, so each middle threshold compares two local scores. Local skips also cost one vote apiece (count distinct bottom skips at the top in the comparison budget). The resulting comparison contradicts the hypothesis.

**PROVED | Budget clarification and extension.** The budget holds for total size bounded by $n^s$ including input nodes. Raise s by two when selecting f for circuits of size $n^s$ excluding input nodes.

With $t_3=\lfloor n^{1/8}\rfloor$, $d=\lfloor n^{1/8}\rfloor$ alone the conditional IP bound is $\Omega(n^{3/2}/\log^{16} n)$. One can also admit r shared integer linear data forms bounded coefficientwise by H. Start the backwards recursion at $B_{l+1}=u$ where $2^u>(2nuH+1)^r$. After the prime stages collide the joint linear totals separately within each block on its u variables, by the displayed box count (each new coefficient is at most nH in magnitude). Use the two assignments as the endpoints of one bit. Already constant forms remain constant, and one differing position per block gives the required parity up to complements. This allows arbitrary real combinations of all the common features. **OPEN** A superlinear lower bound for independent unrestricted normals.

## 3. EXACT OBSTRUCTION | A branching and precision barrier for search

Consider a finite rooted search on the $M\ge2$ scalars $4^i$, $0\le i<M$. Each internal node partitions its reaching scalars into at least two nonempty children, with no order requirement. For fixed integer $D\ge0$, at a node of arity a, for every assignment of labels 0 or 1 to children suppose a complex $b\times b$ matrix polynomial A of degree at most D in the scalar satisfies on every reaching x
$$A(x)=\mathrm{label}(x) I_b+E_x+R_x,\quad \|E_x\|_{\rm op}\le1/8,\quad \mathrm{rank}(R_x)\le r.$$
Sizes and r may vary by node. Suppose $\sum r/b\le1/8$ on every path, each leaf has at most W points, and the depth is at most T. Then
$$a\le 4(D+1),\qquad M\le (W+TD)[4(D+1)]^{(D+2)/8+1}.$$
This tests a universal child merger even just on scalar multiples of identity. It allows unbounded coefficients, nonnormal errors, and different polynomials for different labels. Limits with vanishing extra error work as well by taking slack below $1/4$ in place of $1/8$.

**PROVED | Arity by a divided-difference matrix.** Choose $2m=2\lfloor a/2\rfloor$ distinct child representatives, in order $x_1<y_1<\cdots<x_m<y_m$, labeling x's one and y's zero. There are positive diagonal scalings making $1/(x_i-y_j)$ orthogonal. Indeed
$$\prod_i(z-x_i)/\prod_j(z-y_j)=1+\sum_j c_j/(z-y_j)$$
has positive residues by interlacing (subtract the simple poles and take infinity). Evaluating at distinct x's and subtracting proves orthogonality of rows weighted on the right by $\sqrt{c_j}$, then normalize rows. Call the result U.

The block matrix with blocks $U_{ij}(A(x_i)-A(y_j))$ has rank at most bD. Strip the two invertible scalings. Each divided monomial difference of degree d is $\sum_{h=0}^{d-1}x_i^h y_j^{d-1-h}$, giving at most D block columns in a factorization, including the zero-polynomial case. On the other hand the label part is $U\otimes I_b$, the norm errors are two block diagonals times this unitary on opposite sides, of combined norm at most $1/4$, and the rank errors cost at most $2mr$ by the same factorization. Hence $bD\ge m(b-2r)$ by invertibility before rank errors. This implies the arity bound.

**PROVED | Per-level charge.** At a node let the child containing the smallest x take label one, the rest zero. If there are at least D+1 other points outside this child, interpolate A at x from D+1 such points $z_0<\cdots<z_D$. The Lagrange weights have absolute sum at most
$$\prod_{j\ge1}(1-4^{-j})^{-2}\sum_{i\ge0}4^{-i(i+1)/2}\le(3/2)^2(4/3)=3.$$
Indeed each earlier factor for node i costs at most $4^{j-i}/(1-4^{j-i})$ for $j<i$, each later one at most $1/(1-4^{i-j})$. Use $\prod(1-u_j)\ge1-\sum u_j$ here. The identity then differs from a sum of D+2 rank-r terms by norm at most $4/8<1$, forcing $r/b\ge1/(D+2)$. In the slack version use strict error below $1/4$.

At other nodes follow only the smallest point's child, dropping at most D points there. Each retained path has at most $(D+2)/8$ charged branchings. Suppress unary nodes. The retained tree has at most $[4(D+1)]^{\lfloor(D+2)/8\rfloor}$ leaves by induction, and at most T times this many dropped batches, by charging each unary node to a descendant leaf. This proves the stated estimate, including $D=0$ if no branching is possible.

**EXACT OBSTRUCTION | Consequence.** If $\log M\ge L$, $W,T\le 2^{o(L)}$, then $D=\Omega(L/\log(2L))$ (immediate for $D\ge L$, otherwise take logs). Thus a calculation that reserves $\Theta(L)$ log-rank units per degree and has only $O(\sqrt h)$ available requires $L=O(h^{1/4}\sqrt{\log(2h)})$ by substitution. This even allows reuse of degree across levels. It applies to the stated universal polynomial mergers with additive rank losses on a geometric test grid, including variable branching. It does not bound specialized mergers on the actual score set, or those with side information or nonadditive rank losses. **OPEN** Improving the comparison exponent itself.

## 4. PROVED | Simultaneous collision repair before the next layer

We use the product of margins from 000147. A bad gate can lose all its large coefficients to the exceptional set. Charge only a matching of its surviving conflicts. Bounding the load of **disjoint** sampled pairs avoids any independence assumption on overlapping gate supports.

**PROVED | Margin lemma.** On at most $2n$ bits put $L=\lceil\log(4n)\rceil$. For strict affine scores a and integral $u_a\ge100L$, let $D=L\sum u_a$. Some vertex has $|w_{ai}|<40|a|/u_a$ for every score outside a common set of at most $20D$ positions. Here w measures the change per bit flip. Zero dimensions or empty lists are immediate.

For each a give one slot per power of two r up to the dimension. A slot buys r nonzero positions or none, disjoint across slots. Let $b=u_a\min|w|/20$ on purchases, zero otherwise. Maximize
$$\log\sum_v P(v)-\sum_{\rm buying}u_a,\qquad P=\prod_{\rm slots}(a^2+b^2)^{u_a}.$$
Under normalized P the expected new/old ratio upon removing or feasibly adding one purchase is at most $2^{-u_a}$ or $2^{u_a}$ respectively. Thus buyers have $|a|\le2b$ except mass $(5/8)^{u_a}$, and a specified feasible addition has $|a|>b/2$ except mass $(2/5)^{u_a}$ using its proposed b.

For $z=a+ib$, $u=u_a$ take the realification of $(z^{u-j}\bar z^j)_{j=0}^u/\sqrt{u+1}$ and tensor over slots. This vector has squared norm P and degree at most D. Its squared flip distances summed over positions and vertices total at most $4D\sum P$. Indeed in the orthogonal basis of products of bit signs, each monomial after multilinear reduction flips on at most D positions. For a purchased flip of size d on buyer success the argument change t satisfies
$$1/|\sin t|=|z||z'|/(bd)\le5b/d+\sqrt5\le(u+1)/2.$$
The slot cosine $\sin((u+1)t)/((u+1)\sin t)$ by geometric summation thus has magnitude at most half. Cosines multiply, so perpendicular projection costs at least $3P/4$. Each bought position costs at least $(2/3)\sum P$ on summation. Thus at most $6D$ positions are bought.

Discard bought positions and per score twice its largest purchase size in heaviest unsold nonzeros (one if none, truncate to availability), at most $19D$ total. Require addition success for every feasible off slot buying its heaviest r unsold positions. It suffices to consider dimension above $20D$ (otherwise discard all), so at most $2n$ slots and a union bound works. Each surviving nonzero of unsold rank in $(r,2r]$ has this slot off and feasible. Addition success proves the lemma.

**PROVED | Enhanced first step.** Work with two words of N=kb positions each, $N\le n$, keeping n and L fixed. At depth $3+r$, $r\ge1$, count wires entering layers 1 through $1+r$, with layers by longest path and skips allowed. Suppose first wires $\le AN$, all counted wires $\le BN$, $1\le A\le B$. Write d for first gate support size, f for its fanout to counted layers. Assume only
$$\sum d^3\le A^3 N,\qquad \sum df\le ABN.$$
Both follow from first fan-in at most A. Take $p=2^{-36} A^{-3/2} L^{-4}$ and assume $pb\ge1024 k$. A restriction keeping at least $\lceil k/2\rceil$ matched pairs with $\lfloor pb/4\rfloor$ positions per side per kept block makes every first gate constant or a literal. New first wires are at most $64pABN$.

Designate as unavailable any i with $\sum_{g\ni i}d_g^2>2^{12}A^3$, at most $N/4096$ positions by the cubic hypothesis. Fix them to zero. Recompute supports, so all bounds persist. Mark the heaviest $\min(d,h)$ positions per gate, $h=\max(2,\lceil\sqrt A\rceil)$. Sample every position independently at rate p, ignoring unavailable samples. Break all weight ties by index. If two or more marked positions of a gate are sampled delete its sampled marked positions. Expected such deletions, by ordered pairs, are at most $p^2 hAN$. For the remaining sample write J for the hits per gate. Then
$$E\sum_{J\ge2}J\le p^2\sum d^2\le p^2 A^2 N$$
by Cauchy with first and third moments. Charge direct sampled input wires into later counted layers and all counted fanout of hit gates. Expected charge is $\le pBN+p\sum df\le2pABN$.

For each available i, consider pairwise vertex-disjoint sampled pairs, each assigned to a gate containing that pair and i (repeated gates allowed). The chance of a list of length $q=10L$ is at most
$$\left(p^2\sum_{g\ni i}d_g^2\right)^q\le(2^{12}p^2 A^3)^q,$$
by counting ordered choices before sampling and using independence only on disjoint endpoints. This bound holds even if i is an endpoint. Simultaneously exclude such lists for all i. Also require the three preceding random costs (marked deletions, sum of J on collisions, charge) at most 32 times their displayed bounds. Require initial samples before exclusions at least $pb/2$ in each block and at most $pN/32$ unavailable samples overall. The combined failure probability is at most $2n(2^{12}p^2 A^3)^q+3/32+8k/(pb)+32/4096<1$ by union, variance and Markov.

For every $J\ge2$ enumerate both choices on the heaviest hit, setting other hits provisionally zero. Use the lemma on all available positions outside the remaining sample, including deleted marks, for these two scores with $u=1000(L+J)$. Its exceptional set E has
$$|E|\le 2^{22}L^2 p^2 A^2 N.$$
Indeed $L+J\le2LJ$ and the sum of J was bounded above. Each such gate has $d>h$ since at most one marked hit remains. If any marked position outside the remaining sample and E is available to the lemma, it dominates all hits except possibly the heaviest. At the lemma vertex the cost of restoring all other hits is below $40J/u$ of the absolute score. Thus this gate depends on at most the heaviest hit.

For the failing gates take a maximal matching of pairs of remaining hits lying together in a failing gate.
Each matching edge charges at least $h-1\ge h/2$ marked positions in E of a witnessing gate, and no position gets q charges. Delete endpoints, costing at most
$$4q|E|/h\le 2^{28}L^3p^2 A^{3/2} N\le pN/32.$$
Maximality leaves at most one hit per failing gate. Set endpoint values to zero and all available positions outside the pre-matching sample at the lemma vertex. Good gates retain the earlier guarantee. Total losses including unavailable and marked deletions are below $pN/8$, so fewer than half the pairs can fall below $pb/4$ on either side. Trim by further fixing, and substitute literals. Every wire entering the next layer is covered by the charge, as claimed.

**PROVED | Later steps without moment hypotheses.** Use $p=2^{-48}A^{-2}L^{-4}$ under the same block condition. On all first gates with $d>H=2^{24}AL^2$ use the lemma with $u=\lceil1000(L+pd)\rceil$. Then $D\le1001LAN(L/H+p)$ and $20D<N/512$. Sample all positions as before, removing exceptions. By $E2^J\le\exp(pd)$ before removal all designated gates have $J\le10(L+pd)$ except probability $\le n 2^{-10L}$ (there are at most $AN/H\le n$). Thus all freeze by the margin at the vertex when nonsampled bits are fixed there. Delete sampled endpoints of all pairs in smaller gates, expected cost $\le p^2 HAN$. Direct and smaller-gate hit charges have expectation $\le2pHBN$. Take these two costs within 32 times the bounds. Sampled exceptions cost at most $pN/32$ except probability $\le32/512$ and block starts fail with probability $\le8k/(pb)$. These estimates coexist by union, again losing below $pN/8$. Hence the same trimming works with next first wires at most $64pHBN$.

**PROVED | Terminal step.** At depth three let bottom wires be $W\le2^{-32}b^2/L^2$, $b>2k$. Sample a single left position per block independently. For a support d write T for hits and J for hits among its heaviest $\min(d,b)$ positions across both sides. For touched gates enumerate all $2^J$ head choices, putting other hits provisionally zero. Give each score on the remaining positions $u=\lceil1000(L+T+d/b)\rceil$. Independence gives $E2^J\le\exp(1)$ and at most twice that conditional on hitting any specified left position by removing its block. Thus $E[T2^J]\le2\exp(1)d/b$ (covering $L$ via $1[T\ge1]\le T$), and $(d/b)E2^J\le\exp(1)d/b$. Consequently $ED\le 20000 L^2 W/b$ in the lemma. Fix a sample with $D<b/100$. Any nonhead hit is dominated by a nonexceptional remaining head position since $k+20D<b$.

Sample a nonexceptional right position per block independently. Its hit count Z per touched gate satisfies $E2^Z\le\exp(2d/b)$, so simultaneously $Z\le10(L+d/b)$ is possible by union over $\le W\le n^2$ touched gates. Fix the rest at the lemma vertex. Restoring nonhead hits and varying right bits spends below $40(T+Z)/u<1$ of each applicable margin. Thus every touched gate is left-only and all others right-only, yielding a comparison circuit as in §2.

**PROVED | Composition.** Use matched parity blocks without masks, allowing offsets and fixed discarded pairs. For IP each lost pair gives just a constant contribution. For a table version one needs hardness on all remaining subcubes with $\lceil k/2^r\rceil$ matched pairs. Such tables exist for $k=\lceil 2^r(s+3)\log(2n)\rceil$ by §2. Each fixed restriction of a uniform table is uniform. There are at most $5^k$ choices (retain or four settings), and the failure probability per restriction is at most $2^{-m^2/2}$ for large n by §2 with m the number of strings per remaining side. For IP choose C larger by $2^r$. Budget total circuit size and skips as in §2.

Start $N_0=k\lfloor n/k\rfloor$, $A_0=B_0=X\ge1$. For either step set
$$A'=2^{36}ABL^2,\qquad B'=16 B/p,\qquad N'\ge pN/16.$$
These cover both charges and the unchanged bound BN on total counted wires after removing a layer, with original layer labels shifted down one. In particular $N'B'\ge NB$. Starting $(a,b',c,d)=(1,1,0,0)$ for powers of X in A,B then powers of L in A,B, update by
$$(a+b',\ \lambda a+b',\ c+d+2,\ \lambda c+d+4)$$
with $\lambda=3/2$ for the first enhanced step, 2 thereafter. Constants are given by the displayed updates at $X=L=1$. Write final $A_r=C_r X^a L^c,B_r=F_r X^{b'} L^d$, $e=a+b'-1$. If
$$N_0\ge 2^{36} C_r F_r X^e L^{c+d+2}k^2,$$
then $N_i\ge N_0X/B_i\ge2^{36} A_i L^2 k^2$ throughout by monotonicity, and $p_i N_i=16 N_i B_i/B_{i+1}\ge 1024 k^2$ before each step. This ensures every block condition and terminal contradiction.

Thus counted wires exceed $XN_0$ under the two first-layer moment conditions at scale X, for
$$X=\left(\frac{n}{2^{38}C_r F_r L^{c+d+2}k^2}\right)^{1/e}.$$
At depth four this is a $9/7$ wire exponent up to logs ($e=7/2$), at five $11/10$ ($e=10$). Fixed larger depths improve as well since both coordinates increase strictly with the second coordinate after one more update. **OPEN** Removing the cubic incidence and fanout assumptions. The list argument uses both in controlling the reserve losses and the next layer's cost respectively.

## 5. EXACT OBSTRUCTION | Gap loss and support-free prediction

Let the difference of two weight laws have generating polynomial
$$c\,U(x)\prod_{i=1}^g \alpha_i(x^{a_i}-x^{b_i}),$$
with $0<|c|\le1$, U a probability polynomial nonzero at a primitive root of each order through n, $0<2|\alpha_i|\le\rho<1$ for fixed $\rho$, and $1\le|a_i-b_i|\le n^C$ for fixed C. If the weight residues match separately for each such order, every SYM gap is at most $\rho^{n^{1-o(1)}}$. This covers the single changed band of 95W §5 with the flexible pairs ($\alpha_i=1/128$, untouched biased Bernoulli factors have no unit zeros), even with arbitrary pairing choices.

**PROVED.** Each order divides some difference by evaluation. For every $\gamma>0$ the divisor count of d is at most $K_\gamma d^\gamma$. In the prime factorization use $e+1\le2^e\le p^{\gamma e}$ for large primes, multiplying the finitely many other suprema of $(e+1)p^{-\gamma e}$ into K. Hence $g\ge n^{1-C\gamma}/K_\gamma$. Absolute coefficient sums multiply submultiplicatively by expansion, giving the claim. Cancellation between several changed bands is outside this argument.

**PROVED | Unknown support.** For any M votes on uniform n bits, after $2t$ adaptive exposures ($1\le2t\le M$), the observable conditional mean of their weight S predicts it with mean squared error at most $nM^2/t^2$. Only joint readings with two more votes are needed. First greedily maximize expected conditional binary entropy of the next vote for t steps. The sum of these gains is at most n by multiplying conditional probabilities along each transcript (each positive leaf mass is at least $2^{-n}$). Maximum expected entropy decreases by concavity, so the sum of expected conditional vote variances is then at most $Mn/t$ and stays so by total variance. Binary entropy dominates variance by $-\log p\ge1-p$.

For t more steps greedily maximize reduction of $V=E\,\mathrm{Var}(S\mid\text{transcript})$. Within each fiber exposing bit i reduces variance by squared covariance with S divided by bit variance, zero for constants, by affine regression on a bit. Covariances sum to conditional variance. Thus by Cauchy over fibers and bits the best reduction is at least $V^2t/(M^2 n)$. Until V vanishes its reciprocal increases by at least $t/(M^2n)$ per step, proving the estimate. Greedy choices are global indices, and all these quantities use only exposed outcomes jointly tabulated with up to two additional votes.

At $t=\lfloor cM/n\rfloor$ for fixed positive c and $M\ge n^3$, indistinguishable laws agree to $O_c(n^{-1/2})$ on piecewise-linear $[0,1]$-valued tests of Lipschitz constant $n^{-2}$ by Cauchy around their common predictor. **OPEN** Arbitrary SYM, even constant gap, beyond the product obstruction.

## 6. PROVED | Counting by predicting and checking entire intervals

On n bits split into rows and columns of sizes $R=2^{\lfloor n/2\rfloor}$ and $Q=2^{\lceil n/2\rceil}$. Use polynomially many polynomial-bit rational halfspaces. Score S is their unweighted count (SYM) or polynomial-bit rational weighted sum (THR), including bias. Supply a nonempty polynomial list of column orders enumerable in $Q\,\mathrm{poly}(n)$ time each. For each row let k be the minimum over these orders of consecutive constant-score pieces; write K for the sum of these minima. Exact counting takes
$$(R+Q+K)\,\mathrm{poly}(n)$$
time. In particular $K\le2^{n-n^\delta}$ for fixed $0<\delta<1$ suffices for a superpolynomial saving over exhaustive evaluation regardless of the gate exponent. For example, with Q=R, a vote comparing the binary integers indexing row and column gives at most two pieces per row despite Q distinct score rows. Add arbitrary complementary vote pairs under SYM. Their sums are constant even with unrelated normals across pairs.

**PROVED.** For each row and order bisect the column list recursively. Predict a constant v at a node from its first value. Certify it by testing whether the interval sum of $(S-v)^2$ vanishes. If so apply the top once with interval multiplicity. Otherwise split. Run the orders in parallel per row, stopping at the first completed tree. At each depth every failed interval contains an internal change, so the best tree takes at most $1+2k\log Q$ nodes. For batch implementation double a per-row node budget starting at one, retrying every order breadth first for unfinished rows. Even charging a full budget to all participating orders gives the same bound up to polynomial factors by geometric summation. A tree fits by budget $2Q$.

At one breadth level batch all requests. Expand the squares. Each vote-pair term counts columns in the interval satisfying two lower bounds on their respective column scores, with row-dependent thresholds. Single votes use a dummy test. On each order's balanced interval tree decompose each requested interval into at most $2+2\log Q$ canonical nodes by splitting boundary paths. At each node sort its columns and requests by first score descending, inserting ties before querying. Maintain frequencies of inserted second scores in a balanced tree on sorted ranks, summing a suffix by the same interval decomposition. For h requests this costs $(Q+h)\,\mathrm{poly}(n)$ time, since columns occur once per level. Squared-sum arithmetic has polynomial bit length by common denominator products. There are polynomially many batches and pairs. This proves the algorithm.

**PROVED | Separation.** Even n, $Q=R$. For IP and H supplied orders ($1\le H\le Q/8$), $K\ge Q^2/(32H)$. Divide each order into consecutive groups of length $b=8H$, last possibly shorter. Projection onto group constants has dimension at most $Q/(8H)+1$. Normalized sign rows of IP are orthonormal by cancellation on a differing bit, so summed squared projection lengths across all rows and orders are at most $Q/8+H\le Q/4$ by expanding in orthonormal bases.
Thus at least half the rows have squared projection at most half in every order. Only groups containing a change can contribute squared residual, at most $b/Q$ each by comparison with zero. Score changes include output changes, proving the bound. IP lies in $E^{NP}$ by direct evaluation.

**OPEN** General subexhaustive CAPP past the stated exponents and unrestricted SYM circuit lower bounds. This result restricts joint score variation, with polynomial-bit rational weights.
