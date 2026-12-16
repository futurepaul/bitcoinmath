# Bet 5 · The Blind Permutation

## Compatibility ledger at entry

1. **Upstream.** A uniform, explicitly evaluable and invertible even permutation $P_N$ of the $N$-cube. A clean implementation has arbitrary restored zero ancillas, free affine wiring and $t$ Toffoli toggles. We lower-bound the minimum $T_{\rm clean}$ in this model.
2. **Downstream.** For every nonconstant scalar $h$ computed on the outputs by at most $k$ binary ANDs with arbitrary affine masks, some binary input moment of degree at most $r$ must be nonzero. Constant readouts must vanish. This is the cheap union used in 15C. A circuit implementing $P$ too cheaply would supply a common nonconstant signal from the two ends. We need no reconstruction of every exterior coefficient.
3. **Composition.** Pay for all rows, the actual addresses on the same $N$ wires, all changed edges including the returns, parity, and a deterministic polynomial-time algorithm in both directions. With $j=N-r-2$, the target price is $N+j+k=2N+k-r-2$.
4. **Adversaries.** Test the Cave 118 / 15C shared-header price $2.0733N-3$, its disjoint three-cycle volume cap near $2.101378N$, full Moore injection at $2.160964N$, and the filtered Moore row-only benchmark $2.1904164N$. Also test a cheap invariant of the actual matching. Random degree-three detection approaching $3N$ in 14B is an existence comparison.

**Verdict — ESCALATE.** I get a paper construction for all sufficiently large $N$ with

$$
 T_{\rm clean}(P_N)\ \ge\
 2N+\lfloor .602N\rfloor-\lfloor .3409N\rfloor-2
 \ \ge\ 2.2611N-3 .
$$

The central change is to use one long cycle, with at most one additional transposition. Whole stretches of that cycle force equality of the signal. A small set meeting affine flats supplies the outputs at which equality still has to be checked. The return edges all start in a set where the tests vanish. Many edges and rows use the same words. A local polynomial test makes this possible on the original cube.

There is a nontrivial existence argument **inside blocks of length $O(\log\log N)$**. Exhaustive deterministic construction there is polynomial in $N$. This gives no practical starting width. The [probe](probe_leap16e.py) checks the numerical inequalities, small exact matchings, and individual parts of the proof. The asymptotic claim is a paper proof.

## 1. First attack the distinction

Write $m(f,h)=\sum_x f(x)h(Px)$ in $\mathbb F_2$. Exchanging the current partners $u,v$ of inputs $a,b$ changes it by

$$
 (f(a)+f(b))(h(u)+h(v)).
$$

In particular, the second swap touching $b$ has to use its **new** partner. A cycle on the ordered list $x_0,\ldots,x_{l-1}$ is obtained from the identity by swapping the partners at consecutive inputs in that order. Equivalently its total change is
$\sum_i f(x_i)(h(x_i)+h(x_{i+1}))$ with cyclic indices.

The cheapest obstruction is a partition into cycles on which a cheap bit is constant. At $N=8$ take the 92 nonzero words of weight at most three. Split them by $Y_0Y_1+Y_2Y_3$, order each part by its integer value with bit zero low, and cycle each separately. The lengths are 78 and 14, so parity passes. **Every** input moment through degree three misses that nonconstant two-product signal. The moment matrix on positive degrees through three has rank 90. A second matching of the same rank on the same 92 words detects every two-product signal (§8). Rank and moved volume alone cannot distinguish the two.

This suggests forcing a putative invariant to be constant on one large chain and then proving that it must take the same value at each remaining test point. We will use the following two properties of cheap functions.

* A scalar computed by $k$ ANDs has degree at most $k+1$. More generally a product of $b$ currently available signals after $k$ products has degree at most $b+k$. Expand in the last helper, use idempotence to keep at most one occurrence, and replace it by its two operands. This proves the assertion by induction.
* Through **each** word there is an affine flat of codimension at most $k+1$ on which the scalar is constant. Going through the gates, restrict one affine operand on the current flat to its value at this word. All computed helpers remain affine there. Finally fix the affine readout. Different words can give different flats.

The second statement lets the proof work for $2k>N$. There is no $2k$-variable Moore map in this construction.

## 2. One matching and its moments

Let $H$ be a set of output words, $X$ a disjoint set of input words, and $S\subset X$ a set of centers. All are subsets of the **same** cube. The following are sufficient.

* $H$ meets every flat of codimension at most $k+1$.
* For each $x\in S$, every such flat through $x$ meets $X\setminus S$.
* $|S|\ge |H|-1$, $|H|\ge2$ and $X\setminus S$ is nonempty.
* Degree-$\le r$ input polynomials vanishing on $H$ can prescribe arbitrary values on $X$, and $r+k+1<N$.

Order $H=(y_0,\ldots,y_{m-1})$. Use the first $m-1$ centers $x_1,\ldots,x_{m-1}$. List **all** unused members of $X$ as $B$, the main chain. Cycle the list

$$
 B,\ y_0,\ x_1,\ y_1,\ \ldots,\ x_{m-1},\ y_{m-1}.
$$

If its length is even, split off the last two entries as their own cycle. The total permutation is even in either case. Everything outside is fixed. The edges from $X$ are unchanged by the split. All edges from $H$, including both affected return edges, will be multiplied by zero.

For any admissible test $f$ vanishing on $H$, and $\deg h\le k+1$, the identity contribution vanishes by the degree bound for cube sums. Thus

$$
 m(f,h)=\sum_{x\in X} f(x)\,[h(x)+h(Px)]. \tag{1}
$$

If all these moments vanish, the interpolation property forces $h(x)=h(Px)$ at every $x\in X$. All of $B$ and $y_0$ have a common value. For cheap $h$, a center has that value too, by its constant flat and the second property. Hence so does every $y_i$. The first property now forces $h$ constant everywhere. The proof uses the actual final permutation.

A center only needs one word, even if many rows use its edge. The other endpoint needs no copy for the inverse. Each test polynomial in (1) is a binary row of the detector. In particular, triangular elimination in this equation is a proof of detection and costs no words in the matching.

## 3. Parameters and local tests

Use base-two entropy $h_2$, and put

$$
 p=.602,\quad \tau=.60201,\quad s=.1469,\quad b=.1643,\quad
 u=1-2s,\quad \gamma=.793,\quad M=1000,\quad
 a=.34085,\quad \rho=.3409 .
$$

Take $k=\lfloor pN\rfloor$, $r=\lfloor\rho N\rfloor$. The strict inequalities we will use are

$$
\begin{aligned}
 p<\tau &< \min\{h_2(s),\ s+u h_2(b)\},\\
 s+u h_2(2b)&<\gamma,\\
 \tau+(1-\tau)/M &<1-\gamma/2,\\
 s+2u b(1-b)&<a<\rho<1-p .
\end{aligned} \tag{2}
$$

The two entropies in the minimum are about .6020278721 and .6020444808. The next entropy is .7920063559. The two sides in the third line are .60240799 and .6035. The distance expression is .3408303023. The verifier bounds logarithms by rational intervals.

Use blocks of length $L=\lfloor(\log_2\log_2 N)/2\rfloor$, ignoring a final shorter tail for the cost. All assertions about this choice are eventual. Write $t=\lceil\sqrt L\rceil$. The same ordered list of $L$ binary polynomials $Q_1,\ldots,Q_L$ of degree at most $D=\lceil 3\log_2(L+1)\rceil$ is used on each block. Let $z(w)$ be the number of leading zeros of their value word, with $z=L$ allowed. Define

$$
 c(w)=L-z(w),\qquad C(y)=\sum_{\rm full\ blocks} c(y_i),\quad
 H=\{y:C(y)\le \lfloor\tau N\rfloor\},\quad
 X=\{x: |x|\le\lfloor aN\rfloor,\ C(x)>\lfloor\tau N\rfloor\}.
$$

Here $|x|$ is Hamming weight. The required local properties are as follows.

1. For $0\le j\le L$, at most $2^{j+t}$ words have $c\le j$. Every affine flat of codimension $j$ contains a word of cost at most $j+t$.
2. $z(0)\le t$. At least half of the candidate centers in §4 are good in the sense specified there.

**Separating a point from the returns.** For $x\in X$, take one factor $Q_{z(x_i)+1}$ on each block of positive cost and multiply them to obtain $q_x$. At $x$ this equals one. Wherever it equals one every selected block has cost at least its cost at $x$, so the product vanishes throughout $H$. Its degree is at most $DN/L=o(N)$. Use

$$
 f_x(w)=q_x(w)\prod_{j:\,x_j=1}w_j .
$$

On $X$ its evaluation matrix, in order of increasing weight, is triangular with diagonal one. Its degree is at most $aN+o(N)\le r$. This proves interpolation. In general a row sees many later words. The polynomial uses no field address, orientation code or extra row tag.

**Make the sharing literal.** Put $A_0=\lfloor aN\rfloor$. There is also an explicit dual polynomial

$$
 E_x(w)=q_x(w)\sum_{\operatorname{supp} x\subseteq J,\ |J|\le A_0}\prod_{j\in J}w_j .
$$

On the weight ball this sum is zero unless $x=w$, by summing all intermediate subsets between $x$ and $w$. Thus $E_x$ reads exactly the edge change at $x$ in (1), with the same degree bound. It is zero on $H$. Set $F=\sum_{x\in X}E_x$. Use the actual rows $F$ and $F+E_x$ for $x\in X$. They recover every edge change by addition, and any two distinct rows of the second kind share $|X|-2$ active inputs. Each input in $X$ contributes to $|X|$ rows. No input stores a tag selecting any one of them. This is $|X|+1$ readings of rank at most $|X|$. One dependent reading can be dropped.

For evaluation at $w$, only $x\subseteq w$ in support order contribute. The subset sum for each such $x$ is
$\sum_{j=0}^{A_0-|x|}\binom{|w|-|x|}{j}\bmod 2$.
To evaluate $F$ in polynomial time count the eligible $x$ by total weight and total cost, block by block. Require local support containment and the local factor of $q_x(w)$ equal to one in each block. Combine the counts by addition of the two indices and apply the displayed binomial sum for each final weight. This uses only polynomially many states. A dense change of row basis alone would earn no rate improvement. The key savings come from the single chain and the proof below that its missing return measurements are harmless.

**Size and hitting.** For each vector of block costs with sum at most $\tau N$, property 1 gives at most $2^{\tau N+t\lfloor N/L\rfloor+L}$ words counting the tail. There are at most $(L+1)^{\lfloor N/L\rfloor}$ vectors. Hence $|H|\le2^{\tau N+o(N)}$.

In any nonempty flat, project the current solution space to its first remaining block, choose a feasible block value, then pass to the fiber. If the projection has codimension $j_i$, the remaining codimension drops by exactly $j_i$ by dimension subtraction. Use property 1 on each projection. Total cost is at most $k+1+t\lfloor N/L\rfloor<\tau N$ eventually. This also implies $|H|\ge 2^{k+1}$ by fixing $k+1$ coordinates.

## 4. Centers with paired changes

Within one full block make $g=\lfloor\sqrt L\rfloor$ successive groups of length $l=\lfloor L/g\rfloor$. Put exactly $w=\lfloor sl\rfloor$ ones in each group and zeros on the remainder. There are $\binom lw^g=2^{h_2(s)L+o(L)}$ candidate centers. We use the elementary binomial estimates $2^{l h_2(w/l)}/(l+1)\le\binom lw\le 2^{l h_2(w/l)}$, obtained from the modal term for bias $w/l$.

For a fixed candidate $x$, pair each one in group $i<g$ with a different zero of group $i+1$, in position order. These pairs are disjoint. There are $A=(g-1)w=sL+o(L)$ pairs and $U=gl-gw-A=uL+o(L)$ unpaired zeros in the groups. Define $\mathcal B_x$ to consist of arbitrary simultaneous flips on the two positions of any selected pairs, plus a choice of exactly $\lfloor bU\rfloor$ unpaired zeros to flip. The last group's ones and remainder are left alone. These are **difference vectors**, used only in the proof. Put $\mathcal D_x$ equal to the nonzero vectors formed by arbitrary pair flips and at most $2\lfloor bU\rfloor$ unpaired flips. Then

$$
 |\mathcal B_x|=2^{(s+u h_2(b))L+o(L)},\qquad
 |\mathcal D_x|\le 2^{(s+u h_2(2b))L+o(L)} .
$$

Every nonzero difference of samples belongs to $\mathcal D_x$. Adding such a difference to $x$ increases weight by exactly the number of unpaired flips. With no unpaired flips, the earliest group sending a flip loses ones and receives none. The result is never another candidate center. This is why paired flips can supply almost $sN$ bits of choice at zero increase in total weight.

A candidate is **good** if $z(x)\le t$ and for every set $F\subseteq\mathcal D_x$ of size at most $M^2$,

$$
 \sum_{v\in F} z(x+v) \ \le\ \gamma L\,\operatorname{rank}_{\mathbb F_2} F . \tag{3}
$$

Global centers $S$ consist of arbitrary good local centers on every full block and zero tail. By property 2 and (2), $|S|=2^{h_2(s)N+o(N)}>|H|$. They belong to $X$ by weight and cost. The zero word and in fact all words of bounded weight belong to $X\setminus S$ for large $N$.

## 5. Why the local list exists and can be found

Take independent uniform binary coefficients on each squarefree monomial of degree at most $D$ in each $Q_i$. The value words at any at most $2L^2$ distinct points are independent and uniform. Indeed, one point can be isolated among them by a product of at most $\lceil\log_2(2L^2)\rceil$ affine forms. At each step keep the point and at most half of the remaining others by averaging over linear functionals shifted to be one at the point. Thus evaluation onto these points is surjective. In particular this covers $M^2$ points for large $L$.

* The expected count with cost $\le j$ is $2^j$. Markov and a union bound give failure probability at most $(L+1)2^{-t}$ for the size tests.
* On a fixed codimension-$j$ flat with $j+t<L$, the number $Z$ of words of cost $\le j+t$ has mean $\mu=2^t$. For $m=2L^2$, expanding $\mathbb E(Z-\mu)^m$ leaves no tuple with a singleton index by the independence just proved. With $v\le m/2$ distinct points, the absolute expectation of a product of centered indicators is at most the success probability to the power $v$, using the second moment and absolute value at most one. At most $m^m$ index patterns occur, so $\Pr[Z=0]\le m^m\mu^{-m/2}$. This beats the at most $2^{L(L+1)}$ systems of $L$ padded affine equations. Larger $j$ need no test.
* For a fixed candidate and a nonempty $F$ of rank $e$, the summands in (3) are independent with $\Pr[z\ge j]=2^{-j}$ for $0\le j\le L$. The chance of a violation is at most $(L+1)^{M^2}2^{-\gamma eL}$. To list all such $F$, pick $e$ independent directions in $\mathcal D_x$ and take the other directions in their span. The count is at most $|\mathcal D_x|^e$ times a constant depending only on $M$. By (2) the union bound over $1\le e\le M^2$ tends to zero. So does the probability $z(x)>t$. The expected fraction of bad candidates tends to zero, hence the chance that over half are bad tends to zero. The condition at zero fails with probability at most $2^{-t}$.

All desired properties therefore hold together. Enumerate local polynomial lists lexicographically and take the first one passing these finite checks. There are at most $2^{L2^L}=N^{o(1)}$ lists. Testing all affine systems, words, patterns and sets of at most $M^2$ directions per candidate uses at most $2^{O(L^2+M^2L)}$ times a polynomial in $L$ per list. The gigantic constant $M$ is fixed. There is no search on an $N$-bit flat or over a global set of centers in the evaluator.

## 6. The center condition and cancellation of lower columns

Fix a global center $x$. Use the product of its local sample sets $\mathcal B_{x_i}$ and a zero tail. Given an affine flat through $x$ with at most $k+1$ independent equations, partition the samples by the linear parts of those equations. Some class has $2^{\Omega(N)}$ distinct samples by (2). For **any** two different samples $v,w$ in this class, $x+v+w$ belongs to the flat and lies outside $S$. Two reasons it might miss the main chain are excessive weight and low cost. We exclude a large clique of either kind.

**Weight.** On $m$ samples let $\theta_j$ be the fraction flipping unpaired zero $j$. The mean unpaired distance over ordered pairs with replacement is $\sum_j2\theta_j(1-\theta_j)$. Each sample has the same number of these flips, so concavity bounds this by $(2u b(1-b)+o(1))N$. Pair flips contribute zero to the change of center weight. For distinct samples the bound acquires factor $m/(m-1)$. By (2) a fixed sufficiently large $m$ (for example $100000$) cannot have every distinct pair give weight greater than $\lfloor aN\rfloor$.

**Cost.** Take any $M$ distinct samples and draw two independently, uniformly with replacement. In one block let $\lambda_v$ be the probability of local difference $v$. On the nonzero differences there are at most $M^2$ directions. Order them by decreasing $\lambda_v$ and greedily retain a direction if it increases binary rank. Call the retained set $I$. By (3) on each prefix, followed by summation by parts,

$$
 \sum_{v\ne0}\lambda_v z(x_i+v)\le
 \gamma L\sum_{v\in I}\lambda_v\le \gamma L/2 .
$$

Indeed the rank of each prefix is its number of retained directions. There is a linear functional equal to one on every member of the independent set $I$. A difference in $I$ requires the two sampled bits of this functional to disagree, of probability at most $1/2$. The zero difference contributes at most $t$. Thus the mean total cost of $x+v+w$ is at least $(1-\gamma/2-o(1))N$. If every distinct pair landed in $H$, the mean would be at most $(\tau+(1-\tau)/M)N$ including the diagonal. This contradicts (2). This is the step that controls **collisions** by a binary rank calculation.

Color a pair red if overweight, blue if in $H$ and not red. If there is no remaining pair, this is a two-color complete graph with both monochromatic clique sizes bounded by constants. This is impossible for the exponential class above. For completeness, the elementary recursion $R(i,j)\le R(i-1,j)+R(i,j-1)$ follows by inspecting the two neighborhoods of one vertex. In particular $R(i,j)\le\binom{i+j-2}{i-1}$. A remaining pair gives a word in $X\setminus S$. This proves the center condition and already gives the full detection contract.

### Explicit zero pattern, including all linear, quadratic and cubic columns

The rows need not implement the Moore coefficient table. One can demand more than unfiltered detection here. For any fixed $d_0$ (take three in the stated family), there are degree-$\le r$ rows annihilating **all** $Y$-monomials through $d_0$ that still detect every cheap $h$ of degree greater than $d_0$. A separate triangular set reads the low degrees. Here are the details since postprocessing could otherwise erase a cheap signal.

In fact the raw system detects nonconstants of the form $h+g$, for $h$ cheap and **arbitrary** $\deg g\le d_0$. On each constant flat of $h$, this sum is a degree-$\le d_0$ polynomial. For every flat of codimension at most $k+1$ we need $H$ to hit any polynomial of that degree that is one somewhere on the flat. In the successive projections of §3, choose affine coordinates on the projected block and independent fiber coordinates, parameterizing the remaining flat affinely. If the current polynomial has degree $e$ and some pure fiber monomial of degree $e$ occurs, its coefficient is constant one and every feasible block choice preserves nonvanishing. Use the cheap choice. Otherwise choose any feasible block value preserving nonvanishing. The remaining degree drops, so at most $d_0$ blocks cost an extra $L$ each. The slack in (2) absorbs this. If only the tail is left choose a successful tail freely.

For the center condition suppose the polynomial on a flat is one at $x$. Require a remaining pair where the polynomial is also one. Color the extra excluded pairs green. A green clique of size $m'$ gives an identity matrix of size $m'$ over $\mathbb F_2$ by evaluating that polynomial at $x+v+w$, with diagonal one. The polynomial extends from the flat by affine coordinates. As a polynomial in $v$ for fixed $w$ it has degree at most $d_0$. Thus $m'\le\sum_{i=0}^{d_0}\binom Ni$. The red and blue clique bounds are fixed, so a green clique larger than this is forced if all pairs are colored. Indeed merge red and blue into one color, whose clique size is bounded by their fixed two-color Ramsey number. The two-color binomial bound with one fixed argument grows polynomially in the other. This proves the stronger detector by applying the argument to disagreement with the common chain value.

Here is an explicit linear calibration using the **same** matching. Put the weight-$\le d_0$ ball first in $B$, starting with zero. Every such word belongs to $X\setminus S$ eventually by the cost of the zero block. In (1), adding the common row to each dense row gives edge readings $\Delta_x=h(x)+h(Px)$ on $X$. Prefix sums along the ball give $h(w)+h(0)$ there. Subset inversion recovers the positive ANF coefficients through $d_0$. Call the resulting polynomial $g$ with constant coefficient zero. Replace each edge reading by

$$
 \Delta_x+g(x)+g(Px).
$$

These are linear combinations of the original rows. They vanish on all columns of degree at most $d_0$ including the constant column. If they all vanish on a cheap $h$, the stronger detector forces $h+g$ constant. A cheap signal of higher degree cannot disappear. For low degrees retain the subset-inverted coefficient readings, which vanish on all strictly lower columns.

This calibration also works directly on the dense readings. Use the same low-degree coefficient readings to subtract the response of $g$ from each row. For $E_x$ the correction is $g(x)+g(Px)$. For $F$ it is the sum of $g$ on $H$ plus its sum on $P(H)$, since all other terms cancel in (1). The set $P(H)$ consists of the first chain word and all assigned centers, also after the parity split. For each of the polynomially many low monomials, count words containing its support in these sets by the prefix counts of §7, imposing the required one-bits and the lexicographic cutoff on centers. For the cutoff one can track the three comparison states smaller, equal and larger. Thus each calibrated polynomial can be evaluated at a given input in polynomial time for fixed $d_0$. Its correction uses only the first polynomially many chain edges, leaving the dense overlap elsewhere intact. The cancellation is binary throughout.

## 7. Paying for the permutation

**Ranking.** Given a word, compute block costs and good-center membership by the fixed local table. Count completions of a prefix by dynamic programming over blocks, adding weight and cost, with a Boolean state for still being a center. Within a partial block enumerate its at most $2^L$ completions. The tail uses its actual weight, zero cost and the zero-tail rule for centers. All counts fit $N+1$ bits. This ranks and unranks $H$, $X$, $S$, and $X\setminus S$ lexicographically with polynomial work. The first $|H|-1$ centers are a lexicographic interval in $S$. To count a prefix in $B$, subtract its center-rank interval intersected with this initial interval from its count in $X$. For the initial low-weight ball use the additional weight cut and subtract that ball from the rest of $B$. This also gives polynomial-time unranking by testing each next bit.

**Partners.** Index the list in §2 starting at zero. A member of $B$ has its own rank there. The index of $y_0$ is $|B|$, and the indices of $x_i,y_i$ for $i\ge1$ are $|B|+2i-1,|B|+2i$. Decide the parity split using the total count. Add or subtract one cyclically within the appropriate interval, then unrank that entry. Fix all rejected words in both directions. No row index travels on a wire. Use $d_0=3$ in the permutation definition. Use the identity for small widths where the parameters are undefined, no local list passes, the list sizes fail the construction conditions, or the initial low-weight ball is unavailable in the chain. All those checks are computable and eventually pass.

**Price.** The raw dense family has $|X|+1$ rows. Calibration adds at most $\sum_{i=1}^{d_0}\binom Ni$ readings. Since $|X|\le\sum_{i\le aN}\binom Ni$, the total is at most $2^{h_2(a)N+o(N)}$. They require no extra address bits. The moved volume is exactly $|X|+|H|$, bounded by $2^{h_2(a)N+o(N)}+2^{\tau N+o(N)}$ inside the $N$-cube. In particular there is no copy of the entire patch family for every row or minor. At degree $k+1$, the ambient coefficient space alone has dimension $2^{h_2(p)N+o(N)}$, with $h_2(p)>h_2(\rho)$. Even **all** degree-$\le r$ input moments leave an exponentially large kernel on this layer. This construction does not assert full injection, or even require the filtered Moore row list.

For any $j=N-r-2$ product input signal, every test vanishes since its degree after multiplication by a row is at most $N-1$. The cheap output detector therefore separates the two scalar classes modulo constants. To recall the clean implication, all wire functions belong to the span of $1$, the $N$ inputs, and the $t$ toggling products. Reversal uses the same products because controls are unchanged. Cleanliness makes the reverse starting space the span of $1$ and the $N$ output coordinates. From each end discard dependent products, freely substituting them. A saturated prefix reaching the entire span would contain the opposite endpoint and violate separation. Otherwise the two prefixes have dimensions $N+1+j$ and $N+1+k$, and intersect only in constants. Consequently

$$
 N+1+t\ \ge\ 2N+1+j+k,\qquad
 T_{\rm clean}\ \ge\ 2N+k-r-2 .
$$

This excludes all clean circuits below the displayed bound, including arbitrary affine changes of coordinates and arbitrary restored clean space. It says nothing comparable about ordinary irreversible scalar complexity. The construction is an even permutation as requested. For finiteness, a forward and inverse polynomial-time evaluator can also be compiled reversibly with clean space by computing into a fresh register, undoing the work, swapping the input and answer, and erasing the old value with the inverse evaluator.

**Rate audit.** The rational witness gives $2.2611N-3$. At simultaneous equality in the two entropy constraints and the cost condition in the limit $M\to\infty$, substituting $s=h_2^{-1}(p)$ and $b=h_2^{-1}((p-s)/(1-2s))$ gives approximately $p=.603520235$ and price $2.261481976N$ before rounding. This is a diagnostic for this choice of parameters. I have no universal upper bound there. Within the present proof the center count and pair choices both need entropy above $p$, while the return-set argument needs $p<1-\gamma/2$ and $\gamma>s+u h_2(2b)$ for $2b<1/2$. In particular $\gamma>p$, so this version cannot let $p$ reach $2/3$. Reaching $3N$ would need a different argument.

## 8. Exact finite experiments

### A kernel that misses all cheap tops

Use the nonzero words of weight at most $d$, in increasing integer order, as one cycle when their count is odd. When even, split off the weight-$d$ words containing bit zero and cycle each part separately. Fix every other word. Test all positive monomials through $d$ on both sides, so $2d<N$ in each case. The script constructs the final permutation and inverse, sums over **all** inputs, enumerates the entire positive-column kernel and computes the binary rank of contraction of each nonzero top form.

| $N$ | $d$ | Moved words | Moment rank | Contraction ranks of nonzero kernel elements | Two calibrated row supports on moved words | Intersection | Swaps changing a lower entry in each row |
|---:|---:|---:|---:|---|---|---:|---|
| 6 | 2 | 21 | 20 | 6 | 17, 16 | 12 | 7, 8 |
| 7 | 3 | 63 | 62 | 7 | 55, 55 | 51 | 16, 16 |
| 8 | 3 | 92 | 90 | 7, 7, 7 | 84, 52 | 44 | 16, 45 |
| 9 | 3 | 129 | 128 | 9 | 100, 107 | 78 | 44, 43 |
| 10 | 3 | 175 | 174 | 9 | 138, 153 | 116 | 44, 43 |

This certifies detection of **every** nonconstant signal of budget $d-1$ including arbitrary affine masks. At one gate a quadratic top is a blade. At two gates a cubic can only come from the first product times a linear form in the second gate, since the square of the first product is itself. Such a nonzero top is a wedge of three linear forms. The rank of contraction of a nonzero $d$-blade is $d$, whereas every listed rank is larger. No nonzero kernel element has smaller degree. The resulting clean exclusions are $T_{\rm clean}\ge 2N-3$ in this finite test. These examples exercise the mechanism at small widths.

For each width, eliminate lower columns and select two independent surviving top readings. Complement a test by the constant one if this increases its coverage. For each of the two rows replay every swap of the current partners, recording how often that swap changes some lower entry. The **final** lower entries all vanish and both readings are nonzero. At width eight, for example, these two specific row supports would occupy 136 word slots if privately copied, exceeding a seven-bit region. They occupy 92 distinct moved words together, with no distinguishing tag. This compares disjoint copies of the specified readings. Other bases can change the support counts. The actual permutation still acts on eight bits.

### Scaled center construction

At $N=10$, take $H$ to be the 176 words of weight at most three, $X$ the 672 words of weights four through six, and the 175 least weight-four words in integer order as the assigned centers. Thus $B$ has length 497. Apply §2 exactly, giving cycle lengths 846 and 2. Tests on $X$ are monomials of degrees four through six. They vanish on $H$ and subset inversion isolates all 672 edge changes. The 672 dense rows obtained by omitting one active input apiece all have support 671 on the moved words and pairwise intersection 670. They recover all edge syndromes using the common row. Privately duplicating these 672 lists would require 450,912 active input slots, or 19 address bits. The actual matching uses 848 words on ten bits. This counts the stated row incidences only. The saving over the old asymptotic limit follows from the full price in §7. The full 175-column degree-one-through-three system has rank 175. Two calibrated independent rows cover 840 and 715 moved words, sharing 707. Respectively 16 and 196 swaps disturb lower entries before final cancellation.

Here $H$ hits every codimension-three flat by solving on pivot columns. For a flat through a center, pad the linear equations to three and look at the six columns outside its support. A zero or repeat gives a move adding one or two ones into the chain. For six distinct nonzero columns, any nonzero inside column is the sum of two outside columns, and a zero inside column can be combined with a zero-sum outside triple. The net increases are one and two. The script checks all $7\cdot8^4=28{,}672$ reduced cases. Thus the flat argument is exercised independently of the direct rank computation. This small layout has $r=6$ and $k=2$. It demonstrates correctness, with no large-width rate claimed for it.

The separate paired-change check uses three groups of three bits with one center bit per group. Across all 27 centers and all pairs among 24 samples per center it checks 5,130 exact weight and escape identities. A six-bit local example takes two groups of three, one center bit per group and one sampled unpaired flip among three. The script specifies all 22 vector coefficients of a quadratic map. With slack three it checks every local size and flat condition. For (3) it suffices to check subsets with positive savings, since dropping zero terms cannot increase rank. Across nine candidates it checks 3,015 nonempty subsets. Eight candidates pass. It then checks the weighted nonzero-difference bound directly on all 10,368 ordered four-sample draws with replacement at those eight centers. These parameters exercise the inequalities separately. They do not give the asymptotic rate at six bits.

## 9. Exit audit

| Ledger item | What moved |
|---|---|
| 1. Clean model | Unchanged. The permutation is even and both partners are uniformly computable. |
| 2. Detection | Same cheap union. The proof uses word-dependent affine flats and a common chain. It also detects after adding an arbitrary fixed-degree polynomial, allowing exact lower-column cancellation. It uses degree **at most** $r$, as required by the same two-prefix bound. It does not reproduce the particular Moore matrix. |
| 3. Full price | $k=.602N+O(1)$, $r=.3409N+O(1)$, $2.2611N-3$ after composition. No row tag. The search in a growing block is uniform with impractical constants. |
| 4. Adversaries | Same benchmarks. The new proof bypasses the repeated faces in the volume count and the exterior injection requirement. The matched-rank two-product escape in §1 survives as a warning against unrestricted collisions. |

**Decision.** Escalate this construction for independent proof review. The main issues to audit are the uniform local search in §5 and the two simultaneous clique exclusions in §6. There is no claim of a practical construction width, a formal verification, or a route all the way to $3N$.

### Reproduction and provenance

Run in this directory with assertions enabled.

~~~sh
nice -n 10 taskset -c 8 python3 -W error -B probe_leap16e.py
~~~

The model and two-prefix argument are in [Track 67](../../frontier_tracks/track67_uniform_2n_clean_toffoli/PROOF_DRAFT.md). The 15C proof (commit `05966cdc8cdd`, §§1–2) supplies the shared-header, disjoint-volume and filtered-minor comparisons. See also 14B (commit `3afe816f59ce`, §2) for counting and [Track 82](../../frontier_tracks/track82_alien12c_subcubic_bls_and_tripled_toffoli/BRIEF.md) for the full-injection bound. The assignment is Bet 5 of the supplied conceptual archaeology. No inverse-cost conjecture is assumed.
