# Seam 41K · One top threshold across many restrictions

Stage 1, 17 December 2026. Five attack and repair loops. All lower bounds proved here are unconditional. No priority claim.

## What survived

* **A necessary property of unrestricted circuits.** Take ordinary Andreev lookup and multiply its sign by inner product modulo two on the address inputs and a fresh string. For every fixed $B>0$, in every exact circuit of size at most $n^c$ for this function in P, $\Omega_{B,c}(n^{3/2}/\log^2 n)$ distinct bottom gates each require $\Omega(n)$ coefficients of magnitude greater than $n^B$ **on each of the two strings**, in every integer realization. The conclusion even permits subtraction of arbitrary blockwise offsets and has a real-weight arithmetic-progression version. The gates must also realize high ordinary matrix rank on actual restrictions. The key step subtracts scores for two tables on an entire family of inner-product matrices. It cancels all gates whose recorded bit matrices coincide, whatever their top weights.
* **Ordinary wires versus bits.** The resulting wire bound is $\Omega(n^{5/2}/\log^2 n)$. Writing out signed binary input coefficients separately costs $\Omega(n^{5/2}/\log n)$ bits. The latter is **not a wire lower bound**. A parameterized theorem gives a tail of necessary precisions for the same circuit.
* **One common top for a batch.** A bank of $O(n^{3/2})$ integer thresholds suffices to interpolate arbitrary labels jointly on $\lfloor\sqrt n\rfloor$ suitably separated slices of up to $n$ points each, even after $n$ deletions, with **one** top vector per entire batch. The same bank serves all eligible batches. This reaches the dimension limit in order of magnitude. There is a precise geometric hypothesis on the frozen coordinates. It excludes some nearby slices.
* **One top for the whole function.** Distinct binary place values $2^{-i}$ as the magnitudes of all non-bias top weights require exponentially many gates for the function above. With arbitrary coefficients the polynomial-input-weight bank of Seam 40K still fails, by the first result. The new joint interpolation theorem supplies no top working on all batches at once.
* **Another limit.** Every cloud of $n$ query points, including clouds of small Hamming radius, pays $\Omega(\log n/\sqrt n)$ worst-case expected nonconstancy under a single universal law of random halfspaces. A related construction pays $\Omega(\log^2 n/\sqrt n)$ in marginal cut entropy. This rules out two shortcuts for improving the logs by changing the point set alone.

**Status.** Neither an unrestricted gate exponent above $3/2$ nor an ordinary wire saving over Seam 40K is established. The stronger necessity theorem concerns the makeup of the bank. The interpolation and entropy obstructions delimit particular proof strategies.

## Setting and comparisons

Use bits at inputs and at the bottom, and strict signs at the output. A circuit has score
$$
 G(p)=a_0+\ell(p)+\sum_{g=1}^{s} a_g h_g(p),\qquad
 h_g(p)=[w_g\cdot p\ge\theta_g].
$$
The linear form $\ell$ permits direct input wires. All coefficients are arbitrary reals of either sign. Merge parallel wires, discard constants and combine equal bottom functions. Count one gate per remaining bottom and one for the output. Each nonzero input coefficient costs one wire. Counting output wires as well preserves every wire lower bound. For the claim about many distinct functions, a representative of a repeated gate can be chosen from the original bank. The lexicographic result applies to the original ordered list, without merging. On finite domains shift biases to make decisions strict respecting the chosen tie rule. Strict inequalities persist under small rational perturbations, so clearing denominators gives integer realizations. No uniform precision or margin is presumed. Logs are binary except $\ln$.

* [Kane–Williams, Theorem 1.1](https://arxiv.org/abs/1511.07860) gives $\epsilon^3 n^{3/2}/\log^3 n$ and $\epsilon^3 n^{5/2}/\log^{7/2}n$ lower-bound scales for gates and wires on Andreev, for $\epsilon\gg\sqrt{\log n/n}$. Their depth-three application uses a majority top.
* [Reitwießner, TR26-330, Theorem 8 and its proof](https://eccc.weizmann.ac.il/report/2026/330/download/) uses $km=N=2^k$ in the balanced statement, $n=2N$ and $\epsilon\ge3(k+2)/\sqrt N$. It gives $\Omega(\epsilon^2 n^{3/2}/\log^2 n)$ gates and $\Omega(\epsilon^2 n^{5/2}/\log^{5/2} n)$ wires. The general inequalities (3)–(4) also handle rounding. The near-quadratic gate result there requires blockwise sign coherence. Fixed bottom directions already save a logarithm in Theorem 8. The common top is an additional constraint.
* Seam 40K, report Theorem A, saves $\sqrt{\log n}$ on those wires for $\epsilon\ge c n^{-1/6}$ by charging the whole low-degree space once. Its Theorem C gives binary interpolation on each small test separately with $O(n^{3/2})$ gates, $n$ deletions and input weights at most $8n$ for ordinary subcubes. Below we compare **exact** computation of a different function. Our ordinary exponents and logarithms match its exact bounds. No stronger average-case result is claimed.
* [Chen–Tell, TR18-199](https://eccc.weizmann.ac.il/report/2018/199/) requires a range of depths and specified complete functions for its wire bootstrapping result. A depth-two bound here supplies no such hypothesis. [Monotone Real Circuits with Large Fan-in, Theorems 1 and 2 and §7](https://mkanat.github.io/axioms/complexity/clique/large_fan_in.html) treats coordinatewise nondecreasing real operations. For half-clique on $V$ vertices at acceptance gap at least $1/3$, Theorem 1 implies $\log(s+2)=\Omega(\min\{V^{2/3}/\log V,V^{4/3}/(q\log^2 V)\})$ at fan-in $q$. For its specific evaluation-table function Theorem 2 gives $2^t(p-q')\le3s+2$ for $8192t(\ell+q)\le\ell^2$, $\ell\ge10$, $t\ge1$, with acceptance probabilities $p,q'$. Section 7 discusses allowing a decreasing operation. Complementing gates can make the top coefficients positive but cannot make every bottom nondecreasing in the original coordinates. Neither monotone bound is imported.
* [Becchetti–Russo–Skorupinski, Theorem 3.1](https://arxiv.org/pdf/2609.39855) gives full real row rank for separated data and Gaussian features under its activation hypotheses, including Heaviside, at width $(8\pi/\theta)\max\{m,4\log(1/\delta)\}$ with their log convention. Using just the smallest angle of order $1/\sqrt n$ on $m\asymp n^{3/2}$ rows would cost order $n^2$. Loop 4 instead exploits the distribution of rows across slices.

## Loop 1 · A common order, its power and its limits

Stack fixed matrices of bottom bits on $t$ slices with $m$ points each. Even granting a free bias on every slice and arbitrary direct weights common to the slices, there are at most
$$\sum_{j=0}^{s+n+t}\binom{tm}{j}$$
strict joint labelings. Each row gives a hyperplane in parameter space. Inserting one hyperplane increases the region count by at most the number of regions cut out on it by the preceding hyperplanes. Induction starting with one empty-arrangement region gives the sum by Pascal's identity. In particular shattering needs $s+n+t\ge tm$. Equivalently a nonzero linear dependence among the parameter rows forbids the signs of its nonzero coefficients, since their weighted score sum would be positive.

A single column $(0,1)$ repeated on two slices fits the two opposite orderings separately, but no common multiplier and separate biases fit both. Conversely, for disjoint selector values $j$, a gate on data $x$ can be enabled only on slice $j$ by subtracting $M$ times the Hamming distance of the selector from $j$ inside its affine form. That distance is affine in the selector bits and $M$ can exceed the maximum absolute original score. Using point indicators gated this way and top weights $\pm 2^{-i}$ fits any fixed collection of labels on disjoint slices with zero bias and one indicator per point, since exactly one fires. This spends a separate gate per point and uses the signs of the top weights to encode the labels. The indicators can be fixed independently of the labels. Even the joint count does not rule out a particular explicit labeling. Loop 4 will use one bank across a much larger collection of batches.

### The specific binary-digit attack

Let $N=2^k$, $m=4\lfloor N/(4k)\rfloor$, $a=km$ and $n=N+2a$. The function used throughout is
$$
 F(T,x,y)=T[\pi(x)]\,(-1)^{\sum_{i=1}^a x_i y_i},
 \qquad x,y\in\{0,1\}^a,
$$
where $\pi$ takes parities of the $k$ successive blocks of length $m$ and the $N$ bits of $T$ encode signs. This is in P by direct summation and lookup. For arbitrary sufficiently large lengths pad the largest fitting member with ignored bits. Consecutive lengths have bounded ratio, and fixing padding preserves an exact circuit. An all-positive table gives inner product alone. Setting $y=0$ recovers ordinary Andreev.

Fix the all-positive table. Absorb any newly fixed inputs into the bias. Order the remaining non-bias top inputs by decreasing absolute weight, including any direct bits as identity gates. Suppose each absolute weight strictly exceeds the sum of all later magnitudes, as for a finite list of distinct powers $2^{-i}$. Complement negative-weight bits and shift the bias accordingly. Then weighted order is lexicographic, since the first difference dominates the tail. The accepting strings are a final segment. Compare with its least member by checking bits in order, stopping with a fixed answer at the first difference and accepting on equality. Empty or full segments are constant. Each stopping query is a halfspace or its complement.

Here is the rectangle argument for linear decision lists, in the style of [Chattopadhyay–Mahajan–Mande–Saurabh](https://arxiv.org/abs/1901.05911). Put $M=2^a$. The Walsh matrix $H_{xy}=(-1)^{x\cdot y}$ satisfies $HH^\top=MI$ by pairing columns along a differing index. Any monochromatic rectangle $A\times B$ satisfies $|A||B|\le M$ by bounding its sum by $\sqrt{M|A||B|}$ using Cauchy–Schwarz. Put $q=\lfloor\sqrt M\rfloor+1$. From a current rectangle where no earlier query stopped, sort rows and columns in decreasing order of their separate affine contributions to the stopping test. While the current side exceeds $q-1$, inspect entry $(q,q)$. If it stops, the first $q$ rows and columns form a forbidden monochromatic square. Otherwise deleting the first $q-1$ rows and columns leaves a rectangle entirely continuing. Thus a list of length $L$ needs $(L+1)(q-1)\ge M$, since the final rectangle is monochromatic. This rules out polynomially many binary digits for this function on **any** bank.

More generally, if deleting $b$ top inputs leaves this dominance property, first make each deleted bit constant on a rectangle. For a comparison on an $h$ by $h$ rectangle, sort the two contributions and inspect position $(\lceil h/2\rceil,\lceil h/2\rceil)$. Either its upper left or lower right square has constant answer and side at least $\lceil h/2\rceil$. Iterate, absorbing fixed contributions in the bias. Now $(L+1)(q-1)\ge M/2^b$ for the remaining length $L$. Polynomial size requires $b\ge a/2-O(\log n)$. Arbitrary extra direct terms must be included in this accounting. A bound on the ratio of largest to smallest coefficient alone gives no dominance condition.

### Margin control

Normalize by the sum of absolute top coefficients including the bias. Even a correct one-bit identity with score $x-\delta$ has gap $\delta/(1+\delta)$ for $0<\delta\le1/2$. One may take $\delta=2^{-s\lceil\log s\rceil}$ and add $s-1$ distinct inputs of tiny total weight less than $\delta/2$. Even optimizing on a fixed coordinate bank can fail. [Håstad's integer weight lower bound](https://epubs.siam.org/doi/10.1137/S0895480192235878) gives threshold functions on powers of two $s$ requiring $2^{\Omega(s\log s)}$ maximum integer weight. A normalized gap $\gamma$ permits multiplying by $(s+1)/\gamma$ and rounding to nearest integers with error at most $(s+1)/2$ on every input. Thus the best gap can be $2^{-\Omega(s\log s)}$. This external example is motivation only. Every argument below preserves exact bits, exact rank or strict inequalities.

## Loop 2 · Couple two tables across all inner-product slices

**Failure of a first attempt.** An individual comparator has sign rank at most two in sign encoding, but the bit matrix $[i\ge j]$ has determinant one in every dimension. Replacing bits by real sign witnesses before adding can reverse signs. We instead bound the ordinary rank of a **difference of actual scores** after common contributions cancel.

### A rank fact with proof

A real matrix with strict Walsh signs of order $M$ has rank at least $\sqrt M$ (the [Forster bound](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf), §4.2). Row or column sign changes preserve it. For completeness, factor a rank-$d$ witness into inner products $u_i\cdot v_j$. The case $d=M$ is immediate. Perturb the nonzero $u_i$ preserving strict signs so every $d$ are independent, by avoiding finitely many proper spans successively. We show that some invertible transform followed by normalization gives unit rows $p_i$ with $\sum_i p_i p_i^\top=(M/d)I$.

Minimize $\ln\det A$ for $A=\sum_i e^{t_i}u_i u_i^\top$ on $\sum_i t_i=0$. Expanding the determinant by multilinearity gives a sum over $d$-subsets of their squared determinants times the exponential of their $t$-sum (the two determinant expansions group the distinct indices). Every coefficient is positive. The sum of the $d$ largest $t_i$ is strictly positive on the unit sphere of that hyperplane since $d<M$, so has positive minimum there. Hence the objective tends to infinity at infinity and attains a minimum. The partial derivatives $e^{t_i}u_i^\top A^{-1}u_i$ are equal there and sum to $d$ by trace. The derivative formula follows by factoring out $A^{1/2}$ and taking the determinant of identity plus a rank-one update. Taking $p_i$ to be normalized $A^{-1/2}u_i$ now gives the claimed identity. Normalize $A^{1/2}v_j$ to $q_j$ as well. Then
$$
 M^2/d=\sum_{ij}(p_i\cdot q_j)^2
 \le\sum_{ij} H_{ij}(p_i\cdot q_j)
 \le M^{3/2}.
$$
The first inequality uses unit norms and strict signs. The second is Cauchy–Schwarz on the two row arrays $P,HQ$, whose Frobenius norms are $\sqrt M,M$. This proves the fact.

### One family of restrictions

Fix any partition of each block into $m/4$ reserved positions and $m/4$ ordered triples $(i,j,l)$. Choose one uniformly random reserved position independently per block for a live $x$ bit $z_b$. Sample $r$ triples uniformly without replacement among the $a/4$ triples, in a fixed canonical order after sampling. At selected triple $h$ put
$$
 (x_i,x_j)=(u_h,1-u_h),\qquad
 (y_i,y_l)=(v_h,1-v_h).
$$
Freeze every unspecified $x,y$ bit independently and uniformly. Write $\rho$ for the selection and freezing. The address is $z\oplus c_\rho$ because each tied $x$ pair has parity one. Each selected triple contributes $u_h v_h+(1-u_h)y_j+x_l(1-v_h)$ to the inner product. Thus for **every** $z$ and fixed $\rho$ the target matrix on $(u,v)$ is a row and column signing of the order-$2^r$ Walsh matrix times $T[z\oplus c_\rho]$. The sign changes outside the table factor are independent of $T$. All of these matrices must work with the same top.

### Theorem A · A rank requirement at every scale

Suppose the circuit computes $F$ exactly and $s\le N^C$ for a fixed $C\ge1$. Let $r$ be a multiple of 16 with
$$
 128(C+1)k \le r\le a/4,\qquad D=2^{r/4}.
$$
Call a gate recorded at $(T,\rho)$ if for **some** $z$ its actual bit matrix on $(u,v)$ has ordinary real rank greater than $D$. Let $K$ count the recorded gates. For every fixed $\rho$ and uniform $T$,
$$
 \mathbb E_T K=\Omega\big(N/(k+r)\big). \tag{1}
$$
Moreover $\Omega(N/((k+r)\min\{1,(k+r)/\sqrt N\}))$ distinct gates each have recording probability at least $N^{-C-1}$ over $(T,\rho)$.

**Proof of (1).** Record the indices of these gates and their entire bit vectors over all $2^{k+2r}$ points. For each fixed index varying $T$ only shifts a scalar cutoff on a fixed order, with at most $2^{k+2r}+1$ possibilities. If two distinct tables have identical records, pick a differing entry and its corresponding $z$. Subtract the two score matrices there. Every recorded contribution cancels because its multiplier is fixed. The direct term difference is constant. Each unrecorded gate contributes rank at most $2D$ by subadditivity. The difference has strict signs of the first matrix, since the two target matrices have opposite signs pointwise. This is impossible as
$$1+2sD<2^{r/2}.$$
In fact the argument allows arbitrary additional errors whose **difference** has rank less than the slack in this inequality. It also tolerates a fresh common bias per table and $z$, constant across $(u,v)$. A separate top multiplier vector per table invalidates cancellation.

So the code is injective. For $j=\lfloor2\mathbb E_T K\rfloor$, at least half the tables have $K\le j$ by Markov, also when the mean is zero. Pad sorted records with a blank. Then
$$
 2^{N-1}\le (1+s(2^{k+2r}+1))^j.
$$
The logarithm per symbol is $O(k+r)$, proving (1). In particular, no appeal to typical top margin or to rounding the answers of individual gates is involved.

**Survival estimate for the second assertion.** At most $b=k+4r$ of $2a$ data coordinates are left unfrozen before tying. Each has inclusion probability at most $4(k+r)/a$. A recorded gate is nonconstant even on the larger untied subcube. Fix the table and selection. Order nonzero data coefficients by decreasing magnitude with fixed tie breaking. Follow the monotone path for this gate from the minimizing to the maximizing live assignment, flipping each nonzero live coordinate once in index order. A crossing at rank $i$ puts the frozen sum in a half-open interval of length equal to that magnitude. At least $h=(i-b)_+$ frozen coordinates have weight of at least that magnitude. Condition on all other frozen coordinates. Complementing negative bits, the subsets that hit the interval form an antichain. Prefixes of a random permutation hit at most one member, each size-$j$ member with probability $1/\binom hj$. Thus the probability is at most $\binom h{\lfloor h/2\rfloor}2^{-h}\le 2/\sqrt{h+1}$. For even $h=2p$ use the product $\prod_{j=1}^p(1-1/(2j))\le\exp(-\sum_{j=1}^p1/(2j))\le1/\sqrt{p+1}$, and for odd $h$ use the preceding even bound.

Sum over live ranks and average over the selection. The sum of $\min(1,2/\sqrt{(i-b)_++1})$ over all ranks is at most $b+4\sqrt{2a}$. For $k+r\le\sqrt N$ this proves
$$
 \Pr(g\text{ recorded})\le O((k+r)/\sqrt N).
$$
Above that use one. The gates with probability below $N^{-C-1}$ contribute at most $1/N$ in total. Average (1) over $\rho$ and divide by the upper bound on each remaining probability. This proves Theorem A. $\square$

**A test of the repair.** With appropriate signed binary place values one gate on the free variables gives $[\mathrm{int}(u)\ge\mathrm{int}(v)]$, of full rank $2^r$. These place values can sit just on the first positions of the selected triples. Thus no uniform low-rank claim on a fixed section is available. And even for a fixed bank with opposite labels on two tables, if the multipliers change, subtracting two equal recorded matrices times different scalars can leave this entire rank behind.

## Loop 3 · Convert local ranks into demands on the original wires

A single huge weight or a common enormous offset per block can greatly inflate an integer norm. The following test excludes both explanations.

**Theorem B.** At each scale of Theorem A, every gate with recording probability at least $N^{-C-1}$ satisfies the following on **both** strings of data. In **every** realization of that Boolean gate by a threshold, and for any choices of block offsets $\beta_b$ and common step $\lambda$ on that string, at least $\delta a$ input coefficients lie outside
$$
 \beta_b+\lambda\{-2^{r/16},\ldots,2^{r/16}\}
 \quad\text{in their respective blocks},\qquad \delta=2^{-20}. \tag{2}
$$
Offsets, step and representation may differ from gate to gate and the choices on the two strings may differ.

**Proof.** Suppose fewer are outside on $x$. At most $\delta a$ triples use any such position in their $i,j$ slots. The corresponding fraction of the pool is at most $4\delta$. If $e$ such triples are sampled, the restricted row form has at most
$$
 2^e(4r\,2^{r/16}+1)
$$
distinct values, since the good differences $w_i-w_j$ lose their block offset and are integer multiples of $\lambda$ of index at most $2\cdot2^{r/16}$ in absolute value. Zero step causes no problem. Rows with equal value are identical, uniformly in the choice of $T,z$ and freezing. If $e\le r/8$ the rank is at most $D$ for sufficiently large $k$. For $y$ use the columns and slots $i,l$. Sampling without replacement gives
$$
 \Pr(e>r/8)\le \binom r{r/8}(4\delta)^{r/8}
 \le 2^{-5r/4}<N^{-C-1}.
$$
Indeed a particular set of $r/8$ draws hits bad triples with probability at most the indicated power, and $\binom r{r/8}\le2^r$. The actual bit matrices are unchanged by changing the gate's realization. A failure on either side contradicts the probability defining the gate. $\square$

### Consequences and checks on scope

1. Take offsets zero and step one in any integer realization. With $r$ the smallest allowed multiple also satisfying $r\ge16 B\log n$, Theorems A and B give $\Omega_{B,C}(n^{3/2}/\log^2 n)$ gates, each with $\Omega(n)$ weights larger than $n^B$ in magnitude on each string. These many gates must be present simultaneously for each fixed $B$. The selected sets need not coincide as $B$ varies. The assertion about all realizations avoids the loophole of adding tiny perturbations to break exact collisions. A one-sided rank bound for a single large IP matrix alone would allow the entire rank bill to be paid by one enormous comparator.
2. Taking $\lambda=0$ and zero offsets charges actual wires of real gates. The wire bound holds without the polynomial-size assumption by first discarding constant gates and handling $s>N^3$ by one wire per remaining gate. At the same time a conventional list of signed binary integers, one per input coefficient, costs $\Omega(n^{5/2}/\log n)$ bits already at $B=1$. This does not price compressed descriptions, shared constants, or real wires in bits.
3. At $r$ of order $\sqrt N$ the conclusion is $\Omega(\sqrt N)$ gates requiring linear numbers of coefficients with $\Omega(\sqrt N)$ bits each. At $r$ of order $N$ it requires at least one gate with linear numbers of linearly many bits. All scales use one fixed function and one circuit. For a class where every gate has some realization with fewer than $\delta a$ exceptions to the progressions in (2) on at least one side, the proof rules out even size $s\le 2^{r/128}/N$ when $256k\le r\le a/4$ and $16\mid r$. Indeed the rank inequality and the recording-probability union bound still hold, contradicting (1). This gives exponential size at a linear scale within that class.
4. The polynomial-weight bank of Seam 40K Loop 6 for point tests, or for logarithmic-size parity masks, cannot compute $F$ with any one top, even after adding $o(n^{3/2}/\log^2 n)$ unrestricted bottom gates. For the point bank alone, fixing the table positive and bounding each comparator rank by its number of row sums already suffices. The many-gate assertion uses table coupling. This conclusion presumes polynomially bounded **integer** input weights in that bank. Seam 40K also permits much larger integers for larger fibers.
5. The count in (1) still spends order $\log n$ bits for an active symbol at the smallest scale and the path bound spends another $\log n$. A generic real coefficient vector can violate every concentration requirement in (2), as intended. For example choose coefficients linearly independent over the rationals. Three in the same progression within a block would give a nontrivial rational linear relation, so at most two per block fit. This example addresses the numerical test on a vector only. It gives no hardness of that gate's best realization.

## Loop 4 · Strengthen the shared bank to joint interpolation

**Attack.** Force the same multipliers on a growing batch of restrictions, and ask for an annihilator of the stacked columns. Applying a separate rank theorem on each slice misses this constraint. The following construction withstands the stacked test too.

**Theorem C.** Use the sign cube on $n$ coordinates, equivalent to bits by $X_i=2p_i-1$. A batch consists of a common live set $L$ with $2^{|L|}\le n$ and $1\le t\le\lfloor\sqrt n\rfloor$ frozen sign strings $c_1,\ldots,c_t$ on its complement. Let $C$ have those strings as rows. Require
$$
 CC^\top\succeq(n/4)I_t, \tag{3}
$$
meaning the difference is positive semidefinite. One bank of $O(n^{3/2})$ integer threshold gates with polynomially bounded weights works for **all** these batches. After deletion of any $n$ columns, the bit matrix stacked on all $t2^{|L|}$ points has full row rank modulo two and over the reals. Therefore one real vector of top weights, with zero bias, realizes every prescribed score simultaneously throughout a given batch. It may depend on the batch, deletions and scores.

For example take $n$ a sufficiently large power of two, use $\log n$ live bits and take rows of the order-$n/2$ Walsh matrix on $n/2$ frozen positions, filling the remaining frozen positions arbitrarily. The extra positions add a positive semidefinite Gram matrix. This gives $n\lfloor\sqrt n\rfloor$ simultaneous rows, matching the order of the necessary dimension in Loop 1. Centers differing in one frozen bit fail (3) for large $n$ by testing their difference. Pairwise distinctness alone is not the hypothesis.

**Proof.** Draw one independent standard Gaussian coefficient per sign coordinate and cut at zero. Fix a nonempty subset of the stacked rows. Drop empty slices from this subset, writing $t$ now for the number of nonempty ones. Principal submatrices preserve (3). We show that the number of accepted points of the subset is odd with probability $\Omega(t/\sqrt n)$.

Let $w$ denote the live Gaussian vector. The frozen offsets have the joint law
$$
 b_j+\tfrac12\sqrt n\,Z_j,
$$
where the $Z_j$ are independent standard normals and $b$ is an independent centered Gaussian vector with covariance $CC^\top-(n/4)I$, independent also of $w$. Indeed diagonalizing that positive semidefinite matrix gives its square root to apply to independent standard normals. The two offset vectors have the same centered Gaussian law, as is also seen by taking any linear combination and computing its variance.

Consider a slice with $h$ selected live strings $x$, and let $\eta=1/(16h)$. Call a selected point good if
$$
 |w\cdot x|\le4\sqrt n,\quad |b_j|\le4\sqrt n,\quad
 |w\cdot(x-x')|\ge 2\eta\quad\text{for all other selected }x'.
$$
The first two failures cost at most $1/16$ each by second moments. The last differences have standard deviation at least two, hence density bounded by one. A union bound costs at most $4h\eta=1/4$. Each point is good with probability at least $1/2$.

Condition on $w,b$. As the independent offset $\sqrt n Z_j/2$ varies, the parity jumps at $-b_j-w\cdot x$ for each good point. On the two adjacent intervals of length $\eta$ the parities are opposite. The intervals for good points have disjoint interiors and lie in $[-9\sqrt n,9\sqrt n]$, with density at least $c_0/\sqrt n$ there for an absolute $c_0>0$ by the Gaussian density formula. If $p_j$ is the conditional probability of odd parity, then
$$
 \min(p_j,1-p_j)\ge d_j/\sqrt n,\qquad
 d_j=c_0\,\eta\,\#\{\text{good points on slice }j\}.
$$
Take $c_0\le1$. Then $0\le d_j\le1/16$ and $\mathbb E d_j\ge c_0/32$. Conditional independence of the slice parities gives
$$
 \Pr(\text{jointly odd}\mid w,b)
 =\frac{1-\prod_j(1-2p_j)}2
 \ge\frac{1-\exp(-2\sum_j d_j/\sqrt n)}2
 \ge \frac{\sum_j d_j}{2\sqrt n}.
$$
For the last inequality use $1-e^{-u}\ge u/2$ for $0\le u\le1$. Averaging proves the desired bound. Only the residual offsets need to be independent after conditioning.

For an integer bank round each coefficient times $n^4$ to a nearest integer, replacing the vector by zero if any original magnitude exceeds $n^2$. The replacement probability is at most $n^{-3}$ by second moments. Each unrounded dot product has variance $n$ and Gaussian density at most $1/\sqrt n$. A rounding change requires absolute dot product at most $n/(2n^4)$. A union bound over at most $tn$ points costs at most $t n^{-5/2}$. Thus for sufficiently large $n$ the rounded gate retains joint odd probability at least $c t/\sqrt n$ for some absolute $c>0$. Input weights in sign coordinates are at most $n^6+1$. Conversion to bits doubles these coefficients and makes the bias a sum of at most $n$ of them.

Take $s=\lceil A n^{3/2}\rceil$ independent rounded columns. For a fixed subset let $Y$ count odd columns. Independence and $[Y\le n]\le e^{n-Y}$ give
$$
 \Pr(Y\le n)\le\exp\{n-(1-e^{-1})cst/\sqrt n\}.
$$
Count only **nonempty** slices of the subset. There are at most $2^n$ live sets, $2^{nt}$ ordered centers and $2^{nt}$ choices of subsets of the $2^{|L|}$ points. No cost is paid for unused centers. Summing for $1\le t\le\sqrt n$ is less than one for a sufficiently large absolute $A$. Thus every nonzero binary row sum has more than $n$ nonzero entries in a successful bank. Deleting $n$ entries preserves all those nonzero sums. Full binary row rank gives an odd maximal minor, hence full real row rank and exact solvability for a common vector. Finitely many small $n$ can use repeated point indicators. $\square$

**Adversarial check.** For $n$ bits, the top chosen by Theorem C may fit a batch's restriction of $F$, including with a strict unit unnormalized gap. But its polynomial-weight bank cannot work globally on $F$ by Theorem B. In fact some pair of batches can force incompatible *prescribed* signs simply by giving a common row opposite signs. For consistent targets the global failure here follows from the lower bound, without any such conflicting labels. The actual quantifier is
$$
 \exists H\ \forall(\mathcal B,E,v)\ \exists a\quad H_{\mathcal B,\bar E}a=v,
$$
with $E$ the erased columns. The circuit requires $\exists H\,\exists a\,\forall\mathcal B$ for the prescribed signs, including all singleton batches. This identifies a batch size at which retaining a common top is still insufficient for this family of tests. It says nothing against coupling much larger or more closely spaced families.

## Loop 5 · Can a different collection of queries remove a log?

**Attack.** A lookup with a different address map might reveal all $n$ table entries on a star or other cloud of $n$ queries instead of a cube. For a star, bounded equal-magnitude data weights see a range at most twice one magnitude. Unfortunately mixed magnitudes need not behave that way. We give a universal worst-case law. Here $n$ is the dimension of the **query string**, with another $n$ independent table bits in the entropy version.

**Theorem D.** For any $S\subseteq\{0,1\}^n$ of size $n\ge2$, a random threshold under a single law independent of $S$ is nonconstant on $S$ with probability $\Omega(\log n/\sqrt n)$. In a second version let $U$ be a uniform $n$-bit table. For a gate $h(U,x)$ let $V_S(U)$ be its entire bit vector on $x\in S$, identifying the two constant patterns with one blank. There is a law of gates, independent of $S$, with
$$
 \mathbb E_h H_U(V_S(U))=\Omega(\log^2 n/\sqrt n), \tag{4}
$$
where $H$ is Shannon entropy in bits for the **fixed** sampled gate. This version also gives the first assertion by incorporating the random table into the bias.

**Proof.** Use independent data weights $w_i$ of density $e^{-|z|}/2$. Write $v_x=w\cdot x$, $R=\max_S v_x-\min_S v_x$ and $\mu=\mathbb E R$. We need that $R$ often exceeds a constant times $\log n$.

First, for any nonempty bit set $S$ in any dimension,
$$
 \mathbb E\max_{x\in S} v_x \ \ge\ \tfrac12\ln |S|.
$$
Induct by splitting on the last bit. An empty branch just removes that bit since its contribution has zero mean. With both present, condition on prior coordinates giving the two partial maxima $a,b$. Integrating the last weight $Z$ gives
$$
 \mathbb E_Z\max(a,b+Z)=\max(a,b)+\tfrac12e^{-|a-b|}
 \ \ge\ \tfrac12\ln(e^{2a}+e^{2b}).
$$
Indeed $\ln(1+e^{-2d})\le e^{-d}$ for $d\ge0$. The log-sum expression is convex, as its Hessian is a nonnegative multiple of the matrix with diagonal one and off-diagonal minus one. Jensen and induction now add the two branch cardinalities inside the logarithm. The singleton base has zero expected value. By symmetry $\mu\ge\ln n$.

Second, if $D$ is the maximum Hamming distance in $S$, then $\operatorname{Var}R\le4D$. Here are details to control tails without a dimension loss. For a Lipschitz piecewise linear function $f$ of one weight put $g=f-f(0)$. Integration by parts gives
$$
 \int_0^\infty g^2e^{-x}\,dx=2\int_0^\infty gg'e^{-x}\,dx
 \le2\left(\int_0^\infty g^2e^{-x}\,dx\int_0^\infty(g')^2e^{-x}\,dx\right)^{1/2}.
$$
Linear growth kills the boundary term. Reflect for the negative half and use variance at most the mean square about $f(0)$. Thus variance is at most four times mean squared derivative. For independent variables variance is at most the sum of expected one-coordinate conditional variances with all other coordinates fixed. To see it, reveal coordinates successively. The successive changes in conditional expectation are pairwise orthogonal by conditioning on the earlier reveals. Each change is the average over future coordinates of the function minus its average in the newly revealed coordinate. Squaring and Jensen give the claim. Apply the one-dimensional estimate in each coordinate. Off finitely many tie hyperplanes the gradient of $R$ is the difference of two extremal points, of squared length at most $D$. This proves the variance bound.

For two points at distance $D$ their difference $Z'$ of scores has $\mathbb E (Z')^2=2D$ and $\mathbb E (Z')^4=24D+12D(D-1)\le24D^2$, by independence and integration of the density. Since $R\ge |Z'|$, Cauchy–Schwarz on $(Z')^2\ge D$ gives $\Pr((Z')^2\ge D)\ge1/24$ and $\mu\ge\sqrt D/24$. Consequently $\mathbb E R^2\le2305\mu^2$. Applying Cauchy–Schwarz to the part of the expectation with $R\ge\mu/2$ gives probability at least $1/(4\cdot2305)$.

Fix any anchor $x_0\in S$. Its score has second moment at most $2n$. With $A=1024$, the simultaneous event
$$
 R\ge\tfrac12\ln n,\qquad |v_{x_0}|\le A\sqrt n
$$
has probability bounded below by a positive absolute constant, by the preceding bound and $2/A^2$. On it choose $x_*$ whose score differs from the anchor's by at least $R/2$. Use as cutoff the midpoint of one of $2^n$ equal cells of $[-4A\sqrt n,4A\sqrt n]$, indexed by the binary integer represented by $U$. This is affine in the bits of $U$, so comparison is a single threshold. Conditional on these weights, the probability $p$ over $U$ that $x_*,x_0$ differ lies between
$$
 \frac{\min\{(\ln n)/4,3A\sqrt n\}}{8A\sqrt n}-2^{-n}
 \quad\text{and}\quad 5/8+2^{-n}.
$$
The interval between the two projected values reaches at least that far inside the cutoff range from the anchor. Midpoint discretization loses at most one cell in either direction. Thus for large $n$, $p\ge c\log n/\sqrt n$ and $p\le3/4$. The pair-disagreement indicator is determined by the recorded pattern even with the constants merged. Its binary entropy is at least $\Omega(\log^2 n/\sqrt n)$, by concavity on this interval and $H_2(q)\ge q\log(1/q)$ at the lower endpoint. Grouping pattern probabilities by the indicator can only reduce entropy, as is seen by expanding $-p\log p$ for each group. Averaging proves (4) and the probability statement. For the finitely many smaller dimensions the Laplace weight law still gives positive probability of separating any distinct pair on some but not all grid points, so decreasing constants suffices. $\square$

**Interpretation.** For any distribution on clouds independent of the bank, averaging gives a gate paying at least this expected marginal cost. With $s$ independent gate draws the expected **sum** of costs is $s$ times as large. Thus upper bounds uniform over banks using only expected survivor counts cannot get a per-gate charge $o(\log n/\sqrt n)$ on these clouds. Even replacing the survivor description by the sum of marginal pattern entropies cannot get $o(\log^2 n/\sqrt n)$ uniformly. For comparison take $n$ a power of two and select a uniform set of $\log n$ live coordinates with uniform outside bits. The path argument in Loop 2 gives mean nonblank probability $p=O(\log n/\sqrt n)$ averaged over this restriction and the independent table. For each fixed restriction there are at most $n+1$ patterns. First reveal blank versus nonblank and then the cut if needed. Concavity of binary entropy bounds the restriction-averaged entropy by $H_2(p)+p\log(n+1)=O(\log^2 n/\sqrt n)$, matching (4) in order. This limits that proof step alone. In (4) all gates can use the **same** scalar table value. Joint entropy is at most $n$ and can be much smaller than a sum of marginals. The proof also does not cover clouds chosen adaptively after inspecting a bank, signed projections, or deductions from correctness that exclude this law.

## What remains

For the exact masked lookup, high-rank recorded gates on a family of inner-product slices cannot be dismissed as numerical noise, even at vanishing top margin. An unresolved issue is whether their possible records **jointly** carry substantially less information when the same top works at every freezing. Separate rank, small-batch feasibility under (3), lexicographic order and the sum of marginal entropies do not answer that question.

## Reproducing the finite controls

Run [the exact probe](probe_seam41k.py) from this directory.

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B probe_seam41k.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B -O probe_seam41k.py)
```

The probe uses integers and rational arithmetic with explicit failing exceptions. It checks dyadic ordering, a tiny normalized gap, a sign-witness substitution, Walsh rectangles, comparator ranks and all 64 freezings in a two-block example with two tied triples. It tests 16,384 opposite-table differences. On the resulting abstract Walsh lookup with address shift removed and no row or column flips, an explicit fixed top recovers all 16 tables using differences of rank-three cuts. The rank cutoff for that illustration is two. It exercises recording and cancellation at small size, outside the asymptotic rank-budget hypothesis. Separate integer checks cover 39 choices of parameters in that regime and all samples of sizes one through nine from a twelve-triple progression example.

The finite bank uses 512 deterministic integer columns on eight bits. It tests all 57,344 eligible one- and two-center batches with two common live coordinates, including all binary row sums. Minimum distance 96 certifies survival after any 95 erasures on those batches. The script also verifies the independent parity calculation, 1,024 grid examples of the entropy comparison, and the Laplace moment recurrence through 64 terms. These are finite checks of the arguments. The asymptotic proofs do not assume the test bank is Gaussian or infer an asymptotic bound from the probe.
