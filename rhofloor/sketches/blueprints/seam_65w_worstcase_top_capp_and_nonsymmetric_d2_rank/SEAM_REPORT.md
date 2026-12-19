# Seam 65W · Adaptive top weights and compression without symmetry

Research manuscript on base `d52e75a`. [Standalone exact replay](probe_seam65w.py). Logs are binary, ties accept, inputs are independent uniform bits. Matrix norms use the function table divided by the square root of its number of entries. All error statements concern the uniform input law. These are paper arguments for review.

**A.** On any fixed polynomial bank of bottom thresholds, **deterministically construct signs** supporting a whole family of top weights. After construction an adversary can choose a layout from a prescribed list of size $2^{T^2}$, arbitrary independent signed multipliers on $T$ groups (even exponentially separated), bounded extra drift directions, arbitrary replacements of any $T$ row weights, and an arbitrary separate cutoff on each pattern of the replaced rows. Here $T$ can be a small positive power of $n$. Pair CAPP with a computed error certificate takes $2^{n-n^{\Omega(1)}}$ time, including construction. A random sign vector with $4(T^{80}+1)$-wise independence works simultaneously with failure $\exp(-\Omega(T^3\log T))$. This still leaves unrestricted top vectors open. In particular, the signs within a large group are constrained. No test of the bottom bank is required.

**B.** For the coupled inner-product letters of [64W, Loops 4–6](../seam_64w_moonshot_unrestricted_thr_capp_and_nonproduct_d2_rank/SEAM_REPORT.md), allow **every real score on the letters**, even after deleting all tags from the cyclic model. With tags, allow any nonlinear permutation of the left vectors. Loop 4 gives an additional untagged case for arbitrary permutations. At collected physical Walsh cost $\le 2^B$ of the score, a single approximant works on every split at fixed squared error with rank $2^{O(B^3)}$. In particular polynomial cost excludes $2^{n^{\Omega(1)}}$ approximate rank throughout this model. A stronger $2^{O(B^2/\log B)}$ result applies to a dense nonsymmetric class for the local cyclic permutation. A selector between two long windows meets the latter scale. General polynomial-size depth two need not have this cost bound. I do not improve the lower exponent.

## Loop 1 · What survives centering under adversarial reweighting?

Fix an integer $A\ge 1$, $M\le n^A$ arbitrary bottom halfspaces $h_i\in\{0,1\}$, and a power of two $T\asymp n^c$ for sufficiently small constant $c>0$. All numerical inputs have polynomial bit length per entry. A layout assigns rows to at most $T$ groups, fixes $1\le a_i\le n^A$ and $b_i$ with $\sum b_i^2\le T^2$. Fix the bank and a list of at most $2^{T^2}$ layouts first. Construct $\xi_i\in\{\pm1\}$. In a chosen layout allow the following choices **after seeing the entire vector**.

* Delete any groups. For each remaining group $j$ choose integer $|e_j|\le n^A$, $1\le |z_j|\le 2$, and $|r_j|\le 1$. Use
\[
 w_i=2^{e_j}a_i(z_j\xi_i+r_j b_i),\qquad i\in j.                 \tag{1}
\]
  At $b=0$ this includes arbitrary group multipliers in the covered exponent range, with zero via deletion. Any fixed polynomial bit budget for multipliers is covered by increasing $A$.
* Choose $E\subseteq[M]$ with $|E|\le T$. Set aside these rows, using an arbitrary numerical cutoff indexed by $h_E$ for the remaining sum. In particular one can overwrite all weights in $E$ arbitrarily. A table of cutoffs allows more than a literal threshold circuit. We only need the table when supplied or obtained by subtracting the exceptional subtotal.

For two such banks estimate any Boolean predicate of their two bits and constantly many input parities to additive $O(T^{-1/2})$. The banks may coincide. One can fix signs for both by the same search using a union bound, even sharing signs at corresponding row indices. Tests use exact arithmetic on supplied rationals. The analytic simultaneous assertions hold for real choices in the stated ranges.

### Failure of a direct 64F transfer

[64F (7)–(9)](../seam_64f_moonshot_multituple_past_06226_and_unrestricted_b2/SEAM_REPORT.md) centers independent base samples, separates injective tuples by random colors, then tests all signs of a vector sum. On a fixed difference $\Delta_i=w_i(u_i-v_i)$ and independent masks of rate $p$, write
\[
 \sum_i p^{-1}I_i\Delta_i=\sum_i\Delta_i+\sum_i X_i,\qquad
 X_i=(I_i/p-1)\Delta_i,\qquad
 \mathbb E(\sum_i X_i)^2=(p^{-1}-1)\sum_i\Delta_i^2.             \tag{2}
\]
For vectors use $\eta\cdot\Delta_i$ in each direction $\eta$. For $\ell$ slots the sum of products of centered terms over injections is $\ell^\ell$ times the color expectation of the product of the $\ell$ separate sums, since each injection survives with probability $\ell^{-\ell}$. For fixed sections, Bernstein gives deviation $2\sqrt{qV}+4qK$ except with probability $2e^{-q}$ for variance sum $V$ and summand bound $K$. Indeed the log moment is at most $\lambda^2 V$ at $|\lambda|K\le 1/2$ by Taylor expansion, then optimize up to that endpoint. A union over a fixed sign dictionary is legitimate.

Take $m$ identical copies of one nonconstant bit, all weights one, and the two different patterns. Even at $p=1/2$ the centered variance is $m$ while the uncentered second moment is $m^2+m$. The squared true displacement divided by squared unit Hamming distance is $m$. With half the weights negated the true displacement vanishes identically despite the same variance. No coloring can charge the uncentered moment by a constant times the centered variance or obtain score separation from it. The example attacks the inference, and both circuits themselves are easy. Even on the independent coordinate bank, at the zero cutoff the all-positive vector accepts everything, while a vector with a negative coordinate rejects its singleton. One cannot replace prescribed weights by the signs constructed here while assuming the decision is preserved.

**Pivot.** Keep true signs in (1). Use many independent *input samples* to certify a moving band. To get a product probability we must prevent those samples from lying close to a common low-dimensional subspace. A first-heavy-bucket partition alone controls pairs. Below, a recursive removal rule gives the required stronger statement and keeps exponential branching affordable for CAPP. We make no Walsh-tail assertion for this algorithm.

## Loop 2 · Remove tubes by counting intersections, without a tube oracle

Use the parameters
\[
 q=T^3,\quad \beta=T^{-6},\quad h=T^{-12},\quad \epsilon=T^{-3},
 \quad k=T^{80}+1,\quad B_0=T^{50},\quad
 \tau=T^{-14}(2M+2)^{-q-2}.                                    \tag{3}
\]
Treat $h$ without an index as a width. Fix a layout, $E$, the active groups, $e_j$ and the signs of $z_j$. All partitions in this loop are independent of $\xi,z$ magnitudes and $r$. Use scales $\sigma_i=2^{e_j+\lfloor\log a_i\rfloor}$. Work on current live rows, writing $u$ for their output pattern and
\[
 y(u)=(\sigma_i u_i)_i,\qquad D(u,v)=\|y(u)-y(v)\|_2 .
\]

First branch on $h_E$. In each nonempty node at dyadic radius $R$ use a fixed binary center $c_0$ with
\[
             \mathbb E_{\rm node}(D(u,c_0)/R)^{4k}\le1.         \tag{4}
\]
The root after exceptional pins uses zero and $R=2^{\lceil\log(M+1)\rceil}\max_i\sigma_i$. Empty live sets terminate exactly. Reduce $R$ to the analogous trivial upper bound on the current live set whenever that bound is smaller, keeping the center. This skips gaps of arbitrary length.

Expose **all** patterns on rows with $\sigma_i\ge R T^{-18}$ differing from the center in at most $4T^{36}$ places. Overflow implies $D>2R$ and costs conditional mass at most $2^{-4k}$. Charge it as error and stop there. Each enumerated pattern fixes the contribution of those rows forever on that path. Remove them. If rows remain, let $P$ be the conditional probability given the node and this pattern. Distances now use only these remaining light rows. The center in (4) restricts to them. We use (4) averaged over the node, never conditioned on a particular exposed pattern.

Start with the full remaining set under $P$. Repeatedly remove a child of $P$-mass at least $\tau/2$ with a new binary center satisfying (4) at $R/2$ on that child. Use the search below until it fails. Recurse on removed children. The residual measure $\nu$ is **unnormalized** relative to $P$ and terminal. It satisfies
\[
 \nu\{u:\operatorname{dist}(y(u),L)\le\beta R\}\le T^{-14}
       \quad\text{for every affine space }L\text{ of dimension }\le q. \tag{5}
\]
To see the reduction to balls, round each coordinate of a nearest point in $L$ at $\sigma_i/2$ with fixed ties. A mismatch costs at least $\sigma_i^2/4$ in squared distance, so $u$ is within $2\beta R$ of the rounded pattern. There are at most $(2M+2)^{q+1}$ such patterns. For example, select at most $q$ independent defining hyperplanes of the equalities on each face and count open regions on their intersection by the hyperplane insertion recurrence $\sum_{j\le q-i}\binom{M}{j}$ after $i$ selections. Summing $\binom Mi$ times this bound gives at most $\sum_{l\le q}2^l\binom Ml$. If (5) fails some binary ball has residual mass at least $2\tau$.

### The actual search

Use pairwise independent coordinate masks at rates $p_i=\min(1,\sigma_i^2/L_0^2)$ and equality of the entire selected subpattern. For fixed points, mismatch probability is at most $D^2/L_0^2$, and match probability at most $L_0^2/D^2$ for positive distance. The latter follows from the second moment of the number of sampled differences, or certainty if a differing coordinate has rate one.

Use $T^6$ independent masks at $L_0=R/1024$ and concatenate them. In expectation at most a $4\cdot 2^{20}T^6\beta^2=o(1)$ fraction of any ball of radius $2\beta R$ misses its center's label. Meanwhile the expected total residual pair mass with matching label and $D>R/128$ is at most $64^{-T^6}$. Thus for a ball as above there is a seed retaining at least half the ball on one label and with total far pair mass $\le 4\cdot64^{-T^6}$, by Markov. In that bucket the conditional pair mean of $D^2$ is at most
\[
 R^2(128^{-2}+4M\,64^{-T^6}/\tau^2)<R^2/64^2                  \tag{6}
\]
eventually. Here the live diameter squared is at most $MR^2$, and the loss is **two** bucket denominators.

Enumerate seeds, finding all buckets of current residual mass $\ge\tau$ by extending prefixes of their labels while retaining this mass. In each bucket choose a realized center $c'$ by successive input pins minimizing the expected squared distance to an independent bucket sample. The cost at each step is the sum over rows of $\sigma_i^2(p_i'+p_i''-2p_i'p_i'')$ from the two marginals (current pins and original bucket). Thus the cost is at most the pair mean. In the good bucket at least $15/16$ lie within $R/16$.

Clip this bucket by a strict majority of $T^{100}+1$ independent mask matches to $c'$ at $L_0=R/8$. Success probabilities are at least $3/4$ inside $R/16$, at most $1/4$ outside $R/4$. Each wrong classification outside the annulus costs $\exp(-\Omega(T^{100}))$ by the binomial bound. Some seed keeps at least half the bucket and admits at most $\exp(-\Omega(T^{100}))$ of the bucket from beyond $R/4$, again by Markov. Its conditional $4k$ moment divided by $(R/2)^{4k}$ is at most $2^{-4k}+2(2\sqrt M)^{4k}\exp(-\Omega(T^{100}))<1$. Only accept a removal after verifying its mass and actual moment (4). This proves (5) at termination. Ties in all searches use fixed ordering.

**Attack.** Using only the second moment in (6) could leave mass $1/M$ at distance $\sqrt M$ in radius units, with moment $M^{2k-1}$. Clipping supplies a separately verified moment. A long list of removed subsets must also avoid a growing-depth test. Within a pattern write each child as its raw mask-and-clip predicate intersected with the negation of *all earlier raw predicates* and the incoming path. Flatten path intersections across levels. The residual simply excludes all raw predicates. No recursive Boolean substitution is necessary.

## Loop 3 · Can a cutoff follow the signs on every terminal piece?

On a terminal residual under $P$ define $Z=\sum_{\rm light} w_i(u_i-c_{0i})/R$. The decision is $[Z\ge t]$ with exposed subtotals and the center subtracted from the original cutoff and the result divided by $R$. Let $\nu_0$ restrict $\nu$ further to $D(u,c_0)\le2R$ on light rows, for analysis only. Fix legal $z,r$. Draw $4k$-wise independent fair signs. Then
\[
 \Pr_\xi\!\left[\sup_t\nu_0\{|Z-t|\le 10h\}>\epsilon\right]
                    \le \exp(-\Omega(q\log T)).                  \tag{7}
\]

**Witness for a moving band.** If a band of mass $>\epsilon$ exists, draw $q+1$ points from its normalized restriction. Except with conditional probability at most $qT^{-14}/\epsilon$, for every $j=1,\ldots,q$ the point $y(u_j)$ is more than $\beta R$ from the affine span of *all the others*, by (5) conditioning on the other samples. Thus the mass under $\nu_0^{\otimes(q+1)}$ of such tuples with all score differences from $u_0$ at most $20h$ in absolute value is at least $\epsilon^{q+1}/2$. This leaves out each row in turn. Sequential novelty alone need not control the smallest singular value.

Fix a geometrically separated tuple before drawing the signs. Let $V$ have row $j$ given by $(y(u_j)-y(u_0))/R$ with columns scaled by $z_{\rm group}a_i/2^{\lfloor\log a_i\rfloor}$. These scalings have magnitudes in $[1,4]$. The distance of each row to the span of the others is at least $\beta$. Hence $\det(VV^\top)\ge\beta^{2q}$ by Gram–Schmidt, and $\operatorname{tr}((VV^\top)^{-1})\le q/\beta^2$ by the reciprocal squared distance formula (Schur complement). Rows have norm at most 16 and entries at most $4T^{-18}$ in magnitude. The difference vector is $V\xi$ plus a fixed translation.

For any translation the probability of the required box is at most
\[
                   (C h/\beta)^q+\exp(-\Omega(k)).               \tag{8}
\]
Use the majorant $\prod_j 2\,\mathrm{sinc}^2(x_j/(20h))$, with $\mathrm{sinc}(v)=\sin(v)/v$ extended at zero. This is $2^q$ times a characteristic function with product triangular density at most $(10h)^q$ supported on $|\omega_j|\le1/(10h)$. There $|(V^\top\omega)_i|\le4qT^{-18}/(10h)<1/2$. Under full independence the absolute characteristic function is bounded by $\exp(-\|V^\top\omega\|^2/3)$ by the cosine product. Integrate this Gaussian over all frequencies to get the first term using the determinant. For limited independence match the Taylor terms through order $4k-1$. The two remainders together are bounded by $2(e\|V^\top\omega\|/\sqrt{4k})^{4k}$ using the matched even moment, bounded by pairings. Since $\|V^\top\omega\|\le16q/(10h)$ this absorbs $2^q$ as well. These estimates include exact ties. Integrate (8) over tuples and divide by $\epsilon^{q+1}/2$ to prove (7).

For each point, the $4k$ norm over signs of $Z$ is at most $4(\sqrt{4k}+T)D(u,c_0)/R$, by pairings and Cauchy on the drift. Thus by (4)
\[
 \mathbb E_\xi\mathbb E_{\rm node}(16Z/B_0)^{4k}
 \le [64(\sqrt{4k}+T)/B_0]^{4k}.                                \tag{9}
\]
Evaluate $Z$ on all light rows before conditioning on the heavy pattern. This avoids paying for rare patterns.

### Deterministic construction, including a continuum of multipliers

Write $p_\nu$ for the unconditional probability of the incoming node **and exposed pattern** defining $P$. Always integrate the residual with its original subprobability. Each step at least halves $R$. For a fixed largest live scale there are $O_A(\log n)$ steps before it disappears, by the trivial cap and exposure rule. There are $O_A(T\log n)$ distinct scales by the range of $a_i$. Thus depth is $\le T^2$ eventually and $\sum p_\nu\le T^2$. All outgoing branches are disjoint. Total overflow probability is $\le T^2 2^{-4k}$, and the same bound controls the aggregate discarded in passing from $\nu$ to $\nu_0$.

For an explicit certificate use $C_k(\cos v)=\cos(kv)$ and
\[
 H(x)=\frac{\int_{-1}^x(C_k(v)/v)^2\,dv}{\int_{-1}^1(C_k(v)/v)^2\,dv},
 \quad Q_t(Z)=H((Z-t)/(2B_0)),\quad \delta=8B_0/(kh).
\]
The quotient by $v$ is polynomial since $k$ is odd. The denominator is at least $k/4$ by integrating on $|v|\le1/(2k)$ where $|\sin(k\arcsin v)|\ge k|v|/2$. Hence on $[-1,1]$, $H$ lies in $[0,1]$ and its step error away from zero is at most $4/(k|x|)$ by integrating the tail $v^{-2}$. It is increasing on the entire line. For $|t|\le B_0/2$ and shifts $|s|\le 8h$, the arguments stay in $[-1,1]$ for $|Z|\le B_0$. On $|Z|>B_0$,
\[
                  1+|Q_t(Z+s)|\le (16|Z|/B_0)^{2k}.             \tag{10}
\]
Indeed the coefficient absolute sum of $C_k$ is at most $3^k$ by recurrence, division by $v$ just shifts coefficients, the integral and normalization cost at most $8\cdot9^k$ times $\max(1,|Z|/B_0)^{2k}$, and the shifted argument has modulus at most $|Z|/B_0$ there.

For each fixed discrete choice test a product grid in $z_j,r_j$ with the largest dyadic mesh $\le h/(100(M+T+1))$ including endpoints of all intervals. For every grid vector require
\[
\begin{split}
 \mathcal M&=\sum_\nu p_\nu\int (16Z/B_0)^{4k}\,d\nu\le T^{-4},\\
 \mathcal L&=\sum_\nu p_\nu\max_{t\in h\mathbb Z,\ |t|\le B_0/2}
   \int [Q_t(Z+8h)-Q_t(Z-8h)+2\delta]\,d\nu\le 3/T.              \tag{11}
\end{split}
\]
The maximum is **inside** the sum. The bracket is nonnegative everywhere and at least one on $|Z|\le B_0, |Z-t|\le6h$. On $|Z|\le B_0$ it is at most $1+2\delta$, and at most $4\delta$ outside the $10h$ band. Beyond $B_0$ use (10) to charge a constant times the moment integrand. By (9) and Markov the first test fails with probability $\exp(-\Omega(k))$ or less. For the second, the expected aggregate $p_\nu$ of failures of (7) is at most $T^2\exp(-\Omega(q\log T))$. Except with probability $\exp(-\Omega(q\log T))$ this aggregate is $\le T^{-2}$. The good pieces cost at most $(1+2\delta)T^2\epsilon$, plus discarded mass, $O(T^2\delta)$ and $O(\mathcal M)$. Thus the second test also passes. This uses no union bound over terminal pieces.

There are at most $2^{T^2+O_A(T\log n)}$ combined choices of layout, exceptions, exponents, active groups, signs of multipliers and grid values. Union bounding proves the advertised probability. Enumerate a $4k$-wise independent source to find passing signs. Evaluate a polynomial of degree below $4k$ with independent coefficients in a binary field of size at least $M+1$ at distinct points, then apply a fixed nonzero binary linear functional. Interpolation proves independence. Pairwise masks use degree one and dyadic comparisons on the output word. To handle large gaps **round mask rates up to multiples of $2^{-b}$ with $b=\lceil\log(2^{30}(M+1)T^{20})\rceil$**, capped at one. This adds at most $M2^{-b}$ to mismatch bounds and improves the far bound since the mean increases. In the $T^6$ union bound the new loss is $o(1)$. In clipping use $3/4-M2^{-b}>2/3$ on the near side with the same exponential estimate. All fields have polynomial size and can be built by trial division of candidate irreducibles.

For true continuous parameters, $\mathcal M$ is convex in the multipliers at fixed discrete choices, and the grid contains every vertex, so its bound persists. On $D(u,c_0)\le2R$, rounding changes $Z$ by at most $4(\sqrt M+T)$ times the mesh, by Cauchy. For an interior true cutoff round $t$ separately to the closest grid point, including endpoints. A true $3h$ band on this good set is in the grid $6h$ band with $|Z_{\rm grid}|\le B_0$. Thus its aggregate mass is at most $3/T+T^2 2^{-4k}$, even for different cuts on every piece. No relative precision for the exposed subtotal is needed.

### Evaluate and certify the pair

Use $Q=0,E'=1$ at overflow and the exact bit with zero charge on exact pieces. For interior cuts use
\[
 Q=Q_t(Z),\qquad E'=Q_t(Z+2h)-Q_t(Z-2h)+\delta+(16Z/B_0)^{2k}. \tag{12}
\]
For exterior cuts take $Q=[t<0]$, $E'=(2Z/B_0)^{2k}$. Pointwise $|Q-f|\le E'$ by monotonicity and the shifted tail bound, including $Z=t$, and by (10) outside the interval. For exterior cuts a mistake forces $|Z|\ge B_0/2$. For interior cuts with $|Z|\le B_0$ and $|Z-t|>3h$, both shifted values are within $\delta$ of the same endpoint. Thus $e^2=\mathbb E(E')^2=O(T^{-1})$ by (11), overflow and the true band bound. Compute this squared certificate exactly even for an externally chosen sign vector. For a pair use the multilinear extension of the requested predicate on each parity case. Its linear and mixed coefficients have absolute values at most one and two. Cauchy gives error at most $3(e_1+e_2)+2e_1e_2$ with **joint** mixed terms. No independent-copy calculation is used.

**Resource attack.** Invoke [Williams, Theorem 1.2, p. 3](https://theoryofcomputing.org/articles/v014a017/v014a017.pdf#page=3) for exact counting of fixed-depth $\mathrm{ACC}\circ\mathrm{THR}$ of size $2^{n^\gamma}$ in time $2^{n-n^\gamma}$ with a fixed $\gamma>0$ for the maximum depth and modulus two. Masks are conjunctions, clipping is a DNF over winning subsets, and all predicates in Loop 2 have constant depth by flattening. Prefix searches retain $\le1/\tau$ prefixes. Conditional moments expand into sums over at most $(M+1)^{O(k)}$ conjunctions with these predicates, including powers of squared distance. The same holds for (11), (12), and intersections for the pair with optional parities. There are at most $2/\tau$ removed children per exposed pattern, at most $(M+1)^{1+4T^{36}}$ such patterns per node, and depth $\le T^2$. This bounds the total number of nodes by $2^{O_A(T^{39}\log n)}$. Enumerating clipping seeds costs $2^{O_A(T^{100}\log n)}$ per search and writing their formulas fits this bound. Sign seeds cost $O_A(k\log n)$ bits. All lists, arithmetic, and count calls together, excluding internal work of the counting oracle, fit $2^{O_A(T^{101}\log n)}\operatorname{poly}(n)$, allowing even products of all term denominators to clear fractions. Use the Chebyshev recurrence. Taking $c<\min(\gamma/210,1/210)$ suffices. Bounded lengths can use exhaustive evaluation. This is a CAPP result, with no claim of faster exact counting for the original pair.

## Loop 4 · Can an asymmetric support hide a complex permutation?

Use independent uniform feature vectors $u,v$ of $m$ blocks of $d\ge2$ bits each, $s=2^d$, and **any** permutation $U$ on the whole left cube. Optional independent tag bits $a_i,b_i$ are on the left and right respectively. For an untagged letter use zero in place of both tags. Write
\[
 Y_i=(-1)^{U_i(u)\cdot v_i+a_i+b_i},\qquad
 p(Y)=\sum_{S\subseteq[m]}p_S Y_S,\qquad Y_S=\prod_{i\in S}Y_i . \tag{13}
\]
The feature bits may be any onto binary linear image of uniform physical bits, so the pullback is injective on Walsh labels. The real score before thresholding has at most $2^B$ nonzero physical Walsh coefficients after collection, $B\ge2$. There is no symmetry, product, or coefficient size restriction. Write $k_*$ for the largest active set size and $m_*$ for the size of their union over all nonzero coefficients. Handle constants directly.

For an inclusion-maximal active $S$, take the right vector frequency $\lambda$ with block support **exactly** $S$. Summing over $v$ forces $U_i(u)=\lambda_i$ on $S$, and terms missing any block of $S$ vanish. There is no active strict superset. The coefficient function left after transforming $v$ is exactly
\[
             p_S\,(-1)^{\sum_{i\in S}(a_i+b_i)}
                      [U_S(u)=\lambda_S].                        \tag{14}
\]
Every such fiber has density $s^{-|S|}$ by bijectivity. Its indicator has Walsh support at least $s^{|S|}$ by Parseval and the bound of density on each coefficient. The tags only shift frequencies. Consequently
\[
        \sum_{S\ {\rm maximal}}[s(s-1)]^{|S|}\le2^B,\quad
        k_*\le B/d,\quad m_*\le 2^B.                             \tag{15}
\]
This replaces separation by tags. It avoids assuming the binomial multiplicity of a symmetric score.

**Attempt to recover a single letter.** For fixed $S$, retain now **all** $\lambda$ supported inside $S$, projecting onto the corresponding tag frequencies of $S$ as well. Lower terms can contribute on proper supports. To avoid that interference use just the full-support indicators (14). Their sum over values of the other coordinates recovers $[U_i=t]\prod_{j\in S\setminus\{i\}}[U_j\ne0]$ for $t\ne0$. This does **not** recover the letter when another block vanishes. This is a real obstruction to inferring individual letter complexity by summing those slices alone.


Take untagged $p=(1-Y_1)(1-Y_2)$. Keep $U_i=u_i$ except when $u_2=0$, where we shift block one by $e_1$ times an arbitrary Boolean function of all later blocks. This is a permutation, and the score is unchanged since $Y_2=1$ there. The individual $Y_1$ can have exponential Walsh cost by pinning $u_2=0,u_1=0,v_1=e_1$ and choosing the inner product of two equal halves of the later bits as control (its sign has full support in frequency). Restriction cannot increase support. This refutes unrestricted recovery of letters, without refuting compression of the sign.

Here are three valid ways to obtain at most $2^{O(B)}$ physical characters **per active letter**.

1. For **any permutation with all tags**, project onto the tag frequency of a set $S$ containing $i$ with $p_S\ne0$. Remove those tag signs to get $p_S$ times the untagged product. Setting $v_j=0$ for $j\ne i$ isolates the untagged letter. Restore its tags. All operations take place on the independent feature cube before pullback.
2. For **any permutation without tags**, the same bound follows for all scores with $\sum_{S\ni i}p_S\ne0$ for every active $i$. Restrict all other right vectors to zero. This gives a constant plus a nonzero multiple of $Y_i$. The condition is generic for each fixed support. More generally, setting other right vectors to zero and taking inclusion-exclusion on $S$ isolates $(\sum_{T\supseteq S} p_T)\prod_{i\in S}(Y_i-1)$ at cost $\le2^{B+|S|}$. The counterexample shows why dividing by one of these factors is invalid.
3. For **every score, with any subset of tags**, it suffices that each active letter is local on $O(B)$ feature bits. This holds for the 64W permutation $U_i=(p_i',z_i'+[p_{i+1}'=0])$ where $u_i=(p_i',z_i')$ has $d-1$ prefix bits and indices are cyclic. Each letter uses at most $3d+2$ bits. In general it suffices to have that character cost directly. One may also use the second argument on nondegenerate letters and locality on the others in the untagged case.

## Loop 5 · A nonsymmetric tail bound in the correct probability law

In each of the three cases, the weak sign $F=\operatorname{sgn}p(Y)$ admits one real physical approximant of squared error $\le\zeta$ simultaneously on all splits with rank
\[
  2^{O_\zeta(B^3)}.
                                                                    \tag{16}
\]
The analytic input is [Average sensitivity of polynomial threshold functions, Theorem 1](https://mathcommunity.github.io/oai-math-revised/papers/Average-Sensitivity-of-Polynomial-Threshold-Functions-September-25-2026/main.pdf#page=1), the uniform bound $8j\sqrt l$ for a degree-$j$ threshold on $l$ independent fair signs, with ties positive. We use the bound with growing degree. Here is the reduction including the biased law.

For a fair cube, color coordinates independently in $a\ge2$ bins, multiply each by a fresh independent fair sign common to its bin, then reverse one uniformly chosen bin sign. Given colors and starting values, the restricted sign has degree at most $k_*$ in the bin signs after multilinearization. Thus disagreement is at most $8k_*/\sqrt a$ (trivial too if $k_*>a$). The newly signed point is uniform independently of colors and chosen bin, and the flips have independent probability $1/a$.

Our letters are independent because $U$ is a permutation and $v$ and tags are independent. Untagged letters have **mean $1/s$**, tagged ones mean zero. For each mean $\mu_i$ independently freeze the bit at $+1$ with probability $\mu_i$, else draw a fair sign. Use the preceding flip coupling on all nonfrozen signs with the same freezes at both endpoints. Each coordinate pair is independent of the other pairs in the resulting law. Its normalized centered correlation equals $1-2/(a(1+\mu_i))$, since disagreement is $(1-\mu_i)/a$. In the orthonormal basis of products of $(Y_i-\mu_i)/\sqrt{1-\mu_i^2}$ write the coefficients of $F$ as $c_S$. Then
\[
 \frac12\sum_S c_S^2\left(1-\prod_{i\in S}
           (1-2/(a(1+\mu_i)))\right)\le 8k_*/\sqrt a.            \tag{17}
\]
The bracket is at least $1-e^{-1}$ for $|S|\ge a$. Keep degrees through $D=\min(m_*,\lceil C_\zeta k_*^2\rceil)$ with a sufficiently large constant. This proves the error bound in the actual law, preserved by the onto pullback. If a centered letter uses at most $2^L$ characters, the log support is at most
\[
               D[L+\log(e m_*/D)].                              \tag{18}
\]
Indeed $\sum_{j\le D}\binom{m_*}j\le(e m_*/D)^D$. Each physical character has rank one on every split. Now $L=O(B)$ and (15) gives (16). For the cyclic model one can take $L=3d+3$. A fixed sign multiplier of bounded rank costs that rank factor. A pre-threshold sign twist at zero need not multiply the output. For a signed score twist $g$, use $\operatorname{sgn}p$ on $g=1$ and $\operatorname{sgn}(-p)$ on $g=-1$ with their own approximants at $\zeta/2$, gated by $(1\pm g)/2$. The sum of errors on the two disjoint cases is at most $\zeta$.

**Sharper ceiling.** In the cyclic model suppose $k_*(d+\log(m_*/k_*))\le C B$. This follows, for instance, if the number of highest-degree nonzero terms is at least $\binom{m_*}{k_*}^{c_0}$ for fixed $c_0>0$, by (15). Every coefficient can vary independently and the remaining support is arbitrary. When $k_*\le C' B/\log B$, (18) is $O_{\zeta,C,C'}(B^2/\log B)$ since $D\ge k_*$. Otherwise $d=O_C(\log B)$ taking $C'\ge1$. For $m_*\le B^2/\log^2 B$ the full expansion has log cost $O(m_*d)$ by summing letter products. For larger $m_*$, $k_*\le B$ gives $\log(m_*/k_*)\ge\frac12\log B$ eventually, so $C'=2C+1$ suffices in the first case.

**Attack.** A single monomial on $k$ letters with $d$ fixed and a sum of $2^k$ unrelated singletons can have $B=O(k)$ in the cyclic model and $k\log(m_*/k)=\Omega(k^2)$. A binomial charge would be false. This explains why (16) has a larger exponent. Neither the score-cost premise nor a bound on supports of equivalent scores follows here from a gate budget.

## Loop 6 · Does a bulk change of the score still give high rank?

Take one cyclic system of $2m+1$ tagged letters, one selector $Y_0$ and two consecutive windows $I,J$ of $m$ letters each. For fixed desired loss $0<\zeta<1$ take integer $C$ with $1/C\le\zeta/8$, $\lambda=\lceil\log(n+2)\rceil$, $d=\lceil\log\lambda\rceil$, $a=\lfloor\lambda/(512Cd)\rfloor$, $m=2a^2$, $l=a^2-Ca$, $r=a^2+Ca$. At sufficiently large lengths define
\[
 P(t)=(-1)^r\prod_{j=l}^{r-1}(2t-2j-1),\qquad
 W=\tfrac12[(1+Y_0)P(t_I)+(1-Y_0)P(t_J)],                       \tag{19}
\]
where $t_K$ counts negative letters of window $K$. The sign agrees with $(-1)^t$ on the selected central interval and never ties. Its squared distance from
\[
 F_*=\tfrac12(Y_I+Y_J+Y_0Y_I-Y_0Y_J)
\]
is at most $4/C^2$ by variance $m/4$ and independence of the selector. Swapping windows changes the target with probability $1/2$, hence the sign with probability at least $1/2-2/C^2$. The highest degree is $2Ca+1$ with at least $\binom m{2Ca}$ active sets from a single window with selector, by multiplying the leading terms on distinct letters. This satisfies the sharper density condition for large lengths.

### Exact physical implementation

Use independent pools of sizes $N=\lfloor n/2\rfloor,\lceil n/2\rceil$. In each, encode $(2m+1)(d+1)=b$ features by the array of [58W, Loop 5](../seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md). In the binary field of size $Q=2^{\lfloor(\log N)/4\rfloor}$, index columns by $z,v$ and rows by $j=0,\ldots,b-1$ using entries $v\cdot z^j$ in a polynomial basis, with $z^0=1$. Repeat each column $2\lfloor N/(2Q^2)\rfloor$ times and zero pad. Every row is even and every nonzero combination has absolute bias at most $b/Q+2Q^2/N=o(1)$ by root counting and averaging over $v$. This proves onto mapping and explicit polynomial-time construction.

Each letter uses at most $3d+2$ features, so can be expanded exactly with denominators dividing $2^{3d+2}$ and coefficient absolute sum at most $2^{3d+2}$. Use $2t_K=m-\sum_{i\in K}Y_i$. There are at most $2(1+2^{3d+2})(1+m2^{3d+2})^{2Ca}$ terms before collection, with log below $\lambda/4$ eventually. Clear by $L_0=2^{1+(3d+2)(2Ca+1)}$. Even after clearing the coefficient absolute sum is $2^{O(Ca(d+\log m))}$ by bounding the constant in each linear factor by $O(m)$. Every physical mask $b'$ is even. Write $g(t)=(-1)^{\lfloor t/2\rfloor}$. Compile a mask by
\[
 g(|b'|)\left(1+\sum_{j=1}^n(g(j)-g(j-1))[|x\oplus b'|\ge j]\right)
       =g(|x|)(-1)^{b'\cdot x}.                                  \tag{20}
\]
This telescopes by $|x\oplus b'|=|x|+|b'|-2|x\cap b'|$. Thus the exact integer top score is $L_0 g(|x|) W$, with full-support signed unit bottom weights and varying cuts, fewer than $n^2$ comparisons eventually. Constants go into the top affine term. Also $g(i+j)=g(i)g(j)(-1)^{(i\bmod 2)(j\bmod 2)}$, so untwisting doubles rank at most.

### Hostile splits

Each tagged product on $S$ has normalized operator norm $s^{-|S|/2}$ on the two feature pools. Remove tag signs diagonally. The remaining rows are characters indexed by $U_S(u)$, each with equal multiplicity and orthogonal to the other labels. Thus $F_*$ has norm at most $2s^{-m/2}$. On any physical split with each side at least $\eta n$ for fixed $0<\eta\le1/2$, orient distinct pools to leave at least $\eta n/3$ positions on their assigned sides. Each side has a qualifying pool and the other pool cannot be small on both sides. Pin all unassigned positions. On a retained fraction $\alpha$ of a pool, the kernel $K$ of frequency restriction satisfies $\alpha\le1/|K|+o(1)$ by averaging characters over $K$ on the original columns. Pinning thus puts diagonal signs on the normalized Walsh coefficient matrix and sums frequencies in fibers of bounded size. Each summation operator has norm $\le\sqrt{|K|}$ by disjoint rows. Walsh change of basis preserves normalized matrix norms. The rectangle bound $O_\eta(s^{-m/2})$ holds globally by summing block bilinear forms with the square-root slice weights and applying Cauchy on both sides.

A rank-$b_*$ approximation to the twisted sign, after untwisting and projecting the target on its column space, therefore has RMS error at least
\[
       \sqrt{\max(0,1-O_\eta(b_*s^{-m}))}-2/C.                   \tag{21}
\]
For $b_*\le2^{md/2}$ the squared error is at least $1-\zeta$ eventually. Here $md=\Theta_\zeta(\log^2 n/\log\log n)$. No conditional version of the central-window probability was assumed on pinned rectangles.


### Replay and independent review

From the repository root run

~~~sh
d=rhofloor/sketches/blueprints/seam_65w_worstcase_top_capp_and_nonsymmetric_d2_rank
p="$d/probe_seam65w.py"
taskset -c 3 python3 "$p"
taskset -c 3 python3 -O "$p"
taskset -c 3 ./tools/mutate "$p" --core 3 --seed 65 --limit 10 --check-opt --data-checks
taskset -c 3 ./tools/mutate "$p" --core 3 --seed 65 --limit 10 --check-opt
~~~

The two stdout streams matched byte for byte via `cmp`. The baseline SHA-256 was `0c1a941ed0aec8fa0896b8ad0581fd6394ad5d34207500e3a422ea15a9007b58`. The final audit gave **31/31 TARGETED** in each mode and **10/10 KILLED_EXC** in each mode from 2,568 source candidates. Data mode replaces source mutation, hence the separate commands. These are sampled results. Earlier samples exposed a band-domain check masked by a large allowance, a rate-rounding bound with slack, a shared tag reference, and three edits equivalent on the old fixtures (central roots never tie, masks had no preexisting padding at the call site, and bits square to themselves). I replayed six corresponding edits in memory on the final checks. Both modes rejected all six, using an independent domain check, exact excess, bitwise letter oracle, weak threshold at zero, already padded inputs and fractional XOR. The large-step check uses $C_k^2=(1+C_{2k})/2$ at $k=513$ to make the band majorant genuinely smaller than one off the band.

The small bank gives center price $14/5$ against pair mean $73/25$. The moving band totals 100 versus 85 with a common center, and 2,266 acceptances would drop to 1,314 with strict cuts. The probe checks ordered signed contractions, clipping predicates and first removals, exponent gaps, all 336 weighted ordered triangles, translated boxes, interior and exterior charges, shared-input mixed products, both signed null-site matrices of 64W (15), permutation direction, tag frequencies, unbiased and biased couplings, and signed folds with pins in both orientations. The untagged singleton-window selector matrix has rank 22. The four rows with zero selector label span the four second-block characters. Each nonzero selector label adds six independent contrasts from the two windows, seen at frequencies with that label and a nonzero frequency on just one window. The separate hidden-permutation example changes 32 letter entries and zero score entries. The five-letter compiler checks 8,705 collected terms with exact cleared scores at 14 physical inputs, including both signs and both magnitudes. It uses even padding of independent features for this finite identity, separately from the small array test.

The probe checks finite identities and countermodels. It does not implement the asymptotic counting theorem, certify all sufficiently large parameter inequalities by computation, or test every physical split at growing lengths. The first unrestricted gaps are control of a prescribed sign vector on diffuse residuals in (7)–(9), and any deduction of the score-cost hypothesis of (15) from general depth-two size.

