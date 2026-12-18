# Seam 58W · Adaptive votes after Walsh projection and a depth-two rank obstruction

Stage 1 research manuscript. [Standalone finite audit](probe_seam58w.py). Input errors use uniform probability. For a function matrix on a split we divide by the square root of its number of entries when computing singular values, so Frobenius norm equals root mean square. Frame and tensor norms use ordinary Euclidean coordinates. Logs are binary. The opening gauge, recall and bridge searches pointed to [56W](../seam_56w_stddev_correlated_ltf_multiorder_and_l2_rank_tc0/SEAM_REPORT.md), its private orders and its two proposed filter tests. We use the independent bank from [54W, Loop 5](../seam_54w_weighted_digit_cancellation_and_quadratic_tc0/SEAM_REPORT.md). The two rank statements below concern **different banks**.

## Results and scope

* **All adaptive weights on the random bank.** For even $n$, take $M=\lfloor n^{11/4}\rfloor$ independent uniform sign rows and $h_i(x)=[\sigma_i\cdot x\ge0]$. With high probability, simultaneously for **every** $w\in\mathbb R^M$ and $\theta\in\mathbb R$, the bit $[\sum w_i h_i\ge\theta]$ has, on **each** split, a certified surrogate of $o(1)$ mean-square error and quasipolynomial rank. The surrogate can depend on the split. The deterministic search and pair CAPP take quasipolynomial bit time for quasipolynomial input lengths. The estimate is for any Boolean function of two outputs and constantly many input parities. Even the coupling of the two banks can be arbitrary if each bank is good. No list of directions, margin hypothesis or sample of labeled inputs is used. The proof also covers $M\le n^{3-\gamma}$ for any fixed $0<\gamma\le1/4$.
* **One depth-two threshold with superpolynomial approximate rank.** There is an explicit polynomial-size threshold of full-support, unit-magnitude signed majorities with varying integer cuts whose sign has squared distance $1-o(1)$ from all rank $2^{o(\log^2 n/\log\log n)}$ real matrices on every balanced split. In fact any fixed desired nonzero fraction of energy requires rank $2^{\Omega(\log^2 n/\log\log n)}$. This exponent is tight for this example at fixed error. One can use fewer than $n^2$ bottom gates eventually, and a homogeneous variant has only one exceptional input weight per bottom comparison. This gives a depth-two obstruction at a smaller rank scale than 56W's depth-three parity. It is compatible with subexponential rank. The last gate makes **one comparison**, with no intermediate parity layer.
* **Private orders.** For products of up to $2\lfloor n^{1/4}\rfloor$ votes on private windows of size at most $n^{1/8}$, including arbitrary integer subtotals and parity controls, there is a deterministic counting algorithm of additive error $2^{-n^{1/3}}$ (up to integer rounding of the exponent) in $2^{n-\Omega(n^{5/8})}$ bit time. This gives certified pair CAPP and includes literal depth-three families with arbitrary top and data weights, with no piece condition on permutations. For general programs the simultaneous separation method has a sharp logarithmic transition. Even signed products of $O(\log n)$ width-four programs can have exponential approximate rank on **every** large pinned split. A polynomial-width construction gives the same obstruction for Boolean conjunctions at relative mean-square error, from logarithmic to polynomial product length.
* **One explicit hard bit.** The cubic of 56W in $\mathrm P\subseteq\mathrm E^{\mathrm{NP}}$ has error at least $1/2-o(1)$ against the positive families, uniformly at each supported length. For the random bank this holds with high probability against all weights together.

The random-bank rate means that for each fixed $\epsilon>0$ the probability that the **worst** best certificate exceeds $\epsilon$ tends to zero. Equivalently some deterministic vanishing bound works with high probability. We specify a deterministic search with a returned numerical error bound, but no explicit rate of that convergence. On adversarial inputs the returned bound is always sound and can be large. Descriptions for the larger size convention of 56W may have $S=2^{\lambda^{\lceil\log\lambda\rceil}}$ bits for $\lambda=\lceil\log(n+2)\rceil$. The first algorithm then takes $(nS)^{\operatorname{polylog} n}$ time. Algorithms take rationals. A real dichotomy on the bank can also be represented using polynomial-bit integers by strict separation, unit gap constraints and clearing a basic solution by determinants as in 56W, Loop 1. There is no claim about unrestricted depth-two CAPP, general private program counting at polynomial length, or a separation of complexity classes.

## Loop 1 · Which modes survive adaptive weighting?

Use probability-normalized Walsh coefficients and $\chi_A(x)=\prod_{j\in A}x_j$. Write $p_0=2^{-n}\binom n{n/2}$, $\mu=(1+p_0)/2$. The level-$j$ coefficient on $A$ of row $i$ is $c_j\chi_A(\sigma_i)$ where, for $j>0$,
\[
 c_j=\frac{p_0}2(-1)^a\binom{n/2}a/\binom n{2a},\qquad a=\lfloor j/2\rfloor .
\]
See [55W, (9)](../seam_55w_threshold_aware_tc0_past_real_rank_and_depth3/SEAM_REPORT.md). The even levels are half the tie slice, with generating polynomial $(1-z^2)^{n/2}$. For an odd level take a discrete derivative in one included coordinate, leaving the other signs on the sum $-1$ slice. Its even products have the tie average by negation.

**Self-attack.** Removing just degree one, or even every fixed low degree, fails a uniform variance test. Set $w_i=\chi_{[n]}(\sigma_i)/\sqrt M$. The full-parity coefficient alone has squared size $M p_0^2/4=\Theta(M/n)$. The same calculation with $w_i=\sigma_{i1}/\sqrt M$ forces removal of the linear part if it was retained. Both examples are regular. A single input parity is cheap to keep exactly.

Fix an odd $D\ge5$. Write a row as
\[
 h_i=\mu+c_1\sigma_i\cdot x+c_n\chi_{[n]}(\sigma_i)\chi_{[n]}(x)+P_i+E_i,\qquad
 P_i=\sum_{3\le j\le D,\ j\ {\rm odd}} c_j\sum_{|A|=j}\chi_A(\sigma_i)\chi_A(x).
 \tag{1}
\]
Below, for every fixed $D$, on events of probability tending to one,
\[
 \sup_{\|a\|_2=1}\Big\|\sum a_i E_i\Big\|_2^2\le e_D+o(1),\quad
 \Big\|\sum a_i P_i\Big\|_2^2=v_D+o(1)\quad(\|a\|_2=1),                 \tag{2}
\]
where $e_D\to0$ and $1/(12\pi)\le v_D\le1/4$. The errors are uniform, including after choosing supports. Here and below assertions over a fixed list of degrees can be intersected before choosing weights.

### A frame estimate with room below the cubic dimension

Let $N_j=\binom nj$ and let $R_j$ have rows $r_{ij}=(\chi_A(\sigma_i)/\sqrt{N_j})_{|A|=j}$. For fixed $j$ and $m\le n^{j-\beta}$ rows, any fixed $\beta>0$, the row Gram matrix differs from identity by $o(1)$ in operator norm with failure $O(n^{-C})$ for any prescribed $C$ (for some power saving in the norm). Here is a proof to make clear why the full number of rows is allowed.

For independent rows the inner product has $L^b$ norm $O_{j,b}(N_j^{-1/2})$ for every fixed positive integer $b$. In an even moment, every underlying sign index must occur at least twice, leaving at most $jb/2$ distinct indices. Increase odd exponents to the next even one. Expand the trace of the $2p$th power of the off-diagonal Gram matrix as closed walks with adjacent indices different. Whenever a label occurs only once, integrate out its row. Since $\mathbf E r^\top r=I/N_j$ for one row, this costs $1/N_j$ and joins its neighbors. For equal neighbors delete the resulting loop of value one, merging the two neighboring occurrences. Stop at a singleton or a cyclic word of length $l$ in which all labels recur. If $b$ integrations were performed, $2b+l\ge2p$ with $l=0$ at a singleton. There are at most $b+l/2+1$ labels. Hölder costs $O_{p,j}(N_j^{-l/2})$ on remaining edges, even when edges repeat. Thus the expectation is at most
\[
              O_{p,j}(m)(m/N_j)^p .
\]
There are only constantly many walk types. Markov with $p$ sufficiently large proves the estimate. This also proves, by partition into blocks of $\lfloor n^{j-\gamma/4}\rfloor$ rows and addition of squared norms,
\[
 \|R_j\|_{\rm op}=O(1)\ (j\ge3),\quad
 \|R_2\|_{\rm op}=O(n^{1/2-3\gamma/8}),\quad
 \|R_1\|_{\rm op}=O(n^{1-3\gamma/8}).                               \tag{3}
\]
The first assertion uses all rows in one block, with row Gram $I+o(1)$. All block partitions here are fixed in advance.

For fixed $j=2l+1$, $N_j c_j^2\to b_l=\binom{2l}l/(2\pi\,4^l(2l+1))$. Summing $b_l$ over $l\ge0$ gives $1/4$ by integrating the binomial series of $(1-u^2)^{-1/2}$ from zero to one. Take $v_D=\sum_{1\le l\le(D-1)/2} b_l$, $e_D=\sum_{l>(D-1)/2} b_l$. For the retained odd levels use the row Gram estimate. The fixed even levels $j\ge2$ have $|c_j|\sqrt{N_j}=O_j(n^{-1/2})$. For $j=n-k$, fixed $k>0$, the analogous bound is $O_k(n^{-1/2})$ for even $k$ and $O_k(n^{-1})$ for odd $k$, and the frame is $R_k$ up to row signs and column permutation. Thus (3) disposes of the even low levels and $n-4,\ldots,n-1$. For the remaining discarded levels between $6$ and $n-5$, $c_j^2=O(n^{-7})$ by the consecutive ratio $(2a+1)/(n-2a-1)$ and symmetry. The expected squared off-diagonal Frobenius norm of their Gram is at most $M^2\sum_{A\ {\rm there}}c_{|A|}^4=O(M^2 n^{-7})=o(1)$ by Walsh orthogonality. The diagonal is at most $e_D+o(1)$ by Parseval. This proves (2). We keep the cubic for its variance, instead of putting it into the potentially large shift.

## Loop 2 · Can adaptive coefficients make the polynomial tail non-Gaussian?

Put $Z=\sum a_iP_i$ with $\|a\|_2=1$. For fixed $D$, along any sequence of the good banks with $\|a\|_\infty\to0$, $Z$ converges in all fixed moments to $N(0,v_D)$. We need more than its marginal law.

Represent a degree-$j$ component by a symmetric tensor $T$ with entries equal to the multilinear coefficients divided by $j!$ on ordered distinct tuples and zero on repeats. Then $j!\|T\|_F^2$ is its variance on signs or standard independent Gaussians. Every flattening across $s+t=j$, $s,t\ge1$, has operator norm $o(1)$ for the diffuse sequence above. Moreover, **even without diffuseness**, contraction in one slot against any coordinate vector or any $r_{h1}$ with $a_h=0$ has norm $o(1)$, uniformly.

To check these claims, pass to unordered sets on the two sides, changing only bounded normalization factors depending on $j$. The matrix, up to a bounded factor $O_j(|c_j|\sqrt{N_s N_t})=O_j(1)$, is
\[
                  R_s^\top\operatorname{diag}(a)R_t
 \quad\text{with intersecting pairs of sets zeroed}.                 \tag{4}
\]
For the operator bound randomly color coordinates red or blue and keep rows supported on red and columns on blue. The average times $2^j$ implements zeroing. It suffices to bound the original matrix. For the one-slot contraction bound we address zeroing separately below.

With high probability the maximum absolute inner product of different $r_{i1}$ is $O(\sqrt{\log n/n})$ by the sign tail. For level two the maximum is $O(\log n/n)$ by squaring the unnormalized level-one sum and subtracting $n$. Assume $s\le t$. When $t\ge3$, (3) reduces the bound to $\|\operatorname{diag}(a)R_s u\|_2$ on unit $u$. For $s\ge3$ use (3) directly. For $s=1,2$, at most $O_\epsilon(1)$ entries of $R_su$ exceed any fixed $\epsilon>0$ in magnitude. Otherwise a fixed subset of more than $2/\epsilon^2$ such rows contradicts the Gram row-sum bound. Thus the norm is at most $\epsilon+O_\epsilon(\|a\|_\infty)$.

**Self-attack.** For the cubic, using the global norm of $R_2$ in this last step loses a power of $n$. Set $k=\lfloor n^{1-\gamma/4}\rfloor$. Simultaneously every subset of at most $k$ rows of $R_1$ has operator norm at most 8 with high probability. It suffices to take subsets of size $\min(k,M)$ by extension. For each subset use $1/4$ nets on the two unit spheres of sizes at most $9^k,9^n$ by packing. A fixed bilinear form has tail at $4$ at most $2e^{-8n}$ by the independent sign bound. The subset count is $e^{o(n)}$ and the two net errors cost a factor two. For unit $u$, retain the $\min(k,M)$ largest entries of $R_1u$ in absolute value. On this set $R_2$ has bounded norm by its coherence and $k\log n/n=o(1)$. Use the preceding $\epsilon$ argument there. Off this set the entries are at most $8/\sqrt k$ and (3) costs $O(n^{-\gamma/4})$ after multiplication. This proves the flattening claim.

For contraction by a coordinate in the one-slot flattening, (4) before zeroing costs $O(n^{-1/2}\|R_{j-1}\|_{\rm op})$, and zeroing just deletes columns. For a disjoint head direction $r_{h1}$ before zeroing, use $O(\sqrt{\log n/n}\|R_{j-1}\|_{\rm op})$ by coherence. The removed entries in the scalar contraction at column $B$ are a sum over at most $j-1$ coordinates in $B$. Cauchy bounds the squared norm of the correction by $(j-1)/n$ times the squared Frobenius norm of the unmasked matrix (including the bounded factor). That norm is at most $O_j(\|R_{j-1}\|_{\rm op})$ since $\|\operatorname{diag}(a)R_1\|_F=1$. All these bounds vanish. In particular the largest squared coordinate contraction is $O_D(n^{-3\gamma/4})$.

### Moment argument

For context see [Noreddine and Nourdin, Theorem 1.1](https://www.sciencedirect.com/science/article/pii/S0047259X1100025X) on joint convergence in Gaussian chaoses. We give the pairing argument needed here directly. First use Gaussian inputs. In products of the homogeneous polynomials, the Gaussian moment rule pairs slots, with internal pairs vanishing on the zero diagonals. It follows by differentiating the Gaussian exponential moment. A connected component of two fully paired tensors gives their covariance after summing the pairings. In any larger connected component choose neighboring vertices with at least one of the two also incident elsewhere. Contract their common edges first. The Frobenius norm of the result is at most the flattening norm of the partially used tensor times the other Frobenius norm. Finish by contracting groups along all shared edges, using the product of Frobenius norms as an upper bound at each step. Thus every larger component costs $o(1)$. This works also with a unit linear form in the list, even one chosen from the tensor, since a partially used vertex has degree at least two. The joint moments of $Z$ and that linear form converge to those of **independent** normals of variances $v_D,1$. Moment convergence implies weak convergence here by Gaussian moment determinacy.

For transfer between signs and Gaussians we give the details used also in Loop 3. A multilinear polynomial of fixed degree $D$ on any mixture of the two has $\|P\|_{2b}\le C_b^D\|P\|_2$ for fixed integer $b$. In one variable $\mathbf E(u+Xv)^{2b}\le (u^2+C_b^2v^2)^b$ by coefficient comparison. Induct on variables using $P=U+XV$, Minkowski in $L^b$ and degree $D-1$ for $V$. In a coordinate replacement the squared $L^2$ norm of $V$ is the sum of squared coefficients involving that coordinate, its influence. These influences sum to at most $D\|P\|_2^2$ and for $Z$ their maximum tends to zero by the coordinate bound. In a fixed moment expansion the first two orders cancel, and by Hölder the remaining cost sums to $O_{D,b}(\sum_i {\rm Inf}_i^{3/2})=o(1)$ for bounded norm. The same argument by Taylor's formula applies to smooth tests with bounded third derivatives on any fixed vector of such polynomials, using summed influences. This proves the asserted sign moments. We never use this replacement for an uncontrolled large linear shift.

## Loop 3 · A moving cutoff can depend on the same inputs

Let $H$ be a head of at most $K$ rows disjoint from the support of $a$. Write
\[
             B=\beta+\langle u,x\rangle+\sum_{i\in H} d_i h_i(x).
\]
Coefficients may be arbitrary and unbounded. A term $\beta'\chi_{[n]}(x)$ will cost a union over the two possible shifts, with **no conditioning**. For $Z$ of Loop 2 or $Z=0$ we first compare $\Pr[|Z+B|\le r]$ with a Gaussian experiment, at any fixed $r>0$.

**Order of limits.** Keep $D,K,r$ fixed as $n\to\infty$. Uniformly up to an additive $o(1)$ one may upper-bound this probability by the supremum, with the same head coefficients $d_i$, of
\[
 \Pr\left[\left| Z(g)+\langle v,g\rangle+b+
            \sum_{i\in H}\big(d_i[G_i\ge0]+\alpha_i G_i\big)\right|\le 2r\right].
 \tag{5}
\]
Here $g$ is a fresh standard Gaussian vector in dimension $n$, $G_i$ are independent standard normals independent of $g$, and $v,b,\alpha$ can be arbitrary. In particular (5) pays no factor exponential in $K$ on the main term.

To prove this uniform assertion, follow any alleged violating sequence and pass to subsequences. Remove the largest $J=\lfloor n^{\gamma/4}\rfloor$ absolute coefficients of $u$. If the remaining norm tends to infinity, the concentration probability of the original linear form in any fixed interval tends to zero. Indeed if the $J$th magnitude is bounded below, condition on all but these $J$ bits, flip signs to make coefficients positive and use the antichain bound on intervals shorter than twice this lower bound. A random ordering's initial segments hit an antichain at most once, giving probability at most $\binom J{\lfloor J/2\rfloor}2^{-J}$ under uniform subsets. Cover the interval by constantly many shorter intervals. Otherwise pass to a subsequence where the $J$th magnitude tends to zero. The remaining normalized sum converges to a standard normal by expanding the product of cosines at each fixed frequency, so shrinking intervals have vanishing mass uniformly by continuity. A union over $2^K$ head values and truncation of $Z$ at an arbitrarily large constant by (2) finish this case.

In the bounded remaining norm case, remove the largest $2J$ instead. The remaining coefficients are $o(1)$ in sup norm and bounded in Euclidean norm. Preserve the removed raw bits in the shift and delete their monomials from $Z$ and from all $K$ linear row projections $r_{i1}x$. This costs $o(1)$ in $L^2$ by Loop 2 and $2J/n=o(1)$. A sign change of a row costs $o(1)$ in probability by the largest binomial atom on the remaining coordinates and the vanishing deleted norm. Condition on the removed bits for the shift only. Apply the smooth replacement of Loop 2 to the remaining linear form, truncated $Z$ and the $K$ row projections. More explicitly, split by head patterns, majorize the interval indicators with smooth cutoffs widened by a fixed fraction of $r$, and thicken row half-lines by $\zeta>0$. Derivative bounds are independent of all translations, including the head totals. The Gaussian boundary cost is $O_K(\zeta)$ since row variances tend to one. Take $n$ large then $\zeta$ arbitrarily small. Restoring deleted Gaussian coordinates in $Z$ and the row projections costs $o(1)$ as before. These comparisons can use successively smaller fixed pieces of the slack $r$.

The $K$ head directions have Gram $I+o(1)$ by coherence. Orthonormalize them with $o(1)$ changes in norm, hence $o(1)$ sign errors, **leaving the linear form unchanged**. Decompose that form in the new basis and its orthogonal complement. Replace the Gaussian coordinates along this span in $Z$ alone by independent copies. The mean-square cost is $o(1)$ by the last contraction estimate of Loop 2. In detail, for a tensor in (1) the Gaussian polynomial is its Wick polynomial (use the generating function $\exp(\langle t,g\rangle-\|t\|^2/2)$, differentiating in distinct indices). This representation rotates with the tensor. The expected product of two generating functions is $\exp(\langle t,s\rangle)$, so squared norm is $j!$ times squared tensor norm, also in the rotated basis. Tensor entries involving the span in any slot have squared mass bounded by $j$ times the sum of squared one-slot contractions against its orthonormal basis. This is $o(1)$ for fixed $K$. Terms outside the span are unchanged. The new input to $Z$ shares the perpendicular coordinates with the linear form and is independent of the head normals. This proves (5), including the case $Z=0$.

### Two ways to get a small band

For diffuse tails, condition on the independent head normals in (5). The supremum over $v,b$ of $\Pr[|Z(g)+\langle v,g\rangle+b|\le 2r]$ has limsup at most $4r/\sqrt{2\pi v_D}$ along diffuse sequences. For diverging $\|v\|$ truncate $Z$ by its bounded second moment and use the normal density. For bounded $\|v\|$ take a convergent subsequence of the norms and use the joint moment result with the normalized linear direction (any unit direction at zero). Translations escaping to infinity have vanishing mass. Consequently for any fixed $D,r$, and arbitrarily small fixed tolerance, one can take a sufficiently small **constant** regularity $\tau>0$ such that $\|a\|_\infty\le\tau$ suffices for this Gaussian bound plus the tolerance for all large $n$. Otherwise a diagonal sequence with $\tau\to0$ contradicts the diffuse result. The same holds for any fixed finite list of the moment bounds. Crucially the required $\tau$ here is independent of $K$. After choosing $\tau$ we may take **any fixed** $K=K(\tau)$ in (5).

For $Z=0$, if $m$ of the $|d_i|$ exceed $32r$, (5) is $O(1/\sqrt m)$ uniformly in the $\alpha_i$. Indeed condition on Gaussian magnitudes. The two possible contributions at $i$ differ by $\big|d_i+2\alpha_i\,|G_i|\big|$. With constant probability this exceeds $4r$. For $|\alpha_i|\le |d_i|/4$ use $|G_i|\le1$, and otherwise use $|G_i|\ge4$. By independence and Chebyshev, except with probability $O(1/m)$ a positive fraction succeed. Condition on all other terms and apply the antichain bound to their fair signs.

**Self-attack.** A crude union over all head patterns would cost $2^K$ even after taking the Gaussian limit. This could invalidate the choice of $\tau$ needed to reach such a head. Only the transfer error with $K$ fixed, or a term tending to zero for fixed $K$, pays that cost. Also $Z$ and the linear form cannot simply be declared independent before the replacement. The tensor contraction with disjoint head rows and the joint moment argument with the one remaining linear direction are separate requirements.

## Loop 4 · A checkable certificate and a pair algorithm

Drop zeros and sort by nonincreasing absolute weight, using index order for ties. Call a nonempty suffix $\tau$-regular if its largest weight magnitude is at most $\tau$ times its Euclidean norm. For a proposed head of length $k$, take its bits exactly. For the suffix $J'$ of norm $\sigma>0$ choose a positive dyadic $s$ with $\sigma\le s<2\sigma$ by squared comparisons. Put $a_i=w_i/\sigma$ on the suffix for analysis only, $z=\sum_{J'}w_iP_i/s$, $e=\sum_{J'}w_i E_i/s$. Let $c$ be the threshold minus the exact head and the three explicitly peeled terms of the suffix in (1), divided by $s$. Thus the decision is $[z+e\ge c]$. Once head and parity are fixed, $c$ is affine in raw signs. An empty suffix is computed exactly.

Here is one certificate. Take an integer $T\to\infty$ **after** the large-$n$ estimates at each fixed precision, $h=1/T$, $\rho=h^4$, $j=\lceil\log(2T)\rceil$, $d=(2^{22}Tj)^2$, $R=128\sqrt d$. These parameters are integral where needed. Round $c$ on $[-R,R]$ to a grid value $c'$ with $|c-c'|\le h$, using mesh $h$. Use separate cells for $c<-R$ and $c>R$, retaining the endpoints inside. Define the increasing rational polynomial
\[
 H(u)=\frac{\int_{-1}^{u}(T_b(y)/(by))^{2l}\,dy}
             {\int_{-1}^1(T_b(y)/(by))^{2l}\,dy},
 \qquad l=32j,\quad b=\text{least odd integer }\ge16RT ,
\]
where $T_b$ denotes Chebyshev and $y$ cancels. On $[-1,1]$ this lies in $[0,1]$, with error at most $\rho$ against the step for $|u|\ge4/b$, eventually. Indeed on $|y|\le1/(2b)$ the absolute quotient is at least $1/2$ by the sine formula, and on $4/b\le |y|\le1$ it is at most $1/4$. The tail is at most $b4^{-l}$. Degree $2l(b-1)+1\le d$ eventually.

Use the [56F endpoint filter](../seam_56f_beyond_halfk_universal_comp_and_unrestricted_b2_formulas/SEAM_REPORT.md) at $1-u^2$,
\[
 A(u)=\frac{1-T_B(1-2u^2)}{2 B^2u^2},\qquad B=\lfloor RT/16\rfloor .
\]
It is a polynomial with $A(0)=1$, and for $|u|\le1$ is the square of $\sin(B\arcsin u)/(Bu)$. Hence $0\le A\le\min(1,1/(B^2u^2))$ and $A\ge1/4$ when $|Bu|\le1/4$. For inside cells set
\[
 u=(z-c')/(4R),\qquad Q=H(u),\qquad V=16A(u)^2 .
\]
For outside cells set $Q=[c<0]$, $V=0$. In both cases put
\[
        U=\rho+V+2(8z/R)^d .
\]
On $|e|\le h$, $|Q-f|\le U$. Indeed within $|z|\le R/2$, outside cells are exact. Inside, a distance $|z-c'|\le3h$ gives $V\ge1$, and farther away the step and the answer agree up to the kernel tail. For $R/2<|z|\le R$ the penalty suffices. For $|z|>R$, on each fixed cell $Q,V/16$ are polynomials of degree at most $d$ bounded by one on $[-R,R]$. The absolute sum of the Lagrange basis on $d+1$ equally spaced nodes is at most $(d|z|/R)^d2^d/d!\le(2e_{\rm Euler}|z|/R)^d$ there. Thus the penalty dominates the error globally. Even on $|e|>h$, $|Q-f|\le U+1$. In particular a valid mean-square bound is
\[
                 2\mathbf E U^2+2T^2\mathbf E e^2 .                \tag{6}
\]
The filter then satisfies
\[
 \mathbf E U^2\le C\big(\rho^2+h^4+\Pr[|z-c|\le2\sqrt h]
                      +\mathbf E(8z/R)^{2d}\big).
 \tag{7}
\]
Indeed at $|z-c|>2\sqrt h$ on inside cells with $|z|\le R$, $|z-c'|\ge\sqrt h$, giving $V=O(h^2)$. Use the interpolation estimate beyond $R$. Squaring the endpoint filter before using it keeps the certificate nonnegative even off the approximation interval.

**Choice of head.** First choose large fixed $T$, then fixed $D$ so that $e_D\le T^{-4}$. Choose small fixed $\tau$ by Loop 3, using radius $4\sqrt h$ and tolerance $h$ for the band and requiring $\mathbf E Z^{2d}\le(4d)^d$ by Loop 2 (the limiting moment is at most $(2d)^d$). Stop upon reaching a $\tau$-regular suffix or after $K$ removals. For a regular suffix (5) applies after dividing $z-c$ by $\sigma/s>1/2$ and unioning over parity. The band in (7) costs $O(\sqrt h)+o(1)$, the moment term is at most $(16\sqrt d/R)^{2d}$, and (2) controls (6). All constants in the main band estimate can be absolute since $v_D\ge1/(12\pi)$.

If the remaining suffix stays irregular through $K$ removals, use the simpler surrogate $Q=[-c\ge0]$ with error bound
\[
                 \Pr[|c|\le T]+\mathbf E(z+e)^2/T^2 .             \tag{8}
\]
At each irregular removal the norm contracts by at least the factor $\sqrt{1-\tau^2}$ in the sense that the new norm is at most this factor times the old one. Thus the first $\lfloor K/2\rfloor$ removed weights have magnitude divided by $s$ at least $(\tau/2)(1-\tau^2)^{-\lfloor K/2\rfloor/2}$. Choose $K$ fixed large enough to exceed the $32T$ magnitude test and make $K^{-1/2}\le h$. Loop 3 with zero polynomial and two parity shifts gives $O(h)+o(1)$ for the band. Equation (2) gives $O(T^{-2})$ for the other term. A head of all the nonzero rows needs neither test.

### Computation and the unsigned error bill

The algorithm need not know $\tau,K$ or the convergence rate. Enumerate $k,D,T$ through $\lambda=\lceil\log(n+2)\rceil$ (including $k=0$), trying (6), (8) and exact empty tails where applicable. Use only parameters passing the displayed degree, endpoint and kernel-tail checks, with $T\ge2$, $D$ odd and $D\ge5$. Return the smallest computed bound and its surrogate, including the trivial bound one with $Q=0$. Every required fixed choice eventually occurs.

Here are implementation details for affine comparisons. For each head pattern and parity, each cell boundary is a halfspace or the complement of one. For rational inputs clear denominators, implementing strict integer cuts by shifting by one. Use a deterministic rounded counting program in a common input order with disagreement at most $\delta=2^{-\lambda^{12}}$ per comparison. Specifically propagate probability masses at sorted prefix totals along the two translated edges with half mass each. Keep atoms heavier than $\delta/n$ singly. In each remaining run greedily group consecutive atoms to maximal mass $\le\delta/n$, rounding each group to its least total. Adjacent light groups in a run have combined mass greater than $\delta/n$, so width is $O(1+n/\delta)$. The largest absolute tail-probability difference over cuts cannot grow in propagation and grows by at most $\delta/n$ per rounding since only one group can straddle a cut. Paths only round down, so the final cut probability difference equals disagreement. This is the monotone rounding argument of 56W, Loop 5. Store the edge maps, using dyadic masses.

Select the first passing upper boundary deterministically even on inconsistent rounded tests, with the last cell as fallback. Let $N$ count the comparisons in the entire candidate, including all patterns. For the **rounded** $Q,U$, add $2N\delta$ to (6) and use the exact expectation of the rounded $U^2$. Indeed on a comparison failure $|Q-f|\le U+1$ still holds by the range and interpolation bounds, and failures have mass at most $N\delta$. For (8) round the decision and both band comparisons and add $N\delta$ to the rounded band and exact second moment bound. The second moments in (6),(8) use the actual rows and polynomials, directly by squares of (1). For each fixed candidate $N$ is bounded independently of $n$ and $\sup U^2\le n^{O_{D,T}(1)}$ for any cell since $|w_i|/s\le1$. Thus the rounded test still succeeds asymptotically whenever the corresponding bounds above vanish in the iterated limit.

**Self-attack.** Cell probability accuracy alone does not protect a signed mixed moment. In the [56S local-error test](../seam_56s_retractable_frege_lines_and_multidemand_res_mod6/SEAM_REPORT.md), an additive atom error $\delta'$ on each used conjunction can cost $\delta'\sum |b_\nu|$ for coefficients $b_\nu$ in the expansion. Relative errors cost the corresponding probability-weighted unsigned mass. At equal probabilities even coefficients $L,-L$ can incur $2L\delta'$ additive error if the probabilities move oppositely. Here the common input coupling controls classification failures, and the algorithm averages the **rounded products exactly**. No independence between different comparisons or different queries is presumed.

Indeed exact head and row bits have width $n+1$ by counting, and characters have width two. The number of boundary tests per chosen head pattern is $O(RT+1)$. Expand the univariate polynomials by recurrence and rational integration, then products of at most $O(dD+1)$ degrees in raw signs and row bits. For each pair of head patterns and parity choices, run the tuple of required comparison, counter and character states in a common order, accumulating joint counts and using the specified cells at the end. One may enumerate cells as well. This costs $(nS)^{\operatorname{polylog} n}$ bit time even allowing polynomial overhead in the expanded length for rational sums. Nominal degrees, numbers of tests per pattern and log widths are polylogarithmic, and all initial arithmetic lengths are polynomial in $nS$. Logs of absolute coefficient sums are polylogarithmic in $n$ because the inside grid is bounded, $|w_i|/s\le1$ on the suffix, and the affine shift is used only in comparisons. An enormous head-to-tail ratio is never expanded. For mean-square certificates $\xi_i$ the pair error after multilinear substitution of $Q_1,Q_2$ and clamping is at most $3(\sqrt{\xi_1}+\sqrt{\xi_2})+2\sqrt{\xi_1\xi_2}$ by Cauchy–Schwarz as in 56W, (3). This completes the simultaneous CAPP assertion.

For rank, build the rounded comparisons afresh with the chosen side read first. For the fixed choices proving success the rounding error estimate is independent of order, hence works on all splits simultaneously. Each term factors by the tuple state at the cut. The state bound counts states, independent of the bit lengths of the stored totals. This gives quasipolynomial rank even for long thresholds. We make no simultaneous rank assertion for one fixed system of rounded comparisons. For the explicit hardness in Loop 6 choose the fixed common order there.

## Loop 5 · One comparison with large approximation rank

Here the rows are designed and their cuts vary. We make a sign with a sparse **sign representation** and a diffuse **squared Fourier spectrum**. Write $k=\lfloor\lambda/(10\lceil\log\lambda\rceil)\rfloor$ with $\lambda=\lceil\log(n+2)\rceil$ and let $m=2p+1$ be the least odd integer at least $k^4$. Use $d_0=km$ features in $k$ blocks of length $m$. On independent bits $z$ consider
\[
 F_0(z)=\prod_{\nu=1}^k {\rm sign}\left(\sum_{j=1}^m(-1)^{z_{\nu j}}\right).
\]
It is the sign of a sum of $m^k$ characters, expanding the product of the linear sums. No factor can be zero.

### How much squared mass can a few characters capture?

For one majority sign, the level $2l+1$ coefficient has magnitude $q_p\binom pl/\binom{2p}{2l}$ with $q_p=4^{-p}\binom{2p}p$. Take a derivative on one included bit. The remaining tie slice gives the formula, with sign $(-1)^l$. Its total squared level mass is
\[
 \frac{m q_p^2}{2l+1}\frac{\binom{2l}l\binom{2p-2l}{p-l}}{\binom{2p}p}
             \asymp (l+1)^{-3/2}\qquad(0\le l\le p/2).             \tag{9}
\]
This uses just the central binomial estimate. Even levels vanish. Draw the frequency according to squared coefficients of $F_0$. The blocks are independent. Fix $0<a<1$. For large $k$ a given block has $ak^2\le l\le2ak^2$ with probability at least $c/(\sqrt a\, k)$ for an absolute $c>0$. With probability at least $1-\exp(-c/\sqrt a)$ some block qualifies. Each such whole frequency has mass at most
\[
                   \binom m{2l+1}^{-1}\le 2^{-c' a k^2\log k}
 \tag{10}
\]
by symmetry within that level. The constants can be absolute. This is why using only a fixed-degree part of each majority, with a fixed small per-block loss, would give the wrong answer for the product.

### Make the obstruction survive an adversarial split

Construct a $d_0$-by-$n$ binary matrix $L$ with even rows, full row rank, and all nonzero row combinations balanced to within $o(1)$ of half. Here is an explicit construction. Use a binary field of size $q=2^{\lfloor(\log n)/4\rfloor}$ in a polynomial basis (find an irreducible polynomial by trial division, in polynomial time). For each pair $s,t$ of field elements take the column indexed by $j=0,\ldots,d_0-1$ with bit $\langle t,s^j\rangle$ in binary coordinates. Repeat the complete array $2\lfloor n/(2q^2)\rfloor$ times and fill leftovers with zero columns. Each nonzero combination represents a nonzero polynomial of degree below $d_0$. Except on at most $d_0-1$ roots in $s$, the bit is balanced over $t$. Thus absolute character bias is at most $d_0/q+2q^2/n=o(1)$, proving the assertions eventually.

On **any** set of at least $\eta n$ columns for fixed $\eta>0$, the kernel of the restricted frequency map $v\mapsto L^\top v$ on those columns has size $O_\eta(1)$. If its size is $b$, the fraction of columns annihilating it is at most $1/b+o(1)$ by averaging the characters over the kernel. All selected columns do annihilate it. This proof handles every split at once. For a split with both sides that large use the two orthonormal character bases with probability normalization. The coefficient matrix for $F_0(Lx)$ on binary $x$ has one entry for each frequency, in the corresponding row and column, with no collisions of the joint index since $L$ has full row rank. Each row and column has at most $O_\eta(1)$ entries.

Delete frequencies not qualifying in (10). The deleted matrix has Frobenius norm at most $\exp(-c/(2\sqrt a))$. The rest has operator norm at most $O_\eta(1)2^{-c'a k^2\log k/2}$ by the maximum absolute row and column sums. Hence projection on any $r$-dimensional column space captures norm at most
\[
       \exp(-c/(2\sqrt a)) + O_\eta(\sqrt r)\,2^{-c'a k^2\log k/2}.
\]
Choose $a$ small as a function of the desired captured energy, then $n$ large. Orthogonal projection is optimal in the given column space, proving the claimed bound for $F_0(Lx)$ since $k^2\log k=\Theta(\log^2 n/\log\log n)$. No bound on the entries of the approximating matrix is needed.

The exponent also has a matching upper bound at each fixed squared error $\epsilon\in(0,1)$. The full expression in (9) gives total mass $O(1/\sqrt p)$ for $l>p/2$ by summing $O(1/(p\sqrt{p-l+1}))$. For $L=Ck^2\le p/2$ the chance of any block exceeding $L$ is $O(k/\sqrt L)$ and the expected sum of the degrees truncated by discarding such blocks is $O(k\sqrt L)$. Take $C$ large depending on $\epsilon$, then use Markov to retain all but $\epsilon$ mass with total degree $O_\epsilon(k^2)$. There are at most $2^{O_\epsilon(k^2\log k)}$ such frequencies since $d_0=O(k^5)$. Each lifted character has rank one on every split. The twist below costs only a constant factor.

### Eliminate the parity gates

**Self-attack.** A literal majority of computed parities followed by a product could silently add depth. Also the characters in the sign representation so far only read subsets of inputs. Use the same twist on every term. For an integer $u$ let $g(u)=(-1)^{\lfloor u/2\rfloor}$. For every even-weight mask $b$,
\[
        (-1)^{|b|/2}g(|x\oplus b|)=g(|x|)(-1)^{b\cdot x}.
 \tag{11}
\]
Indeed the count changes by $|b|-2|\operatorname{supp} x\cap\operatorname{supp} b|$. Every one-from-each-block sum of masks is even. Replace the corresponding character by the left side of (11), using
\[
 g(|x\oplus b|)=1+\sum_{j=1}^n (g(j)-g(j-1))[|x\oplus b|\ge j].
\]
Each nonconstant test is a single full-support signed unit-weight comparison, equivalently a majority of literals with an integer bias. Sum these signed jumps in one top threshold, moving constants to its bias. The output sign is exactly $F(x)=g(|x|)F_0(Lx)$ with at most $nm^k<n^2$ bottom gates eventually. All top coefficients have polynomial magnitude. Construction and evaluation are deterministic polynomial time. On every split the twist matrix has rank at most four by residues of the side counts. Multiplying a rank-$r$ approximation to $F$ entrywise by the twist preserves squared distance and gives rank at most $4r$ for $F_0(Lx)$ by expanding the rank-one terms. This completes the depth-two lower bound. For bits the analogous squared error is at least $(1-o(1))/4$ at the small ranks by adding a constant matrix and rescaling. These are designed rows and the circuit has two layers.

There is also a homogeneous variant on one extra input bit $z$. Use $X_i=(-1)^{x_i}$ and $Z=(-1)^z$. For every bottom jump use the sign of the zero-cut form
\[
       -2\sum_i(-1)^{b_i} X_i + (2n-4j+1) Z .
\]
At $Z=1$ this is $2[|x\oplus b|\ge j]-1$. At $Z=-1$ it is the negative of that sign evaluated on the complemented data. Replace the constant term in the signed expansion by that constant times $Z$, available as the sign of $2\sum_i X_i+(2n+1)Z$. Thus the new output sign is $Z F(x\oplus z\mathbf 1)$, since the score is never zero. All rows have full support, zero bias and just one exceptional magnitude, realizable by literal repetitions. The even feature rows leave $F_0(Lx)$ invariant under complementation. The remaining multiplier $Zg(|x\oplus z\mathbf1|)$ has rank at most eight by the side residues and $z$, and is its own entrywise inverse. Removing the one extra bit still leaves both sides linear-sized, so the lower bound persists (the extra bit only repeats rows or columns of the untwisted matrix). This does not give a zero-cut example with all coefficients of magnitude one.

## Loop 6 · Private orders, an actual rank barrier and one hard language

### Count long products by freeing coordinates after choosing the monomial

A private leaf is an integer threshold of the sum of arbitrary integer-valued functions on disjoint windows in its own permutation, each of size at most $n^{1/8}$. A position need not contribute. Each window is given by an explicit computation of polynomial cost in $nS$ including bit lengths. A leaf may also be recoded by multiplying its output sign by any input character. The permutations have **no** common-order requirement. Allow $a\le2\lfloor n^{1/4}\rfloor$ leaves per product. Products may use signs, bits or complements and a constant number of extra characters.

In a designated pool of $\lfloor n/3\rfloor$ coordinates join two positions if they occur in a common window of any of those leaves. Maximum degree is at most $a n^{1/8}$. Greedy deletion of a vertex and its neighbors gives an independent set of size $\Omega(n^{5/8})$. Keep $2q$ positions there with $q=\Omega(n^{5/8})$, partitioned into equal sets $A,B$. Pin everything else. Each subtotal now depends on at most **one** free input. Evaluating that window at zero and one converts the private sum to a single affine form on the free coordinates. Use the monotone rounding above to disagreement at most $2^{-\lceil n^{1/3}\rceil}/(2a+2)$ per leaf, in the order $A$ then $B$. Tuple dynamic programming gives the conditional mean to error at most $2^{-\lceil n^{1/3}\rceil}$, also for signed products. Including the pins, time is at most
\[
           2^{n-2q+O((a+1)(n^{1/3}+\log(nS)))}=2^{n-\Omega(n^{5/8})}.
 \tag{12}
\]
The rounded product has rank at most $2^{O((a+1)(n^{1/3}+\log(nS)))}$ on each pinned split by the tuple states. No assumption is made on dependence of the rounding on the pins. For polynomially bounded total integer ranges the same procedure with exact counters is exact. More generally the exponent calculation works for length $O(n^\alpha)$ and window size $O(n^\beta)$ when $3\alpha+\beta<1$, by taking the precision exponent strictly between $\alpha$ and $1-2\alpha-\beta$.

Apply this to the polynomial certificate (1) of 56W with its own parameters $t=\lfloor n^{1/20}\rfloor$, $\mu=1/2$, or the interval option (14) there. Impose degree at most $\lfloor n^{1/4}\rfloor$ per candidate, including head indicators. The 56W critical-index construction fits since $L+d=t^{4+o(1)}$. Use the actual private leaves in the polynomials. Expand $Q,D$ (here $D$ denotes the 56W error polynomial) and test $\mathbf E D^2$ using an **upper bound** obtained by adding the counting error times the unsigned coefficient sum. Require this upper bound $\le t^{-1/3}$ for the first construction or $\le n^{-1/20}$ for the interval option. The number of terms and unsigned sums, including products, are $(nS)^{O(n^{1/4}+1)}$ by 56W, Loops 1 and 5. Thus their logs are $n^{1/4+o(1)}$ and the added error is negligible. Expand the mixed predicate likewise, adding its counting error to the pair bound. Integer counts per monomial may be accumulated over pins before rational summation. This proves (12) for the certified pair problem. The proof also allows a supplied expanded polynomial with those budgets and a verified pointwise error majorant of the same type.

For a literal example, use $\lfloor n^{29/10}\rfloor$ data votes on arbitrary private windows of data bits with arbitrary integer combinations of window LTFs as subtotals. Use a separate linear-sized control block with character masks such that no nonempty XOR of at most $2(L+d)$ distinct masks vanishes. This is testable by enumeration in $2^{n^{1/4+o(1)}}$ time and independent uniform masks work with high probability by the union bound. Given data, any such set of recoded signs is uniform. Thus $\mathbf E D^2$ is its independent fair-bit value by multilinear reduction. In 56W's bound (2) the regular small-ball term is $O(1/T)$ by its scalar characteristic-function estimate, the irregular one is at most $2^{-m_*}$ by separated coefficients, and the moment term is exponentially small in $d$ by the independent sign tail. This leaves slack even after the counting error, simultaneously for every top weight vector and cut. For the depth-three realization let $P_i=\sum_l(2+b_{il})y_l$ for control mask $b_i$. At each possible control level $u$ replace a data bit $[A\ge0]$ by
\[
 [C(P_i-u)+A\ge0]-[P_i\ge u+1]=[P_i=u][A\ge0],\qquad C>\max|A|.
\]
Use adjacent differences also for level indicators. The one middle comparison takes the sign of the sum over levels of $[P_i=u]\,(-1)^u(2V_i+1)$, where $V_i$ is the integer biased data sum. The odd shift preserves weak ties. Then take the top comparison. This is the 56W literal construction with polynomial product length and larger windows. The new step is converting the windows **after pinning**. Rounding a private path first could destroy additivity.

### How far can arbitrary programs follow?

For sets of $q$ free positions per side from a pool of $m$ positions, 56W's halving argument gives separation in all $l$ permutations if $2^l q\le\lfloor m/2\rfloor$. In the opposite direction a fixed labeled pair of sets is separated in a random order with probability $2/\binom{2q}q$. Even allowing $o(q)$ changes of side in the induced order gives probability $2^{-2q+o(q)}$ by counting binary run strings. A union over at most $(em/q)^{2q}$ pairs shows that for $q,m/q\to\infty$ and $l\ge(1+\epsilon)\log(m/q)$ some lists have no such pair. With $l\le(1-\epsilon)\log(m/q)$ the halving construction works eventually. This is sharp in leading order for the simultaneous few-runs method.

**Self-attack.** Many alternations alone need not imply high rank. Here is a barrier for actual signed products. For $l=\lceil C\log n\rceil$ independent random orders and independent fair labels $b_{tj}$ at the positions, take the product of the $l$ signs
\[
             (-1)^{\sum_{i\prec_t j} b_{tj} x_i x_j}.
 \tag{13}
\]
Each uses width four by storing prefix parity and answer parity. For sufficiently large absolute $C$, with high probability on every disjoint $A,B$ of size $q\ge 100l$ the cross matrix of the total binary quadratic has binary rank at least $\lfloor q/100\rfloor$. Pins elsewhere only give local sign factors.

Here is the sampling argument. Fix $A,B$ and a proposed spanning set $P\subset B$ of $p=\lfloor q/100\rfloor$ columns. Reveal all relative orders and labels on $A\cup P$. Their cross columns span a fixed subspace $W$ of dimension at most $p$. Expose $p$ further prescribed columns of $B$ one at a time. In each order insert the new position uniformly in the current gaps, a valid generation of uniform relative permutations. Its new column is a translation determined by the labels on later $A$ positions plus a sum of independent fair multiples of the $l$ prefix indicators on $A$ (the labels of the new position). Given all insertions, the probability to land in $W$ is at most $2^{-h}$ for $h$ the dimension of those indicators modulo $W$.

Reveal its prefix vectors in order. Conditional on the previous ones, their span with $W$ has dimension $\le p+l$. In any order the $q$ nonempty prefixes on $A$ form a basis, so at most $p+l+1$ of the $q+1$ distinct prefixes, including zero, are in this span. Extra gaps due to non-$A$ positions number at most $2p$. Hence the chance of no dimension increase is at most $(3p+l+1)/(q+1)\le1/16$ eventually. Iterating conditional expectations gives $\mathbf E2^{-h}\le(17/32)^l$. Insertion and label randomness remaining for each next column is fresh given the history. Therefore the chance all tested columns lie in $W$ is at most $(17/32)^{lp}$. If rank is at most $p$ some such spanning set exists. Union over at most $n^{2q}2^q$ choices at each $q$ and over $q$ proves the assertion for large enough $C$. For a binary bilinear character of rank $h$ the normalized nonzero squared singular values are $2^{-h}$, repeated $2^h$ times by grouping equal rows and using character orthogonality. Thus even rank $2^{o(q)}$ has squared error $1-o(1)$ simultaneously on these pinned splits. This is a signed product result. It does not give the same normalized error for an AND of rare bits, nor preclude algorithms using quadratic structure.

### Actual Boolean products at relative error

We can strengthen the last obstruction to a **single AND** on every large pinned split, taking polynomial width. Let $l\ge\lceil 2^{16}\log n\rceil$, $4096l\le q\le n/2$, and $d=2\lceil 2048\log n\rceil$. In (13) augment the binary coefficient $b_{tj}$ for $i\prec_t j$ by
\[
                        U_{ti}\cdot V_{tj},
\]
using mutually independent uniform binary $d$-vectors at every position, also independent of the original randomness. Running the extra prefix register $\sum_{i\ {\rm read}}x_iU_{ti}$ costs a factor $2^d$ in width. Denote the resulting signs by $F_t$, their subproducts by $F_S$ and the bit conjunction by $P=\prod_t\frac{1+F_t}{2}$.

For every $|S|\ge l/16$ the cross rank on $A,B$ is at least $\lfloor q/100\rfloor$ simultaneously with high probability. Repeat the insertion proof with the orders of $S$. Reveal auxiliary labels as needed. They change only the translation of the new column given the insertion gaps, while the fresh scalar labels $b_{tj}$ still multiply the prefix vectors. Pivot columns depend only on the original relative orders and labels on $A\cup P_{\rm piv}$, where $P_{\rm piv}$ denotes the pivot set. Thus the same proof costs $(17/32)^{|S|\lfloor q/100\rfloor}$ before union over $\le 2^l n^{2q}2^q$ choices at each $q$. Indeed $\log(32/17)>7/8$ and $\lfloor q/100\rfloor\ge q/200$ eventually.

To prevent an empty product support, we also need small **bias** for all nonempty $S$, including one program. Condition on the orders, fix any $2q$ free positions and any nonempty $S$, and use one specified $t\in S$. In its induced order form $s=\lfloor q/d\rfloor$ consecutive blocks of $2d$ positions each, ignoring leftovers. Use the first $d$ in each block as row positions and the next $d$ as column positions for a new $m$-by-$m$ cross matrix, $m=sd\ge q/2$. This is inside the free union, independent of its original two colors.

Expose everything except the vectors $V_{tj}$ at these column positions, examining first the independent row labels $U_{ti}$. Each block's $d$-by-$d$ row label matrix has rank at least $d/2$ except with probability $\le 2^{d-d^2/4}$ by choosing $d/2$ spanning rows and testing the others. Thus at least half the blocks are good except with probability at most $2^{-md/32}$ for large $n$ by independence and a union over subsets. Conditional on the exposures, each column in block $u$ is uniform on a translate of the same space $H_u$. This is the image of the matrix of row labels in the first $u$ blocks padded with zeros below, since only those rows precede the column. Columns are conditionally independent. Contributions from later rows use the already exposed $U$ at the column and $V$ at the row. On the good event $\dim\sum H_u\ge m/4$ by projecting each new space onto its own block where all previous spaces vanish.

Guess $p=\lfloor m/32\rfloor$ spanning columns and expose them. Modulo their span $W$, the dimensions of the images of the $H_u$ sum to at least $m/4-p$. Each space is used by $d$ columns. Removing the pivot columns loses at most $pd$ dimensions counted with multiplicity. The chance all remaining columns fall in $W$ is therefore at most $2^{-d(m/4-2p)}$. Pay at most $2^m$ pivot choices. Both failure terms beat $2^l n^{2q}$ and summation over $q$. This proves rank at least $p$ for this auxiliary cross matrix. In particular the full polar matrix of the quadratic on the free positions has rank at least $p\ge q/128$ eventually.

For any pins the absolute mean of $F_S$ on the free positions is now at most $2^{-q/256}$. Indeed square the mean and average the difference under a uniform translation. For each translation outside the polar kernel the difference polynomial is a nonconstant affine bit, with zero sign average. This argument is simultaneous in the pins. Expansion gives
\[
          \|P\|_2^2=\mathbf E P=2^{-l}(1+o(1)).
\]
The contribution to $P=2^{-l}\sum_S F_S$ of $|S|<l/16$ has norm at most $2^{-l+lH_2(1/16)}=o(2^{-l/2})$, since the binary entropy $H_2(1/16)<1/2$. The rest has normalized operator norm at most $2^{-\lfloor q/100\rfloor/2}$ by the original cross-rank bound and triangle inequality. Hence every rank $r\le 2^{q/400}$ projection captures $o(2^{-l/2})$ norm, simultaneously. The best such squared approximation error is $(1-o(1))\|P\|_2^2$ on **each** pinned split. This is an existential obstruction for the product itself. For absolute constant error zero already suffices on these rare conjunctions. The logarithmic transition for low rank on some large pinned split concerns relative error or exact counting by this factorization, with a width cost per cut. It is not a lower bound on running time.

### Explicit hardness

Let $m=\lfloor n/3\rfloor$ and use the 56W language
\[
         G(x,y)=\sum_{0\le i<j<m}y_{i+j}x_i x_j\pmod 2 ,
 \tag{14}
\]
with $m$ data and $2m$ seed bits, ignoring leftovers. For each private monomial take its independent set in the data pool **before** pins. For the random-bank result take two equal linear-sized sets in that pool and use the common order reading the first set before the second in Loop 4. The fixed-precision surrogate on this order has quasipolynomial rank on the cut in every pinning and bounded global $L^2$ norm. For private products use their individual rounded rank bounds from (12).

For either split let $h$ be the binary rank of $(y_{i+j})_{i\in A,j\in B}$. For any nonzero row combination with selector $v$, the $q$ forms in the seed are independent by the distinct polynomial shifts $X^j\sum_{i\in A}v_iX^i$ over the binary field, without wraparound. Counting vectors in the left kernel gives $\mathbf E_y2^{q-h}=1+(2^q-1)2^{-q}<2$. The pinned target sign has normalized operator norm $2^{-h/2}$ as in (13). A surrogate of pinned rank $\le r$ has average absolute pinned correlation at most $\sqrt{2r/2^q}$ times its global $L^2$ norm by the nuclear norm bound and Cauchy–Schwarz over pins. For private products sum using the unsigned coefficient bound, also paying the conditional rounding error from (12). This is $o(1)$ in total. For Loop 4 there is one split and one surrogate, and its rank bound suffices. Changing from a bit surrogate to the true sign costs at most twice its root-mean-square error in correlation, using $1-2Q$ for the sign surrogate. This proves the claimed $1/2-o(1)$ error at all supported lengths. It is uniform over the random-bank weights by first taking any fixed target precision and then letting it tend to zero. No distributional assertion about a bank after pinning is needed.

## Audit boundary and reproduction

From this directory run

~~~sh
taskset -c 3 python3 probe_seam58w.py
taskset -c 3 python3 -O probe_seam58w.py
~~~

On Python 3.14.10, core 3, with hash seeds 0 and 214 respectively, both runs exited zero with empty stderr and byte-identical 580-byte stdout. Its SHA-256 is

~~~text
afff29f4373496f5bc9208bdf74bc5f635ac36ddf03fd1b87107941e2a472310
~~~

The [probe](probe_seam58w.py) is 33,606 bytes. Its source SHA-256 is

~~~text
f37155cc2cd3d5e40db167f0d8973353f0e1b3a4d646672930fa940986a17b77
~~~

The final pre-commit run of `tools/mutate` from the repository root, pinned to core 3 with `--core 3 --seed 58 --limit 8 --check-opt`, sampled eight of 2,627 candidates. All **8/8** raised errors in each mode. Earlier survivors were inspected individually.

* OR and XOR agreed on disjoint pinned and free positions in two polarization calculations. Both now use a translation test on **all** base points, also with overlapping directions. Three OR substitutions failed locally in both calculations in both modes.
* Changing the integrated degree from plus one to minus one fit a loose cap. Nine explicit polynomials now check the exact leading degree and boundary caps, and the altered formula fails. A strict comparison also agreed on odd literal scores. The shared comparison now tests raw ties and the four losses from omitting the odd shift.
* Weakening the histogram guard was invisible on a positive example. The probe now includes both kinds of negative examples and the full histogram. A strict entropy test at a strict numerical gap also accepted a non-strict comparison. Its generalized version tests equality at the center. Both prior changes fail in isolation in both modes. Mutation sampling is a smoke test, with no claim of exhaustive coverage.

The 199,559 checks use integers and rational numbers. A separate in-memory arithmetic audit found all 27,843 executed true divisions returned fractions. The ordered check trace has a pinned digest independent of the stdout hash. Finite coverage includes the following.

* Even majority spectra through 12 inputs, the two adaptive spikes, a frame integration identity, colored flattening, masked contraction and Gaussian pairings. For the labeled mixed polynomial the fourth moments on Gaussians and signs are 94,095 and 29,101. This difference is important at finite size.
* The integrated Chebyshev polynomial and endpoint filter use independent power expansions. On six signs 128 repeated opposite pairs attain $z=c=\pm2$ at $s=16$ with zero omitted sum. Both tests at $R=128,d=100$ require $Q=1/2$ and check the tiny penalty separately. Tests include $|c|=R$, $R+1$, and $z=\pm2^{512}$. An asymmetric pair's moving-cell records computed by counters and directly by characters agree, with joint bit histogram $(11,11,12,30)$. The small kernels exercise algebra at illustrative scales. The large-degree inequalities are checked separately.
* Individual majority levels through width 13, a binary field of order four, every nontrivial full split of an eight-bit even-mask lift, the signed jumps and the extra-input homogeneous realization. The small lift is tested for full rank and kernel fibers, without assuming it already meets the asymptotic bias bound.
* A signed rounding path on nine bits loses at most 43 of 512 assignments at the worst terminal cut. Three private orders on twelve bits have free positions $(0,1,3,4)$ and joint histogram $(512,539,517,493,496,513,523,503)$ in label order. The tuple count and direct evaluation agree, including the mixed predicate tests. All four-position orders, labels and inputs test the width-four computation. The eight-bit example has 46, 362 and 152 ordered three-by-three position choices of binary ranks one, two and three.
* The augmented Boolean product tests two-block affine images modulo pivots, pinned biases and support sizes, including three empty supports on the small instance. The cubic check constructs raw seed masks independently of polarization, checks every five-bit data and ten-bit seed pair, and verifies all nonzero two-row image histograms for every ordered pair of disjoint two-position sets.

These computations do not establish the asymptotic concentration, rank or hardness results. The most sensitive proof steps are the disjoint head contraction in Loop 2, the order of limits in (5), and exposing the pivot columns before insertions in Loop 6. The random-bank argument leaves open arbitrary deterministic banks, including how far one can go when the row count reaches the cubic feature dimension.
