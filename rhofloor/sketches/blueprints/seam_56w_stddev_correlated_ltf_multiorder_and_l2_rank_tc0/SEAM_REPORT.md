# Seam 56W · Central votes, parity of the count and private reading orders

Stage 1 research manuscript. [Standalone finite audit](probe_seam56w.py). The starting gauge searches left `thr` open and flagged the earlier obstructions to compressing raw scores (`real_rank`) and exact signs (`sr_split`). Recall returned the [55W](../seam_55w_threshold_aware_tc0_past_real_rank_and_depth3/SEAM_REPORT.md) audit. We use exactly the independent dense rows of [54W, Loop 5](../seam_54w_weighted_digit_cancellation_and_quadratic_tc0/SEAM_REPORT.md).

## Claims and quantifiers

Let $n$ be even, $M=\lfloor n^{11/4}\rfloor$, $\sigma_i$ independent uniform sign vectors, $h_i(x)=[\sigma_i\cdot x\ge0]$ on uniform signs, $\mu=(1+2^{-n}\binom n{n/2})/2$. Write $t=\lfloor n^{1/8}\rfloor$, $p=\lfloor t/\lceil\log_2(n+2)\rceil\rfloor$. With probability $1-o(1)$ the **same** bank has both properties below.

* **One threshold of the count or weighted sum.** Prescribe up to $2^t$ real linear subspaces of $\mathbb R^M$ of dimension at most $p$ before sampling. Simultaneously for every weight vector in their union and **all** cutoffs, a polynomial pair $Q,D$ in the actual correlated bits satisfies $|Q-f|\le D$, $\mathbf E D^2\le t^{-1/3}$ for $f=[\sum w_i h_i\ge\theta]$. The weights may be selected after seeing the rows within this family. This includes every individual predetermined vector, arbitrary signed weights on $p$ predetermined groups, and unit weights at $\theta=M\mu$. There is no favorable margin assumption. The latter decision is asymptotically balanced. The deterministic certificate and pair CAPP take $2^{n^{1/2+o(1)}}$ bit time on these banks. For predetermined weights a separate choice of precision gives **quasipolynomial** time on quasipolynomial descriptions, simultaneously for every cutoff.
* **Parity of exactly the same count.** The sign $F=(-1)^{\sum h_i}$ has squared uniform distance at least $1-o(1)$ from every real rank $2^{o(n)}$ matrix on **every** balanced split (shorter side at least $\eta n$ for any fixed $\eta>0$). Even rank $2^{(1-\epsilon)s}$ fails for each fixed $0<\epsilon<1$, with $s$ the shorter side. The proof works under arbitrary pins down to two sides of size at least $n^{3/4}$. This is a depth-three threshold circuit. Loop 4 also gives an elementary explicit linear-gate depth-three witness for a fixed split.

For the positive result the subspaces are a sufficient distributional condition only. The algorithm needs neither the list nor its membership test. The statement for a predetermined vector has the probability **inside** that quantifier. We do not obtain simultaneous success on all of $\mathbb R^M$ or a depth-two approximate-rank lower bound.

* **Private orders.** A deterministic pair algorithm in $2^{n-\Omega(n^{7/8})}$ bit time allows entirely unrelated orders at every program for logarithmic product length. Larger products can use logarithmically many reference permutations with polynomially many rearranged pieces per program. This includes literal depth-three families with unrestricted top weights and private data windows. One explicit cubic bit in $\mathrm P\subseteq\mathrm E^{\mathrm{NP}}$ has uniform error at least $1/2-o(1)$ against the certified union at all sufficiently large lengths. Its proof lets different monomials use different splits, even with different pins.

The main distinction between the first two claims is how errors accumulate. One comparison needs a small local concentration probability and one controlled moment. Parity uses every count cutoff with alternating signs. Its rectangle products retain the independence of the sampled rows, which makes it possible to lower-bound approximation error even after fixing many inputs. The third claim exploits a separate feature of the positive construction, a bound on the total magnitude of its expanded coefficients.

These are restricted circuit results. They imply no separation of general complexity classes, unrestricted threshold lower bound, or unrestricted fast CAPP. No priority claim is intended.

## Loop 1 · What must be small when the rows are correlated?

Use binary logs, independent uniform input bits (equivalently signs), weak thresholds, and total description budget $S=2^{\lambda^{\lceil\log_2\lambda\rceil}}$, $\lambda=\lceil\log_2(n+2)\rceil$, including lists, circuits, weights and certificates. It contains every fixed quasipolynomial eventually. Algorithms use supplied rationals. Real-weight assertions about the construction are mathematical statements. On an unrestricted Boolean fan-in one can also realize any threshold dichotomy by integers using strict separation of the two finite score sets, unit gap constraints and a basic feasible solution after splitting into positive and negative parts. Clearing determinants takes $O((f+1)\log(f+2))$ bits per coefficient for fan-in $f$ by the determinant bound. This replacement need not preserve a particular subspace or numerical condition.

### Center the tail only

Use the following general construction for bits $h_i$, a rational centering constant $\mu\in[0,1]$, and integer $t\to\infty$. Put
\[
 T=t^2,\quad j=\lceil\log_2(2T)\rceil,\quad m_*=j^2,\quad L=100T^2 m_*j,\quad
 K=2^{20}Tj,\quad d=K^2,\quad R=128K,\quad \rho=T^{-4}.
\]
Drop zero weights and sort by nonincreasing absolute value with ties by index. Peel a head until the remaining suffix $J$ is empty, is regular ($\max_{i\in J} |w_i|\le\sigma/T$ for $\sigma=\|w_J\|_2$), or $L$ weights have been removed. For an empty tail compute exactly by the disjoint head indicators $I_a=\prod_{i\text{ in head}}(a_i h_i+(1-a_i)(1-h_i))$, using $D=0$. Otherwise choose a dyadic power $s$ with $\sigma\le s<2\sigma$ by squared comparisons. On head assignment $a$ set
\[
 z=\sum_{i\in J} w_i(h_i-\mu)/s,\qquad
 c=(\theta-\sum_{\rm head}w_i a_i-\mu\sum_{i\in J}w_i)/s .
\]
In particular $z-c=(\sum_i w_i h_i-\theta)/s$ on this event. Using $1/2$ instead of the true $\mu$ shifts **both** $z$ and $c$ by order $\sqrt{M/n}$ for the central unit vote. Their difference survives but the tail moment estimate below would then fail. The peeling idea is related to [Diakonikolas et al., bounded independence for halfspaces](https://arxiv.org/abs/0902.3757). Here the needed estimates are on the actual input law.

### A rational global error bound

For an odd $b\ge3$ and **integer** $r\ge1$ let $T_b$ be the Chebyshev polynomial $T_b(\cos u)=\cos(bu)$ and put
\[
 H(v)=\frac{\int_{-1}^v (T_b(y)/(by))^{2r}\,dy}
                 {\int_{-1}^1 (T_b(y)/(by))^{2r}\,dy}.
\]
Cancel $y$ first. The recurrence $T_{i+1}=2yT_i-T_{i-1}$ gives rational coefficients. This globally increasing polynomial has $H(-v)=1-H(v)$ and range $[0,1]$ on $[-1,1]$. For $|y|\le1/(2b)$ the absolute quotient is at least $1/2$ by the sine formula and $\sin u\ge u/2$ for $0\le u\le1$. For $4/b\le |y|\le1$ it is at most $1/4$. Thus $1-H(v)\le b4^{-r}$ for $4/b\le v\le1$. Use $r=32j$ and the least odd $b\ge16RT$. Then $b4^{-r}\le\rho$ eventually and $2r(b-1)+1\le64j(16\cdot128KT+1)+1\le d$. With $H_v=H((z-c+v)/(4R))$, set
\[
 \begin{array}{c|cc}
       &Q&D_0\\ \hline
 |c|\le R&H_0&H_{1/T}-H_{-1/T}+\rho\\
 |c|>R&[c<0]&0
 \end{array}
 \qquad D=D_0+2(8z/R)^d.                                           \tag{1}
\]
Combine by multiplying by $I_a$ and summing before squaring. For $|z|\le R$, the shifted endpoints bracket the answer within $\rho$ including equality. Also $0\le D_0\le1+\rho$, and $D_0\le3\rho$ outside $|z-c|\le2/T$. For $|z|>R$ any degree at most $d$ polynomial bounded by one on $[-R,R]$ has absolute value at most $(2e|z|/R)^d$. At $d+1$ equally spaced nodes the Lagrange basis absolute sum is at most $(d|z|/R)^d2^d/d!$. Thus the penalty covers $|Q-f|$ there, $D_0$ remains nonnegative by monotonicity, and $D\le6(8|z|/R)^d$ there. In particular
\[
 |Q-f|\le D,\quad
 \mathbf E D^2\le 8\sup_u\Pr[|\sum_i w_i h_i-u|\le 2s/T]
                 +18\rho^2+44\,\mathbf E(8z/R)^{2d}.              \tag{2}
\]
The supremum is over a **single** cutoff for the original score, even with a peeled head. The algorithm computes just $\mathbf E D^2$ exactly, accepting at $\xi=t^{-1/3}$ by integer powers. Extra hypotheses used to bound (2) will never be trusted on a supplied input.

The number of terms and the sum of absolute expansion coefficients for $Q,D$ are at most $(nS)^{O(L+d+1)}$ for $t\le n$. Indeed interpolation on $[-1,1]$ also gives coefficient sum $\le(2e)^d$ by the same basis calculation using numerator coefficient sum $\le2^d$. Apply this to $H_v$ in $z/R$. Substitution costs at most $(1+2\sqrt S)^d$, penalties at most $2(16\sqrt S)^d$, and summing head indicators costs at most $3^L$. In particular an arbitrarily long bias does not enter this magnitude bound. Bit lengths are separately charged in the description and arithmetic.

### Pair estimates

Pair CAPP estimates the uniform acceptance probability to additive $o(1)$. For any Boolean predicate of two bits and constantly many input parities, evaluate its multilinear extension in the two bits at $Q_1,Q_2$ with the parities exact. Average and clamp to $[0,1]$. The parity-dependent coefficients have absolute bounds $1,1,2$ on the two linear and one mixed terms. By Cauchy–Schwarz, $\|Q_i\|_2\le1+\sqrt{\xi_i}$ and the total error is at most
\[
             3(\sqrt{\xi_1}+\sqrt{\xi_2})+2\sqrt{\xi_1\xi_2}.        \tag{3}
\]
Add the probability of any leaf rounding error when used. Marginal certifications suffice because the mixed moment is evaluated on the true joint inputs.

For the dense rows, any reading order gives exact width $n+1$ by counting positive summands. Each monomial of degree $a$ is evaluated by propagating counts of input prefixes in the tuple of its $a$ states, including parity states as necessary. This works for a pair of arbitrary banks with no assumption on dependence across banks. For $t=\lfloor n^{1/8}\rfloor$ the degree including squares is $O(L+d)=n^{1/2+o(1)}$. Here and below use bit time on a random access machine. The time bound in the claims follows by ordinary exact arithmetic, even allowing polynomial overhead in the expanded length. Loops 2 and 3 prove that this is a nonvacuous admission test at the central cutoff.

## Loop 2 · Can one certify every cutoff without guessing a margin?

We prove a uniform estimate over one prescribed subspace $V$ of dimension $\le p$. Abbreviate $W=\sum w_i h_i$. The central device is to draw $t+1$ independent **inputs** $x^0,\ldots,x^t$. If any permitted $w$ with nonempty tail and any interval of radius $2s/T$ capture mass $>t^{-1/2}$, then with conditional probability at least $t^{-(t+1)/2}$ the sample satisfies
\[
             |W(x^a)-W(x^0)|\le 8\sigma/T,\qquad 1\le a\le t       \tag{4}
\]
for some such $w$. This follows by selecting a witness before sampling the inputs. All bank and sample spaces are finite. We bound the latter probability in the reverse order. No union over the possible numerical cutoffs is required.

Except on probability $e^{-\Omega(n^{1/3})}$, every two sample points have inner product of absolute value $\le n^{2/3}$, by the exponential sign tail and a union bound. Fix any such sample. Its normalized Gram matrix has spectrum in $[1/2,2]$ eventually by row sums. For a single random orientation let $B=(h(x^0),\ldots,h(x^t))$, writing $B_i$ for the copy at row $i$ and $B_i^a$ for its component at sample $a$. Then
\[
      \mathbf E B=\mu\mathbf1,\qquad
      \tfrac18 I\preceq\operatorname{Cov}(B)\preceq I .            \tag{5}
\]
Indeed two scores are $C+D,C-D$ with independent fair sums of lengths differing by at most $n^{2/3}$. Trim the longer to the shorter. The removed sum has expected absolute value at most $n^{1/3}$. Each classification changes with probability $O((1+n^{1/3})/\sqrt n)$ by the maximal atom of the trimmed score. In the equal-length pair the strict double-positive event is $C>|D|$, of probability $1/4+O(n^{-1/2})$ by exchange, negation and the tie bound. This proves off-diagonal covariance $O(n^{-1/6})$, sufficient since $t=o(n^{1/6})$. The diagonal is $\mu(1-\mu)\to1/4$. The atom bounds here and below follow from the central binomial estimate. Equation (5) concerns **one random orientation**. We will use the full independence of different orientations conditional on these samples.

### A small-box calculation

If $U$ is a random vector in $\mathbb R^k$ with characteristic function $\phi$, then for any $\delta>0$
\[
 \sup_y\Pr[\|U-y\|_\infty\le\delta]\le
 (C\delta)^k\int_{[-1/\delta,1/\delta]^k}|\phi(v)|\,dv .           \tag{6}
\]
Use $\int_{-1}^1(1-|u|)e^{iuz}\,du=(\sin(z/2)/(z/2))^2$, nonnegative everywhere and bounded below on $[-1,1]$. Multiply, take expectations and rescale. In particular the right side is $\le(C'\delta)^k$ when $|\phi(v)|\le e^{-c\|v\|_2^2}$ throughout that box for absolute $c>0$.

For a regular suffix with normalized coefficients $a_i=w_i/\sigma$, the vector of tail differences is $\sum_{i\in J}a_i Y_i$ where $Y_i=(B_i^l-B_i^0)_{l=1}^t$ are independent across rows. By (5) its one-row covariance is $\succeq I/8$, since the difference map times its transpose is $I+\mathbf1\mathbf1^\top$. Take $\delta=16t/T$. Throughout the frequency box $|a_i v\cdot(Y_i-Y_i')|\le2t/(T\delta)\le1$ with an independent copy. Using $1-\cos u\ge u^2/4$ there gives
\[
 |\mathbf E e^{ia_i v\cdot Y_i}|^2
       \le 1-\tfrac12 a_i^2\operatorname{Var}(v\cdot Y_i).
\]
Multiplying proves the Gaussian bound in (6). Thus the small-box probability is at most $(C/t)^t$. No multivariate central limit error is being added to this exponentially small probability.

### Adaptive weights in the subspace

The possible ordered lists of row indices and signs in $V$ number at most $(CM)^{O(p+1)}$. Cut $V$ by $w_i=0$ and $w_i=\pm w_j$. An arrangement of $N$ hyperplanes in dimension $p$ has $(C(N+1))^{O(p+1)}$ faces including ties. To see this, choose at most $p$ equations spanning the equalities of a face, then count regions in that flat by $\sum_{i=0}^p\binom Ni$ using the recurrence from adding one hyperplane. A further factor $M+1$ covers all stopping positions. This counting argument is only for analysis.

Fix one head and suffix. Condition on the head orientations. For regular normalized tails use a Euclidean net of radius $1/(T\sqrt M)$ **inside** the regular unit directions in the projected subspace. A maximal packing has size $(1+2T\sqrt M)^p$ or less by disjoint balls. The difference vector changes by at most $1/T$ in each entry. Normalized head differences belong to a fixed subspace of dimension at most $p$ after conditioning. For (4) they have absolute entries at most $\sqrt M+8/T$. Cover that part of the subspace by a Euclidean $1/T$ net of size $(1+2T\sqrt t(\sqrt M+8/T))^p$ or less. This handles even a head with unbounded norm relative to its tail. Both nets are independent of the remaining orientations. Enlarging $8/T$ to $10/T$ fits inside $\delta$. Hence the probability of any regular witness to (4) on a good sample is at most
\[
                  e^{O((p+1)\log n)}(C/t)^t.                      \tag{7}
\]
It is crucial here that the head differences need only be covered where they can cancel the tail. An unscaled net of the original weights need not preserve a tiny decisive suffix.

## Loop 3 · Can hostile weights hide the answer in a very small suffix?

### A sample-pattern bound

On the same good sample, the largest atom of $B$ restricted to $x^1,\ldots,x^t$ is at most $e^{-c_0t}$ for an absolute $c_0>0$. Here is a proof that also handles weak ties. Put $U_a=\sigma_i\cdot x^a/\sqrt n$ for these $t$ positions. If a prescribed sign pattern occurs, multiplying $U_a$ by the corresponding signs gives $|U_a|$. For a small fixed $\epsilon>0$, either the sum of the signed projections is at least $\epsilon t/2$, or at least $\lceil t/2\rceil$ of the absolute projections are at most $\epsilon$. The first event costs $e^{-\Omega(\epsilon^2 t)}$ by the exponential sign tail, since the squared coefficient norm is at most $2t$ by the input Gram bound. For a subset of $k=\lceil t/2\rceil$ positions use (6). Its characteristic function is a product over coordinates $l$ of
$\cos(\sum_a v_a x_l^a/\sqrt n)$. The arguments have magnitude $\le t/(\epsilon\sqrt n)<1$ in the required box. The Gram bound and $|\cos u|\le e^{-u^2/3}$ there give $e^{-\|v\|^2/6}$. The union costs at most $2^t(C\epsilon)^k$, exponentially small for sufficiently small fixed $\epsilon$. The sign tail used in these arguments follows by multiplying $\cosh u\le e^{u^2/2}$ and optimizing the exponential Markov bound.

### Separated head coefficients

In a nonempty still-irregular suffix case the first $L$ removals were irregular. At each, the remaining squared norm contracts by a factor less than $1-1/T^2$. Select the head positions
\[
              1,\ 1+B_*,\ldots,1+(m_*-1)B_*,
                 \qquad B_*=50T^2j .
\]
A selected magnitude exceeds the norm just before its removal divided by $T$. The next is at most that same norm times $\exp(-B_*/(2T^2))$. Hence successive magnitudes decrease by at least a factor eight and the last is $>32\sigma$ eventually, using the remaining removals as well. Distinct Boolean sums on these $m_*$ positions are separated by at least $6/7$ of the last magnitude by the first differing term, regardless of signs.

Condition on all orientations except those at the selected positions for one fixed sorting order. Guess the selected bits at $x^0$ in $2^{m_*}$ ways. For each other sample, the closest of the $2^{m_*}$ possible completed scores to the completed reference score is unique whenever (4) holds, and must be the true one. As $w$ varies, the residual for each possible completion is linear on $V$. To compare absolute residuals $|u|,|v|$, use the signs of $u-v,u+v$. At most $2t4^{m_*}$ hyperplanes therefore determine the entire list of $t$ closest completions, with ties broken deterministically. Each candidate list prescribes $m_*$ independent row patterns on the last $t$ inputs. Ignore its reference guess when upper bounding probability. The sample-pattern bound and the sorting count give total probability
\[
       (CM)^{O(p+1)} 2^{m_*}(2t4^{m_*}+1)^{O(p+1)} e^{-c_0 t m_*}
                    \le e^{-\Omega(t m_*)} .                         \tag{8}
\]
Here $p=o(t)$, $m_*=\Theta(\log^2 t)$ and $(p+1)\log M=O(t)$. The use of only $m_*$ distinguished positions keeps the peeling cost at $t^{4+o(1)}$. This step avoids conditioning the selected orientations on their values at the reference point.

Combine (7), (8) and the bad sample bound. Multiply by $t^{(t+1)/2}$ from the witness probability and union over $2^t$ prescribed subspaces. Since $(p+1)\log n=O(t)$, with failure probability $\exp(-\Omega(t\log t))$ the supremum in (2) is at most $t^{-1/2}$ simultaneously. The empty-tail case needed no estimate.

### A uniform high moment

For fixed $x$ and a fixed unit direction $a$ on any suffix, $U=\sum a_i(h_i(x)-\mu)$ under the random orientations is a centered sum of independent bits. Jensen with an independent copy bounds its exponential moment by $e^{v^2/2}$ at parameter $v$, using symmetry of each difference and the cosh bound. Integration of the two tails gives $\mathbf E_{\rm bank}|U|^{2d}\le 2^{d+1}d!\le(4d)^d$. Thus except on bank probability $4^{-d}$ its **input** $L^{2d}$ norm is at most $4\sqrt d$. In each possible projected suffix use a $1/2$ net of the unit sphere of size at most $5^p$. The maximum norm of this linear map is at most twice the net maximum by the triangle inequality. Union over those nets, all sorting choices, stopping points and prescribed subspaces still costs $e^{-\Omega(d)}$. On success $\|z\|_{2d}\le 8\sqrt d$ and
\[
                \mathbf E(8z/R)^{2d}\le (64\sqrt d/R)^{2d}=4^{-d}.
\]
Equations (1)–(3) now prove the first claim. The same expansion bounds give an $L^2$ approximant of rank at most $2^{n^{1/2+o(1)}}$ on every split. For each split simply read that side first in all exact row counters and sum products of the prefix and continuation indicators over their tuple states. In particular the proof gets to a vanishing **fraction** of the Euclidean weight scale for regular weights. It uses randomness only to prove admission. On any input bank the computed moment protects soundness.

**Lower cost for predetermined weights.** For any list of at most $2^{t'}$ predetermined vectors one may also run the algorithm with $t'=\lfloor(\log_2 n)^{1/6}\rfloor$ in place of $t$, using the resulting error $t'^{-1/3}$. In (7) the tail direction and head weights are fixed, so no sorting or net costs occur. For (8) even the closest completions are fixed given the reference guess and the other rows. Its bound becomes $2^{m_*}e^{-c_0t'm_*}$ using the new parameters. One direction per nonempty tail suffices in the moment estimate. The same witness and union argument proves simultaneous success for all cutoffs. Thus the degree is $o(\log n)$ and the cost is $(nS)^{O(L+d+1)}$ bit operations, quasipolynomial for each fixed quasipolynomial description cap (using the actual cap for $S$). In particular this option covers the unit central vote.

### Is the center genuinely hard for the old margin test?

For unit weights the tail is immediately regular. Over bank and input the mean square about $M\mu$ is $M\mu(1-\mu)$. Therefore even a band of radius $M/n$ has mass $1-o(1)$ with high probability by Markov twice, since $n^2/M=o(1)$. For $b\le n$ the two shifted arguments of 55W's interval test (recalled in (14)) on this band are at most $-7/(2b)$ and at least $7/(2b)$ respectively. The kernel proof with $3/b$ in place of $4/b$ gives tail $b(2/3)^{2r}=o(1)$ at that test's $r$. Its mean width is at least $1-o(1)$. Yet the true central vote has bias $o(1)$ with high probability. For fixed $x$, the count over banks is binomial $(M,\mu)$ and its probability of reaching the mean tends to $1/2$. For instance couple with fair bits by flipping each zero independently with probability $2\mu-1$. The number added has variance $o(M)$ and the centered fair count has maximal atom $O(M^{-1/2})$, proving the assertion by Chebyshev and symmetry.

For two independent inputs satisfying the overlap test in Loop 2, the two bits in a row have correlation $O(n^{-1/6})$ over orientations. In the product basis of the centered variance-one bit per row, the cross expectation of two basis monomials vanishes for distinct index sets and equals the correlation to the set size otherwise. Cauchy–Schwarz on nonconstant coefficients bounds covariance of the two votes by $O(n^{-1/6})$. Averaging over input pairs proves variance $o(1)$ for the bank's accepting fraction. This also explains why simply comparing the expected count to the cutoff is insufficient. A further consequence of the same calculation for the raw centered sum is that its conditional second moment divided by $M$ converges in probability to $1/4$. Indeed its diagonal terms are constant after input averaging, and the off-diagonal pair inner products have zero mean, zero covariance for different unordered pairs by conditioning on a shared row, and second moment $o(1)$ by the two-input overlap bound. Thus $\sqrt M$ really is the standard-deviation scale up to constants.

## Loop 4 · What if the top can see the parity of the count?

For a fixed split an explicit baseline is binary inner product. On $m$ paired bits per side let $C$ count the $m$ pairwise ANDs. Use one threshold per AND, then $[C\ge j]$ for $1\le j\le m$, then alternating coefficients $+1,-1,\ldots$ on these cutoffs with top cut one. This computes parity with linear gate count and quadratic wire count. The sign matrix on $m$ pairs has orthogonal rows of squared length $2^m$ by pairing columns. Its best rank-$r$ squared mean error is $1-r/2^m$ for $r\le 2^m$, by projection. This elementary depth-three observation alone is order sensitive.

Here is a stronger statement on the **original random rows**. Give their count the same integer-cutoff layer and alternating top. All bottom gates are zero-cut majorities, the middle gates share one score, and the output sign is $F$. For disjoint variable sets $A,B$ of sizes $a,b$ and any pins elsewhere, write $s=\min(a,b)\ge n^{3/4}$. Normalize its sign matrix by $2^{-(a+b)/2}$ and let $\lambda_j$ be its singular values. The rectangle average is
\[
 P=\mathbf E_{u,u',v,v'} F(u,v)F(u',v)F(u,v')F(u',v')
       =\sum_j\lambda_j^4,\qquad \sum_j\lambda_j^2=1,              \tag{9}
\]
where draws are independent with replacement. For every fixed $0<\gamma<1$, with high probability simultaneously on **all** these choices,
\[
                             P\le 2^{-(1-\gamma)s}.                \tag{10}
\]

**One isolated corner suffices.** Fix small $\alpha>0$. Call two strings on one side close if their Hamming distance or its complement is $<\alpha$ times its length. Take $k$ independent rectangles. Within one of them suppose the two column strings are not close and one row string is not close to any of the other $2k-1$ row draws. A corner $v_*$ on that row is then at distance in $[\alpha s,n-\alpha s]$ from each of the other $4k-1$ full strings, including pins. No independence of the other corners is needed.

For one random orientation, condition on $\sigma\cdot v_*=0$, of probability $\Theta(n^{-1/2})$. For another corner at distance $l$, the number of positives among the differing coordinates of $\sigma\odot v_*$ has atom
\[
         \binom lz\binom{n-l}{n/2-z}\big/\binom n{n/2}
                 =O\big(\sqrt{n/(l(n-l))}\big)=O_\alpha(s^{-1/2}).
\]
Thus with conditional probability $1-O_\alpha(k/\sqrt s)$ all other scores have absolute value $>2$. Flip one of the $n/2$ positive coordinates relative to $v_*$. Only the isolated corner changes classification, from tie to rejection. Each image has at most $n$ preimages counting flip choices. On at least half of the good tied points the product of the $4k$ row signs has one fixed value, and the images give at least half that many points with the opposite value. Consequently its absolute mean is $\le1-c/\sqrt n$ for $k=o(\sqrt s)$. Independence raises this to the $M$th power for the bank.

**How often is there no such corner?** For any two independent draws on a side of length $u\ge s$ the close probability is at most $q=2^{1-(1-H_2(\alpha))s}$ by summing the two binomial tails, with $H_2$ binary entropy. Indeed each term of the binomial expansion of $(\alpha+(1-\alpha))^u$ through index $\alpha u$ has probability factor at least $2^{-H_2(\alpha)u}$ before its binomial multiplier. The same bound holds given either endpoint. Suppose $j$ rectangles have nonclose columns. Each of their $2j$ row draws has a close neighbor among the $2k$ row draws if isolation fails. The graph of close pairs on the labeled draws contains a forest of at least $j$ edges, as each nontrivial component on $v$ vertices contributes $v-1\ge v/2$. Choose $j$ such edges. Expose the root of each tree and then children after parents, paying $q^j$, and pay $q^{k-j}$ for the other column pairs independently. Union over the rectangle choices and forests costs $2^{O(k\log(2k))}$. This argument includes repeated strings and identical corners.

Expand (9) to the $k$th power before averaging over the bank. We have proved
\[
               \mathbf E P^k\le
           2^{O(k\log(2k))} q^k+\exp(-c M/\sqrt n).               \tag{11}
\]
Take $H_2(\alpha)<\gamma/4$ and $k=\lceil 12n/(\gamma s)\rceil$. Then $k/\sqrt s=O_\gamma(n^{-1/8})$ and $sk=O_\gamma(n)$. Markov at (10) beats the $4^n$ choices of sides and pins, using $M/\sqrt n=\Theta(n^{9/4})$. This proves (10).

**Mean-square consequence.** For a rank-$r$ real matrix $U$ in the original normalization, projecting onto its column space captures squared norm at most $\sum_{j\le r}\lambda_j^2\le\sqrt{rP}$ using decreasing order. Indeed the projection weights on the left singular vectors belong to $[0,1]$ and sum to at most $r$. Hence
\[
 \mathbf E(F-U)^2\ge1-\sqrt{rP},\qquad
 |\mathbf E FU|\le(rP)^{1/4}\|U\|_2 .                               \tag{12}
\]
Use $\gamma=\epsilon/2$. No bound on $U$ is needed for the distance result. For the bit $(1-F)/2$ the lower bound is $(1-o(1))/4$ by adding rank one. This blocks subexponential rank in $n$ on balanced full splits, and subexponential rank in $s$ on the stated pinned splits. It does not rule out small exact sign-rank or an algorithm outside these approximation methods. The difference from Loops 1–3 is the extra layer that sees **all** count cutoffs. Treating the alternating sum of their individually small errors as negligible would be invalid.

## Loop 5 · Separate the orders locally in each product

### Program syntax and rounding

Use deterministic layered programs that read each coordinate once in a supplied permutation, with dummy transitions for missing bits. Accept an exact bit at the end, or add an integer on each edge and a terminal integer, testing the sum at a weak threshold. The latter includes LTFs and sums of private window subtotals. Explicit programs and the specified syntactic expansions below have widths and arithmetic bit lengths polynomial in $nS$. Each use of an order must be for the actual program being counted.

Here are the rounding details for completeness, following the ordered halfspace idea in [Gopalan et al., Section 8](https://www.cs.cmu.edu/~odonnell/papers/prgs-ltfs.pdf#page=24) as used in 55W. At each state sort the distinct current totals with their unconditional masses after propagation of both edges at half mass. Keep masses $>h$ singly. In each intervening run form maximal consecutive groups greedily of mass $\le h$. Round down to their least total and store the edge map. There are $O(W+1/h)$ totals over a level of original width $W$ since adjacent light groups in a run have combined mass $>h$ and there are at most $1/h$ heavy atoms. In each state measure the largest absolute tail-mass error over cuts. Their sum cannot increase in propagation since each edge translates the cut and halves its source error. Rounding adds at most $h$ per state because a cut splits at most one light group. The rounded path preserves the original underlying states and never increases its total. Thus disagreement at the terminal cut is at most $nWh$. Take $h=n^{-8}/(nWS)$ per weighted leaf, at most $S$ per circuit. Mass numerators require $n+1$ bits with dyadic denominators. This construction operates in each leaf's **own** order. Exact parity controls may be maintained separately and multiplied in after rounding.

### Counting and admission rules

Here is one concrete budget, chosen to match the scale of (10). Test the syntax for each circuit separately.

1. Allow the polynomials (1), or the interval construction below, on rounded leaves. Count nominal degree including indicators. Require at most $n^{2/3}$ per circuit before pairing or squaring. The number of expanded terms, arithmetic bit cost per term and absolute coefficient sum for the output surrogate are bounded as described below. Reject failing degree, size or order checks before an expensive expansion.
2. Either the degree is at most $\lfloor(\log_2 n)/16\rfloor$ with completely private orders, or supply at most that many reference permutations per circuit. Each program in the latter case must read a concatenation of at most $\lfloor n^{1/8}\rfloor$ subsequences of **one** of these permutations, each forward or reversed, using every coordinate once in total. Check the pieces and maps directly. A single common order is allowed. Small degrees can always use the first option. An exact single program uses $Q=f,D=0$. Take $t=\lfloor n^{1/8}\rfloor$ in (1) for the larger budget or $t=\lfloor(\log_2 n)^{1/6}\rfloor$ for the smaller one, testing the actual degree as well. In the latter case $L+d=O(t^4\log^3(2t))=o(\log n)$.
3. In a product from one square or two circuits, keep the necessary reference orders and one order per occurrence of an unrestricted leaf. There are at most $\lfloor(\log_2 n)/8\rfloor$ orders, denoted by $l$. Input parities cost no order. For **any** designated pool of $m=\lfloor n/3\rfloor$ input positions, find two disjoint subsets of equal size $q\ge\lfloor\lfloor m/2\rfloor/2^l\rfloor=\Omega(n^{7/8})$ that are separated in every one of these orders, in either direction.

For the last step start with two disjoint sets of size $\lfloor m/2\rfloor$. Given two sets of size $u$, inspect the first $u$ members of their union in the next permutation. At least half are from one set, so at least half in the last $u$ are from the other. Retain $\lfloor u/2\rfloor$ of each in opposite halves. Previous separations persist. Use deterministic tie rules. There is no requirement that two different monomials make the same choices.

Pin everything outside these two sets. In each piece all free reads on one side precede those on the other side, possibly reversed. Break into at most two runs per piece, absorbing pinned transitions into adjacent runs or keeping a constant run. Sum over states at the breaks, also across piece boundaries. On each state choice the indicator of correct transitions and final acceptance factors into a product of one function of each side. Determinism gives unique paths, so there is no multiplicity. For a product of $a$ programs the number of terms, and hence the rank on this pinned split, is at most
\[
              (nS)^{O((a+1)n^{1/8})}=2^{n^{19/24+o(1)}}             \tag{13}
\]
as an upper bound. Parity cells cost a constant sum of separate characters. For counting, sum each side function over its $2^q$ assignments and multiply the sums. Including $2^{n-2q}$ settings of the pins gives $2^{n-q+n^{19/24+o(1)}}$ time per monomial. No matrix multiplication hypothesis is necessary. A single identical read sequence throughout additionally permits the synchronous algorithm of Loop 1.

### Depth three under this budget

For the interval option use one or two levels of votes above the program bits. At each level choose odd $33\le b\le n$, $r=\lceil6\log_2(2n)\rceil$, $\rho=n^{-8}$, $a_0=2\rho$, $g=16/b$ and the polynomial $H$ of Loop 1 with these $b,r$. Fold constant votes, also cuts outside the possible Boolean score interval. Otherwise normalize the biased score by $A=\sum|w_i|$ and let $[l,u]$ be its interval by signed arithmetic on child endpoints, starting with exact rounded bits. Output endpoints
\[
       L'=(1+a_0)H((l-g/2)/2)-a_0,\qquad
       U'=(1+a_0)H((u+g/2)/2).                                    \tag{14}
\]
Endpoints stay in $[-a_0,1+a_0]$ since the arguments stay in $[-1,1]$. At a negative score the lower argument is $\le-4/b$, giving $L'\le0$, and at a nonnegative one the upper gives $U'\ge1$. The remaining inequalities follow from the range. For true normalized score $v$, $|v|\ge2g$ and $u-l\le g$ imply width $\le4\rho$ by the tail bound. Thus the expected width is at most
\[
      4\rho+2\Pr[|v|<2g]+(2/g)\sum_i |w_i|\mathbf E(U_i-L_i)/A
\]
by Markov. Apply on the original circuit if desired, adding $2n^{-8}$ once at the root by coupling. Use the midpoint and half-width as $Q,D$ and check mean root width $\le n^{-1/20}$, which implies the same budget for $\mathbf E D^2$. Degrees multiply over levels using $2r(b-1)+1$ per level. This version with the displayed precision is intended for reference orders. For **completely private** permutations one may also take $\ell=\lfloor\log_2 n\rfloor$, $b$ odd from $33$ through $\lfloor\ell^{1/3}\rfloor$, $r=\lceil6\log_2(2\ell)\rceil$, $\rho=\ell^{-8}$, and test mean width at $\ell^{-1/20}$ instead. The same proof applies since $b4^{-r}\le\rho$. Even two such levels have degree $O(\ell^{2/3}\log^2(2\ell))=o(\log n)$.

In (14) normalized absolute weight sum is one and normalized bias at most one. Interpolation as in Loop 1 bounds each kernel's coefficient sum by $(2e)^{\deg H}$. Substitution into fixed-depth sums and products gives both term count and absolute coefficient sum at most $(nS)^{O(D_*+1)}$ for nominal degree $D_*$, using maximal degree per layer and their product. For (1) use the nominal head length plus $d$ for a nonempty tail, or just the actual head length in the exact case, applying the expansion calculation of Loop 1 with that head length. Rationals before expansion have polynomial bit length in $nS$ by the recurrence, integration, normalization and explicit lists. Products have only polynomially many factors, and polynomial work even in the total expanded length for outside rational summation fits $2^{n^{2/3+o(1)}}$. In particular one sums integer counts over pins first. Arithmetic on path counts costs polynomial time per contribution. Thus (13) dominates this overhead and (3) gives deterministic $o(1)$ additive error within the stated time. Unsuccessful checks return uncertified. All asymptotic integer budgets can use floors and integer comparisons, with brute force on a fixed finite prefix.

### Arbitrary private orders with no top margin

Split the inputs into data and control sets each of size $\Theta(n)$. Each of $M'=\lfloor n^{29/10}\rfloor$ middle votes can order the data independently and divide its list into windows of length at most $\lfloor\log_2 n\rfloor^2$. Use arbitrary LTFs in the windows, with arbitrary weights across all those bits forming an integer biased sum $V_i(x)$ after clearing denominators. Compute this by emitting subtotals at window ends. Set
\[
          2h_i-1=(-1)^{b_i\cdot y}(2[V_i(x)\ge0]-1)
\]
with binary masks on the controls $y$. Check by enumeration that no nonempty subset of at most $2(L+d)$ masks XORs to zero, using the smaller $t$. Independent random masks satisfy this with high probability by the union bound $(M'+1)^{2(L+d)}2^{-|y|}$. Conditional on all data, even after rounding, any such set of bits is jointly uniform by binary linear independence. Hence $\mathbf E D^2$ for (1) with $\mu=1/2$ equals the independent fair-bit expectation by multilinear reduction.

Under independence the high moment follows directly from Loop 3's one-direction calculation. A regular suffix, after conditioning on the head, has small-interval probability $O(1/T)$ by the one-dimensional proof of (6) with normalized coefficients, Bernoulli variance $1/4$ and radius $8/T$. In the irregular case condition on all but the separated $m_*$ head bits. At most one pattern fits, costing $2^{-m_*}$. Empty tails are exact. Thus **all** top weights and cutoffs pass eventually. Two such banks can be arbitrarily dependent on one another. In the data vote even the weights within the windows and across windows are free.

This part also accommodates the near-independence condition of 55W. On any rounded private programs use the small $t$, $\mu=1/2$ and suppose all nonempty products of at most $2(L+d)$ distinct signs $2h_i-1$ have expectation of magnitude at most $2^{-\sqrt n}$. Substituting $h_i=(1+(2h_i-1))/2$ and reducing sign squares cannot increase the absolute coefficient sum of $D^2$. Its log is $O((L+d+1)\log(nS))=n^{o(1)}$. Hence its expectation differs from the independent one by at most $2^{-\sqrt n+n^{o(1)}}$, and all weights still pass. This is another sufficient condition. The exact check on $D^2$ suffices even if this hypothesis is unknown.

To check literal depth three, let $P_i=\sum_l(2+b_{il})y_l$. For each integer data LTF $[A(x)\ge0]$ and control level $u$, use bottom LTFs
\[
        [C(P_i-u)+A(x)\ge0]-[P_i\ge u+1]=[P_i=u][A(x)\ge0],
                  \quad C>\max|A| .
\]
Use adjacent differences also for level indicators. Sum with the coefficients of $(-1)^u(2V_i+1)$ on every level from zero through the maximum and compare to zero once in the middle. The odd shift handles ties. The top is the desired vote. Check this expansion syntactically with $C$ obtained from absolute coefficient sums. Copies have tied coefficients. This keeps the window and control constraints of 55W while removing the common data order. Ordinary global bottom LTFs themselves can already use any **common** order. The gain applies to middle computations whose windows or other state updates depend on their order.

For another literal case, allow the exact single-program option on a count of Boolean window LTFs followed by any Boolean table on the count. Realize the table by adjacent jumps on middle thresholds of that count and a top comparison at one including the initial value. Read window subtotals in the private order and count exactly. This includes the paired inner product at the start of Loop 4 in its interleaved order. Its exponential rank across the natural half split explains why that one split cannot prove the new transfer.

## Loop 6 · One language for all the different splits

Use $m=\lfloor n/3\rfloor$ data bits $x_0,\ldots,x_{m-1}$ and $2m$ independent seed bits $y_0,\ldots,y_{2m-1}$, ignoring leftovers. The target bit is
\[
             G_n(x,y)=\sum_{0\le i<j<m} y_{i+j} x_i x_j\bmod2 .     \tag{15}
\]
It takes quadratic time by direct evaluation on a random access machine and polynomial time on a Turing machine. These seed bits belong to the input. No advice or sampling is used by the language.

For each monomial of $Q$ use the $x$ pool in Loop 5. Choose separated sets $A,B$ **before** exposing input values. Pin everything else. Up to sign factors on the separate sides, the target sign is the binary bilinear character with matrix $C=(y_{i+j})_{i\in A,j\in B}$. For any nonzero vector $v$ on $A$, the $q$ forms in $v^\top C$ are independent as linear forms in the seed. Their coefficient polynomials are the distinct shifts $X^j\sum_{i\in A}v_iX^i$. A nontrivial combination cannot vanish by the leading term of a product over $\mathbb F_2$, and there is no wraparound. Thus for $h=\operatorname{rank}_{\mathbb F_2} C$,
\[
          \mathbf E_y 2^{q-h}=1+(2^q-1)2^{-q}<2 .                 \tag{16}
\]
This is an average for each fixed pair of sets, with no need for a seed working for every pair.

The character matrix with uniform Frobenius normalization has operator norm $2^{-h/2}$. Its rows before normalization come in groups of $2^{q-h}$ identical rows with orthogonal distinct characters. Local sign factors preserve the norm. A pinned monomial is bounded by one and has real rank $r$ bounded by (13). By singular value decomposition its absolute correlation is at most $\sqrt r\,2^{-h/2}$, since its normalized nuclear norm is at most $\sqrt r$. The monomial itself may depend arbitrarily on the seed subject to this rank bound. Cauchy–Schwarz and (16) give an average bound $\sqrt{2r/2^q}=2^{-\Omega(n^{7/8})}$. Sum using the absolute coefficient bound on $2Q-1$, whose log is $n^{2/3+o(1)}$ or less. This last bound matters because the rank factorizations use **different** splits.

Changing to the actual output sign costs at most $2\sqrt\xi+2n^{-8}$ in correlation. Consequently every admitted circuit has error against (15) at least
\[
                    1/2-\sqrt\xi-n^{-8}-2^{-\Omega(n^{7/8})}
                        =1/2-o(1) .                              \tag{17}
\]
The error rate is uniform over the stated options by using the worst budget. This is an all-large-length advice-free $\mathrm P$ result, hence gives the requested infinitely-often $\mathrm E^{\mathrm{NP}}$ consequence without requiring certification to survive restrictions. The positive dense-bank theorem concerns even lengths. The tests and (17) make sense at every length.

There is also a distributional consequence on the same rows as Loop 4. For each pinned split used in (13), $q\ge n^{3/4}$ eventually. Equations (10) and (12) in place of (16) again give correlation $2^{-\Omega(n^{7/8})}$ per monomial for that random parity sign, simultaneously for all these choices. Summation gives the same hardness against the certified union with high probability. This uses bounds on individual monomials and absolute coefficients. Low global $L^2$ norm alone could not justify summing an arbitrarily ill-conditioned expansion across unrelated splits.

### Degree versus number of orders

There is slack to retain the original interval degree range as well. Fix rational $0<\delta<1/8$. As another choice of the Loop 5 budgets allow degree up to $n^{1-\delta/2}$, up to $\lfloor(\delta/16)\log_2 n\rfloor$ reference orders per circuit (or that many private occurrences), and up to $\lfloor n^{\delta/8}\rfloor$ pieces per program. This covers $b_T b_M\le n^{1-\delta}$ with both logarithmic precision factors in (14), taking $b_M=1$ as a budget factor if absent. The separated sets have size $\Omega(n^{1-\delta/8})$ and the log cost of the state choices is at most $n^{1-3\delta/8+o(1)}$. The coefficient log bound is smaller still. This gives time $2^{n-\Omega(n^{1-\delta/8})}$ and (17) with the new saving exponent. Use one such budget for both queries. For the hardness conclusion alone the same language works for the union of any fixed finite list of the budgets.

## Limits and next tests

* Can the subspace dimension in Loops 2–3 approach $M$? Sorting and the regular-tail nets here already cost $\exp(O(p\log n))$. A net of arbitrary directions is beyond the sample estimate. An adaptive choice that exploits the linear Walsh component need not satisfy the tail moment bound with our centering.
* Does **one** threshold of dense majorities ever approximate the rank obstruction in (10)? Independence raises a single-row rectangle bias to the $M$th power for parity. That step has no counterpart for an arbitrary weighted comparison.
* For completely private orders a logarithmic product length costs a polynomial loss in the size of the separated sets. Polynomially long products here require the piece condition. No speedup for arbitrary products of polynomially many permutations follows.

## Reproduction and audit boundary

From this directory run

~~~sh
taskset -c 3 python3 probe_seam56w.py
taskset -c 3 python3 -O probe_seam56w.py
~~~

Python 3.14.10 on core 3 produced exit status zero, empty stderr and **450 bytes** of identical stdout in both modes, also using different hash seeds. Stdout SHA-256 was

~~~text
069e20c280c6bc45cd192500810588de8765f2c6b00d24170e4e8328bc368be9
~~~

The standalone [probe](probe_seam56w.py) was **36,775 bytes** with SHA-256

~~~text
7990c3c12cc2c699ada661e585d8535bdc35d3f6c1dcb49b77bf549ca4600768
~~~

The probe uses integer and rational arithmetic. Its internal digest covers the ordered comparisons, exact intermediate counts and named faults, separately from the stdout hash. The following are finite tests.

* Both modes passed 183,084 comparisons and rejected 26 built-in changes. The probe checks positive integral $r$, Chebyshev coefficients, derivative and endpoints, signed child intervals, asymptotic parameter arithmetic and actual scaled penalties at $z=\pm2^{512}$ and a nonintegral extreme. It checks the shifted polynomials by direct powers and the penalty by separate numerator and denominator powers. Wrong exponents include $d-2,d+2,\deg H,d/2$. The two central eight-row banks on six bits have $\lfloor1000\mathbf E D^2\rfloor$ equal to 385 and 383 at illustrative precision. The exact joint program histogram matches enumeration, including the mixed expectation of each of 16 predicates. These small kernel instances use their stated finite scales and exact endpoint tails where specified in the code. They do not instantiate the large asymptotic degree.
* On four bits all $16^3$ orientation triples and $16^3$ input triples enter the two calculations of (4) at three integer radii. The counts are 1,389,376, 4,600,096 and 8,295,616. Separate checks cover the one-row tie covariance, difference variances, separated head decoding, linear comparisons on a two-parameter family and centered even moments.
* All 2,702 ordered pinned splits with both sides nonempty on six bits give 906,752 rectangles with multiplicities. On four bits a separate second moment of (9) uses all 65,536 ordered pairs of rectangles, checked by their indices independently of the row masks, and all three-row banks in the reverse calculation. The unnormalized total is 55,640,064. A twelve-bit slice tests isolated-corner flips and the conditional hypergeometric counts.
* The order checks count every input of a sixteen-bit pair by both separated state tables and direct evaluation. They check all predicates with a parity filter, a separate three-run boundary contraction, and a signed program on nine bits with 29 losses at its test cutoff and worst summed prefix tail error $5/64$. The controlled realization checks three literal votes on all 256 inputs. Dropping the odd shift makes 96 mistakes. The cubic test uses 51,200 ordered-set and seed cases on five data bits, including binary ranks, row groups, polarization with pins, and each nonzero vector's exact image histogram.
* Direct faults include a truncated rectangle-pair list, a repeated pair replacing a missing one, swapped banks, swapped program outputs and transposed read positions. In a separate in-memory test 14 single source changes in **each** compilation mode failed at the intended local check before the digest. These included altered scaling, a weakened integer guard, shifted input reversal, cutoff equality, count powers, joint ordering, truncated pair iteration, literal tie handling and a shifted seed index.

These checks do not establish the asymptotic probability bounds, running times or hardness theorems. Those depend on the proofs above.
