# Seam 55W · Decisions after high rank and oscillation

Stage 1 manuscript for audit. [Standalone finite checks](probe_seam55w.py). All expectations are uniform on independent input bits. Thresholds accept equality. Logs are binary. Pair CAPP estimates the probability of **any** Boolean function of two outputs and constantly many input parities to additive $o(1)$.

## Results

* **Certified margins.** Arbitrary bottom LTFs, arbitrary signed weights and even quasipolynomial fan-ins throughout. At depth two the test accepts if the mass in the normalized band of radius $32/b_T$ is at most $n^{-\delta}/8$, where $b_T$ can be as large as the greatest odd integer below $n^{1-\delta}$. At depth three the two inverse radii multiply. Only a weighted mean of middle band masses is charged. The test computes its own error bound, including on malicious inputs. Time is $2^{n^{1-\Omega(1)}}$.
* **On the actual random bank of [54W](../seam_54w_weighted_digit_cancellation_and_quadratic_tc0/SEAM_REPORT.md).** A single event works for every choice of top weights. A rank $O(n^2)$ decision score on every split has error probability bounded by the small-margin mass plus $O(\|w\|_2^2/\Delta^2)$ at absolute radius $\Delta$. A family with spread weights on every row even admits sign-rank at most two up to vanishing error while retaining the raw mean-square obstruction. In the opposite direction, lifting the Chattopadhyay–Mande example gives **one** depth-two function with exact sign-rank $2^{\Omega(n^{1/4})}$ on **every** balanced split and exponentially accurate prediction by one bit.
* **No top margin at all on a different class.** There exist $M=\lfloor n^{29/10}\rfloor$ distinct dense mod-six middle gates such that every pair of different inputs changes at least $3M/8$ gates. The binary degrees are at least $n-2$ individually and $n-4$ for every pairwise XOR. Each gate has linear one- and two-flip statistics and a realization with quasipolynomially many distinct relevant dense LTF cutoffs. **All** top weights and thresholds are independent and free. Two separately certified banks suffice even when cross-bank dependencies are arbitrary. This case defeats both short lookup bundles and, at central majority, the direct margin test. A second realization permits arbitrary weighted inner votes on separate blocks behind parity controls.
* **Direct average-case lower bound.** One explicit language in $\mathrm P\subseteq\mathrm E^{\mathrm{NP}}$ has error at least $1/2-o(1)$ on all sufficiently large lengths against the union of the accepted models. This stronger quantifier here comes from a common approximation property. The restriction to a common reading order for the programs in Loop 1 is essential to the proof.

There is no unrestricted $n^{5/2+\delta}$ theorem, exact #SAT theorem, or claim of a time lower bound for CAPP. The all-split example constrains exact sign representations only. No priority claim is intended. The starting gauge checks left `thr` open and excluded the raw `real_rank` and `all_move` approaches. The installed recall interface used `ask` for the supplied query and returned no indexed hit. The conventions follow [52W](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md) and [53W](../seam_53w_multiblock_predictors_and_higher_order_flips_tc0/SEAM_REPORT.md).

## Loop 1 · Can two unrelated approximations certify a joint decision?

Fix rational $0<\delta<1/8$, $\lambda=\lceil\log(n+2)\rceil$ and description bound $S=2^{\lambda^{\lceil\log\lambda\rceil}}$, covering every fixed quasipolynomial eventually. Include weights, lists and wires. Arithmetic on supplied integers or rationals is exact. Where weights are unrestricted without numerical hypotheses, nonuniform real weights can be replaced on a finite Boolean cube by integers. Shift to separate the two finite sets strictly, impose unit gaps, split unknowns into positive and negative parts and take a basic feasible solution. Clearing determinants costs $O((f+1)\log(f+2))$ bits per entry at fan-in $f$, by Hadamard's bound. Charge the resulting description. A margin condition always concerns the supplied representation.

### Ordered programs for the leaves

All programs read the coordinates once in the **same** order, here the natural order. They have states at each level and deterministic transitions per bit. We use the small-width approximation idea for ordered halfspace programs from [Gopalan, O'Donnell, Wu and Zuckerman, Section 8](https://www.cs.cmu.edu/~odonnell/papers/prgs-ltfs.pdf#page=24). The following forward implementation also handles weights on transitions.

A deterministic width-$W$ program adds an arbitrary signed integer on each transition and a final state-dependent integer. It tests the total at a fixed cut. For each state maintain the sorted distinct rounded prefix totals with their exact **unconditional** masses. Propagate both edges at half mass, merging equal totals within the destination state. In each destination keep atoms of mass $>h$ singly. Group consecutive lighter atoms greedily up to mass $h$ without crossing a heavy atom. Round each group down to its minimum, storing the transition to that representative. There are $O(W+1/h)$ representatives in total. Indeed consecutive light groups in one run have combined mass $>h$, and heavy atoms cost at most $1/h$ and create at most that many extra runs.

For a state take the supremum over cuts of the absolute tail-mass error there. The sum of these suprema cannot increase in propagation. Each outgoing edge translates a cut and carries half the source error. Rounding costs at most $h$ per state since a cut splits at most one light group. Moreover the rounded sum is pointwise no larger on the same input, since the underlying state path is unchanged. Hence disagreement at the final weak cut is at most
\[
                         nWh.                                      \tag{1}
\]
Terminal translations preserve the bound. A bottom LTF uses $W=1$. Take $h=n^{-8}/(nWS)$ per leaf, for at most $S$ leaves of widths $\le S^{O(1)}$. All leaves agree simultaneously except on mass $\le n^{-8}$. The construction uses dyadic masses with at most $n+1$ bits in their numerators. Exact small programs such as parities can simply be retained. Syntax for weighted programs means the transitions themselves are given or derived by the formulas below. No unchecked equivalence to another circuit is allowed.

### A common error budget

On rounded leaves write $f$ for the actual output in zero-one convention. Build a rational polynomial $Q$ and a polynomial $D$ with
\[
                |Q-f|\le D,\qquad \mathbf E D^2\le \xi ,
                \qquad \xi=o(1).                                    \tag{2}
\]
The first inequality will follow identically from construction, the second from an **exact computed expectation**. In Loop 2 we can instead use $L\le f\le U$ with $0\le U-L\le2$, set $Q=(U+L)/2$, $D=(U-L)/2$ and use $\mathbf E D^2\le\mathbf E D$. In either case $\|Q\|_2\le1+\sqrt{\xi}$. If a check fails, return uncertified. This is a decidable class, with sufficient conditions for acceptance proved separately.

Compute the multilinear extension of the requested truth table at $Q_1,Q_2$ and exact parities, then average and clamp to $[0,1]$. For a fixed parity pattern, linear coefficients have magnitude at most one and the bilinear coefficient at most two. By Cauchy–Schwarz,
\[
 |\mathbf E[1_A(Q_1Q_2-f_1f_2)]|
 \le \sqrt{\xi_1}(1+\sqrt{\xi_2})+\sqrt{\xi_2}                      \tag{3}
\]
for every parity cell $A$. Equivalently use the variable coefficients inside the expectation with their absolute bounds. The total error is at most $3(\sqrt{\xi_1}+\sqrt{\xi_2})+2\sqrt{\xi_1\xi_2}+2n^{-8}$. This argument needs no mixed independence or common good set supplied as advice. Equal marginals alone would miss the difference between $(b,b)$ and $(b,1-b)$ for a fair bit $b$.

Each monomial of degree $d$ is evaluated in expectation by the product of its programs, tracking reachable state tuples and path multiplicities, with constant extra parity states. This computes moments of the surrogate. It never needs the true vote's individual level probabilities. For total expanded degree $d\le n^{1-\delta+o(1)}$ and at most $(nS)^{O(d+1)}$ summands the cost is $2^{n^{1-\delta+o(1)}}$ bit operations. Here and below $d$ in the list bound may be the nominal expansion budget even when terms cancel. The constructions expand fixed-depth sums and powers by ordered tuples. Rational constants have polynomial bit length in $S,n$ before expansion, with degree-polynomial products per term. Even multiplying all denominators and using elementary arithmetic polynomial in the resulting total length fits the same bound. For finitely many small lengths one may use the uniform table definition of the error.

## Loop 2 · Pass intervals through signed thresholds

Let $b\ge3$ be odd and $r\ge1$. With $T_b(\cos u)=\cos(bu)$ define
\[
 K(v)=\left({T_b(v)\over b v}\right)^{2r},\qquad
 H(z)={\int_{-1}^z K(v)\,dv\over\int_{-1}^1 K(v)\,dv}.            \tag{4}
\]
Divide out the factor $v$ before evaluation. The recurrence $T_{j+1}=2vT_j-T_{j-1}$ gives rational arithmetic, degree $2r(b-1)+1$ for $H$, monotonicity and $H(-z)=1-H(z)$. On $|v|\le1/(2b)$ the absolute quotient is at least $1/2$ by the sine formula, $\arcsin |v|\le2|v|$ and $\sin u\ge u/2$ on $[0,1]$. On $4/b\le|v|\le1$ it is at most $1/4$. Thus on $[-1,1]$ the range is $[0,1]$ and
\[
          z\ge4/b\ \Longrightarrow\ 1-H(z)\le b4^{-r},              \tag{5}
\]
with the reflected left tail. Monotonicity uses the even power.

At each vote with weights $w$, bias $\theta$, put $A=\sum|w_i|$ and $s=(\sum w_i f_i-\theta)/A$. Fold $A=0$ and cuts outside the possible Boolean interval to constants. Otherwise $|s|\le1$. Use $g=16/b$, $b\ge33$, $r=\lceil 6\log(2n)\rceil$, $\rho=n^{-8}$, $a=2\rho$, with $b\le n$ so (5) is at most $\rho$. Propagate child intervals by signed interval arithmetic to $[l,u]$ for $s$, swapping endpoints on negative weights. At leaves take the exact rounded bit. Return
\[
 L=(1+a)H((l-g/2)/2)-a,\qquad U=(1+a)H((u+g/2)/2).                \tag{6}
\]
All child endpoints lie in $[-a,1+a]$, hence the two arguments are in $[-1,1]$. If $s<0$ the first argument is $\le-4/b$ and $L\le0$. If $s\ge0$ the second is $\ge4/b$ and $U\ge1$, including ties. The other inequalities are automatic. If $|s|\ge2g$ and $u-l\le g$, both endpoints lie within a width $a+(1+a)\rho\le4\rho$ of each other. In particular, with $e=\mathbf E(U-L)$,
\[
 e\le4\rho+2\Pr[|s|<2g]+{2\over g}\sum_i {|w_i|\over A}e_i .       \tag{7}
\]
The last term uses Markov on the interval width. It is unnecessary to charge every uncertain child as a whole bad input. On the **original** circuit use the same recursion to bound the ideal widths. The computed root mean differs by at most $2n^{-8}$ by (1), without amplification down a path.

**Admission test.** Supply $b_T$ at the top and, in depth three, $b_M$ at the middle, each in the above range and $b_T b_M\le n^{1-\delta}$ (use factor one for an absent layer). Accept if the computed root mean width is at most $n^{-\delta}$. Compare fixed rational powers by integer powers. Expansion including pairs has degree $O(b_T b_M\log^2(2n))$. Formula (7) guarantees admission eventually if the original top band has mass at most $n^{-\delta}/8$ and the original middle band masses have top-weighted mean at most $g_T n^{-\delta}/16$. Middle cutoffs, signs, sharing and all bottom orientations are arbitrary. Fixed constants at a layer have zero width. This includes, for example, powers $b_T\asymp n^{3/5}$, $b_M\asymp n^{1/4}$ at $\delta=1/20$, with no restriction to quadratic features or common bottom forms.

The same induction works at any fixed number of vote levels above the leaves with product budget $n^{1-\delta}$. Test the computed root, keeping the same $(4)$–$(6)$ precision. The bound (7) can become vacuous. Equal positive weights on complementary bits with a tiny decisive term show why normalized maximum weight alone cannot certify the band. For $L$ pairs of weights $B,B$ and one weight one, the score before bias is $LB+x$. At cut $LB+1$ all normalized distances are $\le1/(2LB+1)$ and deleting the last term loses half the cube. In (6) a true tie alone forces width at least $1-\rho$ since $l\le0\le u$.

### Full fan-in need not mean a small normalized gap

For a concrete depth-three family take odd $n$ and an odd subset size $k$ within two of $n/2$. Draw $F=\lceil 2^{\log^2 n}\rceil$ independent uniform $k$-subsets per middle. On each use the majority of those signs. One may make the defining form dense by giving the others unit coefficients and the selected signs coefficient $2n$, preserving the bit. The outside coefficients here are inessential. First take unit weights on the bottom outputs.

Given an input of positive total at least $3\sqrt n$, the subset sum has mean at least $(3/2-o(1))\sqrt n$ and variance at most $k(n-k)/(n-1)$ by sampling without replacement. More generally at total $d>0$ the excess of its majority probability over $1/2$ is $\Omega(\min(d/\sqrt n,1))$. To see the latter, increase the population of plus signs one at a time. A step flips the outcome precisely when the changed coordinate is selected and the other $k-1$ selected signs tie. For population within $\sqrt n$ of half the tie probability conditional on selection is
\[
   {\binom{p}{(k-1)/2}\binom{n-1-p}{(k-1)/2}\over\binom{n-1}{k-1}}
                     =\Theta(n^{-1/2}),                            \tag{8}
\]
where $p$ counts the other plus signs. This follows from the central binomial estimate and successive ratios within a bounded number of standard deviations. Negation supplies the central half-step. Use monotonicity farther out.

Use a common core consisting of an odd number $n-O(n^{1/3})$ of signs, with each middle adjoining a distinct even-sized subset of a reserved set of $\lfloor n^{1/3}\rfloor+O(1)$ signs. Apply (8) on each resulting odd population, using its own $k$. With probability $1-o(1)$ over the sampled bottoms, every vote proportion at every input is within $n^{-2}$ of its expectation by the bounded independent tail and a union bound over $2^n\lfloor n^{29/10}\rfloor$ cases. Duplicate subsets within a middle are absent with high probability by a union bound. Hence at bias half the total weight the middle functions are exactly the distinct majorities on their populations, even after independent weight perturbations in $[1,1+n^{-2}]$. Distinct supports imply distinct functions by pivotality. A common core sum of magnitude $\ge n^{2/5}$ forces all middle gaps $\Omega(n^{-1/10})$ with the same sign. The exceptional probability is $O(n^{-1/10})$ by the maximal binomial atom. Use $b_M\asymp n^{1/4}$, a **constant** odd $b_T>128$, positive arbitrary top weights with cut half the mass and $\delta=1/20$. Then (7) applies. This example illustrates the margin hypothesis with high fan-in. Its functions simplify. Loop 5 instead forces high oscillation and raw movement.

## Loop 3 · How far does sign compression actually go?

### The same random zero-cut rows

Take even $n$, $M=\lfloor n^{11/4}\rfloor$ independent uniform orientations $\sigma_i$ on sign inputs, $h_i=[\sigma_i\cdot x\ge0]$, $W=\sum w_i h_i$. For clarity, [54W, (11)](../seam_54w_weighted_digit_cancellation_and_quadratic_tc0/SEAM_REPORT.md) bounds the full-support raw rank between $(s-11)(M-2n)$ and $(s+1)M$ simultaneously on balanced full splits with shorter side $s$. It gives no exact equality to $(s-11)M$. Its mean-square lower bound at rank $\le M/2$ is $\Omega_\eta(M)$ for $|w_i|\ge1$ and $s\ge\eta n$. Also the odd-distance straddle in its Loop 3 requires $C=-1$ for $C\pm D$ with $D$ odd. At $C=1,D=1$ both corners accept.

Use probability-normalized Walsh coefficients. At positive level $j$ the unoriented coefficient is
\[
 c_j=\tfrac{p_0}2(-1)^a{\binom{n/2}a\over\binom n{2a}},\qquad
 a=\lfloor j/2\rfloor,\quad p_0=2^{-n}\binom n{n/2}.              \tag{9}
\]
Indeed symmetrization with $-x$ leaves half the tie plus a constant, whose tie generating polynomial is $(1-z^2)^{n/2}$. For odd levels take the difference in one included coordinate. The other sum must be $-1$, with probability $p_0$. The remaining even product on this slice has the tie average by negation. Orientation contributes the character $\chi_S(\sigma_i)$ on each subset $S$.

Retain levels $0,\ldots,5$ and $n-4,\ldots,n$ in each row, giving score $P$. On a split, a degree-five monomial has at most two variables on some side. Group by those variables, choosing one side deterministically. The high part is full parity times a degree-four polynomial. Thus
\[
 \operatorname{rank}(P-\theta)\le 4\sum_{j=0}^2\binom nj+1 .        \tag{10}
\]
For discarded levels $6$ through $n-5$, $3\le a\le n/2-3$. The binomial ratio in (9) is symmetric in $a,n/2-a$ and its consecutive ratio is $(2a+1)/(n-2a-1)$. Hence $c_j^2=O(n^{-7})$ there. In the Gram matrix $G$ of discarded parts the diagonal is at most one. By orthogonality on independent orientations, for $i\ne l$,
\[
  \mathbf E_{\sigma}G_{il}^2
    =\sum_{S\ \mathrm{discarded}} c_{|S|}^4
    \le O(n^{-7})\sum_S\widehat h(S)^2=O(n^{-7}).                  \tag{11}
\]
The expected squared off-diagonal Frobenius norm is $O(n^{-3/2})$. With high probability $\|G\|_{\rm op}\le2$, simultaneously for every subsequent choice of $w$. Markov on $(W-P)^2$ now gives, for every real $\theta$ and $\Delta>0$,
\[
 \Pr[[W\ge\theta]\ne[P\ge\theta]]
 \le\Pr[|W-\theta|\le\Delta]+2\|w\|_2^2/\Delta^2.                  \tag{12}
\]
A small positive constant shift at zero makes any weak decision score strict without changing its signs on the finite domain. This gives approximate sign-rank $O(n^2)=o(M)$ when the right side vanishes. The discarded variance may still be of order $M$ for unit weights. Even the Gram bound is checkable for a supplied bank. Compute full pair moments by the binomial laws on agreeing and differing coordinates and subtract the retained dot products. Check the off-diagonal sum of squares against one. This test alone does not certify the band.

### A rank-two decision on full support

Take $w_i^0=1+\sum_j\sigma_{ij}$, all nonzero odd integers. With $c_0=(1+p_0)/2$, the expectation over the bank of $W^0(x)$ is $M(c_0+c_1\sum_jx_j)$ by (9). Independence gives
\[
 \mathbf E_{\sigma,x}|W^0-M(c_0+c_1\textstyle\sum x_j)|^2
 \le M(n+1).                                                       \tag{13}
\]
Take bias $Mc_0$. By Markov, with high probability the conditional second moment over inputs in (13) is at most $n^{1/4}M(n+1)$. Also with high probability $\sum_i |w_i^0|=O(M\sqrt n)$ by Chebyshev on the independent absolute weights. It is also $\Omega(M\sqrt n)$ by the central binomial law and concentration. Put $\Delta=M n^{-1/8}$. The deviation exceeds $\Delta$ on $O(n^{-5/4})$ of the inputs. The linear signal has magnitude at most $4\Delta$ on $O(n^{-1/8})$ by the largest atom since $c_1=\Theta(n^{-1/2})$. Retain **any** perturbation with $\sum_i|w_i-w_i^0|+|\theta-Mc_0|\le\Delta$. Outside the two exceptions the output agrees with $[\sum x_j\ge0]$, of sign-rank at most two, and its absolute gap exceeds $\Delta$. This allows independent rational perturbations of each coefficient, retaining magnitude at least one by moving outward. The normalized gap there is $\Omega(n^{-5/8})$. Thus $b_T\asymp n^{3/4}$ at $\delta=1/20$ gives the certified pair result of Loop 2, even for unrelated choices. Intersect these events with 54W's high-probability event. The very same full-support scores then incur its raw rank and mean-square obstruction.

### A hostile change of quantifiers

Sign-rank means minimum real rank of a strictly sign-matching matrix. We use [Chattopadhyay–Mande, Theorem 1.1 and definition on p. 821](https://ir.cwi.nl/pub/31975/31975.pdf#page=2). For $\ell=2^{3k}$ paired blocks of width $m=2^k+3k$, output $-1$ if the largest equal block index is odd, $+1$ otherwise. With the two block lists on opposite sides the sign-rank is $2^{\Omega((\ell m)^{1/4})}$. The following simultaneous placement is useful when the split can be chosen **after** seeing the function.

Fix $0<\eta<1/2$. A layout has $2\ell$ ordered slots, each with two disjoint tests of opposite output signs. Each test compares two $B$-bit strings for equality by pairing their bits. All positions in a layout are disjoint. Use $B=\lceil 16m/\eta^2\rceil$ and the largest $k$ with $8\ell B\le\eta n/8$, so $\ell m=\Theta_\eta(n)$. Reserve constant selector bits outside the layouts. For any disjoint sets of at least $\eta n$ coordinates each, expose a uniform random layout by consecutive draws without replacement. At every pair the conditional probability of a crossing is at least $\eta^2/4$ eventually. The probability of fewer than $m$ crossings in a test is $\exp(-\Omega(m))$ even given the past, by domination by independent Bernoulli trials using fresh uniforms. A slot is bad if either test fails. Thus
\[
 \Pr[\text{at least }\ell\text{ bad slots}]
 \le \binom{2\ell}{\ell}(2e^{-\Omega(m)})^\ell
 =e^{-\Omega_\eta(n)} .                                           \tag{14}
\]
A sufficiently large constant power-of-two menu of independent layouts beats the $3^n$ choices of sets by a union bound. Fix a good menu. This is existential.

Select one layout by address, take the sign of the last successful test in its ordered list (default positive), and negate by a fresh bit. On any full balanced split fix the address and negating bit. In $\ell$ good slots in order choose the test of the required sign. Keep $m$ crossing pairs per chosen test, fixing all other pairs there equal and disabling every unused test by one unequal pair. Orient crossings by swapping endpoints as necessary. The restricted matrix is exactly the cited matrix. The argument also gives a hard submatrix on any two disjoint linear-sized sets with **existential** pins elsewhere.

For the depth-two realization with integer difference $d$ of the two binary strings, equality is $[d\ge0]-[d\ge1]$. Condition each comparison on the selected address and negating bit by subtracting $2^{B}+1$ per mismatched literal. Use coefficients of magnitude $2^j$ for test $j$ starting at one, with its output sign, and default $+1$. Negate signs and default for the opposite branch, using the negating bit as one LTF. The last present power dominates. This takes $O_\eta(n^{3/4})$ bottom LTFs. The sign is balanced by negation. Ignoring all tests errs on at most $4\ell\,2^{-B}$ of inputs, exponentially small in $n^{1/4}$. Even a piecewise strict sign score on a partition into $R$ rectangles with rank $\le r$ per piece requires $Rr\ge2^{\Omega_\eta(n^{1/4})}$ by zero extension and summation. This bound neither applies to arbitrary nonrectangular messages nor reaches the inner dimension allowed by an exponential-time matrix product.

## Loop 4 · Remove the top margin by checking low moments

Here the inputs $Y_i$ to the top are signs computed by Loop 1 programs, possibly after rounding. Recode a bit by $2f_i-1$ and adjust weights and cuts exactly. The independent-sign inspiration is [Diakonikolas et al., bounded independence for halfspaces](https://www.cs.columbia.edu/~rocco/Public/focs09-cr3.pdf). We give the construction because two separately certified marginals must also support mixed expectations under their **actual coupling**.

Let $T=\lceil n^{1/8}\rceil$, $j=\lceil\log(2T)\rceil$, $K=2^{20}Tj$, $d=K^2$, $R=128K$. The following sufficient condition is on the rounded signs **within each bank**:
\[
 \left|\mathbf E\prod_{i\in I}Y_i\right|\le2^{-n^{1/2}}
 \quad(0<|I|\le 2d+2L),\qquad L=100T^2 j .                         \tag{15}
\]
One may use $2^{-\lceil\sqrt n\rceil}$ for testing. The actual admission test is (2) with $\xi=T^{-1/2}$, so (15) is optional. No assumption on two banks together appears here. We show all top weights pass eventually under (15).

### Peel a head

Sort by decreasing absolute weight, dropping zeros. Take the first suffix with largest absolute weight at most $\sigma/T$, where $\sigma$ is that suffix's Euclidean norm. Stop after removing $L$ terms even if still irregular. Treat an empty tail by exact evaluation on the head. Let $p$ be the number removed. For each assignment to the head use its multilinear indicator $\prod_{i\le p}(1\pm Y_i)/2$. Choose a dyadic $s$ with $\sigma\le s<2\sigma$ by squared comparisons and put $z=\sum_{i>p} w_iY_i/s$. Write $c$ for the remaining cutoff divided by $s$ conditional on this head. We need $[z\ge c]$.

For **independent** fair signs,
\[
                  \Pr[|z-c|\le 1/T]=O(1/T)                         \tag{16}
\]
averaged over the heads. Here are both cases.

* In a regular suffix group the normalized squared coefficients greedily until each group first reaches $9/T^2$, discarding the last incomplete group. Each complete group has mass $\le10/T^2$, and the total exceeds $1/4$, so there are $\Omega(T^2)$ groups. A group sum of variance $v$ has fourth moment $3v^2-2\sum a_i^4\le3v^2$ by expansion. Cauchy–Schwarz gives probability at least $1/12$ of squared magnitude $\ge v/2$. By independence and Chebyshev all but $O(1/T^2)$ of the time $\Omega(T^2)$ groups have magnitude $>1/T$. Conditional on group magnitudes the nonzero signs are independent fair bits. Fix the other contributions. The successful subsets in an interval of length $2/T$ are an antichain since one inclusion changes the sum by more than that length. A uniform permutation chain meets an antichain at most once, so its mass is at most the central binomial probability, $O(1/T)$.
* If stopped irregularly, each removed weight is greater in magnitude than its then remaining norm divided by $T$. Each removal contracts squared norm by a factor $<1-1/T^2$. For the first $T^2$ removals the norm before removal is at least $\sigma\exp((L-T^2)/(2T^2))>4\sigma$. Thus these head weights divided by $s$ exceed $2/T$ in magnitude. Condition on everything else and use the same antichain bound. This second argument averages over the head, which is why (16) is stated jointly.

### Rational majorant for both tails

Take $r=32j$, $b$ the smallest odd integer $\ge16RT$, and use (4). The degree is $\le d$ since $2r(b-1)+1\le64j(16\cdot128KT+1)+1\le K^2$. Also $b4^{-r}\le T^{-4}=\rho$ eventually. For $|c|\le R$ set
\[
 H_v=H((z-c+v)/(4R)),\quad
 Q=H_0,\quad D_0=H_{1/T}-H_{-1/T}+\rho,\quad
 D=D_0+ 2(8z/R)^d .                                                 \tag{17}
\]
For $|c|>R$ take $Q=[c<0]$, $D_0=0$ with the same penalty. On $|z|\le R$ the arguments are in $[-1,1]$ and the two shifted values straddle the true answer to within $\rho$, proving (2)'s pointwise inequality. For the second moment use (16) with radius $2/T$ in place of $1/T$. The regular-group proof still works since $3/\sqrt2>2$, and the irregular proof has the stronger exponential factor displayed above. Outside this wider band $D_0\le3\rho$ on the interval, inside it $D_0\le1+\rho$.

For $|z|>R$, a degree-$d$ polynomial bounded by one on $[-R,R]$ has magnitude at most $(2e|z|/R)^d$ by Lagrange interpolation at $d+1$ equally spaced nodes. Indeed the absolute basis sum is at most $(d|z|/R)^d 2^d/d!$. Thus $Q$ is covered by the penalty including the possible unit target, since $D_0\ge0$ by global monotonicity. Also $D\le6(8|z|/R)^d$ outside. For independent signs, expanding the even moment and covering every nonzero tuple by pairings gives
\[
     \mathbf E(8z/R)^{2d}\le(128d/R^2)^d=128^{-d}.                  \tag{18}
\]
The squared majorant therefore has expectation $O(1/T)$ by (16)–(18). Multiply $Q,D$ by the head indicators and sum over heads before forming pair products. Head indicators are disjoint on sign inputs.

**Why nearly independent signs suffice.** After reducing $Y_i^2=1$, (15) changes the independent expectation of $D^2$ by at most $2^{-\sqrt n}$ times its coefficient $\ell_1$ norm. That norm is $2^{o(\sqrt n)}$. Indeed each $H_v$ as a polynomial in $z/R$ is bounded by one on the interval $[-1,1]$. The same interpolation proof with numerator coefficient norm $\le2^d$ gives coefficient sum $\le(2e)^d$. Substitution costs at most $(1+\sqrt S)^d$ since $\sum |w_i|/s\le\sqrt S$ on the tail. The penalty contributes at most $2(8\sqrt S)^d$ and summing indicators costs at most $2^L$ before squaring. The log bound is $O(L+d\log(2S))=n^{1/4+o(1)}$. Degree is at most $2L+2d$. This proves admission regardless of the cutoff, including ties and very long weights. The true test computes $\mathbf E D^2$ directly by Loop 1 even where (15) fails. Its time and the time for two such queries are $2^{n^{1/4+o(1)}}$. This route pays for second moments of a signed surrogate instead of accuracy on exponentially many separate threshold comparisons.

A single duplicated bit already violates (15) on its pair. Even exact pairwise independence alone permits $(u,v,uv)$ on independent signs. Its all-positive probability is $1/4$ versus $1/8$ independently. Passing (15) on each of two banks still permits the two outputs to coincide. The mixed product in (3) is indispensable.

## Loop 5 · A dense mod-six bank that moves everywhere

Use zero-one coordinates. Fix any $a_{ij}\in\{1,2\}$, say all one, and nonconstant $g_i:\mathbb Z/3\to\{-1,1\}$. Choose binary masks $b_i$. Put
\[
  Y_i(x)=(-1)^{b_i\cdot x}g_i(a_i\cdot x\bmod3)
        =G_i\!\left(\sum_j c_{ij} x_j\bmod6\right),                 \tag{19}
\]
where $c_{ij}\equiv a_{ij}\pmod3$, $c_{ij}\equiv b_{ij}\pmod2$ and $G_i(v)=(-1)^v g_i(v\bmod3)$. This uses both factors of six. Each gate has an exact six-state program. Require that every nonempty XOR of at most $2d+2L$ masks has weight at least $n/4$. Verify by enumeration in the same power budget. For a product on $k$ such masks expand the ternary functions in the three characters, each coefficient of magnitude at most one. At a coordinate with odd combined parity the factor averaged over the bit has magnitude $|1-\omega^t|/2\le\sqrt3/2$ for $\omega^3=1$ primitive. Other factors have magnitude at most one. Thus
\[
             \left|\mathbf E\prod_{i\in I}Y_i\right|
             \le 3^k(\sqrt3/2)^{n/4}\le 2^{-\sqrt n}               \tag{20}
\]
eventually. Complex numbers enter only this proof. No random seed is used in pair estimation.

Take $M=\lfloor n^{29/10}\rfloor$ independent random masks. One may take $a_{ij}=1$ throughout. For the stronger example instead take $M$ distinct triples of coordinates, setting $a_{ij}=2$ on the $i$th triple and one elsewhere. The required XOR property holds with high probability by the binomial tail and at most $(M+1)^{2d+2L}=2^{o(n)}$ tests. All mask weights are in $[n/4,3n/4]$ with high probability. For fixed $x\ne x'$ each sign changes with independent probability $1/2$ across rows since $b_i\cdot(x+x')$ is fair, even given the predetermined trit functions. A lower tail $\exp(-\Omega(M))$ beats all $4^n$ ordered pairs at the $3M/8$ cutoff. Distinct masks give distinct functions for a common $g$ and common trit form. For varying $g$ or slopes the pair moment bound also rules out duplicates. These are existence statements. The minimum movement is unnecessary for certification. It defeats any attempt to retain many rows by an adaptive low-change anchor.

**High degree and changes.** Write $I$ for the sum of single-coordinate disagreement probabilities, and $J_2$ for $n$ times the mean two-coordinate disagreement. The sum of $m$ independent uniform bits with nonzero trit coefficients is within $2\cdot 2^{-m}/3$ per atom of uniform by the two nontrivial Fourier terms. Flipping one bit shifts the trit by a nonzero amount. A nonconstant binary trit pattern changes on two of the three residues, and a parity toggle complements that comparison. Thus $I=\Theta(n)$. For two coordinates with opposite mask bits the parity always toggles. The trit shift can be zero, in which case disagreement is certain, or nonzero, giving at least $1/3-o(1)$. Under the two-sided mask-weight bound a constant fraction of pairs have opposite mask bits, so $J_2=\Theta(n)$.

Over $\mathbb F_2$ encode signs as bits. On trit functions the difference $\Delta_a f(t)=f(t+a)+f(t)$ for $a=1,2$ kills constants and takes nonconstant functions to nonconstant ones. A constant one derivative is impossible by summing around the odd cycle. Differentiate (19) as a **bit** on any $n-2\ge2$ coordinates. The parity part vanishes. The other two free coordinates attain all trits and hence the derivative is nonzero somewhere. The binary degree is at least $n-2$. In particular no shifted quadratic representation gives even one of these functions at large $n$.

For two different triples, reserve two positions where the slopes agree and two where they differ. Apply the bit difference in all other $n-4$ positions to the XOR of the two outputs. Each surviving trit function is nonconstant. On the four free bits the two agreeing columns span the entire diagonal line of $\mathbb F_3^2$ by their subset sums, and the two disagreeing columns span the antidiagonal the same way. This holds even for opposite multiples, since the subset sums then include $0,1,-1$ in line coordinates. The joint pair attains all nine values. The XOR derivative is therefore nonconstant. This proves degree at least $n-4$ for every pairwise XOR, ruling out even a common arbitrary Boolean phase times separate quadratic phases in sign notation. Indeed the common phase would disappear from every pairwise product. The trit functions still have small individual programs.

### Two strict separations for the given representation

Put $k=\lfloor n^{1/4}\rfloor$. By expanding each sign-pattern indicator $\prod_{i\in I}((1+y_iY_i)/2)$, on any $k$ gates (15) gives
\[
        |\Pr[Y_I=y]-2^{-k}|\le 2^{-\sqrt n}<2^{-k}.               \tag{20a}
\]
All patterns occur. A bundle with one fixed address function of $o(k)$ bits cannot supply arbitrary weighted subtotals of these gates. Even **one** subtotal with positional powers of two requires $2^k$ distinct values. Thus a partition of this bank into tables of at most $S^{O(1)}$ entries each requires $M/n^{o(1)}$ tables, well past $n^2$. This concerns whole subtotals returned by a lookup as in 54W, Loop 2. It says nothing about arbitrary recodings of the final comparison.

Now use the unweighted majority $[\sum_iY_i\ge0]$ on these exact signs. The normalized Boolean-bit score of Loop 2 is $s=(\sum_iY_i)/(2M)$. By (15),
\[
            \mathbf E s^2\le (M^{-1}+2^{-\sqrt n})/4.               \tag{20b}
\]
Uniformly for $b\le n$, $|s|\le 2/b$ except on $O(n^2/M)+o(1)$ of inputs. Even feeding exact middle bits to (6), the arguments straddle $[-3/b,3/b]$ there. The proof of (5) at $3/b$ gives tail $b(2/3)^{2r}=o(1)$ for Loop 2's $r$. Hence the direct test returns width at least $1-o(1)$ in mean for every allowed $b$. Larger child intervals cannot help. Loop 4 admits all these majorities. They are asymptotically balanced. Indeed the expectation of $Q$ in (17) changes by $o(1)$ from independent signs by the same coefficient bound as for $D^2$, both approximation errors vanish, and independent majority has imbalance at most the central atom. These separations concern the given circuit and these two tests.

### Literal threshold circuits

For either slope construction the minimal positive residues belong to $\{1,2,4,5\}$ with at least $n/4-3$ ones. Keep 16 units. For $h=\lceil\log^2 n\rceil$ choose four other coordinates at each scale $3\le j<h$, giving each its prescribed residue in $[2^j,2^j+5]$. Give all remaining coordinates weights in $[2^h,2^h+5]$ of their prescribed residues. After deleting any one coordinate the rest attain every level through their sum. Fifteen units cover the first scale, and before each later scale at least three preceding weights and the units cover the next weight minus one. Overlapping intervals prove the claim inductively.

Let $S_i$ be this integer sum with maximum $B_i$. Set $F_i(t)=[G_i(t\bmod6)=1]$. The middle bit is
\[
 \left[F_i(0)+\sum_{s=1}^{B_i}(F_i(s)-F_i(s-1))[S_i\ge s]\ge1\right]. \tag{21}
\]
Keep just the nonzero jumps. Their count is $\Theta(n2^h)$ by periodicity. Every cutoff depends on every variable by attaining $\max(0,s-w)$ on the others for weight $w$. Each retained jump is relevant by deleting it at level $s$. All thresholds are distinct. One may equivalently allow **arbitrary signed middle coefficients** on any supplied ordered chain with any bias, checking its prefix classifications at every level for (19). Check box length against the description budget before iteration, coefficients modulo six, and the entire classified table including zero. This freedom preserves the classified word. It does not allow arbitrary independent changes that destroy it.

### A second class with unrestricted inner votes

Split input into controls $z$ and data $x$ of comparable linear sizes. Use any masks on $z$ with no short XOR zero through $2d+2L$. For each $i$ use a private partition of $x$ into consecutive windows of length $\le\log^2 n$. Within windows allow arbitrary LTFs with arbitrary weights in the middle sum $V_i(x)=\sum_j v_{ij}h_{ij}(x)-\theta_i$. The number can be quasipolynomial. Its weak comparison is a weighted program of Loop 1 by emitting a subtotal at each window end. Use
\[
              Y_i=(-1)^{b_i\cdot z}\big(2[V_i\ge0]-1\big).          \tag{22}
\]
Round only the data vote and preserve the parity exactly. Then (15) holds with zero on the right by conditioning on all data, **including after rounding**. Even all the data votes may coincide. Both the $v_{ij}$ and the top weights are unrestricted. For independent random masks one has linear $I,J_2$ from controls alone and the short XOR property with high probability.

For the literal depth-three implementation clear denominators and use $2V_i+1$ so ties negate correctly. Let $P=\sum_l(2+b_{il})z_l$. For each data LTF $[A(x)\ge0]$ and attainable integer level $t$ of $P$, the two bottom LTFs
\[
         [C(P-t)+A(x)\ge0]-[P\ge t+1]=[P=t][A(x)\ge0]              \tag{23}
\]
work for $C>\max|A|$, obtainable by absolute coefficient sums. Level indicators use $[P\ge t]-[P\ge t+1]$. Sum these contributions with coefficients from $(-1)^t(2V_i+1)$ and apply one middle weak threshold at zero. Every data term's first comparison reads all controls. There are $O(n)$ copies per term, with tied signs and scales across copies. Checking the displayed expansion suffices. Formula (22) requires the window structure on the data and the special control wiring. In contrast, Loop 2 allows wholly unrelated dense global bottom LTFs under the band test. Neither argument implies the other for all representations.

## Loop 6 · Transfer without advice or a closure assumption

For $m=\lfloor n/2\rfloor$, group the first $m$ inputs against the next $m$, ignoring an odd leftover on the target side. The language returns the binary inner product of these two strings. Use the natural program order throughout. A product program of width $W$ has real matrix rank at most $W$ across that split including the leftover on the right. Sum the products of its prefix state indicators and the continuation from each state. Hence the approximant $2Q-1$ of every admitted circuit has rank $r\le2^{n^{1-\delta+o(1)}}$ by the expansion bounds and $L^2$ norm at most $1+2\sqrt\xi$. If using arbitrary fixed coordinate orders separately at different gates, this inference and the synchronous product in Loop 1 could both fail.

Write $H_{xy}=(-1)^{x\cdot y}$, duplicating columns for a leftover bit. Its rows are orthogonal and the operator norm is the square root of the column count. For any real matrix $A$ of rank $r$ on this space,
\[
 |\mathbf E HA|\le \sqrt{r/2^m}\,(\mathbf E A^2)^{1/2} .           \tag{24}
\]
Expand in singular vectors and apply Cauchy–Schwarz to its singular values. The desired target sign for zero-one output is $-H$. Replacing the true sign first by its rounded version and then by $2Q-1$ costs at most $2n^{-8}+2\sqrt\xi$ in absolute correlation. Thus the agreement advantage above $1/2$ is at most
\[
    n^{-8}+\sqrt\xi+\tfrac12(1+2\sqrt\xi)\sqrt{r/2^m}=o(1).         \tag{25}
\]
This is uniform over the union for fixed parameters. The language is computable in linear time and uses no advice. Even the exact-sign hard example of Loop 3 illustrates why this proof uses bounded **mean-square** approximants. Rank of an arbitrarily rescaled exact sign witness alone would not give (25).

**External interface audit.** The proof above needs no PCP, hierarchy, or fast rectangular product. For comparison with the previous transfer, the following are the precise interfaces checked.

* [Williams, Natural Proofs Versus Derandomization, proof of Corollary 4.2](https://people.csail.mit.edu/rrw/natural-journal.pdf#page=18) invokes Žák for a unary separation between nondeterministic times $2^u$ and $2^u/u^{10}$. [Williams, Non-Uniform ACC Circuit Lower Bounds, Corollary 4.4](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf#page=16) gives integer zero-one rectangular multiplication at inner dimension $N^{0.1}$ with $O(N^2\operatorname{polylog}N)$ time. Neither states a lower bound for a margin class.
* [Murray–Williams, p. 16, including footnote 4](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf#page=16) presents the Ben-Sasson–Viola oracle verifier with seed and address length $\log T+O(\log\log T)$, polynomial construction in $u,\log T$, perfect **unsatisfiability** on a suitable YES oracle and acceptance density at least $1-1/u$ on NO for every oracle. The previous transfer reverses this polarity.
* [Chen–Williams, Lemma 24 and Appendix A](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf#page=15) supplies the three-query OR test for circuit evaluation at fixed proximity, logarithmic coins, perfect completeness with polynomial-time honest proof, and constant soundness gap on far words. It needs a distance guarantee. A raw rejecting seed need not be far. The three-query to two-query gadget in their Lemma 47 has maximum seven satisfied for a true clause and six for a false one. Pair estimates must reuse each proof name consistently.

Those interfaces do not make the **computed** certificate hereditary under pins. In particular a mask could disappear when all its coordinates are fixed. The direct transfer avoids that assumption entirely. It gives an advice-free $\mathrm E^{\mathrm{NP}}$ consequence for these classes only. The target itself is easy in unrestricted threshold circuits.

## Round 56

The random-bank error term in (12) stops paying at margins $\Delta\asymp\|w\|_2$. A unit-weight bank has $\|w\|_2/\|w\|_1=M^{-1/2}$, below the normalized resolution of the interval method. The trit example escapes by controlling products of many different signs. For arbitrary zero-cut rows even pairs have a common tie contribution and higher moments are dependent. A precise next question is whether a certificate of the form (2) can tolerate those dependencies **at the standard-deviation scale**, or whether some thresholded majority bank remains far in uniform mean square from every bounded-$L^2$ subexponential-rank approximation on a fixed split. Neither the raw obstruction nor the exact-sign obstruction resolves this.

## Reproduction and limits

Run in this directory with Python 3.11 or newer.

~~~sh
taskset -c 3 python3 probe_seam55w.py
taskset -c 3 python3 -O probe_seam55w.py
~~~

Both runs here used Python 3.14.10, exited zero, and produced empty stderr. Stdout compared byte for byte. Each was **268 bytes** with SHA-256

~~~text
431f80db164caa5f71ed1b57aa8436825561961e96308020ae3ba648dd9265e7
~~~

The [probe](probe_seam55w.py) was **40,251 bytes** with SHA-256

~~~text
f3f3f9046287fd5d797935eec73cef6739b5fa8d1424fa9ec42c8736487525c0
~~~

* The probe checks prefix laws and worst tail displacement of a signed two-state program, exact integrated kernels against the binomial expansion, signed corners and nested intervals, sampling moments and pivotal counts. The nine-bit program loses at most 13 of 512 decisions over the tested cuts.
* On twelve bits it checks all Walsh entries, the discarded Gram calculation, projection, band inequalities, linear signal and four-corner identities. The 291 disagreements sum over four cutoffs. The layout test includes 768 placements and input pairs after restriction, plus the signed selector calculation. These sizes do not instantiate the asymptotic sign-rank theorem.
* The head, even moments, antichain, interpolation, coefficient, tail and power checks use exact small parameters. The scaled kernel instances illustrate the inequalities without instantiating the large asymptotic admission budget. A pair of three-sign banks on eight bits checks the product-state distribution and its mixed polynomial moments against direct enumeration, including all 16 predicates on four parity cells.
* The common-trit example uses 24 masks on twelve bits. It checks all 8,386,560 unordered pairs with minimum movement **5 of 24**, the degree witnesses, one- and two-flip counts, and one- and two-mask character sums in integer coordinates of the third roots of unity. All triples realize all patterns, while a four-mask example misses half. This finite bank does **not** meet the asymptotic $3/8$ movement guarantee or the full moment hypothesis. A separate varied-slope test verifies all 276 pairwise degree witnesses by both face sums and multilinear coefficients. A 24-variable chain has 44 required jumps. The controlled example checks all 256 inputs for each of three votes and detects 56 wrong answers when the tie shift is dropped.
* The two modes each passed 292,035 comparisons and rejected 59 distinct named faults. A fixed digest covers the ordered comparison values and negative controls. In a separate in-memory check 18 individual source mutations in each compilation mode failed at the intended comparison, before the final digest. These included sign, truncation, mask, endpoint, degree, threshold, moment, rank and exponent changes. The probe does not establish asymptotic concentration, complexity, the external theorems or immunity to arbitrary source changes.
