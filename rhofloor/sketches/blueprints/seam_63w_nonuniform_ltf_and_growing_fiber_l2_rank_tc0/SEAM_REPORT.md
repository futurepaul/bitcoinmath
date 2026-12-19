# Seam 63W · Nonuniform threshold banks and growing Fourier fibers

Stage 1. [Exact probe](probe_seam63w.py). The inputs are independent uniform signs, except that binary indices and binary linear maps use bits. All logs are binary. Matrix singular values for a truth table use division by the square root of the number of entries. Thus squared Frobenius error is mean squared error. Constants in asymptotic bounds can depend on fixed class parameters.

**Results.** Loops 1–3 give deterministic quasipolynomial pair CAPP at inverse-polylogarithmic error with no common magnitude partition. A polynomial-time sufficient test uses separation from simultaneous lattice resonances. It can be met with independently prescribed flat magnitude profiles up to vanishing perturbations. There are two extensions for noncentral rows, including arbitrary weights on a family of rare events that can read the very same bits as the dense rows. Loop 4 realizes growing signed Walsh blocks *inside* a full-support depth-two circuit. At its natural split the spectral improvement over absolute row sums is superpolynomial. Loop 5 gives a matching exponent ceiling for a larger family of product constructions. Loop 6 reaches windows of size $c\sqrt n\log n$ for $2\lfloor n^{1/4}\rfloor$ factors with a small absolute $c>0$, and transfers both algorithms to one uniform hard bit.

The inputs to algorithms are rational with polynomial or quasipolynomial total bit length. Comparison ties are weak unless stated. Real top weights are allowed in the mathematical results. On a finite list of Boolean features the induced dichotomy has an integer realization of polynomial bit length in the feature count. Move the threshold into the gap, impose unit signed margins, split variables into positive and negative parts and clear determinants of a basic solution. The integer realization preserves the function. Numerical promises may change. Any additional numerical tests apply to the actual supplied representation.

## Loop 1 · Can individual coordinates replace the common blocks?

### The model and a polynomial test

Fix an integer $A\ge1$. Use $M\le n^A$ rows $h_i=[z_i\cdot x\ge u_i]$, with $t_i=u_i/\|z_i\|_2$. Put
\[
 \begin{gathered}
 r=1024(A+1),\quad p=2^r,\quad H=10r,\quad
 T=\lfloor\lfloor\log n\rfloor^{1/256}\rfloor,\quad U=10^5(r+20)^2,\\
 1/2\le\|z_i\|_2\le1,\quad \|z_i\|_\infty\le n^{-1/4},\qquad
 |\langle z_i,z_j\rangle|\le n^{-1/8}\quad(i\ne j).
 \end{gathered} \tag{1}
\]
Row rescaling is permitted. Test, on each distinct row pair and on each single row (omit the second argument),
\[
 \sum_l {\rm dist}(v z_{il}+w z_{jl},\mathbb Z)^2\ \ge n^{1/32}
 \quad\left(\tfrac12 n^{1/32}\le\max(|v|,|w|)\le 2n^H,\
                         v,w\in n^{-3}\mathbb Z\right).
 \tag{2}
\]
This is a polynomial number of rational tests for fixed $A$. Powers clear the fractional exponents. The left side is $O(\sqrt n)$-Lipschitz by (1). On the continuous box with radii $n^{1/32}$ to $n^H$, the bound therefore holds with a factor $1/2$, even after deleting any polylogarithmic number of coordinates. The same is true after rounding entries to mesh $n^{-2H}$ since the total perturbation there is $O(n^{1-H})$. In (1) allow fixed constant slack after these operations. Dimensions in the estimates still refer to the original $n$.

For every passing bank and all real top coefficients consider
\[
       f=\left[P_*(x)+\sum_i w_i h_i(x)+\sum_j b_j R_j(x)\ge0\right],
               \qquad \deg P_*<r.                                   \tag{3}
\]
The polynomial includes the top cut and can depend on constantly many character values. Take $R_j$ absent until Loop 3. All but at most $T^U$ designated dense rows have $t_i^2\le 3\lfloor\log T\rfloor$. Designated rows have arbitrary cuts. Loop 2 gives a further suffix test allowing many more noncentral rows. Pair CAPP means any Boolean predicate of two such bits and constantly many characters on the same input. The two bank tests are separate. Error is $O(T^{-1/p})$, in deterministic quasipolynomial bit time. There exists one real approximant of squared error $O(T^{-1/p})$ and quasipolynomial rank on every split. These results include the rare extension below.

**Nonvacuity with prescribed magnitudes.** Start with any nonnegative profiles of norm in $[3/5,4/5]$ and maximum $\le n^{-1/4}/2$. Add an independent jitter uniform on the $n^{2H+4}$ equally spaced points of $[0,\epsilon]$ including endpoints, with $\epsilon$ dyadic in $[n^{-1/2-1/128}/2,n^{-1/2-1/128}]$. Give every entry an independent fair sign. For a frequency of maximum size $V$, condition on the other entry and the signs at a coordinate. The mean squared distance is at least $c\min(1,V^2\epsilon^2)$, by integrating over an interval of length $V\epsilon$ (on a short interval at least half the points have distance at least one quarter of the length, and on long intervals integrate over complete periods). The mesh error is $O(V\epsilon/n^{2H+4})$ by Lipschitz continuity. Thus the sum has mean $\mu\gtrsim n^{3/64}$ throughout (2). For independent summands in $[0,1]$ the centered $2d$-th moment is $O_d(\mu^d)$ when $\mu\ge1$, by grouping equal indices, each appearing at least twice. For each inner product its $2d$-th moment is $O_d(n^{-d/2})$ by the sign moment bound conditional on magnitudes. For each distance sum $X$ charge $(2(X-\mu)/\mu)^{2d}$, and for each pair charge $n^{d/4}\langle z_i,z_j\rangle^{2d}$. Sum these charges. For $d=1000(H+A+1)$ the expected sum is $o(1)$, and failure costs at least one. Enumerate constant-degree products of summands, averaging each coordinate's discrete choices exactly. Successive conditional minimization over entries is polynomial bit time. This makes the choice before the cuts and top weights. It does not guarantee an arbitrarily prescribed unperturbed lattice profile.

### Removing high correlations of the actual discontinuous rows

Use probability-normalized Walsh coefficients. Let $L$ denote the projection to degrees $<r$ and $B=I-L$ here. Write $E_j(z)=\sum_{|S|=j}z_S\chi_S$, $z_S=\prod_{l\in S}z_l$. For $D=4T^{60}+1$ and $i\ne j$ we claim
\[
 \begin{split}
 |\langle Bh_i,Bh_j\rangle|&\le n^{-r/40},\\
 |\langle h_i,E_d(z_j)\rangle|+
 |\langle E_d(z_i),E_d(z_j)\rangle|&\le n^{-r/40}\qquad(r\le d\le D).
 \end{split}                                                        \tag{4}
\]
These estimates also hold after the polylogarithmic deletions above, uniformly over cuts.

Use the Fourier convention $e(v)=\exp(\mathrm i\pi v)$ and the bilinear extension of the real inner product. At frequencies in the continuous outer region of (2), the joint characteristic function is a product of cosines bounded by $\exp(-c n^{1/32})$, since $|\cos\pi a|\le\exp(-2\,{\rm dist}(a,\mathbb Z)^2)$. The same bound with changed $c$ holds for a single large frequency with up to $D$ sine factors replacing cosines. Thus the high-frequency contribution after subtracting the low degrees is negligible too. Each low term is a product of two single-row transforms with at most $r$ sine factors each, and at least one frequency is large. In the mixed test with $E_d$ allow $n^D$ terms.

Here is the passage to indicators. For $\eta=n^{-H/2}$ the probability of any interval of radius $s\in[\eta,1]$ is $O(s)$. Majorize by a constant times a Gaussian bump of width $s$ and use Fourier inversion. Below $n^{1/32}$ the single-row product is bounded by $\exp(-c v^2)$ by (1). Above it use (2), and beyond $n^H$ the Gaussian transform alone suffices. Truncate half-lines outside $[-3n,3n]$ first and convolve their indicators with a normal of deviation $\eta$. Empty or constant cases can be handled directly. The $L^2$ change is $O((\eta\log n)^{1/2})$ by this interval bound and the normal tail, including ties. The transforms have $L^1$ norm $O(\log n)$ by integrating $C\min(n,1/|v|)\exp(-c\eta^2 v^2)$, with negligible tails above $n^H$. The tests $E_d$ have norm at most $2^d/\sqrt{d!}$ with slack. These losses fit (4).

For the inner box the high part of the joint transform is the product of the two single cosine products times the sum of the degree-$\ge r$ coefficients of
\[
 \prod_l(1+X b_l),\qquad
 b_l=-\tan(\pi v z_{il})\tan(\pi w z_{jl}).                          \tag{5}
\]
Indeed each Walsh coefficient inserts an imaginary sine in the selected slots. For the single mixed test take $b_l=\mathrm i\tan(\pi v z_{il})z_{jl}$, extracting degree $d$ only. For two tensors use $b_l=z_{il}z_{jl}$. In every case $\left|\sum b_l\right|=O(n^{-1/16})$, $\sum |b_l|^2=O(n^{-3/8})$. For the first estimate the linearized product uses (1) and the tangent remainder costs $O(n^{4/32-1/2})$ by Cauchy. For the second use the maximum entry bound on one row. On $|X|=n^{1/32}$ the logarithm series gives a bounded product. Cauchy's coefficient bound and geometric summation cost $O(n^{-r/32})$. This proves (4) with slack for both transform integrals.

**Attack.** Flatness and small inner products do not prove (4). On ordinary even-length signed majorities the top parity coefficient has magnitude $\binom n{n/2}/2^{n+1}$. Aligning its sign with the top weights of norm one gives energy $\Theta(M/n)$ even after any fixed low-degree peel. The lattice frequency in (2) detects this obstruction. The complemented levels of [60W](../seam_60w_arbitrary_cutoffs_and_depth2_l2_rank_tc0/SEAM_REPORT.md) remain useful there. The present test drops the block hypothesis while retaining global pair separation and excluding such resonances.

## Loop 2 · Does Gaussian comparison survive the replacement?

Use the scales of 60W, (5), with $r,U,T,D$ as here. In particular
\[
 \tau=T^{-4U},\quad K=T^{10U},\quad h=T^{-5},\quad
 \omega=T^{-100U},\quad \delta_0=T^{-2000U},\quad B_0=T^{4000U}.
                                                                    \tag{6}
\]
The proof below specifies the replacements needed to invoke that report's projected comparison, tree and generator. Growth such as $(CD)^{CD}=n^{o(1)}$ can be charged against an inverse power of $n$, **never** against an inverse power of $T$ alone.

### A diagonal-free surrogate with a bounded fourth moment

Write $X_i=z_i\cdot x$. For $|t_i|\le T$ take the step polynomial $q_i(X_i)$ of 60W (6) with box $R=T^{40}$, odd index $2T^{60}+1$, centered at $u_i$ with argument $(X_i-u_i)/(2R)$. For $|t_i|>T$ take the nearer constant bit. On the box the step is in $[0,1]$, with Lipschitz constant $O(T^{60})$. Outside distance $T^{-18}$ from the cut, the squared error on dyadic shell $j\ge0$ is $O(T^{-4}4^{-j})$ by integrating the squared Chebyshev quotient. The interval bound of Loop 1 and summation give squared error $O(T^{-18})$. The eighth moment off the box is smaller than any fixed inverse power of $T$, by the interpolation bound $(C|X_i|/R)^D$ and $\|X_i\|_a\le C\sqrt a$. The constant case uses the sign exponential tail. For a standard normal $g$ set
\[
 \gamma_{id}=\mathbb E q_i^{(d)}(\|z_i\|_2g),\quad
 Q_i=\sum_{d=r}^D\gamma_{id} E_d(z_i),\qquad
 |\gamma_{id}|\,\|z_i\|_2^d/\sqrt{d!}\le C.                          \tag{7}
\]
The inequality is Hermite orthogonality and Gaussian integration by parts. Coefficients are rational by normal even moments.

For clarity, $\|B q_i(X_i)-Q_i\|_2\le n^{-1/4+o(1)}$. Expand an ordinary power $X_i^a$. The main terms place $d$ singleton slots on distinct coordinates and pair the others on fresh distinct coordinates. Dropping the freshness requirement on the pairs gives precisely the derivative multiplier in (7), with multiplicity $a!/(2^{(a-d)/2}((a-d)/2)!)$ per fixed singleton set. For a given set $S$ of odd indices, factor out $z_{iS}$. An extra pair on $S$ costs at most $a\|z_i\|_\infty^2$, and a collision of pairs costs $\sum_l z_{il}^4=O(n^{-1/2})$. These cover also all exceptional partitions of the actual power, by splitting even remainders into pairs. Summing absolute contributions for each $S$ costs at most $(CD)^{CD} n^{-1/2}|z_{iS}|$, including coefficients of $q_i$ by the recurrence. Sum squares using $\sum_{|S|=d}z_{iS}^2\le\|z_i\|^{2d}/d!$. This proves the claim, also in fourth norm with the factor $3^{D/2}$. The proof includes the small degrees if included on both sides.

Remove designated heads first. Discard zero weights, then remove a maximum absolute weight until the remainder is empty, its maximum is at most $\tau$ times its own Euclidean norm, or $K$ such removals have occurred, in that priority order. Divide the whole score by its remaining weight norm rounded upwards to a power of two (one for empty), hence $1/2<\|a\|_2\le1$ for the nonempty scaled suffix. Write $P$ for the scaled shift plus $\sum a_i Lh_i$, $J$ for head jumps, $Z=\sum a_i Q_i$ for a regular suffix and zero otherwise. With $S=P+J+Z$, the scaled original score equals $S+e$ where
\[
 \begin{array}{c|ccc}
       &{\rm regular}&{\rm irregular\ at\ }K&{\rm empty}\\ \hline
 \mathbb E e^2 & O(T^{-18})&O(1)&0\\
 a_0\ {\rm (allowed\ displacement)} & h&T&0 .
 \end{array}                                                       \tag{8}
\]
Indeed (4) controls the off-diagonal terms of the expanded residual Gram even after the $D$ sums and the $n^{o(1)}$ factors of (7). Its absolute row sums off the diagonal are $o(n^{-2})$. The diagonal bound follows from the single-row estimates. The same argument bounds $\|Z\|_2=O(1)$. This reasoning is uniform in the choice of the head.

**Broader cutoff test.** Allow arbitrary cuts on every row if, on a regular stop, the mass $\sum a_i^2$ on rows with $t_i^2\le 3\lfloor\log T\rfloor$ is at least $T^{-1}$, or on an irregular stop at least $\lfloor K/4\rfloor$ of the first $\lfloor K/2\rfloor$ removed nondesignated heads meet that cut test, as applicable. The empty case is free. The all-top result above automatically passes eventually. Polylogarithmically many pins and mesh rounding leave the qualifying cuts within $4\log T$ in squared units, by (1). One may discard any additional rows with summed minority probability $O(T^{-1})$, at that additive cost, regardless of weights.

### The two places where a coarse tensor estimate fails

Use the unit row $\beta_i=z_i/\|z_i\|$. The normalized ordered degree-$d$ tensor $A_d$ of $Z$ is the sum of $a_i c_{id}\beta_i^{\otimes d}$ with repeated indices zeroed, where $c_{id}=\gamma_{id}\|z_i\|^d/\sqrt{d!}$. Its squared Frobenius norm equals the variance of that degree. For $d\ge r$, the larger side of any flattening has length at least $r/2$, so its unmasked tensor powers have Gram within $o(n^{-2})$ of identity by (1). Each nonempty smaller side has pair coherence $O(n^{-1/8})$. For a unit test vector at most $3/\tau$ such smaller-side projections exceed $\sqrt\tau$ in modulus by the Gram bound on any $\lceil2/\tau\rceil$ rows. Thus the unmasked flattening has norm $O(\sqrt\tau)$ for a regular suffix, splitting at that level and using $\|a\|_\infty\le\tau$. Delete internal repeats by coordinate projections. Delete cross repeats by averaging disjoint red and blue restrictions with red probability $s/d$ for smaller side $s$. The reciprocal survival probability is at most $(Cd)^s$. Consequently
\[
 \|\operatorname{flat}_{s,d-s}\|_{\rm op}\le C_r D^{r+1}\sqrt\tau
 \ (1\le s\le\min(r+1,d/2)),\qquad
 \|A_d(v,\cdot)\|_F\le n^{-1/12} .                                   \tag{9}
\]
The second bound is for a coordinate or a disjoint head direction, including a head restricted to one balanced color as below. Before masking use the largest projection of a suffix row on $v$ and the large-side Gram. For a coordinate, masking just deletes columns. For a head, Cauchy on at most $D$ deleted entries per column costs $\sqrt D\|v\|_\infty$ times the unmasked Frobenius norm, which is bounded by the large-side Gram. A random coloring into $r$ colors preserves every row's squared norm and every pair product within $O(n^{-1/8})$ of $1/r$ times its original value on each color, with probability $1-o(1)$ by the independent bounded-sum tail and $\sum z_{il}^2z_{jl}^2=O(n^{-1/2})$. This proves (9) also for each alternating box sum on duplicated colors, up to a fixed factor, by embedding each corner. In the first bound use the smaller side also when the differentiated side is larger.

For the second issue resample one bucket of a random $B_0$-bucket partition with fresh signs, writing $d_b$ for the difference. The needed fourth-moment bound is
\[
                 \sum_b\mathbb E|d_bZ|^4
                       \le C_r T^{300}/B_0+n^{-1/4}.                \tag{10}
\]
For one row use the Lipschitz and tail estimates, subtract the low projection of $q_i$ and use the fourth norm estimate following (7). That projection has bounded norm and coordinate influences $\le n^{-1/2+o(1)}$ by the same pair expansion on degrees below $r$ (sum squared coefficients containing the coordinate). The fourth moment of the linear change summed over buckets is $O(B_0^{-1}+\sum_l z_{il}^4)$. The fixed-degree projection satisfies the analogous estimate by squaring bucket influence sums as in 60W (21). Hence repeated labels of types $4$ and $2+2$ fit (10) by Cauchy and $\sum a_i^2\le1$.

For a tuple with a singleton label, expand four differences using (7). Group slots by common coordinate. Each class has two or four slots by parity and at most one from each factor. Averaging hash labels gives a scalar of modulus at most one per class, independent of the name of that coordinate. Enforce distinctness of classes by partition inclusion-exclusion as in 60W (23). For a merged group of $m$ slots, the absolute coordinate sum costs $O(1)$ if $m=2$ and saves $n^{-1/8}$ if it meets the singleton. For $m\ge4$ it costs at most $C^m n^{-(m-2)/4}$ by Cauchy on two factors and the maximum on the rest. This saves at least $n^{-1/8}$ per singleton slot since there are at most $m/2$ of them. All partition, coefficient and factorial costs are $(CD)^{O(D)}$. Thus $B_0M^2 n^{-r/8+o(1)}$ suffices. No four-way sign cancellation is assumed. Applying growing-degree hypercontractivity directly to the *whole* bucket error would not give the required power of $T$.

### Completing the comparison, including an unbounded moving shift

Here are the remaining details of the reduction to 60W, Loops 3–6, to specify which hypotheses are used. For either nonempty stop,
\[
                 \Pr(|S|\le C a_0)=O_C(T^{-1/p}) .                  \tag{11}
\]
For a regular stop, write $H_d$ for the probabilists’ Hermite polynomial and $\varphi$ for the standard normal density. At degrees $r,r+1$ the normalized Hermite coefficients of the step are $\varphi(t_i)H_{d-1}(t_i)/\sqrt{d!}$, by integration by parts. The coefficients in (7) differ by $O(T^{-9})$ by the same Gaussian step estimate. Consecutive Hermites have no common zero, and $\varphi(t_i)\gtrsim T^{-3}$ on the qualifying rows. The Gram estimate (4) and $d!\sum_{|S|=d}\beta_{iS}^2=1-O_r(n^{-1/2})$ there give variance at least $c_r T^{-7}$ on one of the two degrees. Choose the good coloring above also capturing a constant fraction in monomials hitting every color, possible by their expected fraction at least $r!/r^r$. The alternating sum $\Delta$ over $p$ corners annihilates $P$. Iterated Cauchy bounds the $p$-th power of the desired probability by the probability of a $Cp a_0$ band for $\Delta J+\Delta Z$. The selected degree $F$ of $\Delta Z$ has variance $\nu\ge T^{-8}$ eventually, since surviving corner monomials are distinct.

Apply 60W (14) with smoothing width $n^{-1/200}$, (9) in place of its (12), and $K+T^U$ heads. The cubic remainder costs $n^{3/200+o(1)}(n^{-1/12}+n^{-1/4})$ by summing derivative second moments and using the fourth norm inequality. Boundary probabilities are negligible by Loop 1. In Gaussian space project off the head directions separately per color and copy. Their normalized Gram error is $O_r((K+T^U)n^{-1/8})$. The discarded gradient and its derivative for fixed-degree $F$ cost $n^{-1/12+o(1)}$ in second norm by (9). In 60W (16) each nonconstant contraction of order $l$ has a proper flattening on $F$ or, if $l=\deg F<d$, on the degree-$d$ tensor. Its smaller side is at most $r+1$. The factorial multiplier is $O_r(D^{2r+6})$ and (9) thus gives total error $o(T^{-3U/2})$ after summing degrees. These are the inputs of the projected divergence interpolation in 60W (15), giving replacement of $F$ by an independent $N(0,\nu)$ at cost at most $T^{-U}(\|\phi'\|_\infty+\|\phi''\|_\infty)$ for a smooth scalar test. The head jumps are functions of the complementary projection. Smoothing at $h$ now costs $O(hT^4+T^{-U}h^{-2})=O(T^{-1})$ including the normal band.

At an irregular stop the first half of nondesignated removals have scaled magnitudes at least $(\tau/2)(1-\tau^2)^{-\lfloor K/2\rfloor/2}\gg pT$. Replace their Gaussian color sums and those of all other heads by independent normals of variance $1/r$ for unit rows, using square-root coupling of the above Gram and a union bound at width $n^{-1/30}$. For each qualifying large head the translated boxes of 60W Loop 3 give alternating values $+1,-1$ each with probability $\ge \exp(-t_i^2-O_r(|t_i|+1))\ge T^{-8}$ eventually. Indeed force the two copies in each color into $t_i/r+[1,2]$ and $t_i/r+[-4r,-4r+1]$, then swap one pair. Except at cost $O(T^8/K)$ there are $\Omega(KT^{-8})$ independent fair choices after conditioning on eligibility and the rest. A band narrower than each jump is an antichain after orienting signs. Its probability is $O(T^4/\sqrt K)$ by the maximal chain count. This proves (11). A singleton suffix would not justify the first comparison. If all surviving heads and suffix rows are very rare, neither density lower bound holds.

For each formal character choice use the tree on $P$ alone of 60W (17)–(20), with $\lambda$ its leaf scale. Stop at zero variance or maximum influence at most $\delta_0$ times variance, or after $T$ blocks of $T^{3000U}$ maximum-influence queries. Round the deviation up dyadically, multiply by $T^{2000U}$ on an unstopped final path, and take the maximum with the nonempty indicator. For $\lambda=0$ use an exact lookup of the head pattern. Otherwise $P/\lambda$ has conditional variance $\le1$ and influences $\le\delta_0$, and
\[
             \Pr(\lambda>0,\ |S|\le a_0+4\omega\lambda)
                         =O(T^{-1/p}).                              \tag{12}
\]
In that tree proof small scales use (11), ordinary large scales use the fixed-degree rotation estimate following 60W (19) and the head boundary bound. Deleting polylogarithmically many coordinates preserves the head variances and (2). The deep-path estimate (20) is for $P$ alone. Refreshing the queried signs in order with the old transcript retained costs $n^{-1/12+o(1)}$ in second norm for $Z$ by (9) and $n^{-1/4+o(1)}$ per head, sufficient to apply that estimate with an independent refreshed shift. This use of (12) is unconditional, even when formal patterns disagree with actual parities.

Use 60W (24)–(29) with $B_0$ rounded up to a power of two. More explicitly the joint leaf vector consists of the head forms and $(P+Z)/\lambda$ where applicable. Minimize the sum $\mathcal A$ of their fourth resampling moments over a $4D$-wise independent bucket family, weighted by leaf probabilities, summing formal choices. Refinement costs a factor at most 16 by subtracting the mean before refinement and Jensen. By (10) and the fixed-degree estimate its expectation is $O_r(\delta_0+(K+T^{300})/B_0+n^{-1/4+o(1)})$. Independent bucket generators match the product labels of character types and any $2T^{3000U+1}+4D$ bits by the cycle construction of 60W (26). Taylor replacement through order three costs
\[
 \mathcal B=10^{62}(4K+4)^3\omega^{-4}\mathcal A=o(T^{-1})
                                                                    \tag{13}
\]
per smooth test. Indeed conditional moments through degree $4D$ agree given the transcript and product labels. Average the fourth remainders back to ordinary signs before applying the resampling bound. Use the degree-nine step $H_*$ and interpolate over all head patterns with width $\omega$ as in 60W (27). The output estimate uses $H_*(S/l)$ and the charge uses $H_*((S+a_0+2l)/l)-H_*((S-a_0-2l)/l)$ with $l=\omega\lambda$. The finite error is the generator mean of both charges plus $3\mathcal B$, head boundary probabilities and $\sum\mathbb E e^2/a_0^2$ over nonempty outputs, summed over formal choices where needed. By (8),(12) this has the stated order. This is joint averaging of the predicate.

For bit implementation round **both** entries and cuts to mesh $n^{-2H}$ first. Add the actual rounded mass within $(n+1)n^{-2H}$ of each rounded cut to the error budget, computable by an integer sum table. By Loop 1 it is negligible summed over rows. The rounded comparisons, including two at once, admit polynomial-range exact dynamic programming, carrying a parity sign for a requested Walsh mask. This supplies $Lh_i$, band probabilities and the squared residual moments by expansion. Very distant cuts can first be marked constant. All other polynomial expansions, tree searches and generator enumerations take $n^{\mathrm{polylog}\,n}$ bit time as in 60W. Use the trivial error one at small lengths when the parameters do not fit. For rank the noise proof of 60W (30) applies to the hard surrogate $[S\ge0]$, using (9),(12) and the same tree. Loop 3 details the extra terms for rare jumps.

## Loop 3 · Can rare jumps be moved off the dense input?

Here is a positive transfer of [60S (10)](../seam_60s_third_dense_layer_frege_and_nonunit_res_mod6/SEAM_REPORT.md), with an additional comparison needed for signed adaptive votes. After optional common pins, on every face take the union of both lists of switches $R_j$ in (3). Each is a Boolean function on a known support of size $\le L\le T^U$ evaluable in quasipolynomial time, in particular an arbitrarily weighted LTF with arbitrary cutoff. Complementing into the bias is allowed. Assume
\[
 \mu=\sum_j\Pr(R_j=1)\le T^U,\qquad 4^c\le T^U,\qquad
 \text{supports within each of the supplied }c\text{ colors are disjoint}.
                                                                    \tag{14}
\]
The total list size is polynomial, and different colors, dense rows and character masks may overlap freely. A pair can concatenate its two colorings subject to (14). Common initial pins here and in (1) can be any polylogarithmic number, enumerated first. Arbitrary top coefficients on switches are allowed. For example a partition into windows of $\lceil\log n\rceil$ signs with one all-plus test per window gives a bounded total mean, and a second permutation can be completely unrelated. Even some rows with minority probability $1/\log n$ are allowed at polynomial-in-log multiplicity. The test controls the *total* rare activity.

### Price the tail before discarding any patterns

On a face with probabilities $p_j$, for any $0\le d_j\le1$, Hölder across colors, independence within colors and the chord of the exponential give
\[
 \mathbb E 4^{\sum d_jR_j}
 \le\prod_j(1+p_j(4^{cd_j}-1))^{1/c}
 \le \exp\left(\frac{4^c-1}{c}\sum_j d_jp_j\right).                 \tag{15}
\]
Empty lists need no charge. In particular for any subset with $|b_j|\le b$, $b>0$, the probability of absolute weighted sum exceeding $a$ is bounded by (15) times $4^{-a/b}$ with $d_j=|b_j|/b$. This is valid after the coefficients are chosen, for every fixed choice, without a union over weights. Repeated copies of one nonconstant switch would violate the one-color product estimate. A large single jump at a tie can change the answer even when its *average* contribution is tiny. We therefore keep the law of the active set.

First make a common decision tree. While a free coordinate occurs in switches of total current probability $>\rho_0=T^{-6000U}$, pin it, stopping by $T^{9000U}$ queries. At termination charge error one on the face if still active or if the new mean exceeds $T^{3U}$. The sum of incident probabilities charged on the path has expectation at most $L\mu$, by conditional expectation of the actual incident indicators, each charged at most $L$ times. The terminal mean has expectation $\mu$. Thus rejected mass is at most $L\mu/(\rho_0 T^{9000U})+\mu/T^{3U}$. All costs can be computed by enumerating faces and local truth tables. Constants may be absorbed into the bias. From now on use a passing face. The dense estimates tolerate this many deletions.

Let $N=\sum R_j$ and $k=\lceil T^{6U}\rceil$. For a vector of switches with active set $A'$ expand its probability point mass as
\[
 \delta_{A'}=\sum_{J\subseteq A'}\sum_{I\subseteq J}
                         (-1)^{|J|-|I|}\delta_I .                   \tag{16}
\]
Keep only $|J|\le k$. The expected $\ell^1$ error is at most
$2(3/4)^k\,2^{2\cdot4^c T^{3U}}$
by (15), since the error vanishes for $N\le k$ and otherwise is at most $1+3^N$. Compute this truncated joint histogram also with the product signs of each nonempty character incidence type. To compute each moment enumerate the $\le kL$ relevant bits and count the remaining type products exactly, using a fair product whenever a free bit remains. The same bound holds summed over labels. Clip negative masses and normalize per label to its known probability, charging twice the bound (an arbitrary distribution suffices at zero estimated positive mass). This avoids multiplying a CAPP error by the unsigned sum in (16).

### The independence issue

It would be wrong to plug this histogram into an unrelated dense computation without proof. We claim that each of the three **smooth** tests of Loop 2 changes by $o(T^{-1})$ if the switches are evaluated on a fresh input conditional only on having the same type products as the dense input. The original $\mathbb E e^2$ and head boundary charges do not depend on switches. Treat the rare contribution as a shift added to $J$, with all tree decisions and scales made without it. On the fresh experiment (12) is available for each constant shift. Conditioning on product labels costs at most a constant by summing unconditional bounds over their constantly many possibilities.

Here are details and a finite charge for the claim. Write each type string of length $a$ as $x_i=e_i e_{i+1}$ on a cycle of independent fair signs, multiplying the last edge by a fair type label, independently between types. This is uniform by the two preimages at fixed feasible label, also at length one. Keep labels fixed in each hybrid. Replace the latent vertices in the switch input by independent copies in order. At vertex $v$, if $x,x'$ are the two dense inputs obtained by using the old and fresh vertex and $y,y'$ the corresponding switch inputs (earlier switch vertices already fresh), the step difference in expectation equals half the expected mixed difference
\[
       F(x,R(y))-F(x',R(y))-F(x,R(y'))+F(x',R(y')).                 \tag{17}
\]
This is exchangeability of the two vertex values. They flip at most two adjacent edges. The expression vanishes unless some incident switch is active at $y$ or $y'$. Write $E_v$ for this latter event. Unconditionally $\sum_v\Pr(E_v)\le4LT^{3U}$.

Let $m_0=2T^{3000U+1}$. First charge cases where a changed dense edge touches a query on the original joint path. For each incident switch take its support enlarged by the immediate neighboring edges in its type cycles. Before the path first hits that enlarged set the exposed signs use latent variables disjoint from those in this switch, for either hybrid. Conditional on the type labels, the first-hit event is therefore independent of that switch's value. Its conditional activation probability is at most $C_0 p_j$ with $C_0=2^{\#\text{nonempty types}}$, since each label has probability $1/C_0$. On each path the sum of $p_j$ of switches hit in this way is at most $3m_0\rho_0$. There are at most $2L$ incident vertices per switch. Thus $100 C_0 Lm_0\rho_0$ suffices for this part of the error per formal case, including both endpoints. Ignoring first hits and using the unconditional probabilities *after* arbitrary adaptive queries would be invalid.

Outside those charged terms the mixed difference is zero or the paths agree. For any fixed switch vector, the Lipschitz cost is at most $10^{12}/\omega$ times the sum of absolute changes of the normalized vector components of Loop 2. This follows by finite differences over head bits, also for lookup, and is uniform in the shift. Put $b_0=2\lceil\log(n+2)\rceil$, and let $I$ be the maximum of the following numbers, taking zero for absent terms:
\[
  (b_0-1)^{r/2}\sqrt{\delta_0},\qquad
  (b_0-1)^{D/2}\max_l\sqrt{\operatorname{Inf}_l Z},\qquad
  (b_0-1)^{1/2}\max_{i,l}|z_{il}| .                                \tag{18}
\]
Use both banks. Each change on the uncharged paths has $L^{b_0}$ norm at most $8I$ per summand. Indeed an edge pair is flipped together or unchanged with a fair coin independent of the original string. For $P/\lambda$ work inside each *individual* original leaf avoiding both queried edges, without conditioning on the other tree or on product labels. For $Z$ use the full cube and $\lambda\ge1$ whenever present. A fixed flip of two free positions has squared norm of its difference at most four times their summed influences. The even-moment inequality $\|G\|_b\le(b-1)^{d/2}\|G\|_2$ follows by expanding in one sign, using $\binom b{2i}\le \binom{b/2}i(b-1)^i$ and inducting with Minkowski. Sum over formal cases if needed. Hölder applied to (17) thus permits the following additional error per test per case:
\[
   10^{15}(4K+4)\omega^{-1} I\ n^{1/b_0}
       (1+4LT^{3U}) .                                               \tag{19}
\]
Indeed sum $\Pr(E_v)^{1-1/b_0}$ over at most $n$ vertices. By (9) and (6) this is $o(T^{-1})$ since $(b_0-1)^{D/2}=n^{o(1)}$ and $(b_0-1)^{r/2}=O_r(T^{128r})$. The same bounds hold without product labels using ordinary coordinate replacement. This comparison only needs the small total support-weighted activity and the pinning test. Coloring is used to compute the joint histogram.

### Certificate and rank

Evaluate the Loop 2 generator with a shift drawn from the clipped conditional histogram. This is a deterministic weighted sum. The generator matches type labels, and for each label the replacement proof (13) applies to its fixed shifts by averaging, since derivative bounds and $\mathcal A$ are independent of shifts. Equivalently preselect a shift for every label, then average such tables. Add to the Loop 2 certificate three times the histogram and hybrid error bounds, plus the rejected face mass and rounding bill. For finite arithmetic one may round the positive radicals in (18),(19) upwards within a factor two by integer powers. The charge expectations are small on the fresh experiment by (12) and hence on the original one by (17)–(19). This proves the rate and finite soundness with no promised conditional independence of the dense and rare scores.

On the original inputs take the hard surrogate with the *actual* switches. For the noise argument below, hold the formal character choice fixed on the entire cube. The same proof of (17)–(19) works for that fixed choice. At positive scale outside the head boundaries, the band $|S+\sum b_jR_j|\le a_0+\omega\lambda$ is covered by the corresponding interpolated charge (use scaled weights throughout). Hence disagreement is $O(T^{-1/p})$. To check noise stability separately for each formal character pattern flip each sign with probability $\rho=T^{-12000U}$. The preliminary and individual paths change with probability at most $(T^{9000U}+m_0)\rho$. Within a fixed preliminary leaf the probability a switch changes is at most $2\rho L\sum p_j$ by a union bound on active endpoints and touched supports. On the remaining inputs the normalized polynomial changes by more than $\omega/4$ with probability $O((r+D)\rho/\omega^2)$ using individual leaves for $P$ and global second moments for $Z$. Head changes cost $O((K+T^U)(\omega+\rho/\omega^2))$ by the interval and displacement bounds. Apply the charge at the original endpoint. Lookup needs only heads, switches and paths. Thus the hard bit has noise disagreement $O(T^{-1/p})$. The Fourier mass above $1/\rho$ is of this order by the noise eigenvalues $(1-2\rho)^j$. Combine truncated series with exact character-pattern indicators and initial subcube indicators. Each term has rank one on every split even after pins. This gives the simultaneous rank assertion. No approximation on every individual pinned face is inferred.

## Loop 4 · Put the Walsh blocks inside a depth-two sign

The [62L-E report](../../lean_round62l/REPORT_62L_E_LANE_58W.md) bounds the gain by a constant on the old bounded-load placement. Here the growing fibers come from the *function on the features*. The maps into the two physical input pools can still have excellent distance. This distinction lets one keep the whole mass window.

Let $\lambda_0=\lceil\log(n+2)\rceil$, $k=\lfloor\lambda_0/(16\lceil\log\lambda_0\rceil)\rfloor$, $m$ the least odd integer at least $k^4$, $d=\lceil 2\log k\rceil$, $s=2^d$. Split the $n$ bits into two pools of nearly equal sizes. Initially describe the function on independent uniform features on each side. Each of $km$ positions $i$ carries one tag bit and $d$ other bits on each side, denoted $(a_i,u_i)$ and $(b_i,v_i)$. Define
\[
 Y_i=(-1)^{a_i+b_i+u_i\cdot v_i},\qquad
 F_0=\prod_{\nu=1}^k {\rm sign}\left(\sum_{i\in{\cal I}_\nu}Y_i\right),
 \quad |{\cal I}_\nu|=m,                                          \tag{20}
\]
with disjoint blocks. The tags make all $Y_i$ independent fair signs. For any $d$-bit strings $u,v$, summing over $\beta$ first gives
\[
 (-1)^{u\cdot v}=\frac1s\sum_{\alpha,\beta}(-1)^{\alpha\cdot\beta}
                                  (-1)^{\alpha\cdot u+\beta\cdot v}.
                                                                    \tag{21}
\]
Thus $s^k$ times the product of the **unthresholded** sums in (20) is a sum of $(ms^2)^k<n$ signed characters for large $n$. Its absolute value is at least $s^k$.

### Compute the whole coefficient matrix

Write $m=2p_0+1$ and $q_0=4^{-p_0}\binom{2p_0}{p_0}$. For $S$ a subset of positions, let $c_S$ be the product over blocks of the majority coefficients at the selected sizes. The coefficient at size $2l+1$ is $(-1)^l q_0\binom{p_0}l/\binom{2p_0}{2l}$ and at even size is zero, by differentiating on an included bit and extracting the tie-slice coefficient of $(1-X^2)^{p_0}$. In the two probability-normalized Walsh bases the tag subset is **exactly $S$ on both sides**. Outside $S$ all other labels vanish. Inside, (21) gives the direct sum, with zero padding,
\[
       R_S=c_S s^{-|S|}\,{\cal H}_s^{\otimes |S|},\qquad
       {\cal H}_s(\alpha,\beta)=(-1)^{\alpha\cdot\beta}.
                                                                    \tag{22}
\]
Each nonzero block has load $s^{|S|}$ on both sides. Its squared Frobenius mass is $c_S^2$, absolute row and column sums $|c_S|$, and **all** $s^{|S|}$ singular values equal $|c_S|s^{-|S|/2}$, by character orthogonality. No proxy by an upper cap on the entries is needed.

For $W=[ak^2,2ak^2]\cap\mathbb Z$ with any fixed $0<a<1$, retain blocks if at least one majority has $l\in W$. The one-block probability under squared coefficients is
\[
 M_W=\sum_{l\in W}\frac{m q_0^2}{2l+1}
   \frac{\binom{2l}l\binom{2p_0-2l}{p_0-l}}{\binom{2p_0}{p_0}}
 \gtrsim \frac1{\sqrt a\,k}.                                        \tag{23}
\]
Indeed the summand is comparable to $(l+1)^{-3/2}$ up to $p_0/2$ by the central binomial estimate. The discarded norm is $\delta=(1-M_W)^{k/2}\le\exp(-c/\sqrt a)$. If $C_*=\max_{\rm retained}|c_S|$, symmetry on one qualifying level gives $C_*^2\le \max_{l\in W}\binom m{2l+1}^{-1}\le 2^{-\Omega(ak^2\log k)}$. The retained matrix $R$ satisfies
\[
 \||R|\|_{\rm op}=C_*,\qquad
 \|R\|_{\rm op}\le C_*s^{-ak^2}.                                   \tag{24}
\]
Here $|R|$ is entrywise absolute value. This is a superpolynomial gain even over the exact norm with signs erased, with the same discarded mass. A single worst load times largest entry is still worse. Keeping unit tags without the bilinear factors would give only $C_*$.

### Every balanced physical split

For each pool of length $N$ independently use the [58W Loop 5](../seam_58w_walsh_peeled_correlated_ltf_and_depth2_l2_rank_tc0/SEAM_REPORT.md) array with $D_0=km(d+1)$ rows. For completeness take a binary field of size $Q=2^{\lfloor(\log N)/4\rfloor}$ in a polynomial basis, and columns indexed by $z,t$ whose entries at $j=0,\ldots,D_0-1$ are the binary dot products of $t$ and $z^j$. Repeat the array an even $2\lfloor N/(2Q^2)\rfloor$ times, padding with zeros. Each nonzero combination has absolute character bias at most $D_0/Q+2Q^2/N=o(1)$ by the root bound in $z$ and averaging $t$. Thus each map is onto, the physical rows are even, and the feature law is exactly uniform. A restriction to at least $\gamma N$ columns has kernel size at most $2/\gamma$ eventually on frequency labels. Indeed average the characters in the kernel over all columns. The fraction annihilating that kernel is at most the reciprocal kernel size plus $o(1)$, and at least $\gamma$.

Given any physical split with shorter side $\ge\eta n$ for fixed $0<\eta\le1/2$, orient it so the first pool has at least $\eta n/3$ bits on the left and the second has at least $\eta n/3$ bits on the right. To see this take the pool with more left bits for the left if its other pool has enough right bits. Otherwise the latter has more than $n/2-\eta n/3-O(1)$ left bits and the first has at least $2\eta n/3$ right bits, so interchange. Pin the other positions. Each retained matrix on this subcut is obtained from (22) by diagonal sign changes from the pins and two frequency maps merging at most $O_\eta(1)$ labels per image. Each such summation map has norm at most the square root of its maximum fiber size by disjointness. Therefore the normalized retained operator norm on each pinned rectangle is at most $C_\eta C_*s^{-ak^2}$. This also bounds the full normalized matrix. For unit test vectors partition both into pin slices, bound each block by this quantity divided by the square root of the product of slice counts and sum by Cauchy. The discarded **global** norm is exactly $\delta$ by surjectivity. There is no need for small discarded norm on every pinned rectangle. The exact gain in (24) is claimed on the original pool split, the signed upper bound on all balanced splits.

### Compile and untwist, testing scores before signs

For every resulting mask $b$ put $g(j)=(-1)^{\lfloor j/2\rfloor}$ and $D_b=|x\oplus b|$. Since $b$ is even,
\[
 g(|b|)\left(1+\sum_{j=1}^n(g(j)-g(j-1))[D_b\ge j]\right)
       =g(|b|)g(D_b)=g(|x|)(-1)^{b\cdot x}.                         \tag{25}
\]
Thus summing these expressions with the signed coefficients from (21) gives exactly $g(|x|)s^k\prod_\nu\sum_{i\in{\cal I}_\nu}Y_i$ before thresholding. All bottom rows are full-support signed unit comparisons with integer cuts. Even counting the top there are $<n^2$ gates eventually with polynomial integer weights. All arrays and gates are polynomial-time constructible, including searching for the irreducible field polynomial by trial division. The output is $F=g(|x|)F_0$. For the homogeneous variant take $X_i=(-1)^{x_i}$ and the extra sign $Z=(-1)^z$. Use the signs $H_j$ of $-2\sum_i(-1)^{b_i}X_i+(2n-4j+1)Z$, and $Z$ itself from the sign of $2\sum_i X_i+(2n+1)Z$. Replace the initial one by $Z$ and the indicator by $(H_j+Z)/2$. This gives $Z$ times (25) on $x\oplus z\mathbf1$, including the exact score. Omitting the half can preserve the sign at distance two but triples the magnitude. The extra bit is an exceptional weight and the homogeneous claim is for threshold bottoms.

The multiplier in (25) has rank at most two by $g(i+j)=g(i)g(j)(-1)^{(i\bmod 2)(j\bmod 2)}$, as in 62L-E. Untwisting preserves RMS error and at most doubles rank. Projection of the untwisted normalized matrix onto a space of dimension $2b$ captures norm at most $\delta+\sqrt{2b}\|R_{\rm physical}\|_{\rm op}$. Consequently for every balanced split and every rank-$b$ approximation,
\[
              {\rm RMS}\ \ge\ 1-\delta-\sqrt{2b}\,C_\eta C_*s^{-ak^2}.
                                                                    \tag{26}
\]
For the homogeneous example pin $z$ and apply the same argument to both slices, using complementation. Taking $a$ small for any desired gap proves squared error $1-o(1)$ at rank $2^{o(\log^2 n/\log\log n)}$. The spectral gain is real, but the scale in this exponent has not increased.

## Loop 5 · Could larger fibers buy a larger exponent?

A structural ceiling holds beyond equal sizes and the particular bent factors. Consider any product of threshold signs on disjoint groups of *independent fair Boolean signs* $Y_i$ on the uniform physical input. The signs may have arbitrary exact real character expansions with $l_i\ge1$ terms each. Independence refers to their joint values, and does not require disjoint physical inputs. Remove constant blocks. For block $j$ of size $m_j$ put $b_j=\log(2+\sum_{i\text{ in }j}l_i)$ and assume
\[
              \sum_j b_j\le B,\qquad B=O(\log n).                   \tag{27}
\]
This is the expansion budget for a polynomial product of term counts with a constant overhead per factor. It covers (20) with $l_i=s^2$, uneven choices of $s$, arbitrary thresholds on the letters and extra bounded-rank sign twists. It is a hypothesis on the representation before simplifications. No such budget follows solely from polynomial gate count of an arbitrary depth-two circuit.

For a halfspace on $m$ fair signs draw a Walsh subset by squared coefficients, and write $D'$ for its size. For integer $t\ge2$,
\[
                         \Pr(D'\ge t)\le C/\sqrt t .                \tag{28}
\]
To prove this color coordinates independently and uniformly with $t$ colors, multiply each color group by one common independent fair sign, then flip one uniformly chosen group. Conditional on the original input and coloring the restricted function is a halfspace on $t$ signs. Orient them to make it increasing. Its total influence equals its correlation with the sum of those signs by the one-bit derivative formula and is at most $\sqrt t$. Thus disagreement is at most $1/\sqrt t$. The newly signed input is uniform independent of the coloring and chosen group, so this is ordinary independent flip noise at rate $1/t$. Its disagreement is $\mathbb E[1-(1-2/t)^{D'}]/2$, proving (28).

The product law on block subsets is exact by independence. For $m_j\le B/\log B$, their total expansion cost $\sum b_jD'_j$ is at most $B^2/\log B$ deterministically. There are at most $O(B/\log B)$ larger blocks. By (28) and Cauchy,
\[
 \sum_{\rm large}\Pr(b_jD'_j>x)\le C\,B/\sqrt{x\log B},
 \quad \sum_{\rm large}\mathbb E\min(b_jD'_j,x)
                  \le C' B\sqrt{x/\log B}.                          \tag{29}
\]
Increase constants for small $x$, or integrate the bound from zero. With $x=C_\epsilon B^2/\log B$ a union bound and Markov show that keeping total cost $\le 2x$ loses at most $\epsilon$ squared mass, for any fixed $\epsilon>0$. A chosen block degree $u$ permits at most $(\sum_{i\text{ in }j}l_i)^u$ expanded characters counting all subsets and all expansion choices. There are at most $\prod(m_j+1)\le2^B$ degree profiles. Thus at fixed squared error $\epsilon$ a single approximant on every split has rank
\[
                         2^{O_\epsilon(B^2/\log B)}                 \tag{30}
\]
for growing $B$, trivially bounded at bounded budget. Multiplication by a fixed-rank sign matrix costs that factor. Each individual character has rank one. This matches Loop 4 at $B=\Theta(\log n)$. It includes cases with giant fibers and arbitrary cancellation. Increasing a local alphabet changes both the gain and the price in (27). This is a sharp barrier for this product method. Dependent letters, a sign representation much cheaper after collecting terms, or a nonproduct score could escape it. The unrestricted $2^{n^{\Omega(1)}}$ question remains open here.

## Loop 6 · Wider private windows, exact counting and one hard bit

Take the private leaves of [59W Loop 6](../seam_59w_deterministic_banks_and_depth2_l2_rank_tc0/SEAM_REPORT.md). Each compares an integer bias plus a sum of arbitrary integer subtotals on disjoint windows in its own permutation. Windows have size at most $w$, and description length, evaluation cost and subtotal bit lengths are at most quasipolynomial. Product factors may be bits, complements, signs, or parity recodings of these. Different leaves need no common order. Let $a$ be the number of factors, $m=\lfloor n/3\rfloor$, and use the first $m$ positions as a data pool. Join two positions occurring in one window of any leaf. Maximum degree is $\Delta\le a(w-1)$.

### Two free sides and no requirement inside a side

For any $q$ with
\[
             m\binom{m-1-\Delta}q/\binom mq\ \ge q,                \tag{31}
\]
there are two disjoint $q$-sets $A_0,B_0$ with no edge between them. Use actual maximum degree in (31), interpreting insufficient binomial tops as zero. Choose a random $q$-set for $A_0$. The expected number of vertices whose closed neighborhood it misses is at least the left side. Fix the set one vertex at a time maximizing this conditional expectation. After $i$ choices a still eligible vertex $v$ contributes $\binom{m-i-1-\deg v}{q-i}/\binom{m-i}{q-i}$. This computes both sets in polynomial time. Pin all other positions. Every window now depends on one side only. Arbitrary interactions *within* a side cost just table evaluation. Requiring the whole union independent would waste the logarithmic factor.

### Recursive dominance with a simultaneous nuclear norm bound

After fixing pins a comparison reads $L(x)\le R(y)$ or its strict version. Expand parity recodings and signs into at most a constant number of terms per leaf using $2h-1$ and $(1\pm\chi(2h-1))/2$. The total unsigned scalar cost is at most $4^a$ and there are at most $4^a$ terms. For a term with $j\le a$ comparisons make lists of $2^q$ labeled records on each side, retaining local character factors. Sort the combined list by the first remaining comparison value, left before right at equal values for weak inequality, right before left for strict inequality. Break remaining ties by index. Bisect by count. Recurse on each half with the same comparisons. Recurse also on left records in the lower half against right records in the upper half, dropping this comparison. The opposite cross direction always fails it. Empty sides return nothing, zero comparisons give a single rectangle. This partitions the accepting pairs, including ties.

If total size is $N\le2^h$, the sum of the two side lengths over terminal rectangles is at most
\[
             N\binom{h+j}j .                                      \tag{32}
\]
Indeed the two half sizes sum to $N$ and each fits $2^{h-1}$. The cross problem has size at most $N$ and one fewer comparison. Use Pascal's identity, with trivial bases $h=0$ or $j=0$. Counting all internal work adds at most a polynomial factor by the same argument at each recursion depth, or by charging work down to the half children including empty-side leaves. The path length is at most $h+j$. Sum products of local signed totals over rectangles. A rectangle with lengths $u,v$ also costs at most $\sqrt{uv}/2^q\le(u+v)/2^{q+1}$ in normalized nuclear norm, including local signs. With $h=q+1$ this proves, for the full product $P_0$,
\[
 \begin{split}
 D(q,a)&=4^a\binom{q+1+a}a,\qquad
 \|P_0\|_{*,{\rm pinned}}\le D(q,a),\\
 {\rm bit\ time\ for\ exact\ count}
      &\le 2^{n-q}D(q,a)\,{\rm poly}(n,S_{\rm desc}) .
 \end{split}                                                       \tag{33}
\]
All word lengths, sorting logarithms and powers of two for recodings fit the stated overhead. This simultaneously improves the $(C(q+2))^a$ cost of independent prefix depths in 59W. Counting alone would give no nuclear norm estimate. Even a single triangular weak comparison has full exact rank, so replacing (32) by an exact low-rank assumption would be false.

For $a\le2\lfloor n^{1/4}\rfloor$ and $w\le 2^{-16}\sqrt n\log n$, take $q=\lfloor256 n^{1/4}\rfloor$. In (31) the ratio is at least $\exp(-2q(1+\Delta)/(m-q))\ge\exp(-(\log n)/8)$ eventually, using $\ln(1-x)\ge-2x$ for $x\le1/2$. This leaves much more than $q$ candidates. At the largest allowed $a$, $\log D\le 2a+a\log(e(q+1+a)/a)<q/8$ eventually, hence also for shorter products. Exact bit time is $2^{n-\Omega(n^{1/4})}$. More generally for fixed $0<\alpha\le1/2$, $a\le C n^\alpha$, a sufficiently small $c_{\alpha,C}>0$ permits $w\le c_{\alpha,C} n^{1-2\alpha}\log n$ and $q=\lfloor128 C n^\alpha\rfloor$. The same estimates give $\log D<q/8$ and (31) by choosing the log loss in its ratio smaller than $(1-\alpha)\ln n/2$. The saving is logarithmic in window width at the boundary, with no claim past it by a fixed power.

### Pair certificates and transfer

For example use [56W (1)–(3)](../seam_56w_stddev_correlated_ltf_multiorder_and_l2_rank_tc0/SEAM_REPORT.md) with $t=\lfloor n^{1/20}\rfloor$, center $1/2$. For each bit $f$ this gives a polynomial $Q$ and pointwise majorant $|Q-f|\le D_0$ in the leaves. Test $\mathbb E D_0^2\le t^{-1/3}$ by (33), exactly. To identify the parameters, the regularity threshold is $1/t^2$, the head cap $100t^4\lceil\log(2t^2)\rceil^3$ and degree beyond the head at most $(2^{20}t^2\lceil\log(2t^2)\rceil)^2$. Thus degree is $n^{1/5+o(1)}$, and logs of term count and unsigned coefficient sum, even for the squared and mixed tests, are $n^{1/5+o(1)}=o(q)$ by the bounded-domain interpolation estimate there. This last budget matters. The full exact product length by itself does not authorize expanding $n^{n^{1/4}}$ terms. Use (33) for every monomial of the joint predicate's multilinear extension with the characters retained. Cauchy bounds the error by $6t^{-1/6}+2t^{-1/3}$ for passing pairs. This fits the same exponential saving. More generally the counting and correlation bounds permit supplied certificates within the factor cap and with both log budgets $o(q)$, given a valid pointwise majorant and vanishing squared test.

A simultaneous all-top example from 59W still works at the larger window size. Use any fixed polynomial number of data comparisons and recode each sign by a character of a separate linear-sized control block. Index votes by distinct elements of a binary field of polynomial size. For degree bound $d_*$ above use binary expansions of $(1,u,\ldots,u^{2d_*-1})$ as masks. Vandermonde invertibility makes any at most $2d_*$ distinct recoded votes independent fair signs conditional on data. The squared test therefore has exactly its independent expectation by multilinear reduction. The independent estimates in 56W (2) and 59W Loop 6 apply unchanged for every top vector (regular interval $O(t^{-2})$, separated irregular heads, exponentially small moment term). No restriction on data overlaps enters this identity.

For both positive results use the same length-uniform bit as 59W and 60W. On $m$ binary data bits $x$ and $2m$ seed bits $y$, ignoring any remaining positions, take
\[
              G(x,y)=\sum_{0\le i<j<m} y_{i+j}x_i x_j\pmod 2 .       \tag{34}
\]
Direct evaluation puts this in $\mathbf P\subseteq\mathbf E^{\mathbf{NP}}$. On any two fixed disjoint $q$-sets of data indices let $h_y$ be the binary rank of the cross matrix $(y_{i+j})$. For a nonzero left selector $v$, the $q$ output forms in the seed are independent, since $X^j\sum_i v_iX^i$ have distinct leading degrees. Counting the kernel gives $\mathbb E_y2^{q-h_y}=1+(2^q-1)2^{-q}<2$. On pinning the rest, the normalized sign table of $G$ has operator norm $2^{-h_y/2}$ by grouping equal character rows, up to local signs. Thus
\[
 |\mathbb E(-1)^G P_0|\le 2^{(1-q)/2}D(q,a),\qquad
 |\mathbb E(-1)^G V|\le\sqrt{2^{1-q}b}\,\|V\|_2                     \tag{35}
\]
for a private monomial and, separately, an approximant $V$ of pinned rank at most $b$. Use nuclear duality and Cauchy over pins, with nuclear norm at most $\sqrt b$ times Frobenius norm in the second case. The first estimate allows the sets to depend on the monomial, chosen before the pins, and survives the unsigned expansion budget. The second uses two fixed linear-sized data sets and Loop 3's simultaneous approximant of rank $n^{\mathrm{polylog}\,n}$, whose global second norm is bounded. Pin-dependent accuracy is unnecessary. Apply to the signed surrogates $1-2Q$ or the analogous dense approximant, paying twice the RMS bit error in correlation. The error against (34) is at least $1/2-O(T^{-1/(2p)})$ for (3) and $1/2-O(t^{-1/6})$ for the illustrated private certificates. The bit and its evaluation have no advice.

### Audit and remaining limits

Run from the project root on core 3, with the directory below denoted by the shell variable in the commands.

~~~sh
d=rhofloor/sketches/blueprints/seam_63w_nonuniform_ltf_and_growing_fiber_l2_rank_tc0
taskset -c 3 python3 "$d/probe_seam63w.py"
taskset -c 3 python3 -O "$d/probe_seam63w.py"
taskset -c 3 ./tools/mutate "$d/probe_seam63w.py" --seed 63 --limit 10 --check-opt --data-checks
taskset -c 3 ./tools/mutate "$d/probe_seam63w.py" --seed 63 --limit 10 --check-opt
~~~

The data mode of this tool replaces source mutation. It reported **11/11 TARGETED** at their intended obligations in each mode. The separate source run reported **10/10 KILLED\_EXC** in both modes among 1,418 candidate edits. No sampled mutation survived. The two baselines produced identical stdout, SHA-256
~~~text
52f160f88c13fa518cb1a9e13d01042a9926ec2c0d4f41c38b676b73e50fca82
~~~

The probe compares an exact distribution-valued noise polynomial against direct Walsh transforms, derivative tensors against enumerated pairings, integrated Chebyshev steps against a closed coefficient formula at four degrees, and Bernstein charges against a separate monomial polynomial. It tests conditional cycles, the mixed difference, overlap failures, subset inversion, both jump orientations on every even mask at five lengths, direct transforms of tagged bent majorities, per-mask and assembled pre-threshold scores on padded masks, ties in multiple dominance coordinates, and conditional neighborhood counts. These finite checks cannot prove the asymptotic estimates. In particular (2) is expensive and excludes lattice examples, (14) does not cover general dense rare rows, (30) needs the product budget, and the private certificate requires small unsigned expansion cost. No unrestricted threshold CAPP, general depth-two rank ceiling or class separation follows.
