# Seam 64X · Conditional majority votes, simultaneous formula shrinkage and binary private selection

Stage 1, Lane X, base `9c8cef8e28670ec872996744fec9dd9760f214bf`. [Exact finite probe](probe_seam64x.py). Logs are binary. All objects may be nonuniform. These are paper proofs with finite regression tests. No priority or formalization claim.

* **A, partial.** At two, a random Toeplitz matrix inside the word makes the whole guarded list hard even **conditional on any affine flat of codimension $t\log^3 t$ (up to rounding)** after ordinary bottom switching. This gives $n^{-2/5+o(1)}$ with adaptive parity decision trees and exponentially many further groups of private parity tests satisfying a joint independence test. Private systems can have linear rank in $t$, with no bound on output multiplicities. A separate fractional selection criterion gives the conditional depth-$d$ cascade (9b) for every prime. Arbitrary overlapping systems remain open, as do the unrestricted odd-prime and deeper improvements. The missing condition is in Loop 3.
* **B, reduction.** For arbitrary $n^{3-\epsilon}$ De Morgan or $n^{2-\epsilon}$ binary formulas, I put the entire OR on a **single small cube** with $2^{O(t)}$ formulas of sublinear size in the original word length. The estimate is reversible up to powers in the size budgets. The 58X polynomial table itself belongs to the XOR relaxation of the resulting class. A lower bound for the residual OR is still needed.
* **C, proved here.** Two square-zero generators, a binary line-sum code, and an elementary link calculation give $\Theta(t)$ full-witness adaptive privacy, including unique traces and simultaneous upgrades. This removes the external code theorem from [59X, Loops 5–6](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) and the overhead in [63X, Loop 6](../seam_63x_polyk_split_growing_deg_and_uncapped_formula_ac0p/SEAM_REPORT.md). The coset and planting ideas come from [Anqi Li, §§1.1, 3 and 5](https://arxiv.org/pdf/2612.16305v1). Loops 5–6 prove the properties used from scratch. Local testability is unnecessary.

## Loop 1 · Separating the two sources of difficulty at depth two

**Experiment.** Count all variables in $n$ and use $O(n)$ width-three clauses, repeating literals for padding. A fixed tape independent of the instance $C$ specifies unrelated readers $R_x(C)$ for each complete candidate. Retain $C(x)\land R_x(C)$ with verification free. Value is the supremum over tape laws of minimum singleton probability on the indicated family. A family upper bound also bounds the minimum over all satisfiable inputs of this size.

At level $j$ the first $j$ of $t$ tags are free and the rest independently forced fair. Each tag has two labeled words, active on legal labels. Sample independently on the corresponding uniform fibers of a balanced status bit $f$, active at zero. Guard the two implications copying each printed bit to scratch by its label, then compute $f$ by deterministic binary gates with one wire per output and at most four forbidden-tuple clauses per gate. Pin acceptance. Vary only signs of pinned constants, each a signed projection or constant. There is one trace per legal tag string. The solution set is affine since each local factor has one or two points. Upgrade the next inactive word to a fresh active one. Every old full witness stays fixed, and given the upgraded data the old child is fair since the two active words are iid.

Let $q_j,s_j$ be the nonempty and singleton probabilities, and $q'_j$ nonemptiness on the old child using the upgraded description. A singleton leaves one child empty, so $s_{j+1}\le2(q_{j+1}-q'_j)$. Using $s_0=q_0$ gives
\[
 2s_0+\sum_{j=1}^t s_j\le 2+2\sum_{j<t}(q_j-q'_j).
 \tag{1}
\]
Fix all but the changing word, including the tape and forced labels. The old witnesses are fixed. For their OR $T$ the absolute gap is $|\mathbb E(-1)^{T+f}|$ on the uniform word. A simulation with joint error $e$ changes sign correlation by at most $2e$, hence the averaged value bound by at most $4te/(t+2)$. With conditional fiber errors $e_0,e_1$ the gap penalty is $e_0+e_1$. These factors matter. Flipping the target on one of six equally likely inputs costs $1/6$ in error and $1/3$ in correlation. Errors for one reader do not certify the OR.

Losses $o(1/t)$ give value $(2+o(1))/t$ by averaging with the weights of (1). For the reverse bound require a uniform pattern on the first $i$ tags, choosing each $0\le i<t$ with mass $1/(t+2)$ and $t$ with double mass. Conditional singleton probability is $[i\ge j]2^{j-i}$. These tests are constants at each candidate. Dyadic tape rounding can have arbitrarily small loss. Power budgets here can be padded by pinned zeros between successive dyadic scales of bounded ratio.

**Why changing the votes matters.** A fixed parity bundle is exactly one modular row. The [59X bulk trial](../seam_59x_uncapped_poly_formula_and_depth2_ac0p_isolation/SEAM_REPORT.md) can propose $w$ vote values with replacement at cost $w$ such rows, with exact conditional success $(a/\ell)^w$ when $a$ votes have the proposed sign. Making the bundles longer alone offers no protection. Nor can a low-degree rejection list simply simulate conjunctions. A point indicator on $r$ binary variables has degree $r$ and every member of an exact nonzero list for it is zero off that point. At least one must be its indicator. The growing-degree puncture theorem of 63X therefore does not pay for even a single rank-$t$ point test via this exact substitution.

**Replacement word.** Write $L=\lceil\log(t+2)\rceil$, $m=\lceil t^{3/2}L^{30}\rceil$, $k=100L$, $\ell=2\lfloor t/2\rfloor+1$, $v=k\ell$. Use independent fair bits $u_0,\ldots,u_{m+v-2}$, $z_0,\ldots,z_{m-1}$ and a pad $e$. Set
\[
 W_i=\sum_{j=0}^{m-1}u_{i+j}z_j\pmod 2\quad(0\le i<v),
 \qquad f=e\oplus\bigoplus_{a=0}^{k-1}\operatorname{Maj}_\ell(W_{a\ell},\ldots,W_{a\ell+\ell-1}).
 \tag{2}
\]
The pad gives exact balance. Multiplying the bit polynomials for $u$ and the reversal of $z$ gives these coefficients. For a short cost proof use lengths padded to a common power of two $N=O(m)$, split into $b=\lceil\log^2 N\rceil$ chunks of equal padded length $h=\lceil N/b\rceil$, and work over a binary extension of degree $a=\lceil\log(2b)\rceil$. Interpolate the chunk-variable product at $2b-1$ distinct points with coefficient polynomials in the original variable. At each point multiply the two length-$h$ polynomials by at most $a^2$ binary length-$h$ multiplications on basis components, combining via fixed structure constants. Evaluation, interpolation, recombination and overlap cost $N\operatorname{polylog} N$ Boolean gates by dense matrices. Thus the recursive calls have aggregate length $O(N(\log\log N)^2)$ and arity $O(b(\log b)^2)$. For each fixed $\xi>0$ the sum of their $(1+\xi)$-powers is $o(N^{1+\xi})$, proving $m^{1+o(1)}$ cost by induction. Binary addition trees suffice for the majorities. Fields exist by the roots construction in Loop 5.

**Easy part of the OR.** Here and below a reader hypothesis may be imposed on each fixed comparison. Permit a binary parity decision tree of depth $10t$ on raw word bits, with different leaf lists. Each leaf is an OR of at most $2^{10t}$ polynomial-size depth-two $\mathsf{AC}^0[2]$ tests. OR and MOD roots are unrestricted. At an AND root the linear parts of bottom parity tests have rank at most $\sqrt t/L^2$ per test circuit. Negations are normalized, and literals, repetitions and skipped layers are allowed. Additional full-rank tests enter in Loop 3. The tree can pin a different set of dense common directions down each path.

Fix $e$. Apply two independent restrictions, retaining stars first at $1/8$, then at $1/(1000L^2)$, otherwise fixing fairly. Except for probability $2^{-\Omega(tL^2)}$, simultaneously at all leaves the easy OR is a list
\[
             \bigvee_b G_b [P_b\ne0],\qquad
 |G_b|\le C tL^2,\qquad \deg_{\mathbb F_2}P_b\le \sqrt t/L^2+O(L^2),
 \tag{3}
\]
where $G_b$ is a conjunction of raw literals. The tree's parity queries stay outside this expression.

Here are details of the two estimates from [56X, Loop 3](../seam_56x_zero_conjunctions_subquad_witness_secrecy_and_formulas/SEAM_REPORT.md). For a circuit with $S=\mathrm{poly}(t)$ bottom literal gates, complement disjunctions and greedily remove $L^2$ stars from a nonfalsified residual term with that many. For $h=\lceil100t\rceil$ rounds the failure bound is $(S(2/9)^{L^2})^h$. For each prescribed gate sequence scan fresh bits until enough stars or a falsifier. Previously scanned stars have been removed and fixed bits cannot help. The first outcome other than a fixed satisfying bit is a star with probability $2/9$. Branch on the $O(tL^2)$ removed variables as guards. OR roots now give lists and MOD roots exact low-degree sums. At AND roots the ordinary part is a width-$L^2$ CNF. Under the second restriction its canonical tree has depth $\ge A$ with probability at most $\sum_{j\ge A}(8L^2\rho/(1-\rho))^j$, $\rho=1/(1000L^2)$. Indeed for the complementary DNF take a long path through complete first-nonfalsified-term batches, set those stars to satisfying bits and record their term positions, batch ends and answers in $(4L^2)^j$ choices. Recover terms successively as the first nonfalsified one, restoring answers before the next. The probability ratio is $(2\rho/(1-\rho))^j$. Choose $A=C'tL^2$ large enough to union over all branches, circuits and leaves. Expand accepting paths into guards. Consistent parity systems need only independent equations, whose indicators multiply to give (3). The estimates use the original uniform experiment, before any conditioning on tree answers.

## Loop 2 · A restriction inside each affine flat, charged relative to its probability

Let $J,U$ be the surviving $z,u$ positions. Require at least $M=\lfloor m/(10^9 L^4)\rfloor$ pairs $j\in J,\ j+i\in U$ for each $0\le i<v$. For fixed $i$ these are independent trials of probability $(8000L^2)^{-2}$. A binomial tail and union bound give failure $o(t^{-20})$. Fix **any** restriction with this property. For any nonempty affine flat $F$ in the remaining bits of codimension $r\le tL^3$, and any list (3), including an arbitrary number of terms, I claim for $T$ that list or its complement,
\[
             \left|\mathbb E_{F}(-1)^f T\right|\le t^{-15}
             \quad\text{for large }t .
 \tag{4}
\]
All estimates below are uniform in these choices. The pivot choices may depend on $F$. A common random restriction inside all flats is unnecessary.

**Make pivots diffuse.** Write the equations as $Az=Bu+c$ on live variables. Set $b=\lceil\sqrt t L^4\rceil$. Remove a set $E$ of at most $rb$ columns so the remaining columns have $b$ disjoint bases of their own span. For completeness choose disjoint independent sets $I_1,\ldots,I_b$ of maximum total size. Mark all unused columns and close under edges $x\to y$ for $x\notin I_a$, $y\in I_a$ with $y$ in the basis expansion of $x$ in $I_a$ when $x$ is spanned. No reachable $x$ can be inserted freely in some set. Otherwise take a shortest path from an unused column to such an endpoint. For every edge replace its target by its source in the indicated set and insert the endpoint freely. In each set the replacement matrix on its removed positions is triangular with nonzero diagonal, since a nonzero coefficient at a later target would shorten the path. The endpoint adds an independent column. The path has no repetitions, so this increases total size, impossible. Consequently each $I_a$ restricted to the marked columns spans all marked columns. Remove the unmarked columns, all originally used. This also covers zero rank.

One can sample a basis $P$ of the remaining span with
\[
           \Pr[D\subseteq P]\le b^{-|D|}\qquad(D\ne\varnothing).
 \tag{5}
\]
Start with the average of the disjoint basis indicators. Merge two bases of weights $\alpha,\beta$ until identical. For $x$ in just the first there is $y$ in just the second so that either exchange gives a basis. In fact expand $x$ in the second basis and then back in the first. Some $y$ contributes to the $x$ coefficient. Swap $x$ out of the first with probability $\beta/(\alpha+\beta)$, otherwise swap $y$ out of the second, updating only the chosen basis. This decreases their symmetric difference and preserves the mean vector in expectation. A product of distinct coordinates of the current weighted mean has nonincreasing expectation, since along the two affected coordinates its quadratic term is nonpositive. Merge equal bases by adding weights. Iteration proves (5). Merely choosing one of the original bases uniformly can put an entire guard in the pivot set with probability $1/b$.

**Preserve the votes.** Sample the uniform completion in $F$, exposing $z_E,u$ first. Given $z_E$, the live $u$ are uniform on an affine space of codimension at most $r$ by elimination and equal fiber sizes. With $P$ sampled independently, write $z_P$ as an affine function of the free remaining $z$ coordinates. For any nonzero vote combination $c'$ with first nonzero index $i$, the coefficients on $J$ before substitution are $(\sum_a c'_a u_{j+a})_{j\in J}$. As a linear map of live $u$ these have rank at least $M$ by the triangular minor on the paired positions for $i$. Removing $E$ and solving pivots loses at most $|E|+r$ in rank, since after removing $E$ the substitution on coefficients is onto with kernel dimension $|P|$. Conditioning on feasible $u$ loses at most another $r$. Thus the resulting vector is uniform on a translate of dimension at least $M/2$ eventually. On independent pivot coordinates of that image its weight has a binomial lower bound. Except with probability $2^v\exp(-\Omega(M))$ **every** nonzero combination has weight $\ge M/8$.

Retain each free $z$ coordinate independently with probability $\theta=100v/M$ and fix the rest to the sampled completion. Except for an additional $2^v\exp(-100v/8)$, the residual vote map is onto. All these choices use only the exposed data and locations. The remaining fair bits can be parametrized by the $v$ votes and independent slack bits via an affine bijection. Freeze the slack fairly. Constants in the votes only translate this bijection.

**One live accepting term.** Delete a guard if more than $a=\lceil\sqrt t/L\rceil$ of its original literals lie in $P$ or the retained free positions together. Given a full input in $F$, select its first hit before either random choice. All positions of this particular guard are fixed as a set. By (5) and the independent retention rule its deletion probability is at most
\[
  \binom{\lfloor CtL^2\rfloor}{a}(b^{-1}+\theta)^a
      \le (e_{\rm nat}CtL^2(b^{-1}+\theta)/a)^a=o(t^{-20}).
 \tag{6}
\]
Here $C$ can be rounded up. Bits in $E$ and all $u$ bits are fixed in the simulation. No false hits occur. Average this error on the joint experiment. Conditioning on a particular first hit while estimating correlation on the cube would be invalid.

The remaining guards cost degree at most $a$ after substitution, even if pivot literals become dense. For a finite list of binary polynomials $Q_i$, its OR equals $2\mathbb E_\lambda[\sum_i\lambda_i Q_i\ne0]$ for uniform independent coefficients. A finite domain allows removal of duplicates. The degree here is $D\le a+\sqrt t/L^2+O(L^2)$. Use [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, Theorem 1](https://eccc.weizmann.ac.il/report/2026/208/revision/1/download/#page=2), which bounds absolute sign correlation of a Boolean degree-$D$ polynomial with XOR of $k$ independent odd-$\ell$ majorities by $(4D/\sqrt\ell)^k$. This is an external input to A. On the good cube $f$ is balanced, so in indicator form the factor two cancels the conversion from signs. The same estimate holds for the complement. Adding the two rank failures and (6) proves (4). In particular no additive error is multiplied by the number of flats when averaging a partition.

## Loop 3 · Combining full-rank private systems, and the remaining obstruction

Here is a sufficient hypothesis on the **whole fixed old-face OR**. In addition to the easy part of Loop 1 allow a disjunction of up to $2^{10t}$ groups. Each group event can use an arbitrary parity decision tree of depth $10t$ on the original word. Different outputs in a group may overlap arbitrarily, provided their OR is this event. Require only that these **event indicators** are $H$-wise independent under the uniform original word, $H=\lceil1000L\rceil$. The easy tree need have no independence from them. A single arbitrary common rank-$10t$ sketch even without independence is already allowed by the easy tree. This condition imposes no bound on the number of reader hits on any input.

These hypotheses allow $2^t$ unrelated rank-$t$ systems of dense equations. Sketches with jointly independent rows in each $H$ groups suffice. Independent uniform rows have this property for large $t$ with positive probability, by a union bound with dependence probability $2^{-\Omega(m)}$ per nonempty combination over $2^{O(tH)}$ choices of groups and coefficients. Also even a single group can have exponentially many output counts by taking all prefix comparisons with the sketch interpreted as an integer, one comparison per output. If depth two on individual outputs is desired, use groups of $2^i$ duplicate copies testing bit $i$ for $0\le i<t-1$. Arbitrary rank-$t$ systems in other outputs can coexist. For a random rank-$t$ group its span cannot be contained in $\sqrt t$ private directions plus individual perturbations of polylog weight even after dropping $t\,\mathrm{polylog}(t)$ coordinates. On the complementary columns all nonzero combinations have linear weight in $m$ with high probability. A dependence among $\lfloor\sqrt t\rfloor+1$ representative direction vectors would force a short combination of independent rows. This last comparison concerns the row presentation.

The conditioning order matters. Work **before** thinning for all probabilities in the sieve. Denote the number of groups firing by $Y$, their probabilities by $p_i$, and $\lambda=\sum_i p_i$. For any intersection $I$ of $h\le H$ group events and the easy OR $T_0$,
\[
 \left|\mathbb E(-1)^f [I]\,(1-T_0)\right|
       \le t^{-15}\Pr[I],\qquad
 \mathbb E\binom Yh=\sum_{|S|=h}\prod_{i\in S}p_i\le\lambda^h/h!.
 \tag{7}
\]
For the first inequality partition $I$ by $e$ and the joint paths of the at most $H$ involved parity trees, then by the easy tree path. Every nonempty cell is an affine flat $F_0$ of codimension at most $1+10t(H+1)\le tL^3$ eventually. Charge errors as follows.

1. Generate thinning by sampling the full word uniformly in $F_0$ and **independently** sampling the star locations, revealing the complement. The paired-location failure is unchanged, in fact $\exp(-\Omega(M))$ up to the factor $v$.
2. The ordinary bottom-switching failure can now increase by a factor at most $2^{1+10t(H+1)}$ over the unconditional probability, by conditioning on this particular cell. This is why Loop 1 pays for $O(tL^2)$ guard length and $2^{-\Omega(tL^2)}$ error. It still costs $o(t^{-A})$ for each fixed $A$. No further union over cells is required.
3. Conditional on the exposed values and locations, the live bits are uniform in the intersection flat on the subcube. Its codimension cannot exceed the original equation count. The successful simplification uses only exposed information and symbolic branches. Apply (4), which in fact has error $o(t^{-A})$ for **any fixed** $A$, since $4D/\sqrt\ell\to0$, $k=100L$ and $CtL^2(b^{-1}+\theta)/a=O(1/L)$. Average over cells to get the factor $\Pr[I]$ in (7).

Thus there is no requirement of independence after restricting or conditional on a tree leaf. For example, two independent bits become identical on a leaf querying their XOR and obtaining zero.

If $\lambda\le 10L+1$, approximate $[Y=0]$ by the alternating sum of $\binom Yh$ through $H-1$. Its absolute error is at most $\binom YH$ by the partial binomial identity. Thus the correlation in indicator form for $(1-T_0)[Y=0]$ is at most
\[
                 o(t^{-100})\exp(10L+1)
                 +(e_{\rm nat}(10L+1)/H)^H=o(t^{-3}).
 \tag{8}
\]
If $\lambda>10L+1$ take a prefix with mean in $[10L,10L+1]$. Its avoidance probability differs from that for independent trials by at most twice the last error term in (8), by equality of the truncated moments. Independent avoidance is at most $\exp(-10L)$. Avoiding all groups costs at most this prefix probability plus the error. The sign of the full OR is twice its complement minus one. The unconditioned target has zero mean, and the preceding conditional accounting already charges all bad restrictions. By (1) the resulting value is
\[
                (2+o(1))/t=n^{-2/5+o(1)},\qquad n=t^{5/2+o(1)}.
 \tag{9}
\]
For raw pure ANDs of parity tests, ranks above $10t$ can be allowed entirely freely on top of this statement for the original $2^t$ candidates. Each such conjunction hits with unconditional probability at most $2^{-10t}$, before any restrictions, including when multiplied by any further condition. Dropping them has joint error at most $2^{-9t}$. The same conclusion holds with no independent groups and just the easy tree. The prefix lower strategy is available when the family of readers includes constants.

**A shorter version for parity trees alone.** If the easy tree has constant leaves, keep all the further event trees and their independence hypothesis, now on the word $(a,b,e)$, where $a,b$ have length $m'=tL^2$ and $f=e\oplus(a\cdot b)$. This costs linear work in $m'$ and gives $n^{-1/2+o(1)}$ by the same sieve without the external correlation theorem. Indeed all Walsh coefficients have magnitude at most $2^{-m'}$ by averaging over $b$ first, which pins $a$. On any nonempty affine cell of codimension $d$ the conditional mean of the sign is bounded by $2^{d-m'}$, by expanding its normalized indicator as the sum of $2^d$ signed characters from the equation span. For $d\le 1+10t(H+1)$ this pays for (7) with superpolynomial slack. The longer construction (2) addresses the problem that (3) itself could contain the inner product as a single polynomial of degree two. For example the MOD root over coordinatewise ANDs computes it exactly.

**A conditional cascade at all primes by fractional selection.** Here is another, one-sided sufficient condition with *no private rank or total output count cap*. Use the separate [58X Loop 2 product bound](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md) as an imported lemma, including its correlation input. Take $H=1000L$, $T_*=(t+1)H$. With its balanced XOR-of-majorities words of cost $T_*^{1+2\max(0,d-3)+o(1)}$, the lemma gives absolute fiber gap $\le2^{-6T_*}$ for every product of at most $2H$ polynomial-size depth-$d$ readers over a fixed prime. The following use has no requirement of conditional independence.

In each comparison choose weights $\pi_i\in[0,1]$ on old candidates, depending on the fixing but independent of the remaining word. Write $S$ for the set of firing indices as a function of that word. A sufficient condition is
\[
 \mathbb E_{\rm old}\left[
   [S\ne\varnothing]\prod_{i\in S}(1-\pi_i)
       +\sum_{J\subseteq S,\ |J|=H+1}\prod_{i\in J}\pi_i\right]=o(1/t).
 \tag{9a}
\]
Indeed independently include each candidate with probability $\pi_i$. For the number $Y'$ of included hits, the alternating OR polynomial $\sum_{h=1}^H(-1)^{h+1}\binom{Y'}h$ minorizes nonemptiness everywhere since $H$ is even. Its deficit from included nonemptiness is at most $\binom{Y'}{H+1}$ by the partial binomial identity. Averaging gives exactly the first loss and at most the second loss in (9a) on the old fiber, with **no** cost from bad lists on the new one. The absolute coefficient sum of the averaged minorant is at most $(1+2^t)^H$. Thus (1) gives
\[
       \mathrm{value}=(2+o(1))/t
            =n^{-1/(2+2\max(0,d-3))+o(1)} .
 \tag{9b}
\]
In particular at $d\ge3$ the denominator is $2d-4$. Constant prefix filters satisfy (9a) by choosing one representative whenever the fixed list is nonempty.

For example if on every positive old input the fractional load $\sum_{i\in S}\pi_i$ lies in $[10L,20L]$, the two losses are bounded by $e^{-10L}$ and $(20e_{\rm nat}L/(H+1))^{H+1}$. The criterion allows arbitrarily many additional hits of zero weight and also arbitrary duplication of useful events by splitting weights under this load condition. One may have exponentially many distinct counts, for example by adding groups of sizes $2^i$ gated by independent spare word bits to a constantly firing group of size $10L$. Conversely let a fair bit activate all $K=2^j$ candidates half the time, and otherwise activate just the one given by a uniform $j$-bit index. Independent spare bits suffice and these are small tests. The first loss forces the average weight to be $1-o(1/t)$, so at least half the weights exceed $1/2$ eventually. The second loss is then at least $\binom{\lfloor K/2\rfloor}{H+1}2^{-H-2}$, huge at $j=\lfloor t/2\rfloor$. Thus even a very simple OR presentation need not satisfy (9a). Spare fair bits in these examples can be appended at negligible cost. This is a test of that sufficient condition, not a lower bound against alternative presentations.

**Hostile overlaps.** The ordinary switching step for unrestricted AND roots gives a union of guards times *arbitrary* affine systems. One can drop a system of rank $>C't$ at cost $2^{-C't}$ per term and union bound with $C'$ chosen after the guard enumeration. But there is no general independence conclusion. Even pairwise independent sketches can break the moment identity. Take independent uniform $r$-bit sketches $A,B$ and use $A,B,A+B$. All pair laws are products, yet the three zero events intersect with probability $2^{-2r}$ instead of $2^{-3r}$. One small cluster could be put into the tree. On the actual cube, take all $2^r-1$ nonzero binary combinations of $r$ independent $r$-bit blocks. The mean number vanishing is $1-2^{-r}$, yet the avoidance probability is $\prod_{i=1}^r(1-2^{-i})$ by invertibility, bounded by $21/64$ for $r\ge3$, whereas independent avoidance tends to $1/e_{\rm nat}$. To fit the raw budget take $r=\lfloor t^{2/3}\rfloor$ and uniformly random dense independent block rows. The combined rank $r^2$ exceeds $tL^3$ and all nonzero combinations have weight $\Omega(m)$ with high probability. Thus neither the direct moment substitution nor conditioning on every direction is justified. This is a failure of those rules, without a claim that the example distinguishes (2). No unrestricted depth-two or higher-depth cascade follows.

## Loop 4 · Simultaneous formula shrinkage with private heavy variables

Reset parameters. Let $0<\epsilon<1$, $\gamma=2$ for De Morgan and $1$ for the full binary basis. Put $\delta=\epsilon/100$, $r=\lfloor m^\delta\rfloor$, $t=\lfloor m^{\delta/4}\rfloor$ and let $F$ be **any** Boolean table on $r$ bits with a circuit of size $O(mr^2)$. Use the balanced word
\[
             f(z,e)=e\oplus F(Az),\qquad n=\Theta(tmr^2).
 \tag{10}
\]
Here $z$ has $m$ bits. Choose binary $A$ so a uniform set of $2r$ columns misses rank $r$ with probability at most $2^{-r}$. Indeed for uniform independent entries the expected probability is at most $(2^r-1)2^{-2r}$. In particular $A$ has rank $r$. The size budget includes the address XORs. Let $\mathcal O_\gamma(s,h)$ be the OR of at most $2^h$ formulas in the indicated basis with at most $s$ leaves apiece on just $r$ bits. For $F$ write $\Delta_\gamma(s,h)$ for maximum absolute sign correlation with this class on the uniform address, allowing constants. Let $\Gamma$ denote the analogous maximum for $f$ on the full word against an OR of $2^t$ arbitrary formulas of size $n^{\gamma+1-\epsilon}$. There is a constant $C_\epsilon$ such that for large $m$
\[
 \tfrac12\Delta_\gamma(\lfloor m^{1-\epsilon}\!/\log m\rfloor,t-1)
       \ \le\ \Gamma
       \ \le\ \Delta_\gamma(\lceil m^{1-\epsilon/3}\rceil,C_\epsilon t)+2^{-2t}.
 \tag{11}
\]
For the left side use a test on $e=0$ and a constant on $e=1$ chosen to maximize the absolute correlation. This gives at least half the unpadded $\Delta_\gamma$, or more exactly $(\Delta_\gamma+|\mathbb E(-1)^F|)/2$ as the padded quantity. Each address literal costs $O(m^\gamma)$ leaves by balanced parity trees. Include a pad literal in each term and one extra term if needed. This lifting is a statement about the OR comparison, not a construction of successful isolators. For the upper bound we will shrink all formulas on the same final live set. No count, graph, address-degree or shared syntax assumption is made.

**Batch bound.** Use [Tal, Theorem 1.2](https://eccc.weizmann.ac.il/report/2014/048/download/#page=3) for De Morgan only, expected restricted minimum leaf size $O(\lambda^2 s+\lambda\sqrt s)$ at density $\lambda$. The following details specify how to use this input with repeated occurrences. At envelope $S$ and current size at most $S$, first branch on all variables of frequency $>S/t$ in this formula, at most $t$ variables. Simplify deterministically. These variables are marked for this path but kept in the global sampling pool. Freeze them only inside this branch. For an independent density-$\lambda$ restriction on the pool there is an exact new formula obeying
\[
 \Pr[s'>C_0\lambda^\gamma S]\le \exp(-c_\lambda t)
 \quad(S\gg t,\ \lambda\text{ fixed}),
 \tag{12}
\]
with $C_0$ absolute. For the full basis count surviving leaves. For De Morgan push negations down and cut into pieces as follows, as in [58X, Loop 3](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md). At each lowest subtree reaching $b=\lceil\lambda^{-2}\rceil$ leaves replace it by a port. Each cut removes at least $b-1$ leaves, counting ports, and gives a piece of size at most $2b$. In each piece including the final remainder, split off the forks where two port paths meet. The segments and hanging ordinary subtrees together form $O(1+\#\text{ports})$ pieces with at most one port. The total number is $O(1+S/b)$ since each port occurs once in a parent piece. A one-port formula is $G(0)\vee(y\wedge G(1))$ by monotonicity in its port. Thus the sum of the two restricted sizes pays for reassembly with just one descendant occurrence, and pure forks cost no leaves. Constants are propagated for free. Costs are bounded by $4b$ and their expectations sum to $O(\lambda^2 S)$ for $S\ge b$, by Tal on the individual pieces. One may keep the trivially restricted formula if smaller.

Each independent restriction symbol enters at most $R=\lceil S/t\rceil$ costs. For costs $0\le Y_i\le M_0$ with $M_0=4b$ or $1$, Hölder in one symbol at a time with ones to fill unused factors gives
\[
 \mathbb E\exp\!\left(\sum_i Y_i/(M_0R)\right)
 \le\prod_i(\mathbb E\exp(Y_i/M_0))^{1/R}
 \le\exp\!\left((e_{\rm nat}-1)\sum_i\mathbb E Y_i/(M_0R)\right).
 \tag{13}
\]
The last step is the chord bound. Markov gives (12). Use instead exactly $\lfloor\lambda l\rfloor$ survivors among $l$ locations. Conditioning on that binomial count costs $O_\lambda(m)$ at most, since a mode has mass at least $1/(l+1)$ and the chosen count is at most one below a mode with adjacent ratio bounded for large $l$. Outside the pool the values were already fixed.

**Ensuring an exponential tail large enough for the whole OR.** In (12) lower the frequency cutoff to $S/(K t)$ for a sufficiently large fixed $K=K_\epsilon$. The exponent becomes $c_\lambda Kt$ and the number of marks added is at most $Kt$. Choose $\lambda<1/16$ sufficiently small that $C_0\lambda^\gamma\le(\lambda/2)^{\gamma-\epsilon/8}$. Start at $S=m^{\gamma+1-3\epsilon/4}$, which dominates the given leaf budget by (10), then multiply by $(\lambda/2)^{\gamma-\epsilon/8}$ per stage. Stop just before a batch would fall below $2r$ and trim uniformly to $2r$. The envelope before trimming is at most
\[
        m^{\gamma+1-3\epsilon/4}
            (O_\lambda(r)/m)^{\gamma-\epsilon/8}\le m^{1-\epsilon/2}.
 \tag{14}
\]
Indeed every pool ratio is at least $\lambda/2$. The envelope is always $\gg t$ since the number of batches is at most $\log_{1/\lambda}(m/(2r))$ and for $\lambda$ small the extra exponent from the factor $1/2$ is less than $1/8$. Enlarge $K$ after fixing $\lambda$.

Follow only the branch reached by a uniform complete input and the sampled nested pools, for each original formula. Given the history, all unexposed bits in the pool are fair. Previous heavy bits still live are already fixed locally. Every batch uses a fresh uniform subset independent of this history. If at most $Kt$ marks are still live before a branching, after it there are at most $2Kt$. The probability of retaining more than $Kt$ in the next pool is at most $2^{2Kt}\lambda^{Kt}$ by the subset bound. The final trim adds no marks. Together with (12), union over stages and the $2^t$ actually reached paths costs less than $2^{-4t}$ for large $K$. This is not a union over guesses for the heavy bits.

For a given restriction reconstruct the entire OR by replaying each private branching algorithm. Frozen heavy answers are forced. Record surviving heavy answers as literal guards. Omit branches that exceed an envelope or live mark limit. Every successful branch along this replay used only its heavy answers and the intermediate fixed bits. A rule inspecting other live values to decide whether to omit the branch would invalidate this step. There are at most $2^{Kt}$ successful leaves per original formula, by the binary tree of guesses still live at the end. A position is branched on at most once per path, and suppressed guesses are fixed by the final restriction. The resulting global error is at most $2^{-4t}$ on the joint experiment, with no false positives.

Finally, except for the rank failure in (10), freeze all but an independent column basis among the $2r$ positions, selected by locations. Rewrite every remaining literal including guards as an affine address bit at $O(r^\gamma)$ leaves by the inverse basis. Since $(m^{1-\epsilon/2}+Kt)O(r^\gamma)\le m^{1-\epsilon/3}$ eventually, averaging over the free addresses and both fixed pad cases proves (11), charging twice the joint error and the rank failure. A $\Delta_\gamma=o(1/t)$ at the upper parameters would now give polynomial-decay isolation by (1).

**Adversarial test of this reduction.** For the specific 58X choice $F(a)=\pi(P(a))$ on $\mathbb F_{2^r}$ with $\deg P<m$, Frobenius powers are binary linear, and $a^i$ is a product of $\mathrm{wt}(i)$ such powers for $i>0$. Thus the ANF has degree $\le\lceil\log m\rceil$ and at most $(r+1)^{\lceil\log m\rceil}=2^{O(\log^2 m)}$ monomials. Each monomial is a tiny formula in either basis. Replacing the residual OR by arbitrary XORs, as would happen upon taking a worst-case linear combination of its entries, admits perfect correlation even with the smaller list budget $2^{t-1}$. This holds for every polynomial table in that construction. It does not turn that XOR into an OR. The remaining question is a global OR lower bound on the small cube. Per-formula table correlation and (11) alone do not establish it.

There is also a conditional formula consequence of (9a) at the budgets in (10). For the particular hard polynomial table of [58X Loop 3](../seam_58x_depth2_ac0p_past_third_and_superquad_formula_isolation/SEAM_REPORT.md), use its distance-$m/3$ address choice and its product gap directly, independently of the random-column choice for (11). A product of $H$ formulas has size at most $H n^{\gamma+1-\epsilon}\le m^{\gamma+1-\epsilon/2}$ eventually. The imported gap $2^{-r/6}$ absorbs $(1+2^t)^H$ because $tH=o(r)$. This gives polynomial decay under (9a). It does not resolve the global question for unrestricted formulas.

## Loop 5 · Binary codes from an algebra with just two square-zero letters

**Goal and provenance.** We need three binary linear spaces $A,B,C$ of length $N$ with positive constant rates for $A,B$, positive relative distance for $C$, coordinatewise $A*B\subseteq C$, simultaneous transitivity, and bounded-weight bases for $A^\perp,B^\perp$. Following the coset idea in [Li, §§1.1 and 3](https://arxiv.org/pdf/2612.16305v1#page=7), drop the local testability objective and the auxiliary direction used there. The following proof uses no code, expander, or lifted-code theorem.

Choose a large fixed $s=2^h$, $q=s^6$, $K=\mathbb F_s\subset Q=\mathbb F_q$. These fields can be taken as the roots of $X^s-X$ and $X^q-X$ in a splitting field of their product. Splitting is obtained by successively adjoining a root via quotient by an irreducible factor. The two individual derivatives are one, and the Frobenius identities give closure under addition, products and nonzero inverses and the inclusion. For $d\le24$ let $D_d$ consist of binary functions on $K^d$ of even sum on every affine $K$-line. For $1\le d\le24$ we have
\[
       \mathrm{rate}(D_d)\ge 1-(1-2^{-120})^{\lfloor h/5\rfloor}
             \ge 11/12,\qquad
       \mathrm{dist}_{\rm rel}(D_d)\ge 1/s .
 \tag{15}
\]
Choose $h$ large enough for the second rate inequality throughout. For distance, all lines through a nonzero point need another support point and otherwise are disjoint. For rate the binary check matrix has unchanged rank over $K$ by elimination. The monomials with exponents in $[0,s-1]$ are a basis over $K$ by successive univariate interpolation. Keep a monomial if its $d$ exponents all have zeros in some common aligned block of five binary digits. The discarded fraction is at most the failure term of (15) by independent blocks. Upon substitution of a line each resulting power of the scalar has exponent $b$ equal to a sum of binary submasks of the original exponents, by expanding Frobenius factors. Cyclically rotate all $h$-bit masks to put the zero block on top. This multiplies their sum modulo $s-1$ by a power of two. If $b>0$ the rotated sum is positive and at most $24(s/32-1)<s-1$. Hence $b$ is not divisible by $s-1$. Its power sum vanishes, since some nonzero scalar has $b$-th power different from one by reducing the exponent and counting roots, and multiplication by it permutes the field. The constant sum vanishes in characteristic two. This proves (15). Using total degree below $s-1$ in 24 dimensions instead would give far too small a rate for the next union of constraints.

**Lengths.** For $a\ge3$ take the associative algebra over $Q$ with basis the empty word and all alternating words of lengths $1,\dots,a$ in $x,y$. Concatenate, giving zero for a repeated neighbor or excess length. This is a quotient by a monomial ideal. Index $3$ by $3$ matrix units cyclically, write $e_{ij}(b)=I+bE_{ij}$ for $i\ne j$, and set
\[
 U_i=\{e_{i,i+1}(\alpha x+\beta y):\alpha,\beta\in Q\},
 \quad G_a=\langle U_1,U_2,U_3\rangle,\qquad N_a=|G_a|.
 \tag{16}
\]
Truncating by one length gives a surjection for $a>3$ with kernel at most $q^{18}$, since only two coefficients per matrix entry are lost. The lengths are unbounded. Put $c=x+y$, so $c^j$ is the sum of the two alternating words of length $j$ for $1\le j\le a$. The commutator of $e_{ij}(b),e_{jk}(d)$ at distinct indices is $e_{ik}(bd)$ by multiplication. Obtain $e_{32}(c^2)$ from indices $31,12$. From $e_{12}(\sigma c^j)$ commute first with $e_{23}(c)$, then with $e_{32}(c^2)$ to obtain $e_{12}(\sigma c^{j+3})$. The independent lengths $1\bmod3$ already give unbounded size. Fix $a$ below and write $G,N$.

**Local constraints.** Index coordinates by $g\in G$. On each left coset $gU_i$, in the coordinates $(\alpha,\beta)$ from (16), require $A$ to depend only on $\alpha$ and belong there to $D_6$ using $Q\simeq K^6$. Require the symmetric condition in $\beta$ for $B$. For $C$ require every row and column separately to belong to $D_6$. Different origins translate the coordinates, so the conditions agree. All codes are invariant under left translation. Products and their sums belong to $C$. A nonzero local $C$ view has support fraction at least
\[
                          \delta_0=s^{-2}
 \tag{17}
\]
by a nonzero row and then its nonzero columns. Every local check has weight at most $q^2$. A basis chosen from the check rows spans the dual by elimination. Simply subtracting all local check counts globally would give a useless bound for the rates.

**Planting on a quotient.** Set $Y_j=yE_{j,j+1}$, $X=xE_{i,i+1}$ for a fixed type $i$. The subgroup $H=\{I+Y:Y\in\mathrm{span}_Q(Y_1,Y_2,Y_3)\}$ has size $q^3$ since all $Y_jY_k=0$. Work in the ambient vector space of functions constant on right $H$-orbits $gH$, of dimension $N/q^3$. This is exactly the required invariance in the $y$ direction at all types. For a single type $i$ let $H_i=\langle H,I+QX\rangle$. I claim that its elements have the unique normal form
\[
 (I+Z)(I+Y),\qquad
 Z\in W_i=\mathrm{span}_Q\{X,Y_{i-1}X,XY_{i+1},Y_{i-1}XY_{i+1}\}.
 \tag{18}
\]
Indeed all products of two displayed $Z$ basis matrices vanish. Two occurrences of $X$ on a path need two intervening $y$ steps to return to its row, and $y^2=0$. Conjugation by $I+Y$ sends $X$ to $X+YX+XY+YXY$. These conjugates span $W_i$ by taking the two incident coefficients independently in $\{0,1\}$ and differencing. They generate all $I+Z$ by scalar multiples and the zero products. Moving the $H$ factors right proves existence. The four words are independent even at $a=3$, and the degree-one $y$ terms recover $Y$, giving uniqueness.

Inside each $gH_i$, after quotienting by $H$, the coordinate $Z$ ranges over $Q^4$. Right multiplication by $I+\alpha X$ translates it by $\alpha(I+Y)X(I+Y)$. For this type it suffices to impose $D_{24}$ on the $Z$ table in each block. Indeed every $K$-line in $\alpha$ maps to a $K$-line there, and the $\beta$ component is an $H$ translation. A different choice of origins per block is harmless, since we need only a sufficient space. Hence each type costs at most $1/12$ of the ambient quotient dimension. Intersecting three such spaces and interchanging $x,y$ for the other code gives
\[
                  \dim A,\dim B\ \ge\ 3N/(4q^3).
 \tag{19}
\]
The quotient before imposing these large spaces is essential. The constraints of independence of one coordinate alone already cost most of the original $N$.

## Loop 6 · From the two-letter link calculation to perfect adaptive privacy

**Local mixing.** Write $K_i=\langle U_j,U_k\rangle$ for the two types different from $i$. Consider $K_3$ by cyclic symmetry. It consists of upper unitriangular matrices with entries $A',B'$ in $\langle x,y\rangle_Q$ at $12,23$ and $C'$ in $\langle xy,yx\rangle_Q$ at $13$. This follows by multiplication and the commutator identity. Right $U_1$ and $U_2$ orbits in this group are labeled respectively by $(B',C')$ and $(A',C'-A'B')$. For uniform independent coordinates, the correlation between centered functions of the two labels is bounded in absolute value by $\eta=q^{-1/2}$ times their two quadratic norms.

To see this, expand in the last coordinate in the orthonormal signs $(-1)^{\psi(c_1 w_1+c_2 w_2)}$ for $c\in Q^2$ and any fixed nonzero binary linear functional $\psi$ on $Q$. Orthogonality follows by translating by a point with negative sign. The zero mode gives just the product of means. A nonzero mode gives the kernel
\[
 M_c(A',B')=(-1)^{\psi(c_1 A'_x B'_y+c_2 A'_y B'_x)} .
 \tag{20}
\]
Two rows are orthogonal unless all active coordinates of $A'$ agree, in which case they coincide. With averaging normalization the squared operator norm is $q^{-|\mathrm{supp}(c)|}$ by these equal-size diagonal blocks. Cauchy–Schwarz across modes proves the claim, also inside every translate. The single-coordinate modes rule out replacing $\eta$ by $q^{-1}$.

**Global mixing without an expansion theorem.** A vertex is a typed coset $gK_i$. Draw a uniform $g$ and a uniform permutation of the three types, giving vertices $V_1,V_2,V_3$ in that order. Let $P$ take the conditional mean at $V_2$ given $V_1$. It is self-adjoint by symmetry. The graph is connected since multiplying $g$ on the right by any generator keeps two vertices of the triple, and generators reach the whole group. Hence the eigenvalue one has only constants, by averaging at a maximum. Conditional on the first vertex, fixing the order of the other two types, their labels are functions of the two orbits in the preceding calculation because $K_i\cap K_j=U_k$ by inspection of the entries. For the same function $g_0$ at both neighbors, let their conditional means be $a_1,a_2$. Their mean product is at most $a_1a_2$ plus $\eta$ times half the sum of conditional variances. Since $a_1a_2\le((a_1+a_2)/2)^2$ and $(a_1^2+a_2^2)/2$ bounds that square from above, averaging gives
\[
 \langle g_0,Pg_0\rangle\le(1-\eta)\|Pg_0\|^2+\eta\|g_0\|^2.
 \tag{21}
\]
For every nonconstant eigenvalue $\lambda<1$ this means $\lambda\le\eta/(1-\eta)$ by factoring the quadratic. Only an upper bound is needed.

**Distance.** For a nonzero $C$ word mark its supporting group elements, all meeting $U_i$ cosets and all meeting vertices. In a marked vertex let $u,v$ be the fractions of marked orbits of the two types there and $w$ its marked point fraction. Every such orbit lies entirely inside the vertex. By (17), local mixing and containment in both marked orbit sets,
\[
       \delta_0\max(u,v)\le w\le uv+\eta\sqrt{uv},
       \qquad \min(u,v)\ge\delta_0-\eta .
 \tag{22}
\]
Every marked orbit forces the neighboring vertex to be marked. Thus a random neighbor of a marked vertex is marked with probability at least $\delta_0-\eta$. If the vertex density is $\alpha$, (21)'s eigenvalue bound on the centered indicator gives $\alpha\ge\delta_0-\eta-\eta/(1-\eta)$. Averaging $w$ yields
\[
         d_{\min}(C)/N\ \ge\
         \delta_0(\delta_0-\eta)(\delta_0-\eta-\eta/(1-\eta))
         =:\Delta>0
 \tag{23}
\]
since $\eta=s^{-3}$. Merely showing that one marked orbit exists gives no such lower bound.

**Selector and costs.** For $M$ data pairs, take the first $a\ge3$ with $(3/(4q^3))^2 N_a\ge M$. Thus $N=O(M)$ by (16), with enormous absolute constants. Choose information sets for $A,B$ by independent columns of their generators. The expected size of the intersection after a uniform left translation of the second is the product of their sizes divided by $N$. By transitivity and (19) take $M$ common independent sites $I$. Use $J$ for zero extension. Write $H_A,H_B$ for independent sparse check bases from Loop 5. Extend $I$ to an information set of $A$. Force $H_AX=0$, put the $M$ selector bits $x$ at $I$ (repetitions of a tag are allowed), and pin zero at the extra information sites. Thus $X$ is unique.

Draw independent uniform $a_0\in B^\perp$, $h_0\in C^\perp$ and print two records per coordinate. For binary data $d_0,d_1$ put $D=d_0+d_1$. Use selected products only and require
\[
 z_c=a_0+c h_0+Jd_c,\quad v_i=z_{X_i,i},\qquad
 H_B^\top w=v+Jy,\qquad y=d_0+D*x .
 \tag{24}
\]
The last identity is a consequence, not a check requiring both data. Indeed $h_0*X$ annihilates $B$. Thus $v+J(d_0+D*x)\in B^\perp$. No nonzero word in $B^\perp$ is supported on $I$ by independence. This forces $y$, and $w$ is unique by row independence. Keeping redundant checks as coefficient variables could double the witness count.

For a printed bit gate its own wire by the selector literal. When selected impose equality to the signed pinned bit by two guarded implications and otherwise force zero. Add the two gated bits afterwards. All other XORs, checks and incidence sums cost constant work per incidence, including dense columns by chains. A subsequent deterministic verifier uses only $y$. Every intermediate check value is forced. For fixed description all selector trace coordinates are affine in the tag, including the unique linear-system solutions. Local status traces on legal one- or two-point sets preserve this property. A changed data bit flips exactly the two sign copies at its own systematic record. If the label was inactive all old tags select the other record. Keeping both masks fixed therefore preserves **every wire** of every old witness simultaneously. Siblings selecting the new word now receive it intact and pass if the remaining choices are legal. Independent masks preserve the fair-child law.

**Full-witness law.** Fix a tag independently of masks, conditional on the data. Its selected $v$ is uniform in $B^\perp+Jy$, independently of $h_0$ by translation. The trace is determined by this and the tag. Opposite records equal $v+h_0+JD$. The projection of $C^\perp$ on fewer than $\Delta N$ coordinates is onto, since a missing projection would give a nonzero annihilator supported there in $C$. Consequently the entire trace and answers on any such set of clause records have the same joint law for data agreeing on the chosen $y$. Fixing sampler coins and a transcript specifies its indices and answers, including repeats, giving the adaptive statement. Integrate over the common active-word laws for a compatible fixed tag. This covers a uniform legal witness with fair forced labels. It does not cover choosing a tag after examining masks, querying parities of records for free, or comparing two descriptions.

For verifier cost $G_0$ split each printed bit into $R=1+\lceil G_0/N\rceil$ bits of prescribed XOR, by independent uniform zero-sum splits plus the value in the first share. Gate before summing. Selected splits are uniform given their sums and every partial opposite split is independent of its sum. Fewer than $R\Delta N$ queried records complete opposite splits at fewer than $\Delta N$ sites. The preceding law applies, with changes only in the first share at upgrades. Total cost is $O(M+G_0)$ and the radius is a constant fraction of that budget. For constant word length this gives **$\Theta(t)$ variables and clauses**. The all-free face already needs at least $t$ variables and the singleton face requires every variable to occur. This closes C. With masks fixed, changing signs still depend on at most one source bit apiece, so (9) and (11) survive the compilation at constant-factor cost. This privacy theorem by itself gives no bound on an OR whose readers see the full description.

### Reproduction and limits of the checks

From the repository root run

```sh
p=rhofloor/sketches/blueprints/seam_64x_moonshot_unrestricted_ac0p_and_formula_isolation/probe_seam64x.py
taskset -c 4 python3 "$p"
taskset -c 4 python3 -O "$p"
taskset -c 4 ./tools/mutate "$p" --seed 64 --limit 10 --check-opt --data-checks
taskset -c 4 ./tools/mutate "$p" --seed 64 --limit 10 --check-opt
```

The final probe has SHA-256 `9d9f06f62ad3b84f8bbe25c166364b3a6e71a5dd165d913fa7f8eba4d12d6660`. Both ordinary runs exited zero and the audit baselines had empty stderr and identical 474-byte stdout with SHA-256 `cf1040d7be394cdf4dffa842ea540bc54904e23f9ac37682210b988e0943db81`.

* The inherited 63X paired-law regression checks 8,160 entries including the shifted and unshifted single-mark orientations, both diagonal orientations, the pointwise residual probabilities and signed mark weights through four prefix bits. The simulation test enumerates all 4,096 pairs of tables with three points per fiber, including the exact one-error gap and the four-step weight in (1).
* For three disjoint binary bases every inclusion probability through order three is checked, with 33 final bases. For two votes the paired-location law is checked on all masks and all nonzero combinations. In the conditioned five-bit example the 192 choices of allowed key and two retained bits split into 12, 108 and 72 of ranks 0, 1 and 2. The probe compares all corresponding vote fibers after elimination with direct convolution. The seven dependent zero tests have counts 0, 1, 3 and 7 with multiplicities 168, 294, 49 and 1. It checks the truncated-sieve error on all inputs, the weighted minorant for all 32 firing sets against all 32 samples with five unequal weights, and every Walsh coefficient for three-bit inner product with a pad.
* The private branching example has 120 joint negatives, 41 omitted positive paths at the OR level and 159 preserved positives. A separate eight-address field table checks the exact ANF and its XOR replay.
* The binary line check on the 16-point plane over the four-element field has 20 lines and rank 9. The 128-element block at two verifies generation, normal forms and every local right action. A fourth-length commutator tests length growth. The four-element link checks the 4,096 incidences, both marginals and all mode Gram matrices. These small fields test identities independently of the large-constant inequalities.
* The asymmetric seven-position fixture checks every projection through size three, including the first three leaks. Its 64 adaptive laws give 6,144 keys in total, compared key by key with a coset oracle including repeats. All 8,192 legal upgrades check the changed record, the complete old trace and sibling feasibility on both sides. Parity-chain states are reconstructed independently. Partial three-share laws are exhaustive. The fixture uses small binary matrices, separately from the coset construction.
* The data hook replaces sampling of source edits. **15/15** damages failed their designated first obligations in both modes. The separate final source sample killed **10/10** by exception in both modes out of 1,411 available edits. Two earlier samples each had one survivor. Replacing a square product by bitwise union preserves the generated square span here, so I added the exact product entries. Altering a partial-sum mask could be missed when the oracle reused the same wire trace, so I added independent step-by-step reconstruction. Ten further in-memory source edits, including both original survivors, a wrong sign in the fractional minorant, a stale sibling and an incorrect simulation penalty, raised validation errors in each mode. These finite checks and sampled mutations cannot establish the asymptotic estimates or solve the remaining unrestricted OR problems.
