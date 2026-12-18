# Seam 53W · Joint partial sums and moves inside a common fiber

Stage 1 manuscript for audit. [Standalone checks](probe_seam53w.py). All counts and errors refer to the uniform cube. Logs are binary. A pair query can ask for any Boolean combination of two outputs, filtered by a constant number of input parities. All algorithms are deterministic. The general bit-time bound is $2^{n-\Omega(n^a)}$ for a fixed $a>0$.

## Results

* **Exact pair counting with arbitrary independent top weights.** Each prediction reads its own block and a common additive summary of up to $n/8192$ bits. With perfect predictions given as the gates themselves, two independent partitions and two summaries allow $2^{(1-\Omega(1))n}$ time. With up to $n^{2-\epsilon}$ errors per input the bound above holds, including verification. There exist $\lfloor n^{11/4}\rfloor$ distinct signed majorities **at cutoff zero**, every coefficient of magnitude one, with perfect predictions and $\Omega(n^{9/4})$ changes between every two different inputs. All one-block predictors fail even in mean. Conversely some banks of the same size at the same cutoff defeat even arbitrary summaries of that length with private blocks.
* **Pair CAPP with arbitrary independent top weights.** Group the rows by *equal values of several forms*, then anchor within each group. Equation (4) below survives arbitrary choices of the free coordinate set with constant loss in expectation, even for a growing move size. One consequence permits $n^{11/4}$ fully dense signed majorities with independent changes to any $n^{2/3}$ signs per gate from a bank of $n^{1/25}$ shared directions. No home blocks are needed. This is a different sufficient condition from exact counting.
* **Depth three with independent top weights.** The same method permits $\lfloor n^{2.9}\rfloor$ distinct shifted quadratic parities with quasipolynomially many dense, relevant bottom cutoffs per middle gate. Every nonzero fixed translation disagrees on half the inputs of each gate. Even an adaptive move of distance up to $\lfloor n^{1/50}\rfloor$ changes a constant fraction of the bank at **every** point. A different explicit bank of comparable size forces at least $3/8$ of its gates to change between **any** distinct pair. This rules out even unlimited adaptive moves with a sublinear changed fraction.
* **Mixed observations.** For a scalar, an auxiliary residue and coprime primes, (7) gives an exact width for aligned color counts. In dimension $d$, $b$ joint bits versus $b$ separate binary experiments give factors $2^{b/d}$ versus $(1+b)^{1/d}$ at the level of powers. The cost of obtaining these data matters. No extra modular predicate is presumed free.
* **Transfer.** One advice-free language in $\mathrm E^{\mathrm{NP}}$ has constant uniform error hardness infinitely often against any fixed finite union of the pair classes below at the stated description bound. The examples separate accounting criteria on the given representations. They do not lower-bound the complexity of those particular example functions.

The unrestricted $n^{5/2+\delta}$ pair problem and unrestricted polynomial-size depth three remain open in this work. A supplied common summary, sparse changes from shared directions, or small conditional disagreement really is required by the corresponding argument. In particular, the signed rows above cannot all be chosen independently from the full cube without a condition.

## Starting points and conventions

The initial `gauge hunt thr` left the independent pair problem open. `join match 50W` flagged the cost of joint observations. `recall show a473885962d6` returned the December 18 Lee abstract, discussed in Loop 6. The unrestricted reference point is [Chen, Tal and Wang, TR26-039, Theorem 6.1 and Corollary 6.2](https://eccc.weizmann.ac.il/report/2026/039/download/). We build on [50W, Loops 2 and 5](../seam_50w_beyond_n52_thr_thr_and_unrestricted_depth3_tc0/SEAM_REPORT.md) and [52W, Loops 2–6](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md), including the binary counting primitive, comparison by fingerprints, the prime-box theorem and the advice-free transfer. [Nag's manuscript](https://github.com/devnag/wire4_gate3/blob/main/paper/paper.tex) is background on localization, integer multiplicities and the transfer. We do not charge a free top weight by its magnitude.

Use the description convention of 52W. With $\lambda=\lceil\log(n+2)\rceil$ set $S(n)=2^{\lambda^{\lceil\log\lambda\rceil}}$. Allow explicit descriptions up to $S(n)$ for hardness and $S(O(n))^{O(1)}$ for algorithms, including all certificates, weights, lists and wires. This includes every fixed quasipolynomial eventually. All power parameters are fixed rationals, $0<\epsilon<1/10$, upper bounds rounded down. Use integer arithmetic for comparisons and sufficient signed widths. Biases use $\ge$. Clear rational denominators. For unrestricted real thresholds on Boolean inputs one can shift to a strict gap on the finite domain, scale to unit margin, take a basic feasible point after splitting signs and clear determinants, as in 52W. This gives $O((f+1)\log(f+2))$ bits per entry at fan-in $f$. Structural coefficient conditions refer to the displayed representation. Nonuniform choices of top weights never require preserving their digits.

## Loop 1 · Make the weighted sum split after two short messages

Write $F=[\sum_i w_i h_i\ge\theta]$. Each $h_i$ may be an LTF. More generally allow a fixed-depth AND/OR/NOT circuit on LTFs, input parities and block-local bits, or a middle threshold of any number of block-local bits and constantly many such global bits or chains of cutoffs as in 52W. A chain means an arbitrary weighted sum of increasing threshold tests on one linear form. Sort and merge equal cutoffs. Each bit of its prefix-sum word is a union of intervals, so it costs one shallow global word regardless of chain length. Each local bit is any explicit Boolean circuit on a single block. The whole circuit uses one partition into at most 64 blocks of size $\le n/32$. Gates without a block condition may use a dummy partition. The two outputs need not share partitions.

Supply an affine sum $L(x)=c+\sum_j x_j\ell_j$ in a product of cyclic groups, with total binary width at most $n/8192$ (sum of ceiling logs). Exact bounded integer sums use a modulus larger than the span and the appropriate offset. The prediction is
\[
       g_i(x)=G_i(x_{B_i}, L(x)),\qquad r_i=h_i-g_i,                \tag{1}
\]
where $G_i$ is an arbitrary explicit circuit, $B_i$ any one block. The whole word $L$ may be needed at every gate. Constants are allowed. This is a succinct predictor description, with no need to list all messages. Here are two exact algorithms.

**Choosing sides.** State the algorithms on $q$ remaining variables after fixing any coordinates, $q\ge n/4$, allowing block size $q/8$ and width $q/2048$ per circuit. Work also after putting aside $o(q)$ special coordinates. Color each block of each partition independently red or blue, treating even identical partitions as separate. Take red-red coordinates for one side and blue-blue for the other. The expected product of sizes is at least
\[
       (q-o(q))(q-o(q)-2q/8)/16>q^2/32.
\]
Indeed a pair of coordinates in distinct blocks in each partition has probability $1/16$ of the specified colors. Enumerate the constantly many colorings and trim to sides $U,V$ of size $s=\lfloor q/32\rfloor$. No block meets both. Enumerate everything else outside the group of rows being printed.

Send the partial sums on $U$ and $V$ for **both** circuits. There are at most $2^{q/512}$ joint guesses. After fixing the other bits and these guesses every $g_i$ can be evaluated on one side. Thus $\sum w_i g_i$ is the sum of two arbitrary local words, even for unrelated long weights. This also works for two rows differing only on the special coordinates with the **same** messages. A guessed partial sum is checked directly by its own side.

**Perfect format.** If the input gates are given by (1) with $h_i=g_i$, count exactly without printing. For each fixed outside assignment and message guess, retain the consistent side assignments. Split further by the finitely many local parities. Each requested pair of output values gives two weak sum inequalities on two lists of points. Reverse and shift an inequality by one to handle strict integer complements. Sweep in the first coordinate, inserting the eligible second coordinates into a sorted tree with multiplicities and subtree counts. Each query counts a suffix including ties. This costs $2^{s+q^{o(1)}}$ per guess including list preparation. The full time is
\[
                   2^{q-s+q/512+q^{o(1)}} .
\]
Use this bound also for LTFs given syntactically as local sums plus decoded common linear forms. If equality to predictors needs semantic verification use the following slower bound.

**Checked corrections.** Require at every input
\[
                        \#\{i:r_i\ne0\}\le q^{2-\epsilon}.            \tag{2}
\]
Count violations exactly and reject invalid certificates. On valid rows add the positive and negative corrections to the predicted words using clipped counts per sign and binary position. Each such count and the mismatch count has cap (2). This yields exact joint counts. We detail how the large enumeration interacts with the printer because multiplying the output time by the number of guesses would lose the saving.

Use the binary primitive of 52W Loop 4 with slack rescaled if necessary. For clarity, its applicable interface is as follows. With $g$ grouped bits fixed, leaves are local bits on the two sides. LTFs compare two signed local words, two-word addition and comparison use constant Boolean depth by carry propagation. Counts on Boolean inputs clipped at $D\le q^{2-\delta}$, followed by Boolean operations and addition of the resulting digit counts, cost base degree $O(\sqrt D)$ for a single such stage. The count layer on a path here is unique apart from Boolean operations and counts of constant cap. The radix trick groups $\lceil\log(D+2)\rceil$ positions, tabulates each block into two radix digits, then adds two shifted words. Fingerprint linear combinations over $\mathbb F_2$ and products of $q^{o(1)}$ of their bits are also allowed. For any fixed $\delta>0$ the following works for $g$ up to $q^{8a}$ with $a>0$ sufficiently small, e.g. $a=\delta/(10^6 H)$ for a fixed bound $H\ge100$ larger than the number of shallow layers.

The clipped count construction repeatedly halves the population by bounded-independent masks and uses forward differences on the short interval around twice the child count. With independence a sufficiently large even multiple of $\lfloor q^{8a}\rfloor$ one gets pointwise failure $\le 2^{-10\lfloor q^{8a}\rfloor}$ after the union bound on true inputs, seed length $r\le q^{8a+o(1)}$, and degree at most $q^{1-\Omega(\delta)}$ including the lift. These are the binary estimates proved in 52W Loop 4, using its larger grouping parameters. They only require the size before polynomial expansion to have logarithm $q^{o(1)}$ **per branch**. For each seed and row lift the resulting polynomial $V$ from characteristic two by
\[
          \sum_{i=l}^{2l-1}\binom{2l-1}{i}V^i(1-V)^{2l-1-i},
                    \qquad l=g+r+3 .
\]
Modulo $2^l$ this is a bit for every integer input by the binomial identity, including for faulty seeds. Each expanded list has size $2^{o(q)}$ after merging monomials.

**Insert the exact local selectors after lifting each branch.** Multiply each separable term by the two local equality indicators for its guesses. Concatenate lists over guesses, rows and seeds in the inner dimension. At each actual input exactly one branch survives for every seed. No failure probability is charged for a false guess and no power of the lift falls on the guess count. The combined inner dimension is $\le 2^{q/512+o(q)}\le (2^s)^{1/10}$ eventually. Even linear work per list term per side assignment for preparation fits. Use [Williams, Corollary 4.4](https://people.csail.mit.edu/rrw/acc-lbs-journal-final.pdf#page=16) on zero-one planes of the integer product, recombine modulo $2^l$, divide the least residue by $2^r$ and round. Before rounding the error is less than $1/2$ at every column. Each product costs $2^{2s}\operatorname{poly}(q)$, so the total per print is $2^{q-g+q^{o(1)}}$. This also verifies (2) on inputs producing overflow, using the overflow bit itself.

A failed shortcut is to split the raw threshold bit additively. A Boolean matrix of the form $a(u)+b(v)$ has a constant side, since differences between two unequal rows would force both rows to be constant. Already $[u+v\ge 1]$ has nonzero mixed difference. The messages remove this requirement on the original rectangle.

## Loop 2 · The zero-cut example and a converse at the same cutoff

Use even $n$, signs as inputs, and $M=\lfloor n^{11/4}\rfloor$. In the positive construction take multiples of $64W$ with $W=2^{18}$. Partition into 64 equal blocks of size $m$, each tiled by $W$-sets. Store the count of ones in every tile, with modulus $W+1$. This takes $19n/W<n/8192$ bits. For a gate choose a uniform home block, independent fair signs on its individual coordinates and one independent fair sign per **tile** elsewhere. The gate is $[\sigma\cdot x\ge0]$. Its entire outside sum follows from the shared counts. These are syntactic perfect predictions. Every variable is pivotal by setting the other signed contributions to $-1$, and the normalized largest weight is $1/\sqrt n$.

Fix two different inputs. Condition on choosing a particular home block on which they differ in $d>0$ places. Their scores are $A+C+D$ and $A'+C-D$, where $C,D$ are independent simple sign sums of lengths $m-d,d$ and $(A,A')$ are the outside contributions. Each outside variance is at most $Wn$ by summing squared tile totals. With probability at least $1/2$ both magnitudes are at most $2\sqrt{Wn}$.

* For $d<m/2$, the two cutoffs on $C$ differ unless $2D=A'-A$. No atom of $D$ exceeds $1/2$. With conditional probability at least $1/4$ the cutoffs differ and $|D|\le2\sqrt n$ by Chebyshev. Both cutoffs have the attainable parity of $C$ because $n$ is even. The smaller one gives opposite answers. At this level the probability is at least $c_W/\sqrt n$ for large $n$.
* For $d\ge m/2$, impose $|C|\le2\sqrt n$ and $4\sqrt{Wn}<D<5\sqrt{Wn}$. This has probability bounded below depending only on $W$ and forces opposite answers.

The binomial estimates in both cases follow from the central coefficient bound and multiplying successive ratios out to a fixed multiple of the standard deviation. There are $\Theta_W(\sqrt n)$ admissible levels in the second interval. The constants here can be extremely small. Including the home choice, the separation probability is $\Omega_W(1/\sqrt n)$ for **each pair**. Sample $M$ gates independently. The lower Chernoff tail is $\exp(-\Omega_W(n^{9/4}))$ per pair, enough to union bound over $4^n$ pairs. The duplicate probability is at most $\binom M2 2^{-m}$ by conditioning on the second home and the first signs. Different orientations give different functions by pivotality. This is an existence proof, without an efficient deterministic construction claim.

A predictor on any $n/32$ coordinates has constant mean error on every such gate. The block sum has magnitude at most $\sqrt n/3$ with probability at least $1-9/32$. The independent remainder exceeds this in either specified direction with probability at least $1/24$ by the second and fourth moments, as in 52W Loop 2. Thus the bank violates (2) for one-block predictors. Also, any anchor distinct from an input incurs $\Omega(n^{9/4})$ raw changes. Both failures coexist with exact counting.

**Adversary against the common word.** Allow even an arbitrary map of the cube to $2^{n/8192}$ messages, then a different function of that message and one block per gate. There exist $M$ distinct zero-cut rows sampled from all sign patterns for which every such representation has at least $M/200$ errors somewhere, for every allowed partition.

Indeed, for a random sign row at input distance $d$ the two scores are $C\pm D$ with independent sums of lengths $n-d,d$. Uniformly for $1/80\le d/n\le1/16$ the disagreement probability is
\[
              (2/\pi)\arcsin\sqrt{d/n}+o(1)> 7/100
\]
eventually. Along every convergent subsequence of ratios this follows from the elementary central limit theorem and the angle of the event $|C|<|D|$ in two independent standard normal coordinates. The boundary has limiting mass zero. Compactness gives uniformity. By the same sampling argument (now with a constant gap), choose distinct rows with disagreement fraction at least $7/100$ on all those pairs.

Sort nonempty blocks by increasing number of gates using them per coordinate. Take the shortest prefix reaching $s\ge n/32$ coordinates. Then $s\le n/16$ and at most $Ms/n$ gates read it privately. Fix the other inputs. One message class has size at least $2^{s-n/8192}$, larger than a Hamming ball of radius $\lfloor 2s/5\rfloor$ by the entropy bound $H_2(2/5)<0.98$. A pair there has distance $>2s/5$. Its predicted vectors differ in at most $Ms/n$ positions. More precisely, throughout this range the true disagreement fraction can be taken at least
$(2/\pi)\sqrt{2s/(5n)}-1/100$ by the same uniform convergence and concentration. Subtracting $s/n$, the resulting concave lower bound is greater than $1/100$ at both endpoints of $[1/32,1/16]$. Thus one endpoint of the pair has at least $M/200$ errors. The finite eight-bit analogue in the probe uses all 256 sign rows. At distances one and two exactly 70 change. For singleton private blocks, two least used blocks account for at most 64 gates, and a one-bit summary forces a collision on the four inputs varying there. At least three errors occur somewhere.

This converse concerns pointwise Boolean predictions, even with nonlinear summaries. It does not exclude a different weighted decomposition or imply a CAPP lower bound.

## Loop 3 · Conditional disagreement, grouping, and restriction

Use (1) with no pointwise error promise. The zero prediction is allowed throughout. Add a **second**, generally much shorter, additive map $A$ in a product of cyclic groups. The maps of the two queried circuits can be unrelated. Each circuit must supply its own map, and the algorithm uses the intersection of their fibers. For $T\subseteq[n]$ partition inputs by $(x_{-T},A(x))$. Write $D_T^A(r)$ for the probability that two independent uniform points in the same cell have different $r$ values, weighting the cells by their uniform masses. Equivalently start at uniform $x$ and resample $x_T$ uniformly among strings with the same partial $A$ sum. Put
\[
 E_t^A(r)=\mathop{\mathbf E}_{|T|=t}D_T^A(r),\qquad
 J_{A,t}(r)=(n/t) E_t^A(r).
\]
In a cell with value probabilities $p_z$ the disagreement is $1-\sum_z p_z^2$. Convexity of squares implies that **every refinement decreases or preserves average disagreement**. Fixing more coordinates or adding the other query's equations refines the partition. This argument includes residuals in $\{-1,0,1\}$. For $t=2$ and the exact Hamming count, resampling swaps unlike bits with probability $1/2$. For general $t$ the procedure can implement many coupled exchanges in one step. Exact counts in several groups preserve every symmetric or periodic function of those counts.

Take $a$ as small as in Loop 1 with $\delta=\epsilon/4$. On original length $n$ use $t=\lfloor64n^a\rfloor$, map width $\le\lfloor n^a\rfloor$, and require
\[
                       \sum_i E_t^A(r_i)\le n^{2-\epsilon}.          \tag{3}
\]
Statements with growing group sizes apply for all sufficiently large lengths. On smaller lengths use direct finite computation. The test is on the unweighted population. It places no relation on the $w_i$.

**Restriction inequality.** Let $D$ be any $q$ free coordinates. For $s\le q$ put $\pi=\Pr_{|T|=t}[|D\cap T|\ge s]$. Then for $\pi>0$, uniform pins $\nu$ outside $D$ and the restricted map $A_\nu$,
\[
       \mathbf E_\nu E_s^{A_\nu}(r_\nu)\le E_t^A(r)/\pi,\qquad
       \mathbf E_\nu J_{A_\nu,s}(r_\nu)
          \le {qt\over ns\pi}J_{A,t}(r).                            \tag{4}
\]
Condition on success and choose a uniform $s$-subset $R$ of the intersection. By symmetry it is uniform in $D$. Its full-cube disagreement is exactly the mean of the pinned disagreements and is at most $D_T^A(r)$ by refinement. Dropping the nonnegative failures gives (4). For $q\ge n/4$, $s=\lfloor8q^a\rfloor$, the intersection mean is at least $t/4$, its variance at most $t$ by negative covariance of sampling without replacement, and $\pi=1-O(1/t)$. Requiring all $t$ chosen coordinates to survive instead would introduce an exponential factor. Pinning retains the coefficients of the free variables, absorbing constants into offsets, in both maps.

**Algorithm.** We describe the smaller-length budget, which also works on the full length with its larger move size. Use $s=\lfloor8q^a\rfloor$ (or the original $t$), width $\le 2q^a$ per query, and (3) with right hand side $q^{2-\epsilon/2}$. Enumerate the $2^{O(q^a\log q)}$ sets of the specified size. For each circuit, set, pair of partial strings with equal partial sum and gate, count disagreement over all outside coordinates exactly by Loop 1 at grouping size $k=\lfloor q^{4a}\rfloor$ on outside coordinates. This uses two fixed substitutions on the same original variables. For each ordered pair in a fiber of size $h$, multiply its outside probability by $1/(2^s h)$, using the actual move size for $s$. Sum to check (3) and choose one set minimizing the combined sum for the two circuits.

For the arithmetic in this step, clearing all cell-size denominators by a gigantic common product in each column would be wasteful. Accumulate each outside count as an integer first. Only after printing form rational sums of at most $2^{O(q^a\log q)}S(O(q))^{O(1)}$ terms with polynomial bit length per initial term. Even naive polynomial work in this total length takes $2^{o(q)}$ time. The enumeration multiplying the prints is absorbed by the $k$ saving.

For the selected set sort its strings by the **joint** partial sums. Within each fiber cut consecutive groups of size $2^b$, $b=\lfloor q^a\rfloor$, leaving fewer than $2^b$ unused. The omitted fraction is at most $2^{4q^a+b-s}=2^{-\Omega(q^a)}$. Treat leftovers as singletons in the refinement argument. For each full group choose a common anchor string minimizing the sum of residual disagreements over its rows and uniform outside assignments, across both circuits. Use the same exact counts or recompute them. An independent uniform anchor gives the refined disagreement in expectation. Consequently the unnormalized mean number of changed residuals over retained rows is at most $2q^{2-\epsilon/2}$. The group index and the outside assignment specify a column. A grouped word simply indexes a fixed string in that group. No dependence on either live side enters the substitution. The anchor has the same outside assignment.

For each group run the binary printer over the $q-s$ outside variables with these $2^b$ rows, putting the fixed partial strings into the local preprocessing. There are at most $2^{s-b}$ groups. This gives total print time $2^{q-b+q^{o(1)}}$ per event. Discard rows exceeding $K=\lfloor q^{2-\epsilon/4}\rfloor$ changed residuals in either query. Markov bounds their mass by $O(q^{-\epsilon/4})$. On the common retained mask the comparison is
\[
 \underbrace{\sum_i w_i g_i(x)+\sum_i w_i(r_i(x)-r_i(x'))}_{U_0}
      \ \ge\ \underbrace{\theta-\sum_i w_i r_i(x')}_{V_0},          \tag{5}
\]
where $x'$ is the anchor. The left word uses Loop 1, counting the four nonzero differences separately by signed digit, with a shift for magnitude two. The right word can be computed once per column. It need not split.

**Comparison check.** Add the same safe offset to both words, e.g. $4\sum_i |w_i|+|\theta|+1$, padding unsigned widths to a common $l$. Expand the comparison as equality plus the sum of $U_j(1-V_j)$ times equality of the more significant prefixes. Replace each equality by equality of binary polynomial evaluations at a uniform point of a binary field of order $F>4C(l+1)^3q^2$, using the next power of two. Here $C\ge1$ bounds the absolute coefficient sum of the multilinear polynomial for the desired two-output predicate. A true equality always passes. A false one passes with probability at most $l/F$. Expand the predicate **over the integers** into products with at most two equalities. The mean absolute error is at most $2C(l+1)^2l/F$ by a union bound per product. A single evaluation of a comparison can exceed one. Construct the fields by enumerating irreducible binary polynomials and testing by trial division. The field size is $2^{q^{o(1)}}$, within the stated overhead.

Enumerate field points, terms, parity patterns and target fingerprints. On the left use exact linear forms in the bit polynomials over $\mathbb F_2$ and multiply $O(\log F)$ bit tests. On the right select the targets and coefficients per column. Apply the common mask even to constant terms. The binary prints are exact, and $2^{q^{o(1)}}$ terms and per-column work fit the saving. This proves deterministic pair CAPP with $o(1)$ error. Invalid (3) candidates are rejected by the verifier. This proof uses only the binary case of 52W. It does not combine arbitrary external-word comparisons with odd-prime printing.

## Loop 4 · Sparse deviations and what defeats adaptive moves

### A larger move with a syntactic certificate

There is a way to use substantially more than $q^a$ coordinates without a large search. Fix $0<\tau<1$, $\tau>a$, put $t=\lfloor n^\tau\rfloor$ and use additive summaries of width at most $n^\tau/100$ per circuit. Suppose gate $i$ has a declared exception set $P_i$, and for any fixed $T$ and two strings on $T$ with equal partial $A$ sum, its disagreement over uniform outside bits is at most $c_i|P_i\cap T|$. Here $T$ has size $t$. The bound may exceed one. Use zero predictors. Require
\[
                   \sum_i c_i |P_i|\le n^{3-\tau-\epsilon}.         \tag{6}
\]
Use the explicit syntactic cases below, without trusting a guessed probability bound. For a pair, take the $t$ least loaded coordinates, load $\sum_{i:j\in P_i}c_i$ summed across both circuits. The total selected load is at most $2n^{2-\epsilon}$. Apply the joint grouping in Loop 3. Even the first string of each group suffices as anchor by the fixed-string hypothesis. The $2^t$ strings can be processed in $2^t S(O(n))^{O(1)}$ time, which is subexponential, and the $2^{t-b}$ groups multiply the **outside** cost $2^{n-t+n^{o(1)}}$. No $2^t$ factor multiplies a full-length print. In particular (6) is independent of the costly enumeration for (3).

* If each $h_i$ is determined by $A(x)$ and the private bits $x_{P_i}$, take $c_i=1$. For the printer it must still have the feature syntax in Loop 1. For an explicit certificate use a chain whose linear form is a supplied combination of shared exact sums and private bits. Check the identities of all coefficients, constants included, and the extrema for the declared exact ranges. For periodic chains one can instead check equality of the form modulo its period by checking coefficients and verify the periodic output table over the whole score interval between the extrema. For a cyclic summary component of order $d$ used with coefficient $a$ in a score modulo $m$, check $m\mid da$ so that wrapping is harmless. Exact sums may be decoded first. For this periodic certificate require an explicit entry per integer level within the description bound, checking the span against the list length before iterating. Check periodicity of the **entire signed prefix word** used by the middle threshold. The example below has a quasipolynomial table. A fixed number of such chains can enter one middle threshold, with any additional inputs confined to the private bits or certified by the same maps. This handles arbitrary symmetric functions, many different slopes, and arbitrary oscillation on the shared scores. A single shared Hamming count allows every periodicity simultaneously. No error is charged for oscillation within the function of the summary alone.
* For signed sums on **all** $n$ sign inputs, allow an arbitrary cutoff per gate and any shared direction, reversing the signs on $P_i$. Store the exact sums of the shared directions in $A$. At matched partial sums the two true partial scores differ by at most $4|P_i\cap T|$. Outside $T$ the true signed sum is a translated simple sign sum of $n-t$ bits. Its largest atom is at most $2/\sqrt n$ eventually by the central binomial bound and its spacing is two. The half-open interval between the two cutoffs contains at most $2|P_i\cap T|$ attainable levels. Hence $c_i=4/\sqrt n$ works. This certificate permits $M$ rows with at most $n^\beta$ reversals each whenever $M\le n^{7/2-\tau-\beta-2\epsilon}$ eventually. In particular use $\tau=1/20$, $\beta=2/3$, $\epsilon=1/100$, $M=\lfloor n^{11/4}\rfloor$, and up to $n^{1/25}$ shared directions. Their $O(n^{1/25}\log n)$ bits fit. All the central cutoffs defeating one-block prediction are permitted, subject to this restriction on directions.

Both certificates survive pins. On $q\ge n/4$ live variables the width bound may be relaxed to $q^\tau/20$ per query, the private incidences only decrease, and the signed-sum cost increases by a factor of at most two. Constant factors in (6) fit slack $\epsilon/2$. Take $\lfloor q^\tau\rfloor$ new coordinates by the same load rule. An arbitrary LTF with no structure can always use $P_i=[n]$, $c_i=1$, but this gives no improvement there. The two costs need not be mixed in one model. For either homogeneous cost compare after clearing the fixed power denominators.

### A depth-three bank requiring genuinely long moves

For even $n$ put $Q(x)=\binom{|x|}{2}\bmod 2$, on zero-one bits. Its complement accepts Hamming weights zero and one modulo four. Over $\mathbb F_2$ the polar matrix is $B=I+\mathbf1\mathbf1^\top$, with $B^2=I$. For a shifted gate $Q_u(x)=Q(x+u)$,
\[
                Q_u(x+v)+Q_u(x)=Q(v)+(x+u)^\top Bv .
\]
Thus every nonzero fixed translation has disagreement $1/2$, including all fixed pairs and quads, and each $J_2=n/2$. In contrast an exchange preserves the unshifted count exactly. An exchange of two unlike bits need not preserve all the **shifted** counts.

We use this elementary list in both directions of the argument. In dimension $l$ take the least binary field of order $N\ge4l$ and a nonzero binary linear functional $\ell$. List the $N^2$ strings
$\sigma_j=\ell(a b^j)$ for $0\le j<l$ over all $a,b$ in the field, with $b^0=1$. Every nonzero binary linear form takes either value on at least $3/8$ of the list. Its coefficient of $a$ is a nonzero polynomial in $b$ of degree below $l$, vanishing on fewer than $N/4$ arguments. Else the functional is balanced in $a$. Repeated entries count in this list.

Set $k=\lfloor n^{1/50}\rfloor$. Take a binary syndrome matrix $H$ with $l=O(k\log n)$ rows and $Hv\ne0$ for every mask of weight $1,\ldots,k$. Use the columns $(1,z,\ldots,z^{k-1})$ on $n$ distinct elements of a binary field of size in $[n,2n)$, expanded in a binary basis. Vandermonde independence proves the claim. For every entry of the preceding list take center
$u=B H^\top\sigma$. Then $u^\top Bv=\sigma^\top Hv$.

Distribute $M=\lfloor n^{29/10}\rfloor$ gates evenly to within one across the $R=N^2=O(n^{1/25}\log^2 n)$ entries. Use shifts $u+e$ where $e$ has weight three. For each new gate choose the first triple producing a shift unused so far. This succeeds since $\binom n3>M$ eventually, even for repeated centers. Different shifts are distinct functions by the polar identity. For any $v$ with $1\le |v|\le k$, the three-bit contribution to the derivative is
$e^\top Bv=|v|+e^\top v\bmod2$. Except for triples meeting the support of $v$, this is a common bit. At most $Rk\binom{n-1}2=o(M)$ gates are exceptional. List imbalance costs at most $R=o(M)$ more. At **every** point, every such change therefore flips at least $(3/8-o(1))M$ gates. This includes swaps chosen after seeing the entire assignment. A move of length four alone does not repair the bank.

Nevertheless store $Q(x)$ via $|x|\bmod4$, and the parities $x^\top Bu$ for the centers. The value
$Q_{u+e}(x)=Q(x)+Q(u+e)+x^\top Bu+x^\top Be$
then uses only three private bits, since the parity of $|x|$ is known. Width $2+R=o(n^{1/20})$ and $3M\le n^{3-1/20-1/100}$ eventually satisfy (6) at $\tau=1/20$, $\epsilon=1/100$. Alternatively with $k=\lfloor\log n\rfloor$ the list takes polylogarithmic width and (3) follows directly from $E_t^A\le3t/n$ per gate. In the periodic certificate one may use $|x+u+e|\equiv |x|+|u+e|-2x^\top(u+e)\pmod4$. Store the center parities $x^\top u$ instead of $x^\top Bu$, which are equivalent given $|x|\bmod4$. Only the three private coefficients need correction. Both versions allow arbitrary independent top weights.

**Literal dense chains.** To realize each shifted function use literals $x_i\oplus(u+e)_i$. Give six variables weight one, three each weight $2^j+1$ for $2\le j<h$, and the remaining variables weight $2^h+1$, $h=\lceil(\log n)^2\rceil$. These weights are all one modulo four. For weighted sum $S$ use every positive even cutoff up to its maximum, with coefficients $+1,-1,+1,\ldots$ starting at two and middle bias one. The word is $\lfloor S/2\rfloor\bmod2$, exactly the desired $Q_{u+e}$. The number of cuts is $\Theta(n2^h)$. After deleting any single variable, the remaining weights fill every level from zero through their sum. At least five ones remain, and before weight $2^j+1$ there is mass at least $2^j$, already from two preceding copies for $j>2$. Induct by overlap of intervals. For any weight $w$ and cutoff $s$ the other literals can realize $\max(0,s-w)$, making the variable pivotal. All cuts are distinct, and at $S=s$ deleting that term changes the middle answer in either sign case. This proves relevance in the displayed representation. A shorter chain can compute the same bit.

### The all-move obstruction

Use $r=\lceil\log(4n)\rceil$, field size $N=2^r$, $j=\lfloor(9/10)\log n\rfloor$. Use shifts consisting of the binary coordinates of $a,b$ in that field, a free $j$-bit string $c$, and the remaining $n-2r-j$ bits
$\ell(ab),\ell(ab^2),\ldots$. Use all triples. There are $\Theta(n^{2.9})$ **distinct** shifts. Any nonzero linear test using $c$ is balanced. Otherwise the test on the $a$ prefix is $\ell(a d)$ for some $d$ by nondegeneracy of multiplication paired with $\ell$. Together with the tail this gives coefficient $d+\sum_{i\ge1} d_i b^i$. Unless identically zero it has fewer than $n$ roots, so each answer occurs at least $3/8$ of the time. In the remaining case the test is a nonzero linear form on $b$ alone. Apply this to $Bv$ for each $v\ne0$. Regardless of the additive bit from $x,v$, between $3/8$ and $5/8$ of the gates change.

In particular a cell of size $L$ loses all but its anchor at a raw change cap below $3M/8$ and independent resampling costs at least $(3M/8)(1-1/L)$ in expectation. This is sharp in order even for arbitrary partitions and adaptive resampling. It concerns raw-gate movement. All these shifts share a quadratic part, so algebraic simplification remains an entirely different option.

## Loop 5 · What counts as one extra bit of a residue histogram?

A record is an integer vector in $[0,B)^d$. For every prime $p$ in a set $\mathcal P$ observe its joint vector histogram modulo $p$. Also observe the vector histogram modulo an auxiliary $q$ coprime to the primes. The extra data for each $p$ are the joint counts with a color of the **same record's** residue modulo $q$. The auxiliary histogram is still supplied in full. For $b$ binary questions distinguish the following two experiments.

* Ask them together and retain each $b$-bit pattern. Put $R=2^b$.
* Retain only $b$ separate flag histograms with the $p$ bins, without their intersections. Put $R=1+b$, since each flag contributes one new row per bin and its complement follows by subtraction.

At most $q^d$ independent color functions can be used, so truncate $R$ at $q^d$. Questions may vary with $p$. Even adaptivity in choosing linear measurements on a transcript cannot improve the following rank argument at an interior positive rational input. Once its answers are fixed, perturb along a common rational kernel by a sufficiently small amount. In particular the transcript stays fixed. The rank bound for a fixed transcript is
\[
                          q^d+R\sum_{p\in\mathcal P}(p^d-1).
\]
For each color function its sum over all $p$ bins is already known from the $q$ histogram.

**Sharp scalar budget when $R\mid q$.** For $d=1$, $D=\sum_{p\in\mathcal P}(p-1)$, the greatest recoverable length starting at zero is exactly
\[
                                  q+RD.                              \tag{7}
\]
Use color $x\bmod R$, either jointly encoded or using $R-1$ singleton flags. For a kernel polynomial $F$ of degree below this length the $q$ histogram implies $F=(X^q-1)H$, $\deg H<RD$. Splitting by exponents modulo $R$ commutes with multiplication by $X^q-1$. On each component $X^j H_j(X^R)$ of $H$, the $p$ histogram of the corresponding component of $F$ forces vanishing at all nontrivial $p$-th roots, since the factor $X^q-1$ does not vanish there. Raising roots to $R$ permutes them, hence $\deg H_j<D$ forces zero. If $D=0$ the initial histogram suffices. The matching upper bound is the rank calculation. At the very next length an explicit collision for this encoding is the signed coefficient vector of
\[
            (X^q-1)\prod_{p\in\mathcal P}
                    (1+X^R+\cdots+X^{(p-1)R}).
\]
Its constant term is $-1$, so splitting signs gives equal masses and a differing count at cut one. At $q=8$, $p=3,5$ and three bits, joint recording gives width 56 and separate flags 32. The flags can be chosen freely. They need not be the ordinary positional bits of the residue. The probe recovers each entry at both endpoints and checks the next-width signed vectors with masses 3 and 6 respectively. For a prime $q$ the divisibility statement includes $R=q$ but makes no exact interpolation claim for $1<R<q$.

**Every fixed dimension.** For odd primes through $P$ take $q$ a power of two and $R=q^d$. With $d\log q$ simultaneous bits or $q^d-1$ separate flags one has all mixed bins. In each residue class write $x=qz+c$. The vector bins of $z$ modulo each $p$ follow by a permutation. Apply [52W, Loop 3, equation (4)](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md) to the box padded to side $\lceil B/q\rceil$. Removing prime two loses only constantly many roots in the induction base. This recovers up to
\[
             B\le c_d q P^{1+1/d}/(\log P)^{(d+1)/(2d)}
\]
with a suitably reduced constant. The rank bound gives $B=O_d(qP^{1+1/d}/(\log P)^{1/d})$. For intermediate budgets choose the largest power of two with $q^d$ fitting the desired number of colors. Thus the powers agree, with no claim of matching logarithms for $d>1$. With $R=P^{\theta+o(1)}$ the optimal power is $1+(1+\theta)/d$ in this model with $q^d=\Theta(R)$. For $0<\theta\le d$ one may also take an auxiliary prime $q\le P$ of comparable size and exclude it from the primary list, by the prime number theorem. It was then already among the original histograms. A single binary experiment per prime has no power gain. A fixed positive power gain $\delta$ needs at least $d\delta\log P-o(\log P)$ simultaneous bits or $P^{d\delta-o(1)}$ separate questions in the stated regime.

Beyond the rank bound a rational kernel gives two nonnegative integer histograms by clearing denominators and splitting signs. With polynomially bounded $R$, at any fixed excess in the side exponent there are also disjoint zero-one collisions for the fixed encodings. Indeed $N=B^d$ binary entries give $2^N$ choices and the raw $J=O(q^d+R\sum p^d)$ rows give at most $(N+1)^J$ answers. Remove the intersection. A lexicographic threshold distinguishes the sets somewhere, possibly with small gap. This concerns full recovery. For a finite positive-dimensional check the probe uses parity in both coordinates jointly with each of $3,5,7,11,13$, recovering a $28^2$ box. Separate unmixed histograms including parity have fewer than 784 rows.

**Cost boundary.** These are statements about supplied bins. In the prime printer the residue test for $p$ uses degree $p-1$ over $\mathbb F_p$. Testing a different modulus $q$ in the same field does not follow by changing that exponent to $q-1$. Even the indicator of even weight on $m$ Boolean inputs has multilinear degree $m$ in odd characteristic, since it equals $(1+\prod_i(1-2x_i))/2$ and its full coefficient is nonzero. This obstructs the direct exact polynomial shortcut. If a color is already a shallow computable predicate it can be a filter. No such filter for unrestricted large scores has been obtained here.

## Loop 6 · Rounding, exact thresholds and the uniform transfer

### Rational precision does not remove the count cap

[Troy Lee's Hexagon lead](https://hexagonmath.org/2612.03715v1) concerns minimax approximation of OR at rounded Chebyshev extrema. The requested local abstract and [indexed abstract](https://aixiv.online/abs/2612.06784) were available. The primary page and PDF were inaccessible in the web reader. The following calculations are independent rational certificates. We use no general theorem from that lead.

For OR on 90 bits in zero-one convention interpolate $Z$ at $(1,10,32,59,81,90)$ to $+1,-1,\ldots,-1$. On positive integer weights $|Z|\le1$ and $Z(0)=3255889/2015761$. Thus $1-eZ$ has uniform error
$e=2015761/5271650$. The error alternates at zero and the six displayed nodes. Any strict improvement of degree five would force six distinct zeros of the difference by signs. Nearest rounding instead uses $(1,9,32,59,82,90)$, with absolute interpolant value $4334479/4333499>1$ at 10 and 81. The initial interior coordinate of the lead is measured from the left endpoint one. The two positive offsets from one before reflection are $89(3-\sqrt5)/8$ and $89(5-\sqrt5)/8$, so nearest rounding can also be checked by squaring.

For majority on 91 bits use signed inputs with sum $x$ and signed target $\operatorname{sgn}x$. Put $E=4525744/4965309$. At $x=1,33,75$ prescribe $1-E,1+E,1-E$ respectively. Interpolate these values divided by $x$ as a quadratic in $x^2$, then multiply by $x$. At 91 this gives $1+E$. Every positive odd level has error at most $E$, verified over rationals in the probe. Odd reflection gives eight alternating extrema, enough for degree-five optimality by the same argument. Multivariate approximations of the same degree cannot do better for either target since averaging multilinear monomials on each Hamming layer gives polynomials of at most the same degree.

Here is the asymptotic obstruction without any rounding theorem. For degree $d\ge1$ and $m\ge1+Ld^2$, $L$ a positive integer, interpolate at $x_j=1+Lj^2$ for $0\le j\le d$. The weights at zero satisfy
\[
  \lambda_0=\prod_{i=1}^d(1+1/(Li^2)),\qquad
  {|\lambda_j|\over\lambda_0}=
     {2\over 1+Lj^2}{\binom{2d}{d-j}\over\binom{2d}d}
       \quad(j\ge1)
\]
by factoring $i^2-j^2$. Their absolute sum is at most $e^{2/L}(1+4/L)$ using $\sum i^{-2}\le2$. For zero-one OR with uniform error $\eta$, apply interpolation to one minus the approximant to obtain $1-\eta\le\eta\sum|\lambda_j|$. Thus $d=o(\sqrt m)$ forces error $\ge1/2-o(1)$. Fixing the requisite number of ones in a central threshold leaves OR on at least half the variables. An integer-valued polynomial within $1/2$ strictly is exact, and the full mixed difference of $[|x|\ge t]$ is $(-1)^{m-t}\binom{m-1}{t-1}$ for $1\le t\le m$ by Pascal's identity. Its rational degree is $m$. Choosing the right rounded nodes improves on the nearest-node interpolant but gives no sub-square-root deterministic uniform replacement for the counting layer. This argument has no such implication for probabilistic polynomials or conditional averages.

### From pair algorithms to one advice-free language

Fix a finite list of the perfect format, the checked (2) class at original length $n$, the checked (3) class, and the two syntactically certified formats of (6), with fixed parameters. The following spells out the use of [52W Loop 6](../seam_52w_arbitrary_top_weights_past_n52_and_depth3_tc0/SEAM_REPORT.md). In particular, no appeal to a transfer for a single query is sufficient.

Take $m=4u$ and $q=u+O(\log u)\ge u$. On restricting $m$ inputs to any $q$ free positions, blocks and message widths fit the relaxed sizes of Loop 1. The pointwise (2) count is preserved in absolute units and fits slack $\epsilon/2$. In the perfect format the predictors specialize directly. Retain constants in restricted forms and chains. For (3) the short map width fits $2q^a$ and (4) bounds the expected charge by $O(m^{2-\epsilon})$. By Markov at $q^{2-\epsilon/2}$ only an $O(u^{-\epsilon/2})$ fraction of uniform pins need replacement by constants. The syntactic bounds of (6) hold after every pin with their stated relaxations. Allow descriptions of length $S(m)^3$ in the smaller verifier and explicit constants in every class. Membership for (6) uses the coefficient and table checks, or the signed direction and exception checks, with the specified structural certificates. Every accepted candidate is a total circuit. Uniform averaging over pins, including ignored padding, is essential for (3).

For completeness the remaining reduction uses the following ingredients.

1. Fix unary $L\in\mathrm{NTIME}[2^u]\setminus\mathrm{NTIME}[2^u/u^{10}]$ by Žák's hierarchy as stated in [Williams, proof of Corollary 4.2](https://people.csail.mit.edu/rrw/natural-journal.pdf#page=18). Apply the [Ben-Sasson–Viola short oracle PCP in Murray–Williams](https://people.csail.mit.edu/rrw/easy-witness-nqp.pdf#page=16) to a deterministic verifier of the choices, time $2^u\operatorname{poly}(u)$. Reverse the output. Pad uniformly to width $q$ as above for both seed and oracle address. On YES some table accepts every seed. On NO each table rejects at least half the seeds eventually.
2. Guess an ordinary oracle circuit of size $\le G=S(m)^{100}$. Encode a seed by itself followed by all binary Hadamard coordinates of evaluations of the polynomial with its bits as coefficients over a binary field of size in $[4q,8q)$. Relative distance is at least $1/4$ eventually by the root bound, and each bit is a parity. Test legality and acceptance of the systematic seed using the guessed circuit. Apply [Chen–Williams, Lemma 24](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf#page=15) at proximity $1/8$. Enumerating all coins gives a power of two, $\operatorname{poly}(G,u)$, of three-literal clauses. An accepting seed has a deterministic polynomial-time perfect filling. On a rejecting seed every filling violates at least a fixed rational fraction $\gamma>0$, since the codeword is far from every legal accepting one.
3. For each clause with signed inputs $a_i$ use the ten clauses $(a_i)$, $(t)$, $(\neg a_i\vee\neg a_j)$ for $i<j$, and $(a_i\vee\neg t)$ with fresh $t$. At $s=\sum a_i$ the number satisfied is $s+t+3-\binom s2+3(1-t)+st$. Maximum satisfaction is seven for $s>0$, six otherwise. Use the least maximizer in the honest filling. There are exactly 16 unsigned occurrences with multiplicities. Guess a single model from the list and one certified circuit per auxiliary name, reused at all occurrences. Compute parity bits exactly. Verify all certificates and estimate the violations with pair CAPP. Accept below $3+\gamma/4$ averaged per original clause. Ten errors sum to less than $\gamma/32$ eventually. NO has true average at least $3+\gamma/2$ on every branch.
4. The number of calls is $2^{u^{o(1)}}$. Every verification and estimate fits $2^{q-\Omega(q^{a'})}$ for a common positive $a'$. The nondeterministic simulation of bit-cost random access guesses reads, checks processor states and sorts memory accesses by address and time to check the latest write including initialization. Sequential merge passes and polynomial-length addresses cost polynomial overhead in $u$. This fits $2^u/u^{10}$ eventually. Hence there are infinitely many YES lengths with no accepting branch, or finitely many exceptions could be hardwired.

Define a language at $m=4u$ on YES lengths using the lexicographically first perfect oracle table. Give zero on other lengths and on a finite initial segment. Table existence, prefix search, and then search for the first ordinary circuit of size $\le G$ for that **particular** table use exponential-length padded NP queries. Checking a proposed table on all seeds and comparing a circuit on all addresses take $2^{O(u)}$ time with witnesses supplied. Even exponentially many prefix queries fit $\mathrm E^{\mathrm{NP}}$.

When this circuit exists return the honest unsigned occurrence bit on seed, clause index, four-bit slot and ignored padding. These fit $m$ bits. An approximator with error $e$ gives, after pins and the exceptional replacements above, average occurrence error $\le e+o(1)$. Choose a least-error cofactor per auxiliary name among its occurrences and padding. Reusing this choice cannot increase the occurrence-weighted mean. With exact parities, true violations per original clause are at most $3+16(e+o(1))$. For $e\le\gamma/128$ this supplies an accepting branch, contradicting each failing YES length.

Otherwise encode the oracle table itself as in 52W. Place it on a zero-padded grid of side $h=2^{\lceil\log u\rceil}$ in $l=\lceil q/\log h\rceil$ dimensions and interpolate to individual degree below $h$ over the binary field of size $P$ the least power of two at least $100lh$. Return a specified Hadamard bit of the value at a specified point. This uses $(l+1)\log P=(2+o(1))u$ bits plus ignored padding, and direct interpolation fits $2^{O(u)}$. At error $1/1000$ fix padding preserving the mean. Nearest Hadamard decoding gives symbol error at most $4/1000$. On the line from a desired grid point in a uniform direction, each nonzero parameter gives a uniform point. By Markov the chance of at least a quarter errors is at most $16/1000$. Decode the line of degree at most $l(h-1)$ by solving $B(t)=E(t)y_t$ on nonzero parameters with $E$ monic of degree $\lfloor(P-1)/4\rfloor$ and $\deg B\le l(h-1)+\deg E$. A good line admits the padded error locator. Every solution has $B$ equal to the true polynomial times $E$ by the root bound. Divide and evaluate at zero, defaulting on failure. Majority over sufficiently many $O(q)$ independent directions has failure below $2^{-q}$ by the binomial tail, so directions can be fixed for all addresses at once. The ordinary decoding circuit costs $\operatorname{poly}(u)S(m)^{10}<G$ by direct simulation of explicit words, lists and gates, a contradiction. The fixed directions enter only this contradiction.

It follows that $\min(1/1000,\gamma/128)$ works on the same infinitely many lengths for the entire list. The machine defining the language needs no advice. Membership in this list concerns the full specified classes with arbitrary top weights. The examples only witness some of their hypotheses.

## Round 54

Try to handle an arbitrary signed-majority bank through a decomposition of the **weighted comparison** that does not predict each row. The obstruction in Loop 2 already uses cutoff zero and defeats small common words with private blocks. A concrete first test is whether a short summary can expose two local score words and leave only a small number of nonzero **signed digit sums after cancellation** on most matched rows. The certificate must count and verify those sums cheaply for two independent weight vectors. For depth three the all-move example gives another test. Its common quadratic term can be exposed by a two-bit Hamming residue, but the remaining weighted sum of unrelated parities can still vary throughout a fiber.

## Reproduction and scope of the finite checks

From this directory run

~~~sh
taskset -c 3 python3 probe_seam53w.py
taskset -c 3 python3 -O probe_seam53w.py
~~~

Both exited zero under Python 3.14.10 with a 1 GiB virtual-memory limit and empty stderr. The byte comparison passed. The 292 output bytes in each mode have SHA-256

~~~text
c7b87df567fc316c30b02ccf536ddbb5f42a4d2630bf3dccecc05705113907d9
~~~

The source [probe_seam53w.py](probe_seam53w.py) has SHA-256

~~~text
d68f410eb2fde50c51c7e01484f0fb852d5ea1e1df347a4407d947f3a84d48dd
~~~

* The probe compares 112 gates per toy partition with their direct truth tables on 256 inputs. The first bank changes at least 14 gates over 32,640 unordered pairs. It checks every reconstructed pair of outputs, both signed sums, corrections and all cap choices. The message sizes here test the algebra, without satisfying the asymptotic small-width requirement.
* There are 1,232 pinned tests, including intersection success probabilities $1$ and $11/14$, 6,144 grouped and 1,024 leftover rows across the tested subsets, and 44,688 matched signed-sum cases with the full outside truth table checked. Anchor costs share one choice over all outside assignments. The finite syndrome check uses an extended Hamming matrix of distance four. The 12-bit bias calculation tests all 4,095 nonzero masks against all 512 shifts. The minimum smaller side is 208. All 24 nested cutoffs in a separate 12-bit example are relevant and individually depend on every bit.
* Prefix tables include 1,248 non-Boolean values in the deliberately small field. The residue checks recover all scalar entries at both widths and all 784 box entries by rational elimination. The four box right sides are packed linearly before solving and unpacked only after recovery. The interpolation checks use every grid point and the clause gadget uses all assignments.
* All 24 built-in mutations have distinct required failure labels. In each mode 20 additional in-memory source mutations were caught at their expected checks. They changed the orientation, tie, side sum, correction, dominance filter, joint parity, anchor sign, intersection inclusion, signed window, field progression, polar mask, alternating sign, prefix evaluation, XOR coefficient, residue label, collision sign, box permutation, OR nodes, majority signs or gadget sign. These are finite tests of the displayed identities. They do not verify asymptotic time, the existence proof for random banks, the hierarchy, PCP results or matrix multiplication theorem.
