# Seam 34C · Randomized SAT, multiplicity profiles and mixed DAGs with sparse checkpoints

Stage 1, based at `8e930a5776e0155a9e57bab58bb0bee205bf45de`. [Exact finite checks](probe_seam34c.py). Logs are binary except for $\ln$. These are research arguments subject to independent review. No priority claim.

## Results

Write $T=N_{\rm bits}$ for the full encoded length in §1. A Boolean branching program (BP) probes one addressed **bit** per level, with $s$ bits of state (width at most $2^s$), public level, nonuniform transitions and arbitrary adaptive addresses. Time $t$ is worst case. Randomness can select an entire such deterministic program independently of the input.

* **Unrestricted adaptivity, two-sided error.** Write $d=\log(T/(s+1))\to\infty$. For any constant error below $1/2$, SAT requires
  \[
                   t=\Omega(Td/\log d).                                      \tag{1}
  \]
  In particular this is $\Omega_\delta(T\log T/\log\log T)$ at $s\le T^\delta$ for each fixed $0\le\delta<1$. In fact the two test distributions in §1 have acceptance probabilities differing by $o(1)$ for any program of time $o(Td/\log d)$. Sections 2–3 give a fractional rectangle cover and a one-sided comparison of *measures*. A second packing in §§3.4–3.7 gives the same time bound at polynomially sublinear space even for worst-case success $1/2+2^{-T^\gamma}$ for every fixed $0<\gamma<1-\delta$. Existence of one satisfiable cross in a large rectangle would be insufficient.
* **Compressed read counts.** If $s\le T^\delta$ and the private read multiplicities on the §1 family have a codebook of at most $2^{T^\delta}$ profiles covering $1-o(1)$ of the independent experiment, then
  \[
                      t=\Omega_\delta(T\log T) .                                \tag{2}
  \]
  The codebook may depend on public data and coins. Predicting the epoch of any individual read is unnecessary. The same bound holds for exact nondeterministic UNSAT with $s+g\le T^\delta$ and this profile bound for one successful path per missing challenge. Section 4 specifies both hypotheses. This is a conditional time bound for a class of programs. The unrestricted gain in (1) is in the error model.
* **A limit to the proposed quotient.** Section 5 constructs actual small-space adaptive BPs obstructing two large, nearly full-entropy legs with separated epoch traces. At the same time, many colors can avoid the two-color geometric loss on fixed schedules. No general $\Omega(T\log T)$, unrestricted nondeterministic UNSAT or general word-probe result follows.
* **Mixed DAGs, no signal hypothesis.** A single direct $\mathbf E^A$ bit, uniformly for every oracle $A$, forces
  \[
       S=\Omega\left(\frac{n^2}
        {L\log n\, [\log n+2^w(w+1+r/\log(r+1))]}\right).                      \tag{3}
  \]
  Here $S$ charges a binary truth gate one and an ordered $j$-pin oracle gate $j$, $r\ge2$ bounds arity. Choose **any** division of a topological order into stages with at most $w$ gate outputs live **between** stages. Within stages take the sum of numbers of paths from raw pins to newly exported results, stopping at the stage boundary. The required sum is at most $2SL$. No internal frontier, fan-out, depth or local dependence assumption is made. In particular $w=O(1)$, $L\le n^\beta$, $r\le n^\alpha$, fixed $\alpha>0$, $\alpha+\beta<1$, give $\Omega_\alpha(n^{2-\alpha-\beta})$ for a fixed width cap. Bounded arity gives $\Omega(n^{2-\beta}/\log^2 n)$. Sections 6–8 also give a stronger bound in terms of the cheapest raw coordinates, a criterion using only gate fan-out, and linear-treewidth witnesses outside the small-reference-charge regime.

### Method and comparison

[Ajtai, Theory of Computing 2005](https://theoryofcomputing.org/articles/v001a008/) gives a deterministic superlinear Boolean BP bound for parity of interior sums. [Beame, Saks, Sun and Vee, JACM 2003, §§4–6](https://homes.cs.washington.edu/~beame/papers/randomts.pdf) use embedded rectangle covers for randomized computation. Their Boolean quadratic-form scale at polynomially sublinear space is $n\sqrt{\log n/\log\log n}$. [Beame and Vee, STOC 2002](https://homes.cs.washington.edu/~beame/papers/multibp.pdf) use multiparty cylinders and achieve $n\log^2 n$ for general BPs on a **large domain**, as well as an oblivious result. These are different problems and alphabets. Equations (1)–(2) count probes to binary encodings of SAT. They do not improve the large-domain exponent. The sources of the starting tools here are Seam 33C §§2–4 (asymmetric sample and SAT dictionary) and §§6–7 (restricted gate records), and Seam 32C §§4,7 (omissions and splitting). The needed arguments are included below.

## 1. Two experiments on actual SAT strings

### 1.1 A short witness with a long output

Take even $a$, $N=2^a$, $u$ the largest power of two at most $a/2$, $D=Nu=2^\ell$, $B=2^{a/2}$,
\[
                Q=2^{\lfloor a/64\rfloor},\qquad H=4\ell Q,\qquad J=2QH .
\]
The private string $X$ consists of $N$ words of $u$ bits. A witness $\sigma$ consists of $Q$ pairs of $\ell$-bit offsets $a_i,b_i$. For $0\le j<H$, using zero extension and bit indexing, put
\[
        W_j(X,\sigma)=\bigoplus_{i=1}^Q X[j\oplus a_i]X[j\oplus b_i].
\]
The public word $y$ has $H$ bits. The formula asks for some $\sigma$ with $W(X,\sigma)=y$.

In both experiments $X$ is uniform. Under $\mu$ take $y$ independently uniform. Under $\nu$ choose fresh independent uniform offsets and set $y=W(X,\sigma)$. The witness is hidden from the solver. Every $\nu$ input is SAT. Under $\mu$ the SAT probability is at most $2^{2\ell Q-H}=2^{-H/2}$ by the range bound for each $X$. All measure comparisons are on pairs $(X,y)$ mapped into the same fixed-length syntax. The BP may query public bits throughout.

### 1.2 Packing audit

One concrete convention uses a unary field width $f=a+20$ followed by zero, then an Elias gamma code of the positive clause count, then exactly three signed $f$-bit names per clause. Repeat the last literal of shorter clauses. Remaining bits are ignored padding. Names run from zero. Invalid syntax can be rejected. A formula with $C$ clauses has core length
\[
          f+1+2\lfloor\log C\rfloor+1+3C(f+1).
\]
The following linear clause count is essential.

1. Use eight permutations of cells, split into $B$ successive buckets of $B$ slots each per permutation, sharing bucket indices. Every set of at most $J$ distinct cells has a matching to distinct incident buckets for some fixed wiring. For $j$ cells and $j$ specified buckets the probability all eight images lie inside is at most $(j/B)^{8j}$ by sampling without replacement. Union over both sets and $1\le j\le J$ costs at most $\sum_j [NB(J/B)^8]^j=o(1)$ since $J\le N^{1/8}$ eventually. This excludes a deficient neighborhood, which would otherwise arise by alternating paths from an unmatched cell in a maximum matching. No efficient construction of this input wiring is required.
2. For each bucket guess $u$ bits and form a one-hot equality dictionary on all $2^u$ values using a true root and two AND children per prefix with the next signed bit. Reserve an aligned block of $2^u$ names for its leaves. There are $B2^u\le N$ reserved names. In each of its $8B$ slots equate a new flag by two clauses to the dictionary leaf whose low $u$ **name** bits are the private cell word. All other name bits are fixed. Across all occurrences a probe needs at most one private bit. No gate per private bit is used.
3. Guess a slot per bucket, multiplex its flag and require it true. Output the selected cell name too. For the latter take $v$ the largest power of two at most $a/8$. On the low $\log v$ slot bits precompute all $2^v$ functions by shared minterms and ORs, using $O(v2^v)$ gates. Use $8B/v$ high-pattern indicators. Each of the $a$ name bits ORs their conjunctions with the appropriate precomputed functions. The total per bucket is $O(v2^v+aB/v)=O(B)$ even for arbitrary permutations.
4. Compare each of the $J$ addressed requests against all selected cell names and read the corresponding guessed bit by multiplexing. Demand a hit. Cost $O(JB(a+u)+J\ell)=o(N)$ includes addresses, products, parity and comparison to $y$. Encode each binary gate by at most four clauses forbidding wrong rows. Matching supplies all distinct requested cells. Unused buckets can select any true slot. Conversely every selected word equals the input at its supplied name, so repeated requests, collisions and multiple bits of one word are sound.

For a loose explicit budget, the high indicators use at most $128B$ binary gates per bucket and the name-bit ANDs and ORs at most $256B$. The low-pattern library eventually fits in $B$ gates, flag multiplexing in $24B$, and the prefix tree in $2B$. Signed wires need no NOT gates. The $8N$ slot flags take $16N$ clauses. Guesses, units, constants and the last request circuit fit with room in $2^{16}N$ clauses and $2^{20}N$ available names eventually. The probe checks a gate-by-gate upper ledger and also serializes small complete formulas.

Choose the largest even $a$ with $2^{20}Na\le T$. This fits the above core for all large $T$. The next scale is $4N(a+2)$ before the constant factor, and $a/4<u\le a/2$. Hence $D=\Theta(T)$ at **every** sufficiently large encoded length. The factor $a$ from explicit identifiers was already paid in $D$. Public bits can be compiled into level transitions for each fixed $y$, leaving a probe or a no-op.

## 2. SAT loop I · turn asymmetric sampling into a measure bound

### 2.1 Epochs, stems and admissible sizes

Argue along a sequence with $t=o(Td/\log d)$. Take an integer $k\to\infty$ with $k\ge t/D+3$ and $k\log k=o(d)$. Set
\[
       q=1/4,\quad p=k^{-10},\quad e=k^4p^{-k},\quad b_* = Dp^k/2 .
\]
For fixed $y$ and coins prepend a public sweep of $X$. Use $e$ nearly equal epochs, each of length at most $kD/e$ including rounding. Fix all boundary states. Each epoch is then an adaptive deterministic tree, requiring its prescribed endpoint. The sweep probes are hardwired even on incompatible starts. Run each tree fully even on failure. The conjunction checks a real trace. The accepting traces for a specified output bit are disjoint across lists of states. There are at most $2^h$ lists for $h=O(e(s+\log T+1))$. We have
\[
          b_*=D^{1-o(1)},\qquad (h+\log D)/b_*=o(1)
\]
since $e,p^{-k}=2^{o(d)}$ and $(s+1)/T=2^{-d}$. This uses the *encoded* conversion in §1.

Independently color each tree red, blue or neutral with probabilities $q,p,1-q-p$. At $x$ let $R$ and $V$ be the coordinates read exclusively by red and exclusively by blue. Write $r_0=|R|$, $b=|V|$. Let $P$ be all coordinates read by red and no neutral. A red stem is the assignment outside $R$, including its domain. It fixes every nonred path, so the complement of their reads stays $R$ on its whole subcube. The sweep ensures total coverage. Thus the red stems partition the cube, and likewise for blue. At a blue stem both $V$ and $P$ are determined.

Call a point admissible when
\[
        b\ge b_*,\qquad 2m\le r_0,\quad m=k^3 b,\qquad
        |P|\le(1+k^{-6})r_0.                                                   \tag{4}
\]
These tests use only the displayed statistics. In particular they **omit** any test on the complete read histogram.

For each point the chance of (4) is $1-o(1)$ uniformly. Indeed with $j_i$ the number of distinct trees reading $i$, $M(z)=\sum_i z^{j_i}$ satisfies $M(z)\ge Dz^k$ and $zM'(z)\le kM(z)$ by convexity and negative covariance for $0<z\le1$. A core at color probability $z$ has mean $M(z)$ and variance at most $(kD/e)zM'(z)$, summing only pairs sharing a tree and bounding each covariance above by the first inclusion probability. Relative half-mean failures cost at most $4k^2/(ez^k)$. On success $b/r_0\le3M(p)/M(q)\le12p$. The excess has mean
\[
        M(q+p)-M(q)-M(p)\le ((1+p/q)^k-1)M(q)\le 8kp M(q)
\]
by integrating the derivative bound. Markov costs at most $16k^7p$ when $r_0\ge M(q)/2$. These estimates are used before forming the classes.

### 2.2 The missing partition

For each admissible accepted point create **all** incidences $(x,U)$ for $U\subseteq R$, $|U|=m$, each of weight $1/\binom{r_0}m$. Within one endpoint list and coloring group them by
\[
                 (r_0,b,U,V,\ x|_{\overline{U\cup V}}).                        \tag{5}
\]
Every nonempty class is already a Cartesian product on $U,V$.

Indeed take the $U$ part from $y'$ and the $V$ part from $z$ in this class. Red trees replay $y'$ since they avoid $V$. Blue trees replay $z$ since they avoid $U$. Neutral trees avoid both and agree. At each step the prescribed start and preceding answers fix the next address. All endpoints pass. The resulting $V$ is determined by red and neutral paths, so equals $V(y')$. The resulting $R$ is determined by blue and neutral paths, so equals $R(z)$ and contains $U$. Also $P=P(y')$. Thus **every test in (4) persists**, including the size of the possibly changed red core. This proves closure, including the reverse inclusion from the two projections. A preselection by some other statistic could destroy closure. With (5) each incidence has one class, and the sum of weights at an input is at most one even after summing accepted lists.

### 2.3 Removing thin classes at small total cost

For fixed sizes and endpoint list, call a leg bad if its density in its own cube is below $\eta_R$ or $\eta_B$, respectively. In a red stem meeting these sizes $R$ is fixed. For each $U$ there are $2^{r_0-m}$ choices of the other red bits, and at most $\binom D b$ choices of $V$. Each bad red leg supplies fewer than $\eta_R2^m$ points at that fixed blue assignment. Conversely every point in that leg at this blue assignment lies in the same red stem, by avoidance. Dividing by $\binom{r_0}m$ and summing stem volumes gives total bad red weight at most $2^D\binom D b\eta_R$.

In a blue stem meeting (4), $V,P$ are fixed. Each possible $U\subseteq P$ specifies a single class there at the fixed outside-$V$ assignment. All blue alternatives in the leg stay in the stem. Thus the corresponding bad weight is at most
\[
       2^D\eta_B\binom{\lfloor(1+k^{-6})r_0\rfloor}m/\binom{r_0}m
            \le 2^D\eta_B\,2^{4k^{-6}m}.
\]
The product of ratios has each factor at most $1+2k^{-6}$ by $2m\le r_0$. Use
\[
         Z=h+5\lceil\log(D+1)\rceil,\quad
         \eta_R=2^{-Z}/\binom D b,\qquad \eta_B=2^{-Z-4k^{-6}m}.
\]
Summing over lists and size pairs loses $o(2^D)$ for **each** coloring. The remaining leg deficiencies (number of positions minus log cardinality) are at most $Z+b\log(\mathrm e D/b)=o(m)$ and $Z+4k^{-6}m=o(b)$ since $\log(D/b)=O(k\log k)$. Averaging over colorings gives weighted coverage of all but $o(1)$ of uniform accepting mass, in the sense of additive loss. No data-dependent choice of one sample or one coloring is needed.

## 3. SAT loop II · compare planted and independent probabilities

### 3.1 Why a single dense slice fails

A point of probability $2^{-H}$ inside a rectangle cannot by itself control constant error. Even finding a dense source after fixing $o(m)$ bits might retain only a vanishing fraction. We need the following uniform inequality for **every** product $C$ from §2.3 and every public $y$.
\[
       \Pr_{X\ {\rm uniform\ on}\ C,\sigma}[W(X,\sigma)=y]
                      \ \ge\ (1-o(1))2^{-H}.                                   \tag{6}
\]

For a leg of length $l$ and deficiency $\Delta=o(l)$, work with its residual unassigned set of strings until its size is below $2^{-\sqrt l}$ times the original. Each starting residual has deficiency at most $\Delta+\sqrt l$. Within it, whenever some pattern on $a'>0$ remaining positions has probability greater than $2^{-7a'/8}$, condition on it, deleting those positions. This lowers deficiency by more than $a'/8$. At termination at most $8(\Delta+\sqrt l)=o(l)$ positions have been fixed. Remove **only this final slice** from the residual and repeat from the full coordinates. The process terminates since each slice is nonempty. It partitions $1-o(1)$ of the leg into disjoint slices with every marginal atom on $b'$ remaining bits at most $2^{-7b'/8}$. Apply independently to both legs. Use the true mass of each pair of slices.

### 3.2 Simultaneous Fourier test

Fix one pair, with remaining position sets $I,J'$ of size $D^{1-o(1)}$. In each row of $W$ the number of ordered hits in $I\times J'$ has mean $Q|I||J'|/D^2\ge128\ell$ eventually. Using the moment of two to the negative count, the chance of fewer than $64\ell$ is at most $2^{64\ell}\exp(-64\ell)$. Union over $H$ rows costs $o(1)$. The probability of any repeated address among all $2QH$ requests is at most $(2QH)^2/D=o(1)$ since rows sharing an offset have distinct addresses. Thus a $1-o(1)$ fraction of offsets pass both tests, uniformly for each pair of slices. No joint success over different slices is needed.

For such offsets and a nonempty row subset $K$, all terms joining the two legs in either order form a matching of $b'\ge64\ell|K|$ edges. All other signs depend on just one leg or are constant. Sum them into signed marginal vectors $v,w'$ on the respective endpoint bits. Their absolute masses are at most one and maximum absolute entries at most $2^{-7b'/8}$, including when a local sign depends on an endpoint. The matrix $((-1)^{z\cdot z'})$ has orthogonal rows of squared norm $2^{b'}$. Hence
\[
    \left|\mathbb E_X(-1)^{\sum_{j\in K}W_j}\right|
        \le 2^{b'/2}\|v\|_2\|w'\|_2\le2^{-3b'/8}\le2^{-24\ell|K|}.
\]
Expanding the $H$ target indicators gives a lower bound $2^{-H}[2-(1+2^{-24\ell})^H]$. Dropping failed offsets and discarded slices costs only a multiplicative $1-o(1)$ in this lower bound. This proves (6). An additive $o(1)$ inside the probability in (6) would be useless.

### 3.3 Sum first, then vary the public input

Let $E$ be the event of one specified program output. For fixed $y$, a retained class of weight $\lambda$ contributes $\lambda |C|2^{-D-H}$ under $\mu$. Under $\nu$ it contributes at least $1-o(1)$ times as much by (6). All its points belong to $E$. For each coloring the total pointwise weight is at most one under either measure. Sum over classes and $y$, then average over colors and coins. This gives $\nu(E)\ge\mu(E)-o(1)$. The opposite output yields the reverse inequality. Equivalently the equal-prior distinguishing success is at most $1/2+o(1)$. A worst-case SAT solver with error $\epsilon<1/2$ fixed would separate the experiments by at least $1-2\epsilon-2^{-H/2}$. This proves (1). Hardwiring $y$ separately was valid because (6) holds for every rectangle, including those selected by the program for that $y$.

### 3.4 Escalation to exponentially small advantage

For **each** $0<\gamma<1-\delta$, $s\le T^\delta$, the same lower bound
\[
             t=\Omega_{\delta,\gamma}(T\log T/\log\log T)                       \tag{9}
\]
holds even for worst-case success $1/2+2^{-T^\gamma}$. This strengthening uses a second family in the same SAT syntax. The proof follows, including the extra encoding costs. Simple substitution in §3.2 would leave a polynomial collision error.

Fix $\gamma<\sigma<\eta<1-\delta$. We seek errors at most $2^{-\Omega(N^\sigma)}$ where $T=\Theta(Na)$ as before. Under a proposed $t=o(T\log T/\log\log T)$ take $k\log k=o(\log D)$ as in §2, but now $e=\lceil N^\eta\rceil$. Keep $p,q$ and (4). The endpoints cost $h=N^{\delta+\eta+o(1)}$ at most. In the thin-class estimates use $Z=h+\lceil N^\sigma\rceil+5\lceil\log(D+1)\rceil$. The deficiencies are still $o(m),o(b)$, and the mass discarded there is at most $2^{-N^\sigma}$. In slicing, $2^{-\sqrt l}$ need not suffice. Stop at residual fraction $2^{-\lceil N^\sigma\rceil}$, still losing only $o(l)$ coordinates within a slice.

For a fixed input, changing one color affects each of $r_0,b,|P|-r_0$ by at most $kD/e$. The paths are fixed before coloring. For the core counts use deviations of half their means, and for the excess use $k^{-6}M(q)/4$ above its mean, which is itself at most that amount eventually. Each tail is bounded by $2\exp(-\Omega(e p^{2k}/k^{14}))=2^{-N^{\eta-o(1)}}$ or smaller. Indeed expose colors one by one. Each conditional expectation increment has mean zero and absolute value at most $c=kD/e$. By convexity its conditional exponential moment at parameter $t'$ is bounded by $\cosh(t'c)\le\exp((t'c)^2/2)$. Iterate, apply Markov and optimize at deviation divided by $ec^2$. Thus the cover loss meets the proposed precision. The construction below keeps the public word longer than its witness while producing that precision in (6).

### 3.5 A code for many groups of probes

Choose a fixed integer $d_0$ large and a small fixed $\lambda>0$ with
\[
       \sigma+\sigma/d_0+20\lambda<1 .
\]
Take $h_0=2^{\lfloor \sigma a/d_0\rfloor}$, $R=(16h_0)^{d_0}=\Theta(N^\sigma)$, $W=2^{\lfloor\lambda a\rfloor}$, $L=W^8$, $K=W^2$.
Use a binary linear map $E$ from $h_0^{d_0}$ to $R$ bits, of relative distance at least $\rho=4^{-d_0}$. It is the tensor power of a map from $h_0$ to $16h_0$ with relative distance at least $1/4$. An independent fair matrix works by the union bound since each nonzero input's chance of weight below $4h_0$ is at most $2^{4h_0}(3/4)^{16h_0}<2^{-h_0}$. Encoding along each axis multiplies lower bounds on nonzero entries by at least $4h_0$ per axis, starting with a nonzero entry and following its nonzero lines. The transpose costs $O(d_0 R h_0)$ binary gates per channel by applying one axis at a time. The constants in $d_0$ are fixed.

Also fix $L$ binary matrices of size $K\times L$ such that for **every** subset $S_0$ of at least $\sqrt L$ columns, at least half the matrices satisfy
\[
     \text{each nonzero combination of rows has at least }|S_0|/4
                      \text{ ones on } S_0.                                    \tag{10}
\]
For one fair matrix and fixed subset, failure has probability at most $2^K(2^{1/4}\cdot3/4)^{|S_0|}=2^{-\Omega(\sqrt L)}$. For $L$ independent matrices, the probability at least half fail is at most $2^L 2^{-\Omega(L\sqrt L)}$. Union over $2^L$ subsets succeeds. All matrices are fixed public wiring, independent of program, legs and challenges.

There are $R$ groups, each with $W$ trials. In a trial guess two $\ell$-bit offsets and a $\log L$-bit matrix index. Form the $L$ products $X[a_i\oplus j]X[b_i\oplus j]$ for $0\le j<L$. Multiply the column of products by the selected matrix. XOR the $W$ resulting $K$-bit words within a group. For each of the $K$ channels apply $E^\top$ across the $R$ group bits. The challenge consists of the resulting
\[
             H'=K h_0^{d_0}\quad\text{bits, versus}\quad
             g_0=RW(2\ell+\log L)=o(H')
\]
witness bits. Use the same independent experiment with this challenge length. Its SAT probability is at most $2^{g_0-H'}$. Guessed routing and dictionary variables will be constrained to return the true values, so they do not enlarge this range.

### 3.6 Disjoint addresses without a collision loss

For planting only, draw the $2RW$ offset high parts (above $\log L$) uniformly **without replacement** among $D/L$ blocks. Draw all low parts and matrix indices independently uniformly. This is possible since $2RWL=o(D)$. The formula permits all offsets. For the planted distribution every requested address is distinct. No solver sees the offset choices.

Fix a slice pair as in §3.2, $|I|,|J'|=D^{1-o(1)}$. Even after all earlier draws, at most $2RWL$ raw positions are excluded, negligible compared to each leg. For any fixed $j$ in the trial the probability of its ordered hit in $I\times J'$ is at least $|I||J'|/(4D^2)=N^{-o(1)}$, by exposing the offsets consecutively, excluding also the first block for the second draw. The expected hit count $Z_0$ in this trial is at least $L N^{-o(1)}$. Since it is at most $L$,
\[
            \Pr[Z_0\ge\sqrt L]\ge(\mathbb E Z_0-\sqrt L)/L=N^{-o(1)}
\]
as a lower bound. By (10) the chance of this many hits with a matrix good on their set is still at least $N^{-o(1)}$ conditionally on the past. Call such a trial successful. A group has no success with conditional probability at most $\exp(-W N^{-o(1)})$. Hence the probability that at least $\rho R/2$ groups fail is at most $2^R\exp(-\lceil\rho R/2\rceil W N^{-o(1)})$ by a union bound and sequential conditioning. This uses no independence between groups.

For any nonzero Fourier character of the challenge, one channel is nonzero. Its image by $E$ makes the group coefficient vector nonzero at $\ge\rho R$ groups. Outside the failure event at least $\rho R/2$ such groups have a successful trial. Each contributes at least $\sqrt L/4$ distinct crossing edges to that character, by (10) applied to its nonzero coefficient vector. No other term can cancel these edges because all addresses are distinct. Use **all** crossing edges, including those in other trials, in §3.2. The Fourier error after summation is at most
\[
              2^{H'} 2^{-3\rho R\sqrt L/64}=2^{-\Omega(R\sqrt L)}
\]
since $K=o(\sqrt L)$. The success criteria are simultaneous for all characters. This proves the analogue of (6) with multiplicative error at most $2^{-\Omega(N^\sigma)}$, including discarded slices. By §3.3 the distinguishing gap is at most $2^{-\Omega(N^\sigma)}$. Since $N^\sigma\gg T^\gamma$, this contradicts success $1/2+2^{-T^\gamma}$ as soon as the following packing is verified.

### 3.7 Packing the stronger witness

The trial computations by evaluating **all** $L$ matrix choices and multiplexing cost $O(RWKL^2)$ gates. The outer code costs $O(Kd_0 R h_0)$. Both are $o(N)$ by the parameter inequality. There are $J_0=2RWL=N^{\sigma+9\lambda+o(1)}$ requests. The all-pairs bucket comparison from §1 would now be too expensive.

Choose fixed $\xi$ with $\sigma+9\lambda<\xi<1$, $B'=2^{\lfloor\xi a\rfloor}$ buckets and $M=N/B'$ cells per bucket per permutation. Use a fixed power of two $c_0$ of permutations so large that $1+\xi+c_0(\sigma+9\lambda-\xi)<0$. The same matching proof applies since $NB'(J_0/B')^{c_0}=o(1)$. Now take $u$ the largest power of two at most $\log M$, $D=Nu=2^\ell$. Thus $u=\Theta_{\xi}(a)$, which justifies all the earlier size estimates. The dictionaries require $B'2^u\le N$ leaves. For each bucket use $v$ the largest power of two at most $(\log M)/4$ for the name computation. The library costs $O(v2^v)=o(M)$, and the indicators, output names and slot multiplexer cost $O(c_0 Ma/v+c_0 M)=O_{\xi,c_0}(M)$. Total $O_{\xi,c_0}(N)$ gates and clauses.

Route the $B'$ selected name-word records and $J_0$ request records through a guessed permutation network, with tagged padding to a power of two. Each request carries the address, including its in-word index, and a proposed answer bit also used by the challenge circuit. Check sorted cell names with padding last. Require every new cell group to begin with a selected record. Carry forward its word within the group, checking each request by indexing this word and requiring any subsequent selected word there to agree. There is an accepting arrangement by matching and sorting. Conversely the network preserves the exact multiset, so every answer is forced, including repeats.

For $b$ records a power of two, use input pairs of switches sending one record each to two half networks and output pairs receiving one each. For a desired permutation, draw one edge per record from its input pair to its output pair. The degree-two bipartite multigraph consists of even cycles. Alternating colors route one edge of each color at each pair, leaving two permutations of half size. This proves rearrangeability by induction with $O(b\log b)$ switches. Each data switch uses a single guessed bit across the record and $O(a)$ binary gates. All routing, checks and address computation therefore fit in $O((B'+J_0)a^2)=o(N)$ gates. The guessed record order cannot forge a name or a word.

Use §1's syntax with $f=2a$, enough for all $O_{\xi,c_0,d_0}(N)$ names eventually. A fixed sufficiently large multiple of $Na$ fits every clause including explicit binary names. Choose the largest even scale fitting this multiple within $T$, padding the remainder. Again $D=\Theta_{\delta,\gamma}(T)$ with fixed choices of the intermediate parameters. This closes (9). The instances used for (9) may depend on the desired advantage exponent. No claim about errors as small as guessing one whole assignment is used.

## 4. SAT loop III · when an unordered profile really saves a logarithm

### 4.1 What must be recoverable

The factor $k^{10k+4}$ sets the number of epochs for concentration. The argument never enumerates permutations of transcripts. For a bit read by $k$ distinct epochs, independence gives blue exclusivity $p^k$. At constant $p,q$ the expected envelope-to-red ratio for exactly $k$ readers is $(1+p/q)^k-(p/q)^k$. Even if reader names are erased entirely these calculations persist. With $p\le 1/k$ and $k\gg\log D/\log\log D$, $Dp^k=o(1)$. Adding relative offsets, or independently thinning the same readers at levels $p_i$, still pays $(\prod_i p_i)^k$. This limits that estimate.

A useful quotient records the total probe count $c_i$ for **each private bit**, including repeats and the sweep. A multiset of these counts without their attachment to coordinates loses information. With a fixed vector $c$, at a red stem the nonred counts determine exactly which bits have no red probe, by equality with $c_i$. The neutral paths are also fixed, so $V$ is determined. The symmetric statement holds at a blue stem. Even if each count is one of two consecutive integers, permuting which half get the larger count gives $\binom D{D/2}$ possibilities. A single cyclic offset saves at most a factor $D$. This phenomenon is realized by a sweep plus reading one of each pair according to the first bit of the pair, with $2^{D/2}$ profiles and one common histogram. For a stem example keep blue reads of $i,j$ fixed, have red read a control bit and then one of $i,j$. Interchanging its decision swaps the blue core with the same histogram.

### 4.2 A small codebook, including outliers

Fix $\delta<1$ as in (2). For each public word and deterministic program selected by the coins, suppose there is a list of $\le 2^g$ possible count vectors with $g\le T^\delta$. Require only $\mu$-probability $1-o(1)$ of membership on average over the coins. It suffices even to have this coverage on the event of announcing UNSAT, up to $o(1)$ additive mass. There is no requirement under $\nu$. The lists need not be computable.

Suppose $t=o(T\log T)$. Take $k\to\infty$, $k\ge t/D+3$, $k=o(\log D)$ and now use $e=k^4 2^k$, red and blue equiprobably, no neutral. Then $e=D^{o(1)}$,
\[
        l_* =D2^{-k}/2 = D^{1-o(1)},\qquad h+g+\log D=o(l_*).
\]
Each accepted point has $|R|,|V|\ge l_*$ except with probability $O(k^{-2})$ over colors by §2.1. The sweep is still included. At fixed endpoints and colors let $A_x,B_x$ be the vectors of counts in red and blue. Thus $R$ is the zero set of $B_x$, $V$ that of $A_x$.

There is a subtlety. Requiring $A_x+B_x=c$ **inside** a product can correlate the legs on coordinates read by both. A mixed cross may have another profile. Round $g$ up, take $b_0=g+\lceil 3\log(D+1)\rceil$, and define a public additive hash $F$ by a dot product with independent uniform coefficients modulo $2^{b_0+\lceil\log(t+D+1)\rceil}$. A fixed pair of distinct possible counts collides with probability at most $2^{-b_0}$ by conditioning on all but a differing coefficient. Indeed a nonzero coordinate difference has magnitude at most $t+D$ and the probability is bounded by its gcd with the modulus divided by the modulus. Use lists with entries in this range and without duplicates.

For each list vector $c$ and each hash value $a_0$, retain points of the endpoint class with both cores large and
\[
             F(A_x)=a_0,\qquad F(B_x)=F(c)-a_0 .
\]
Partition further by $R,V$ and the assignment off $R\cup V$. These are rectangles by the same replay, since each hash constraint follows one color. Keep a rectangle only if it contains a **seed** of actual profile $c$. This last rule discards whole rectangles.

Let $b_1$ be the bit length of the hash output and $Z'=h+g+b_1+5\lceil\log(D+1)\rceil=o(l_*)$. The uniform mass of seeds in rectangles having either leg density below $2^{-Z'}$ is $o(1)$. In a red stem, for fixed endpoints, $c$ and $a_0$, **all seeds there determine the same $V$** by §4.1. There is at most one seed-containing red-leg class there at the fixed outside assignment. At most $2^{|R|-Z'}$ seeds can lie in it if thin. Sum disjoint stem volumes, then sum over the $2^{h+g+b_1}$ choices. Interchange colors for blue. The estimate counts seeds only, which is sufficient for coverage under $\mu$.

For each fixed input to an accepting list of endpoints, all retained rectangles containing it have labels $c$ with $F(c)=F(A_x+B_x)$, at most one rectangle per label. The true profile contributes at most once. Expected extra multiplicity is at most $2^{g-b_0}$ **pointwise**, even at an outlier. This holds because the original counts are independent of the hash. The seed and thickness filters only decrease multiplicities. Hence under $\nu$ the expected weighted sum is at most $\nu(E)+o(1)$, whereas under $\mu$ it is at least $\mu(E)-o(1)$ for $E$ announcing UNSAT. Apply (6) to each retained rectangle before averaging to get $\nu(E)\ge\mu(E)-o(1)$, a contradiction for a solver. This proves (2).

For example permutations of complete scans chosen online, with local adaptive reorderings and arbitrary repeated reads subject to an agreed per-coordinate quota, have a singleton profile. The order and the epoch sets can encode many independent decisions. The $2^{O(k)}$ clock is valid here. No general compression of the multiplicities by relabeling epochs has been assumed.

### 4.3 Nondeterminism and the cost of guessing addresses

For exact UNSAT take a fixed $y$ with a $1-o(1)$ fraction of missing inputs (average over $y$). Equivalently average the following uniform seed counts over $y$. Allow one accepting trace with at most $g'$ guessed bits per missing input, and a list of $\le 2^g$ profiles covering those selected traces except on $o(1)$ independent mass, where $s+g'\le T^\delta$, $g\le T^\delta$. Use a padded guess string, including its cursor at checkpoints, charging $g'+O(e\log T)$ extra bits. Count seeds over all strings. The same thickness argument works since $g'=o(l_*)$. A single thick rectangle suffices by (6) and soundness of every concatenation. No planted overlap bound is needed. With no profile condition the §2 counts give (1) for the same short-guess exact verifier as in Seam 33C.

There is also a variant with **unbounded local choices**. Suppose for each fixed endpoint pair the accepting local paths of an epoch specify pairwise disjoint subcubes of answers (identical subcubes with identical trace can be merged). A probe path fixes all the bits it queried. Local nondeterminism may choose these subcubes without paying for an index. The sweep must still be executed. For a fixed endpoint list, intersections of nonred accepting path subcubes form disjoint red stems on their union, of volume sum at most $2^D$, and similarly for blue. On accepted points the paths are unique for that list, and replay uses accepting paths only. Thus the same seed counts prove the exact bounds, without a guess charge, for this local condition. An unrestricted choice between probing two different bits and accepting a one already gives two overlapping subcubes on input $11$. Repetition gives exponential overlap. Global unambiguity alone does not supply disjoint subforests by this argument.

## 5. SAT loop IV · hostile address generators, many colors and pebbling

### 5.1 A stronger obstruction than the expected number of cores

Here is a limitation even with **arbitrary** grouping of the epochs into two sides, chosen after seeing the program. Its hypothesis concerns trace separation. The accepted language itself can be the whole cube. Write $D=2^l$, $b=2^{\lfloor\theta l\rfloor}$, $0<\theta<1$ fixed. Choose $K\to\infty$ with $K=o(\log D)$. A block first probes $b$ seed coordinates in fixed order, then uses their answers to choose $b$ further probes. There are $K$ passes of $D/b$ blocks, total time $2KD$, space $b+O(1)$ by hardwiring each lookup by level and seed. Every seed pass is a permutation. The program can simply accept.

For each fixed $C>0$ there are such programs with the following property. In any product on disjoint feet $U,V$ with fixed outside, $|U|,|V|\ge D2^{-CK}$, where each block avoids **one entire foot on the whole product**, the smaller leg has deficiency at least $c_C\min(|U|,|V|)$ for some $c_C>0$. This applies also to coarser epochs that are unions of blocks. In particular it rules out arbitrarily high rates $1-o(1)$ at these lengths in this replay model.

**Seed spread.** Put $u=|U|\le |V|$, $a_u=bu/D$, $M=KD/b$. There are $K$ independent random permutations for which every eligible $U$ has at least $\lambda M$ blocks containing $\ge a_u/2$ of its seeds, where $\lambda=2^{-2C-8}$ suffices. Otherwise a subset of at most $\lambda M$ blocks contains at least $Ku/2$ seed incidences. For a prescribed subset and prescribed $U$ let $f_i$ be the fraction of blocks selected on pass $i$. The probability that specified incidences land there is at most the product of the corresponding $f_i$ by sampling without replacement within each pass. Summing over subsets of $\lceil Ku/2\rceil$ incidences bounds failure by
\[
   \binom{Ku}{\lceil Ku/2\rceil}\lambda^{\lceil Ku/2\rceil}
        \le 2^{Ku}\lambda^{Ku/2}.
\]
Here the mean of products without replacement from the list with $u$ copies of each $f_i$ is at most the corresponding power of its mean. Pairwise averaging preserves the sum and increases the elementary symmetric polynomial, proving the inequality. Union over at most $2^M$ block choices and $(\mathrm e D/u)^u$ sets for each $u$ succeeds because $M=o(Ku)$ uniformly and $\log(D/u)\le CK$.

**Adaptive probes.** For each block and each seed string independently draw $b$ uniform addresses with replacement. For any $V$ of size at least $u$, a seed string avoids $V$ with probability at most $\exp(-a_u)$. In any seed subcube of dimension $z\ge a_u/2$ the fraction avoiding $V$ is at most $2^{-a_u/4}$ simultaneously for all these tests with positive probability. Indeed a violation would give at least $j=\lceil 2^{z-a_u/4}\rceil$ successes among $2^z$ independent trials. The union bound is at most $(\mathrm e\,2^{a_u/4}\exp(-a_u))^j$. Since $a_u\ge b2^{-CK}=D^{\theta-o(1)}$, this beats the union over $M$ blocks, $D$ sizes, $2^D$ sets $V$ and $3^b$ subcubes. The transition table is nonuniform, with only $2^b$ seed values per level.

Every spread block reads some of $U$ and hence must avoid $V$. It has no seed from $V$. Its $z$ seeds in $U$ range over a projection of the smaller leg, with all other seeds fixed. That projection has size at most $2^{z-a_u/4}$. In one pass the seed sets partition $U$, so the leg size is bounded by the product of projection sizes. Sum the log losses over passes and divide by $K$. The deficiency is at least $\lambda M a_u/(4K)=\lambda u/4$. Swapping the smaller side is harmless. Substitution $D=\Theta(T)$ from §1 leaves the same barrier at encoded scale (the BP can probe designated private name occurrences).

The same proof allows $C=\log(D/u_{\min})/K$ varying provided $bu_{\min}/D\gg\log D$, using $\lambda=2^{-2C-8}$. Thus for $K\gg\log D/\log\log D$ and $u_{\min}=D^{1-\theta/2}$ it forces a loss at least $K^{-o(1)}$ as a fraction, exceeding any fixed inverse power of $K$. The statement does **not** rule out constant-rate extraction, interleaving the seed and lookup phases with separate checkpoints, or a proof discarding redundant work. With $b$ charged in space, cutting every block at its midpoint in this example would cost order $KD$ bits by the naive checkpoint ledger. The all-accepting function itself has a trivial solver.

### 5.2 Defeating the geometric loss on fixed schedules

With $p'$ colors one can seek bits **omitted** by a color. A bit incident to $j$ pieces survives with probability $(1-1/p')^j$ instead of $2^{-j}$. Here is a quantitative test. For fixed schedules of $o(D\log^2 D)$ probes split into $D^\eta$ pieces for small fixed $\eta>0$ (round up). At least half the coordinates meet $o(\log^2 D)$ pieces uniformly by twice the mean. Give each of $p'=\lfloor c\log D\rfloor$ colors its own disjoint chunk of these coordinates of size $\lfloor D/(2p')\rfloor$. Independently color pieces. The expected omitted count in each chunk is $D^{1-o(1)}$, and the variance is at most the mean times $1+o(\log^2 D)\lceil t/D^\eta\rceil$ by shared-piece counting. Chebyshev and a union bound give all the omissions at once. For $s\le T^\delta$, $\eta+2c<1-\delta$, even division of these counts by $4^{p'}$ leaves room over the $O(D^\eta(s+\log T))$ checkpoints. This is the fixed-set mechanism of Seam 32C §4. It removes a purely geometric argument against *all* forest methods. A color in an adaptive forest can start reading its supposedly omitted block after another block varies. The two-leg replay and (6) do not give a multiparty cylinder estimate.

### 5.3 A true branching CNF test

Give each internal node of a complete binary tree an independent input table on two child words of $z$ bits, returning $z$ bits. Leaves are input words. The root predicate tests one output bit. With $M$ leaves there are $P=Mz+(M-1)z2^{2z}$ table and leaf bits. A direct CNF with input units and binary multiplexer trees has $\Theta(P)$ gates and clauses and $\Theta(P\log P)$ bits with explicit names. Postorder keeps $O(z\log M)$ bits, reads the leaves and one addressed word per internal node, at most $(2M-1)z$ probes to the unit signs. Even a packed projection providing every table bit at one known location cannot force many passes on this family. Both children really choose the address. Replacing the tree by a shared DAG permits many visits under this algorithm. A black-pebbling argument would still have to justify the evaluation constraint for arbitrary BPs. None of the arguments here prescribes a computation order to SAT solvers.

## 6. DAG loop I · arbitrary-depth stages without a reference test

### 6.1 The graph parameter

A binary gate uses any two-input Boolean code. A call to $A$ has an ordered address, one output and positive arity $j\le r$. Allow constants, signed pins, repeats and arbitrary reuse throughout. Zero-arity constants can be substituted. Count paths with pin multiplicity. Add a final terminal which can be implemented by an identity gate of cost one if necessary. A constant or literal output will be impossible for the target for all large $n$, so we can take an actual last output gate and discard unused gates.

Put cuts anywhere in a topological order, including the option of no interior cut. A live output at a cut is an earlier gate used later. At the end keep the designated answer. Raw inputs are available at every stage. Take $w$ to bound the live gate count at interior cuts, with zero allowed. For each stage separately start an expression at every gate **first exported** there (computed in this stage and live at its end, including the final answer). Expand inside the stage, duplicating subexpressions, stopping at constants, raws and earlier live signals. A carried live signal needs no expansion. Define $P_i$ as the number of leaves labeled by raw $i$ across all these expressions, and $P=\sum_iP_i$. Only paths to an export in the **same** stage enter this computation. An export can itself be used in another expression within its stage. The definitions count both uses.

The theorem will require no knowledge of the computed functions. For example, if along every route within a stage from a raw pin to a new export there are at most $b$ vertices with more than one choice of next edge, and at most $f$ choices per such vertex, then $P\le 2Sf^b$. Count termination at an export as one choice, including at an export with further internal uses. This follows by bounding the leaves of the forward tree of continuations from each raw pin. Edges carrying a value across the boundary are represented by one termination. More generally the maximum product of these choice counts suffices, by dividing a unit of mass equally at every choice. Absolute depth can be arbitrarily large. The sharper total-path test allows heavily reused inputs among many cheap inputs.

Charging all paths through the entire computation would fail already for a chain of binary diamonds that compute the same running signal through two paths per step. Putting a cut after each diamond costs one live value and resets the path count. A bound on live values *at every gate* would go too far in the other direction. Section 8 gives stages with linear treewidth.

### 6.2 Why a table per stage is too expensive

Fix all but $m=3\lceil\log n\rceil$ raw variables. A stage with no free raw leaves acts as a map from its incoming live bits to outgoing bits. It may update **all** of them arbitrarily. Writing this map for every stage could cost $\Theta(S)$ even when no raw input varies. Instead compose each maximal run of such stages as one map. Earlier live bits carried through or used many times are part of the same ordered state. There are at most $w$ incoming and $w+1$ outgoing bits (including the final answer). Its table costs at most $(w+1)2^w$ bits plus framing. For a sequence of stages with a single changing parity this gives the expected constant cost. Equality on a prefix and suffix of $w$ input bits distinguishes all prefixes, so dropping intermediate state without preserving the map is unsound.

A stage containing one free occurrence, however, may contain a gate with many oracle pins or a huge computation on the incoming bits. Charging its entire price would preclude (3). We next make the cost proportional to its free **leaves**.

## 7. DAG loop II · compress a partially active stage

### 7.1 Treat incoming bits as formal parameters

Let $F$ be the total free leaf count after unfolding, and put
\[
              \Lambda=\log n+2^w(1+w+r/\log(r+1)).
\]
The following restricted record has length
\[
                        O(\log n+(F+1)\Lambda).                              \tag{7}
\]
We only need the case $(F+1)\Lambda=o(n)$, so all counts used as identifiers are polynomial in $n$. In particular $w=O(\log n)$ there.

In each active stage consider its expressions on the incoming vector $z$ and the free raw leaves. Every wholly inactive subexpression is an arbitrary single bit function of $z$. This includes an arbitrarily large oracle circuit. In the subtree containing the active leaves, a maximal path of nodes with only one active child composes to a table $G(z,b)$ on the incoming vector and the one upward bit. Its length costs at most $2^{w+1}$ bits altogether. Signs on child edges and output wires can be absorbed or tagged. Multiple occurrences of a free variable are always referred to by its true index.

At a branch with $c\ge2$ active children and original arity $j$ there are two choices.
* Record the table on $z$ and the $c$ active child bits. Compute it on all patterns using the actual inactive expressions and the true code or oracle. At most $2^{w+c}$ bits suffice.
* Retain the original operation. In original pin order use a sign and a tag for an active child, or supply a full table on $z$ for an inactive child. This costs $O(j2^w)$ plus the children themselves. In particular a high-arity call keeps its entire address. The oracle in the decoder is the same $A$.

As $\min(2^c,j)=O(cr/\log(r+1))$, the cheaper cost is $O(2^w cr/\log(r+1))$. For $c\ge\frac12\log(r+1)$ use $j\le r$ and otherwise use $\sqrt{r+1}=O(r/\log(r+1))$. The sum of $c$ over branches is at most twice the number of active leaves since each branch spends $c-1$ on excess leaves. There are at most twice that many unary chains plus root and leaf positions, up to a constant factor. For an inactive output of an active stage supply its table on $z$, also for carried outputs. Pay at most $(w+1)2^w$ per stage for these. There are at most $F$ active stages and $F+1$ inactive runs.

For concreteness encode the stage list in sequence with a stop tag, specifying each outgoing length in unary. Incoming length is the preceding outgoing length, initially zero. Expressions are prefix trees with fixed-size tags for a raw, inactive table, unary table, branch table, binary code or oracle. Specify relevant arities and active counts in unary, raw names in $\lceil\log(n+1)\rceil$ bits, branch tables in lexicographic order, and a signed pin pattern before the active subtrees of retained operations. The decoder knows table lengths from these fields. The arity of a branch table is **its active count**, so this option pays no original arity. Unary fields and signs fit the displayed bounds. Whole inactive runs use a list of inactive tables. The last vector has one bit. This proves (7) by induction over expressions and then stages, even for inconsistent formal parameters that never appear during evaluation. No actual value of an incoming wire is guessed.

### 7.2 One direct bit

For each $n$ and oracle $A$ consider every restriction in $\{0,1,*\}^n$ and every such binary record of length at most $100n$ on that restriction. Reject malformed records, including tables longer than the remaining record, before evaluating. Include both output fibers in the restricted cube whenever their size is at least $n^2$. There is a binary labeling of the full cube splitting every included fiber. The sum of probabilities of monochromatic events for independent labels is at most $3^n2^{100n+3-n^2}<1$ eventually.

Define the labeling by assigning values in lexicographic order to minimize this conditional sum, breaking ties toward zero. A specified-color event contributes zero after a conflict and otherwise $2^{-j}$ for $j$ remaining points of that fiber. The two conditional sums average to the previous one, proving success. Clear denominators with $2^{2^n}$. The integers have $O(2^n+n)$ bits. Recomputing everything for every point by scanning all descriptions, restrictions and completions takes $2^{O(n)}$ time even including the written oracle addresses. For bounded small lengths use zero. This defines one bit $B^A$ in direct deterministic $\mathbf E^A$ independently of the width, arity, graph or cut choices.

On **every** restriction leaving $m$ free inputs, the larger fiber of a correct record has size at least $2^{m-1}\ge n^2$, which cannot be monochromatic for $B^A$. Thus (7) implies $(F+1)\Lambda=\Omega(n)$ on every such restriction, uniformly over $A$. This statement follows also by contradiction along any proposed sequence with ratio tending to zero.

### 7.3 Cheapest coordinates and the price bound

Let $P_{(i)}$ be the increasing rearrangement of the raw path counts. At least $n-m+1$ coordinates must occur, since $m$ unused coordinates give a constant restriction with a short literal table. Thus $P\ge n-m+1$. Choosing the $m$ cheapest gives the stronger statement
\[
            1+\sum_{i=1}^{m}P_{(i)}=\Omega(n/\Lambda),\qquad
            P=\Omega(n^2/(\Lambda\log n)).                                    \tag{8}
\]
Indeed the left side is at most $1+mP/n=O(mP/n)$. This proves (3). It suffices even that a fixed positive fraction of labels have total path count at most $2SL$, with a proportional constant loss by averaging there. Arbitrary path explosion on the rest is harmless. For $w\le\gamma\log n$, $L\le n^\beta$, $r\le n^\alpha$ and $\alpha>0$, the bound is $\Omega_\alpha(n^{2-\alpha-\beta-\gamma})$ for fixed parameters with $\alpha+\beta+\gamma<1$. The $r/\log(r+1)$ term absorbs $w$ and the outer log cancels for the polynomial arity cap. For bounded arity this gives $\Omega(n^{2-\beta-\gamma}/\log^2 n)$.

## 8. DAG loops III and IV · scope and stress tests

### 8.1 Non-cut examples with two independent broadcasts

Take even $u$ raw sites on a cycle and add edges $\{i,\pi(i)\}$ for a permutation. Discard loops, retaining parallel edges. Some choices have $\Omega(u)$ edges crossing every set of size in $[u/4,3u/4]$. Indeed sets with at most $cu$ cycle crossings have at most $2\sum_{j\le cu}\binom uj$ choices, by transition locations. For a fixed set the permutation image is uniform at the same size and must be within symmetric difference $cu$ if at most that many permutation edges cross. There are at least $2^{\lfloor u/4\rfloor}$ sets of the given size by choosing from disjoint pairs and completing with fixed sites. The union bound is at most $2(\sum_{j\le cu}\binom uj)^2 2^{-\lfloor u/4\rfloor}<1$ for sufficiently small constant $c$, by $\binom uj\le(\mathrm e u/j)^j$.

Stage one makes $P,Q$ the parities of the two halves of the inputs separately, by balanced trees. Only these two outputs cross the seam. In stage two deliver copies of $P,Q$ to each site by binary trees of identity gates. Make $G_i=P\oplus Q$ at each site from its copies, then $H_i=G_i\oplus x_i$. A receiver per edge takes its two site outputs, and a binary tree reduces the receivers to one bit. The receivers can be arbitrary ordered two-pin oracle calls. There is a version with distinct site functions even at the first junction by using $(P\oplus x_i,Q)$ as its pins instead, and taking its output for $H_i$. Neither the pricing nor the path test requires syntactically different functions.

* Price is $O(u)$, depth $O(\log u)$ and gate fan-out at most four. Each raw pin in the first stage has one path to export, each site raw at most four paths to the answer. Thus $w=2$, $P_{\rm total}\le5u$ in the path notation. The stage-two broadcasts can be arbitrarily complex on the two formal inputs, even with exponentially many paths. Inserting long chains of parity-preserving diamonds on them leaves the raw path bound unchanged.
* A mask of $m=3\lceil\log u\rceil$ free labels hits both halves with probability at least $1-2^{1-m}$. Then $P,Q$ vary independently on the full cube, and at least one of their two occurrences at **each** $G_i$ is exceptional for every single reference, even up to sign. For the variant, hitting at least two labels in each half suffices, also with probability $1-o(1)$ by a union bound over the exceptional draw. Thus the Seam 33C charge $(u/m)\sum_{\rm pins}\Pr[\text{exception}]$ is $\Omega(u^2/\log u)$ on the linear-price examples. Its admissible $D$ would have to be $\Omega(u/\log u)$. This tests the actual semantic criterion. The path theorem uses no reference choices.
* The undirected gate graph contains the site graph with every edge subdivided once. Deleting $o(u)$ vertices, or suppressing outgoing edges at $o(u)$ sources, cannot leave components with $o(u)$ sites. Otherwise group surviving components until at least a quarter of the sites are included. Only $o(u)$ site edges could have been broken, by bounded degree on this subgraph. The same argument rules out sublinear treewidth. In any tree decomposition put unit weight for each site at one bag containing it. A weighted centroid bag leaves components of weight at most half, by walking toward a heavier component until none exists. Removing a sublinear such bag would allow grouping components to reach between a quarter and three quarters, contradicting expansion. Site raws enter at distinct gates. In particular two values live at one chosen time do not give a cheap balanced partition of the site computation.

These circuits witness the scope of the graph condition. They compute their own functions. The lower bound excludes small circuits of that kind for the splitter. The example also shows why charging **all** syntactic paths from each raw across both stages loses the result.

### 8.2 Where the remaining graph condition bites

Bounded fan-out alone does not control (8). For example take $n=2^l$ signals on $l$-bit labels. At layer $j$ each output uses its own previous position and its partner differing at bit $j$. After $l$ layers each starting position has one path to every last-layer position. A final binary reduction tree sends all positions to one output. Fan-out is at most two, depth $2l$ plus input gates and price $O(n\log n)$. With no interior cuts $P\ge n^2$ using one raw pin at each input gate. A cut of the natural order between full layers retains $n$ values. This tests the proposed ledger in that schedule, without a lower bound over equivalent presentations. Unrestricted logarithmic depth or bounded fan-out remains open here.

Nor can arbitrary background addresses be omitted. Two inactive functions of $z$ can differ at exactly one pattern. An oracle may read that pin or distinguish just that pattern at one ordered address. Retaining only the branch masks or only one sign per incoming signal can change the answer. The table and the full-call options in §7 cover both possibilities.

Uniformity means one machine with access to $A$ defines the bit and all constants work simultaneously for all $A$. This is a circuit lower bound for a direct exponential-time language. It implies no such polynomial bound for ordinary SAT, no unrestricted superlinear circuit lower bound and no general reduction of the Track C oracle rate below $k+1$.

## 9. Reproduction and boundaries of the evidence

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_34c_clone_compressed_bssv_past_nlogn_and_noncut_dags/probe_seam34c.py)
~~~

Observed exit 0 and zero bytes on standard error. Optimized execution raised the mandatory assertion guard. The probe uses integers and exact fractions.

| Finite experiment | Observation |
|---|---|
| Encoded length | A complete 8,691-clause toy CNF occupied 651,877 bits. Flipping each of 32 private bits changed 32 disjoint identifier positions per bit. Across 512 offset and target choices, 128 correct witnesses passed, and corrupting a required word rejected them. The toy uses direct name muxes. The large-scale ledger uses the high/low library. |
| Incidence replay | 18,007 classes, 51,576 crosses in classes with both legs varying, 5,088 changes of red core, 1,536 ambiguous red stems. Removing the opposite-core safety check exposed 2,310 unsafe cases. Small samples exercise closure. Separately, all 21 exact $k^3 b$ sample tests passed and the full-core substitutions violated the comparison. |
| Color and profiles | All 81 colorings with the asymmetric probabilities were used for moment and single-color change tests on eight traces. Two common bits produced 160 excess incidences across modular hash choices. The outlier multiplicity bound held. Four independent guessed probes gave overlap 16. |
| Planted trials | Slices had sizes 128 and 64. For two rows on eight raw bits, 114 of 1,024 input-target pairs were missing. Sixteen offset choices gave disjoint ordered hits in both rows and 16 had collisions. The tiny range is deliberately outside the asymptotic regime. All four signed Fourier masses in the separate parity-source test were 4,096 out of 16,384. |
| Small advantage | The second symbolic ledger used $a$ from 65,536 through 131,072, with 18 checkpoint tests on each side of its budget. Among 163 column subsets, 80 individual matrix/subset pairs failed the weight test, yet the family met the half-good test. All 255 nonzero tensor characters had at least six crossing positions in the toy with one failed group. All 40,320 permutations of eight slots were realizable. The sorted-record checker gave 108 feasible and 1,188 infeasible two-request tests. |
| Trace obstruction and branching | The tiny adaptive lookup blocked all 82 tested full products. The projection bound was checked on every nonempty subset of a four-bit leg. Two-child table evaluation agreed in 3,456 tree tests. |
| Circuit records | 3,345 restricted records decoded correctly on 15,680 rows. Erasing inactive address data changed 2,380 answers. The encoding used 10,565 branch tables and 2,415 retained oracle stars, and composed away 7,330 stage boundaries inside inactive runs. |
| Non-cut and splitter | The minimum balanced crossing counts in the two eight-site graphs were 2 and 6. Of 56 three-coordinate masks, 48 forced at least one exception even after minimizing over all local reference tables. The 30-fiber splitter started at conditional sum $15/64$ and reached zero. Adding a singleton prevented splitting. |

The experiments test small instances and inequalities, including intentionally undersized and malformed variants. They do not verify asymptotic quantifiers. In particular, the new randomized step relies on closure under **all** tests in (4), and the small-advantage construction relies on a single set of successful groups for **all** Fourier characters. Neither result follows by checking individual traces or individual output bits alone.
