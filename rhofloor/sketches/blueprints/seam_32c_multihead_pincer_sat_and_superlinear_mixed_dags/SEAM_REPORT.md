# Seam 32C · Canonical SAT under random access and arbitrary-depth mixed DAGs

Stage 1. Based at `8e930a5776e0155a9e57bab58bb0bee205bf45de`. The starting arguments are 31C §§1–7, sibling commit `897e954`. The [standalone probe](probe_seam32c.py) checks finite instances. The arguments below carry the asymptotic claims. No claim of priority.

### Results and scope

Write $T$ for encoded bits of ordinary 3-CNF SAT, $t$ for steps and $s$ for bits of work state. A branching program (BP) reads one input bit per step. Its space is log width, with time supplied by the level. All logs are binary.

| Solver or verifier | Lower bound |
|---|---|
| Any fixed $k\ge1$ mobile sequential input heads, arbitrary paid work tapes | $t(s+\log T)=\Omega_k(T^2/\log T)$, also for nondeterministic UNSAT |
| Fully adaptive deterministic Boolean BPs, even nonuniform, $s\le T^\delta$ for any fixed $\delta<1$ | $t=\Omega_\delta(T\sqrt{\log T/\log\log T})$ |
| Oblivious bit schedules, $s\le T^\delta$ | $t=\Omega_\delta(T\log^2 T)$, also for nondeterministic UNSAT |

Each contradiction uses a single guessed canonical history and a decoder **inside its range**. The multi-head construction changes the map from SAT data to oracle bits. The adaptive construction allows the two sets of varying coordinates to be discovered after the program runs. The covers must work over the possible inputs before choosing a completion.

The communication and BP methods have precedents in [Babai, Nisan and Szegedy](https://doi.org/10.1016/0022-0000(92)90047-M) and [Beame, Saks, Sun and Vee (BSSV), PDF pp. 1–2](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=1). Our question is whether **canonical mixed range avoidance on ordinary SAT encodings** admits these attacks. The adaptive bound does not match the uniform small-space RAM exponent $2\cos(\pi/7)$ in [van Melkebeek, Theorem 1.2, PDF p. 4](https://pages.cs.wisc.edu/~dieter/Papers/sat-lb-survey-fttcs.pdf#page=4). It also makes no claim of a superlinear number of probes of whole logarithmic words.

For circuits let $n$ be input bits, $S$ price and $r\ge2$ the arity cap. A binary truth code costs one. A $j$-pin call to the same Boolean oracle $A$ costs $j$. Pins are ordered, with repetition, constants and unrestricted reuse. Graph restrictions below apply to the undirected **gate graph only**, deleting the raw inputs and merging parallel edges. There is one output. In particular raw fan-out and the geometry of the raw wiring are unrestricted.

| Arbitrary-depth class, every $A$ | Lower bound for a single direct $\mathbf E^A$ bit described below |
|---|---|
| Planar gate graph, $r=o(n)$ | $\Omega(n\log^2(n/r))$ |
| Gate treewidth at most $w-1$, $wr=o(n)$ | $\Omega(n\log^2(n/(wr)))$ |
| A gate partition as in §5.2 with $L\le 2S+1$, $b=o(n)$ checked communication bits and maximum local raw load $\Delta=o(n)$ | $\Omega(n\log^2(n/(1+b+\Delta)))$ |
| Gate treewidth at most $w-1$ | $\Omega(n^2/[\log n\cdot wr(4^w+w\log n)])$, also for arbitrary input slots at every bag |

The partition theorem applies more precisely to the **sum of local raw loads**. It tolerates arbitrary reuse on both kinds of gate. The treewidth estimate in the last row is independent of the communication argument. With constant $w$ and $r\le n^\alpha$, $0<\alpha<1$, it gives $\Omega(n^{2-\alpha}/\log^2 n)$. Neither the general bounded-fan-out case nor a separation of P and NP follows.

## 1. A linear-size violation check

### 1.1 Same-slice experiment

Use $N=2^n$ with even $n$, and fix all shorter oracle slices to zero. Longer slices are irrelevant. Use $G=2^{\lfloor n/1024\rfloor}$ and a padded description length $h=O((n+1)^2 G)$ covering all acyclic mixed circuits of at most $G$ gates, arity cap $n$, on $n$ input bits. Take a fixed sufficiently large constant in $h$. Set $H=2h$. Invalid seeds map to zeros. On the $N$-bit slice $A$, let $F_A$ send a seed to its first $H$ row values in order. The remaining rows of the target will be zero.

Use the postorder construction of [Li, Algorithm 1, PDF p. 8](https://arxiv.org/pdf/2310.17762#page=8), [Lemmas 3.7–3.8, PDF p. 9](https://arxiv.org/pdf/2310.17762#page=9) and [verification, PDF p. 10](https://arxiv.org/pdf/2310.17762#page=10). In a complete binary tree of height $h+2$ let successive leaf pairs spell the successive $2h$-bit integers starting at zero. In left-first postorder assign each internal node the least preimage of its children's concatenation, stopping at the first failure. There are more than $2^h$ distinct bottom pairs. The failed word $Y(A)$ exists.

Guess the stop, the two child labels and the left-sibling roots on the right turns to the stop. These $O(h^2)$ bits describe the completed forest. A violation is bad syntax, an incorrect leaf, a smaller seed at an assigned internal node or any seed at the stop. For a guessed node, expand down from its listed root using halves of $F_A$ to obtain the relevant label. At internal nodes this expansion already enforces the preimage equation. Induction from the leaves fixes all earlier labels to the least choices and forces precisely the first failure. Thus the violation test is UNSAT for a correct history, and every UNSAT history specifies the same missing word on that input.

The test apart from table access has size $O((h+n)^{10})$ and uses at most $N^{1/8}$ table requests eventually. For example, walk at most $h+2$ edges and perform a constant number of additional evaluations. An evaluation uses $H$ rows of $G$ slots. In each slot scan the description, select up to $n$ sources from at most $G+n+2$ wires by comparisons of $O(n)$ bits and Boolean selection, and issue at most one length-$n$ request, using zero for shorter calls. Check syntax separately by the same scans. Path arithmetic, node choices, comparisons and index bookkeeping fit well inside the stated polynomial. Dummy requests may be used. Ordinary SAT can guess the answers and hence the full adaptive list. They must all be checked.

### 1.2 Batched access without a logarithmic price per cell

A separate multiplexer of size $N$ per request would lose the adaptive lower bound. Here is a linear-size **existential** checker for $L\le N^{1/8}$ requests, including their $n$-bit names. Its public wiring may be chosen independently at each length.

Use $B=\sqrt N$ buckets. Each of eight independent permutations of the cells contributes $B$ consecutive groups of $B$ cells to the buckets in order. There is one choice of the eight permutations such that every set of up to $L$ cells admits a matching to its buckets. Indeed for $l$ given cells to land entirely in $l$ given buckets the chance is at most $(l/B)^{8l}$ by sampling without replacement in each permutation. The union bound for a Hall violation is at most
\[
 \sum_{l=1}^L [NB(L/B)^8]^l\le\sum_{l\ge1}N^{-3l/2}<1.
\]
The matching criterion follows, for example, by augmenting paths. If some unmatched job has no augmenting path, all its reachable buckets are matched to reachable jobs with that job left over.

Guess one of the $8B$ entries in each bucket and select its bit by a binary multiplexer. Also compute its true name. The latter has $n$ bits but costs only $O(B)$ gates per bucket. Split the local index so the low part has $u$ possible values with $n/16\le u\le n/8$, a power of two. Precompute all $2^u$ functions of those low bits by direct tables in $O(u2^u)$ gates, and all high-part indicators in $O((B/u)n)$. For each output bit, OR over high prefixes the corresponding indicator AND the precomputed function giving that bit on the prefix. This uses $O(nB/u)$ further gates. The choice of function is wiring. Total size is $O(N)$. Compare each request against the $B$ selected name-bit pairs in $O(LBn)=o(N)$ further gates. Matching serves all distinct requests, and equality of names and values enforces even repeated adaptive reads. Topological induction recovers the true adaptive execution.

A uniform nondeterministic controller seeking an UNSAT certificate can guess the permutations, check them by sorting, and use an additional SAT disjunct for a Hall violation. Guess marked jobs and buckets, check that every marked job has all neighbors marked and that there are at most $L$ jobs marked but strictly more than the marked buckets. Edge tests cost $O(N)$. Sum flags by a balanced tree of adders, with $O(N\sum_i i/2^i)$ gates. This prevents a defective graph from falsely certifying UNSAT. A fixed good graph suffices throughout the nonuniform arguments.

### 1.3 Ordinary bits and padding

Encode a binary truth code by the four clauses excluding its wrong outputs. Constants use units and an output flag is required. Thus an assignment to primary wires has a unique consistent gate extension. Clauses of size at most three suffice. One sign per private bit is enough in the sequential model.

For the BP models use $D=Nn$ independent bits. Partition them into $N$ words of $n$ bits. Reserve an aligned interval of $N$ variable names, fixed by public units to the parities of their low $n$ bits. A pair of clauses equates each data wire to the variable named by its word, using the two implications. The two copies of a varying identifier are **the same bits**. On this family a solver's single query needs at most one query to a $D$-bit input. For the direct representation the word parity gives the corresponding slice bit. This packs $\Theta(\log N)$ varying bits per pair of clauses without a parity circuit at every word.

All identifiers can be fixed-width $n+O(1)$, with the dictionary disjoint from every other variable. The number of clauses is $O(N)$ and the total bit length is $O(Nn)$. Use a delimited core and ignored padding, or public repeated units with a bounded final pad. For each sufficiently large $T$ take the largest even $n$ fitting a sufficiently large fixed multiple of $Nn$ within $T$. Thus $T=\Theta(Nn)$ and data positions can be fixed before choosing public circuitry. These are ordinary explicit binary-name 3-CNF instances. Width restrictions refer to programs on the encoding, not on an abstract vector of clause numbers.

## 2. SAT loop 1 · many heads and a coded oracle slice

### 2.1 Cylinder intersections

There are $p$ independent blocks $X_1,\ldots,X_p$ of $M$ uniform bits. A cylinder intersection is a product of indicators, each omitting at least one entire block. Set
\[
 Z_j=\prod_{i=1}^p X_{i,j},\qquad {\rm GIP}=\bigoplus_{j=1}^M Z_j .
\]
For a cylinder intersection $C$ and a column set $I$,
\[
 \left|\mathbb E 1_C(-1)^{\sum_{j\in I}Z_j}\right|
 \le (1-2^{1-p})^{|I|/2^p}\le 2^{-|I|/4^p}.                    \tag{1}
\]
To see this group all indicators by one omitted block. Average over the first block inside, bound its outside indicator by one and apply Cauchy–Schwarz over the other blocks. Squaring introduces two independent copies of block one. The remaining duplicated factors still omit their respective blocks. Iterate, obtaining the expectation of the sign product over all $2^p$ corners as a bound on the $2^p$-th power. Each selected column contributes the sign of the product of the $p$ pairwise bit differences, which is negative with probability $2^{-p}$. Columns are independent in this final average. This proves (1), even with completely unrestricted local computation. In particular a monochromatic GIP cylinder has density at most $2^{-M/4^p}$.

### 2.2 Make every target appear in a large cylinder

Take $M=N$. Form an $H$-by-$N$ binary matrix $E$ with its first $H$ columns the identity and with every nonempty row sum of weight at least $N/16$. For example choose $16H$ random further columns, repeat that block as often as it fits and pad the remainder with zeros. For a fixed nonzero linear combination the weight $W$ in the random block has
\[
 \Pr[W\le4H]\le 2^{4H}\mathbb E2^{-W}=2^{4H}(3/4)^{16H}<2^{-H}.
\]
Union bound and use $H=o(N)$. Form $A$ with prefix $EZ$ over $\mathbb F_2$ and suffix $Z_{H+1},\ldots,Z_N$. The change from $Z$ to $A$ is invertible. Compute $EZ$ by first folding repeated positions by XOR, then applying the short matrix. This takes $O(N+H^2)$ gates. The product columns cost $O(pN)$.

For any $y\in\{0,1\}^H$, Fourier expansion and (1) give
\[
 \Pr[C,\ EZ=y]\ \ge\ 2^{-H}\left(\Pr[C]-(2^H-1)2^{-N/(16\cdot4^p)}\right).       \tag{2}
\]
Thus a large cylinder can be made to store **any** word in the first $H$ rows by choice of a point in it. The decoder on row $x$ reads $A(x)$ once and masks to zero at $x\ge H$. Its $O(n)$ gates fit in $G$ and the cap is $n$. In the terminology of 31C this is rate one for the zero-extended target, meaning arity at most $n+o(n)$ and $2^{o(n)}$ gates. The code is paid for in the SAT instance. It does not assert that an arbitrary cylinder on a directly split, uncoded table supports the two-party decoder of 31C.

For each history use the violation formula of §1 with this public transformation. If the UNSAT sets all had covers of log size $b$, the union across histories would cover the whole input cube with at most $2^{O(h^2)+b}$ cylinders. In a largest member the history fixes a missing $y$. By (2) this is impossible if
\[
                  O(h^2)+b+H < N/(16\cdot4^p).                 \tag{3}
\]
Indeed the masked lookup at the resulting point produces exactly the forbidden word on the first $H$ rows. This is a collision against the universal interpreter, with one history for all rows. In particular the cost for some history is $\Omega_p(N)$ for fixed $p$. Sending all the blocks costs $O_p(N)$.

### 2.3 Crossing replay

Take $p=k+1$. Place the $p$ private sign blocks in order, with public gaps of length $\Omega_k(T)$ between successive blocks. Heads start at the left. In each epoch of length less than half the smallest gap, each head's reachable interval from its starting position meets at most one block. Some block is entirely missing. This applies also to heads on separate copies of the encoded tape. Work storage, including any copied input, is charged. Allow arbitrary computation between accesses subject to the clock and full state accounting.

Record the state at every epoch boundary, including all head positions, tapes and control. A public epoch number supplies the time. Pad halted configurations by self-loops and demand acceptance at the end. Given a transcript, each epoch starts from a fixed configuration. Local simulation checks that its final configuration is exactly the prescribed next one. The predicate omits the missing block and can existentially quantify the local choices. Concatenation works because **every** persistent bit is in the state. Thus a fixed accepting transcript gives a cylinder intersection, even when the missing block changes. The log cover size is
\[
                   O_k((1+t/T)(s+\log T)).
\]
Negate a deterministic SAT decision or use an UNSAT verifier directly. Worst-case time is $\Omega_k(T)$ already by putting a decisive unit near the far end in ordinary SAT. Therefore (3) gives
\[
                 \boxed{t(s+\log T)=\Omega_k(T^2/\log T).}       \tag{4}
\]
No restriction on the number of revisits or passes was used. More generally if any accepting run splits into $e$ segments each missing one block, the same proof costs $O(e(s+k\log T+\log(t+2)+\log p))$ by recording the cuts and missed indices and rejecting any local attempt to access the missing block. This covers arbitrary addressing within such segments. The factor $4^p$ in (3) must be kept for growing $p$.


## 3. SAT loop 2 · fully adaptive random access

### 3.1 A sharp failure of the fixed partition

Even a fixed read-once schedule can visit one bit of each block in turn, accumulate the column product, XOR it into a running parity, and repeat. It has constant width and computes GIP in $pM$ probes. Every consecutive window of at least $p$ probes sees every block. At fixed $p$, either output needs $\Omega_p(M)$ log cover on these blocks by (1) and its marginal probability, which tends to $1/2$. There is an $O_p(M)$ upper bound by singletons. Equality gives an exact two-party version. Paired reads use constant width, whereas the $2^M$ accepting diagonal points need different rectangles, since an off-diagonal cross is rejected. The same obstruction survives regrouping the schedule at many scales. One cannot price every adaptive history just by the number of large epochs times space at a predetermined partition.

The next steps change the partition and keep only some coordinates inside it. This uses deterministic paths. Disclosing the sets of coordinates as arbitrary lists would itself be too expensive.

### 3.2 Recover two large sets of free probes

Here are details of the embedded rectangle argument adapted from BSSV [PDF pp. 11–13](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=11), [Lemmas 4.10–4.11, PDF pp. 19–20](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=19) and [Lemma 4.12, PDF pp. 20–21](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=20). We specialize to one accepting rectangle and give the counting argument since its deficiency must survive packing.

Use the $D=Nn$ identifier bits in §1.3 directly, with their parities giving $A$ and no code. Assume $s\le T^\delta$, $\delta<1$. Suppose along a subsequence
\[
                     t=o(T\sqrt{\log T/\log\log T}).
\]
Choose an integer $k\ge8$ at least $\lceil t/D\rceil+2$ with $k=o(\sqrt{n/\log n})$. Prepend a sweep of all $D$ bits. Put $q_0=n^{-6}$ and take
\[
             e=\lceil 256 k^2 q_0^{-2k^2}\rceil=2^{o(n)}
\]
epochs of nearly equal length. Each has at most $kD/e$ queries since $e\le D$. Choose a most frequent correct history and accepting checkpoint sequence on the uniform cube. For fixed history the solver is deterministic. The resulting intersection of the $e$ local decision trees has density at least
\[
                   2^{-b},\qquad b=O(h^2+e(s+1)).
\]
Each tree starts at its claimed state and checks its endpoint. Every input, even one failing an endpoint check, is read everywhere by the combined trees because of the compulsory sweep. Simulate each epoch to the end. If using an unlevelled BP, log size bounds the bits per checkpoint. An extra $O(\log T)$ there is harmless.

For an input $x$ let $\nu_j$ count positions read by exactly $j$ different trees. Thus $\sum\nu_j=D$, $\nu_0=0$, $\sum j\nu_j\le kD$. Independently color each tree red or blue with probability $q$ each, neutral otherwise. A color's core consists of positions read **only** by trees of that color. For either color the expected core size is
\[
                  \mu=\sum_j \nu_j q^j\ge Dq^k
\]
by convexity. We need a scale at which the core can be inferred with few errors.

For $a=1,\ldots,2k+1$ let $j(a)$ be the least maximizer of $\nu_jq_0^{aj}$. These indices are nonincreasing and $j(1)\le k$. Indeed the contribution from $j>k$ is at most $Dq_0^{k+1}$, smaller than the largest term at $j\le k$ by the lower bound on $\mu$ at $q_0$. Some three consecutive indices coincide. Let $a$ be their middle and $l$ their value. With $q=q_0^a$ the neighboring maxima imply
\[
                     \nu_j q^j\le\nu_l q^l q_0^{|j-l|}.
\]
Keep a common $a,l$ on at least a $1/(2k^2)$ fraction of the chosen intersection.

The variance of each core size is at most $(kD/e)\sum j\nu_j q^j\le(k^2D/e)\mu$. Indicators with no shared tree are independent, and a position read by $j$ trees has at most $jkD/e$ potentially dependent positions including itself. The last inequality follows because weighting the multiplicity distribution by $q^j$ can only decrease its mean. Chebyshev gives probability at most $4k^2/(e q^k)$ of deviation greater than $\mu/2$.

For either color count two errors. Core positions of multiplicity other than $l$ have expectation at most $4q_0\mu$. Positions read by exactly $l$ trees of that color, at least one of the opposite color and no neutral tree have expectation at most
\[
        \sum_{j>l}\nu_j\binom jl q^j
        \le\mu\sum_{i\ge1}((k+1)q_0)^i\le2kq_0\mu .
\]
Use $\binom{l+i}l\le(l+1)^i$. Markov with threshold $100kq_0\mu$ for the combined errors per color and the variance bound show that a fixed coloring works on at least half the retained points. Call these points good. Their density is $\rho\ge 2^{-b}/(4k^2)$. Each core has size $m_j$ between $\mu/2$ and $3\mu/2$, hence $m_j\ge Dq_0^{2k^2}/2=N^{1-o(1)}$. Here $\mu$ may still depend on the point.

Partition the **whole accepting intersection** by both cores and the outside pattern. Every part is a rectangle in its core coordinates. Splicing red and blue assignments from two points in a part replays each tree's original path from one of the points. The other color's core was never touched. All read sets are preserved in the sense needed for both cores, because the complement of each core is exactly the union read by trees outside that color.

For the red leg, fix a red stem, the partial assignment outside its core. All completions have the same red core since trees outside red run identically and the sweep ensures coverage. Such stems partition the cube. The fixed blue and neutral paths predict the blue core by taking positions with $l$ blue reads by distinct trees and no neutral reads. By the two error bounds, on good points at most $200kq_0m_{\rm red}$ corrections suffice. The number of possible blue cores there is at most
\[
               B(m)= (D+1)^{1+\lceil 200kq_0m\rceil},
               \qquad m=m_{\rm red}.
\]
Indeed one may list the corrections, and the outside pattern follows from the stem. Given this stem and one blue core, completions in the part have precisely the red leg's density within the stem. Hence the fraction within any stem of good points in parts of red density below $\rho/(4 B(m))$ is at most $\rho/4$. Sum over stems and repeat with the colors exchanged. A good point survives both exclusions.

We obtain an accepting embedded rectangle with each leg's deficiency (negative log relative density)
\[
       d_j\le b+O(\log(kD)+kq_0m_j\log D)=o(m_j/n).              \tag{5}
\]
In fact $h^2=N^{2/1024+o(1)}$, $e(s+1)\le N^{\max(\delta,0)+o(1)}$ and $kq_0\log D=O(n^{-4})$. This strict saving of a word length is important.

### 3.3 Pass to sparse varying oracle bits

Each core touches at least $m_j/n$ different words. Assign each word to one of the two colors, retaining at least a third of each touched set for its own color. A fair independent coloring of words and Chebyshev suffice since both counts diverge. In each leg fix all bits in words lost by that leg, choosing a section of at least its old relative density. The two remaining sets of words are disjoint. On each retained word the parity is a balanced map of its still free bits with a constant offset. Projection to parities has equal-size fibers on the ambient cube, so the projected leg's deficiency does not increase. All other word parities are constant. The product of the projected sets is realized by actual accepting inputs.

In each projected leg fix any subset of $a>0$ unfixed coordinates having a pattern of probability greater than $2^{-7a/8}$ to that pattern. On deleting these coordinates the deficiency decreases by more than $a/8$. Iterate. By (5) only a vanishing fraction can be deleted. On the remaining red and blue coordinate sets $U,V$, both of size $N^{1-o(1)}$, every marginal on $a$ coordinates has all atoms at most $2^{-7a/8}$. The two sources remain independent and can be internally correlated. Only this one slice is constrained.

### 3.4 A decoder for unknown, very sparse legs

The following use of the small prefix $H$ avoids needing sparse access to every row of a full random table. Choose
\[
          Q=\left\lceil128nN^2/(|U||V|)\right\rceil=2^{o(n)} .
\]
Use $2Q$ independent uniform $n$-bit offsets, paired in order. For row $x<H$ query the slice at $x$ XOR each offset. XOR the products of the paired answers. Mask other rows to zero. Only the offsets and the final comparator are advice, so this costs $O(Q+n)$ gates with literal wiring and fits $G$ eventually.

For any fixed row the count of pairs landing in $U\times V$ is binomial of mean at least $128n$. The probability of fewer than $64n$ is at most $2^{64n}(1-|U||V|/(2N^2))^Q\le 2^{64n}e^{-64n}$. A union bound over $H$ rows works. This estimate precedes conditioning on distinct addresses. The chance of any address collision across all those rows is at most $(2QH)^2/N=o(1)$, since addresses sharing an offset are distinct across rows. Fix a simultaneous success.

For a nonempty subset $I$ of rows, take all cross pairs in either orientation and write $a$ for their number. All other products contribute **local signs**, possibly correlated with the selected cross positions. Absorb them into signed measures $u,v$ on the two ordered cross lists. Each has $\ell_1$ norm at most one and each entry has magnitude at most $2^{-7a/8}$. This follows by summing the signed mass over all completions of that cross list. Thus
\[
   |\mathbb E(-1)^{\sum_{i\in I}D_i}|=
   |u^\top((-1)^{x\cdot y})_{x,y}v|
   \le 2^{a/2}\|u\|_2\|v\|_2\le2^{-3a/8}\le 2^{-24n|I|}.
\]
The norm follows from cancellation of distinct Walsh rows. Here $D_i$ is the decoder bit. Expansion of the target indicators gives mass at least
\[
                   2^{-H}(2-(1+2^{-24n})^H)>0
\]
for every word. Choose the missing word of the fixed history. Its positive mass supplies a completed oracle on which the decoder contradicts the history. Every row after the prefix has the specified zero output. This proves
\[
              \boxed{t=\Omega_\delta(T\sqrt{\log T/\log\log T})}.  \tag{6}
\]
The little-oh assumption on a subsequence makes the decoder genuinely subexponential. Failure of an eventual big-Omega bound would provide such a subsequence. In particular a deterministic bit-probe solver making a constant number of arbitrary passes with bounded multiplicity cannot have space $O(T^\delta)$.

The same calculation gives $\Omega(T\sqrt{\log(T/s)/\log\log T})$ for $1\le s\le T$ when $\log(T/s)/\log\log T$ diverges. Put $d=\log(T/s)$. In the contradiction $k^2\log n=o(d)$, $e=2^{o(d)}$, $m_j\ge D\,2^{-o(d)}$ and $e s/m_j\le O(2^{-d+o(d)})=o(1/n)$. The rest is unchanged. Linear worst-case bit-probe time alone follows by requiring the parity of all the data parities to be one with a public XOR circuit, since flipping one independent identifier bit then toggles SAT.

### 3.5 Exact scope of the obstruction

A word RAM that reads a whole varying name at once does not obey the one-bit epoch budget. Nor does the rectangle extraction above apply to general nondeterministic BP paths. A path with guesses need not be determined by its initial checkpoint and the fixed variables of a stem. The crossing proof of §2 used a geometric omission independent of those choices.

For $t=T^{1+\varepsilon}$ the scale bound $q_0^{2k^2}$ in this proof becomes smaller than one coordinate and $e$ exceeds $D$. This failure is quantitative. Even the more favorable scheme of assigning a random half of the epochs to a color leaves only $D2^{-k}$ expected exclusive positions if each occurs in $k$ distinct epochs. The GIP and equality examples rule out a general fixed-cut cover theorem at short times. They do not rule out every possible adaptive argument for SAT.


## 4. SAT loop 3 · oblivious schedules and the clock audit

### 4.1 Omit one of many colors

Here is a common lemma for the last SAT attack and the DAG attack. There are $D$ ordered data coordinates and a collection of pieces. Each piece has a fixed set of at most $\Delta$ coordinates it can use. Count a coordinate once per piece and write $L$ for the sum of the sizes. For a nonnegative overhead $b$ put
\[
              R=D/(1+b+\Delta),\qquad g=\log R .
\]
In this section $R$ is a ratio of sizes, unrelated to the arity rate. Suppose $R\to\infty$ and $L\le Dg^2/4096$. Set $p=\lfloor g/8\rfloor$. Eventually one can choose $p$ disjoint ordered groups of data coordinates, each of size at least
\[
                          m=\lfloor D R^{-1/8}/(10p)\rfloor ,    \tag{7}
\]
with each piece missing one group completely. The groups can be in order, with every coordinate in a group preceding every coordinate in the next.

At least half the positions have incidence at most $d=g^2/1024$. Split these in order into $p$ chunks of at least $D/(4p)$ positions. Color pieces independently uniformly with $p$ colors. In chunk $j$ retain positions incident to no piece colored $j$. The expected count $\mu_j$ is at least $D(1-1/p)^d/(4p)\ge DR^{-1/8}/(4p)$ eventually, by $\log(1-1/p)\ge-2/p$. Indicators sharing no piece are independent, so the variance is at most $(1+d\Delta)\mu_j$. The union bound for falling below half the mean is at most $4p(1+d\Delta)/\min_j\mu_j=o(1)$. Truncate each successful chunk to $m$. Note that
\[
                        m/4^p\ \gg\ b+1
\]
since $4^p\le R^{1/4}$ and $b+1\le D/R$. This is an existence argument, with no cost of announcing the groups to anyone.

### 4.2 Application to the SAT schedule

Take $D=Nn$ varying bit positions as in §1.3. The oblivious schedule is fixed at length $T$ **before** choosing any of the public clause data. Let $\delta<1$ be fixed, $s\le T^\delta$, and assume $t=o(T\log^2 T)$ along a subsequence. Use $e=\lceil D^\eta\rceil$ consecutive epochs with $0<\eta<\min(1/4,(1-\delta)/3)$. Repeated references to the two copies of an identifier count as references to the same bit. Each epoch is a piece with $\Delta\le\lceil t/e\rceil$ (empty epochs allowed), and $L\le t$. Use
\[
                       b=C(h^2+e(s+1)+H)
\]
with a large constant. Then $R\ge D^{\Omega_\delta(1)}$, $g=\Theta_\delta(\log T)$, and the lemma applies.

We need distinct **words** for the selected bits. Greedily take $\lfloor m/(2pn)\rfloor$ positions in each group, discarding a word globally each time a position is selected. All discards together remove at most $m/2$ positions from any one group. Set all unselected identifier bits to zero. The remaining word parities are single independent bits. Denote the new common group size by $M$. We still have $M/4^p\gg b+1$, since only polylogarithmic losses were incurred and $R$ is polynomially large.

Use those $p$ groups as blocks for (2), with the code built for $M$ columns, writing its $H$ outputs into the oracle prefix and using zeros elsewhere if needed. The formula has a public choice of wires reading the selected word parities, and all dictionary and data clauses stay in their original positions. There are at most $N$ selected words. The cost $O(pM+H^2)$ fits. Neither the grouping nor the code depends on the assignments of the remaining private bits or on the history. Use a fixed good graph. For any accepting checkpoint sequence and history, each epoch misses its assigned group and checks its endpoints without that group. Thus (3) with $M$ in place of $N$ contradicts the choice of $b$. We have proved
\[
                       \boxed{t=\Omega_\delta(T\log^2 T)}.       \tag{8}
\]
This includes nondeterministic UNSAT, permitting the state transitions to depend on private bits. It requires an input-independent schedule. The $p$ here grows with the input, whereas (4) was optimized for fixed $p$.

### 4.3 Avoiding a circular diagonalization

* The interior map enumerates **all** $G$-gate descriptions. Its computation never calls a SAT solver. Only its evaluation on one short path enters a SAT instance. Its circuit is public. At no point do we feed the solver's time bound or a solver circuit back into $F_A$.
* The choice of a successful history costs $O(h^2)$ once. Its signs or equivalent constants are public after conditioning. The communicating tests apply to ordinary UNSAT for this **fixed** history on all possible private inputs. In §3 the one chosen transcript also fixes all epoch starts before computing the cores. Advice for the sparse decoder is chosen later. The interpreter has always included every such circuit.
* The prefix has length $H\ll N$ but exceeds the entire seed length. A decoder of the prefix **and a specified zero suffix** suffices. No storage theorem for arbitrary cylinder intersections or for an infinite sequence of adaptive tails is implied. The single-length contradiction avoids any assertion that intersecting successive embedded rectangles preserves their feet.
* The direct clock can also be checked separately. Given a uniform $O(T^a)$ UNSAT verifier on all paths, $a\ge1$, both colors of the canonical bit on even lengths (zero by convention on odd lengths) have nondeterministic direct clocks $O(2^{Kn})$ for any $K>a$. Use §1 with the direct table, guess a graph and a history, use the Hall disjunct, and run the verifier. A deterministic SAT solver supplies such a verifier. Correct graphs exist and a bad graph cannot pass. Reads of the $n$-slice, writing queries on an erased tape, generating the ordinary clauses and sorting the graph cost $N\operatorname{poly}(n)$. For the name tables one may sort bucket entries by local index and group the low parts for each output bit, using $O(n)$-bit records. All regular trees and comparisons can be emitted in indexed order. The solver term is $O((Nn)^a)$, strictly within the stated clock. For the coded version one may guess the short systematic code, reject malformed codes and include a disjunct for a nonzero combination of weight at most $4H$ on the short random block. That check is polynomial in $H$ with quadratic matrix work and linear-size summation. To supply any given $A$ invert the systematic prefix and take one block equal to $Z$, the others all ones. For this uniform variant use a code of minimum short weight strictly above $4H$, as proved in §2.2.
* The clock observation is independent of the cover proof. In particular an inverse choice of one representation of $A$ does **not** prove a cheap protocol over all its representations. In §2 that guarantee comes from correct verification on every encoded input and the omitted-block simulation. The lower bounds also hold for nonuniform programs where no uniform generator of their advice is promised.

## 5. DAG loop 1 · replace live-wire accounting by checked cuts

### 5.1 A reuse counterexample to charging every active fork

For a syntactically reached circuit let $a_v$ count reached input pins and $f_v$ count outgoing occurrences including the output terminal. With $R_0$ uses of free raws, counting both ends of the reached wires gives
\[
  \sum_{\rm reached}(a_v-1)+\#\text{reached terminals}
      =R_0+\sum_{\rm reached}(f_v-1).
\]
An upper bound can discard negative terms. For a random $m$-set a gate with $d_v$ distinct raw ancestors is reached with probability at most $\min(1,md_v/n)$. This is the quantity used by 31C §7.

Take two rails $P_i=P_{i-1}\oplus x_i$ and $Q_i=A(P_i,Q_{i-1},x_i)$ with fixed starting bits, output $Q_n$. Price is $O(n)$, the gate graph is planar with constant treewidth, and $\Theta(n)$ prefix gates contribute one unit each to the capped excess for $m\ge2$. Even the true expected reached excess is linear by considering the last half of the prefix gates. Claiming small excess from planarity, constant fan-out, or small treewidth would fail. The cheap ladder computes its own function. It witnesses failure of that charge, with no conclusion about the target below.

### 5.2 A target that can choose a partition

Use data bits, as many selection bits, and a binary parameter $p$. Take the selected data in order, divide into $p$ equal consecutive groups, and return GIP on the groups. Use zero on malformed parameters or empty groups. One can allocate $\lfloor n/3\rfloor$ bits each to data and mask and use the remaining bits for $p$, ignoring surplus bits. This target is polynomial-time and independent of $A$.

Suppose a mixed DAG admits a partition into pieces with $L$ total and $\Delta$ maximum distinct local data bits as in §4.1. For fixed selectors suppose both output colors admit covers by $2^b$ choices **each**, where a choice is a conjunction of one predicate per piece on its own local bits. The partition and sets of available data bits must work before fixing the selectors. The predicates may depend on the selectors, guesses and $A$ and can otherwise be arbitrary. No efficiency in finding the partition or cover is needed.

For example, partition the actual gates and transmit the values of all gates used outside their own pieces, **once per source**, along with the output. Each piece evaluates in topological order on its local raws and the guessed incoming bits, checking all its promised outputs. Even if the quotient has cycles, agreement is sufficient by induction in the original DAG. This costs at most the number of broadcast sources plus one. Another example removes gates of total arity $J$. Announce their input vectors and answers, checking answers publicly against $A$ or the binary codes. Each remaining component receives the announced answers, computes its own gates and checks its supplied pins and the output if applicable. A raw pin at a removed gate can have its own singleton piece. This costs at most $2J+1$ bits, with $L\le2S+1$. Constants can be handled in the checks. Raw parallel edges can only reduce the distinct local load. The proof does not assume there is a partition of the **raw variables** separating the components.

Set $D$ to the data count. If $R=D/(1+b+\Delta)$ diverges, then
\[
                         L=\Omega(D\log^2 R).                   \tag{9}
\]
Otherwise apply §4.1 on a violating subsequence. Set $p$ and the mask to select just the retained groups, and fix other data. Each piece now omits a group. A choice accepting either color gives a monochromatic cylinder intersection, and at most $2^{b+1}$ of them cover every assignment. This contradicts (1) since $m/4^p\gg b+1$. In fact the explicit small-$L$ condition of §4.1 is impossible eventually.

This is a restriction using the circuit's **incidence sets**, followed by a communication calculation. No independence, switching lemma or shrinkage of computed pins is needed. It works with arbitrary oracle behavior inside the pieces, and applies after any prior cuts whose checked costs are included in $b$.

## 6. DAG loop 2 · planar, treewidth and sparse cuts

### 6.1 Planar gate graphs

Give a gate $v$ cost and weight $j_v$ equal to its number of pins, so $\sum j_v\le2S$ and $\sum j_v^2\le2rS$. Apply [the weighted planar separator theorem, Theorem 6.1, PDF p. 24](https://web.cs.dal.ca/~nzeh/Publications/planar_separators_sicomp08.pdf#page=24) to the simple gate graph. For $0<\tau<1$ there is a set of total cost $O(\sqrt{\sum j_v^2/\tau})$ whose removal leaves components of weight at most $\tau\sum j_v$. Thus in §5.2 one may use
\[
                   b=O(1+\sqrt{rS/\tau}),\qquad
                   \Delta\le1+2\tau S.                         \tag{10}
\]
Paying one bit per separator vertex regardless of its input vector would be unsound. A single lookup can combine arbitrary private bits from both sides. Conversely paying for every outgoing edge is unnecessary.

Put $M=n/r\to\infty$ and $\tau=M^{-1/4}$. If $S=o(n\log^2 M)$ on a subsequence, then $b=O(1+nM^{-3/8}\log M)$ and $\Delta=O(1+nM^{-1/4}\log^2 M)$. Hence $\log R=\Omega(\log M)$, contradicting (9) and $L\le2S+1$. We obtain
\[
                          S=\Omega(n\log^2(n/r)).               \tag{11}
\]
More generally the second moment $\sum j_v^2$ in (10) is sufficient. Any planar sequence with $S=O(n)$ and $\sum j_v^2=o(n^2)$ is excluded by taking $\tau\to0$ sufficiently slowly. Planarity is allowed to fail on a set of gates of total arity $o(n)$ for this exclusion, charging them first.

### 6.2 Treewidth and less regular decompositions

A tree decomposition has a bag for each node of a tree, contains both ends of each gate edge together somewhere, and has a connected nonempty set of bags for each gate. Assume bags have size at most $w$. Assign each gate's pin weight to one containing bag. Root the tree and sweep upwards. When unassigned subtree weight exceeds $\tau$ times the total, mark that bag and reset this weight to zero for propagation. There are at most $1/\tau$ marks by disjoint charging. Every remaining tree component has assigned weight at most $\tau$ times the total. Delete the gates of marked bags. By connectedness an undeleted gate and its assigned weight stay in the same tree component, and neighboring undeleted gates stay together. Thus $b=O(1+wr/\tau)$ and $\Delta\le1+2\tau S$. With $M=n/(wr)\to\infty$ the same choice $\tau=M^{-1/4}$ proves
\[
                           S=\Omega(n\log^2(n/(wr))).            \tag{12}
\]
This includes graphs made forests by deleting at most $w-2$ gates, by putting those gates into every bag of a width-one decomposition. One can instead use the maximum sum of pin costs in a bag in place of $wr$.

The general result (9) also covers $o(n)$ arbitrarily shared broadcast bits whose removal as **edges from the source** leaves pieces of raw load $o(n)$, provided the producing piece checks each broadcast. It does not require any hereditary separator theorem. For example one can have nonplanar components, arbitrary binary and oracle gates in every component, and arbitrarily many occurrences of each broadcast. If $b+\Delta\le n^{1-\epsilon}$ for fixed $\epsilon>0$, the price required is $\Omega_\epsilon(n\log^2 n)$.


## 7. DAG loop 3 · summing the cost of small interfaces

The previous proof charges the circuit once for an entire separating set. At small treewidth we can do better by restricting the inputs first and replacing whole inactive regions by local truth tables. It is important that the regions can still process **computed** signals.

### 7.1 A direct exponential-time bit

Build a variant of the 31C splitter. For each of the $3^n$ restrictions enumerate descriptions of length at most $100n$ on the remaining variables. Allow ordered mixed DAGs with signed references to constants, free inputs and earlier gate outputs. In addition, a pin may use a local truth table with a list of earlier gate references as arguments. Encode arities and list lengths in unary with terminators, types with a constant number of bits, binary codes with four bits, references with $\lceil\log(102n+3)\rceil$ bits and truth tables verbatim in binary order. Use one output reference. Invalid descriptions may be skipped. For each description include both output fibers as subsets of the full cube with the given outside values.

Choose a table splitting every such set of size at least $n^2$. Under independent fair labels the total expected count of monochromatic events is at most $3^n 2^{100n+3-n^2}<1$ eventually. In lexicographic order choose a bit minimizing the remaining conditional sum. For each required color in each set, conflict costs zero, otherwise the contribution is $2^{-a}$ for $a$ unassigned points. Clear denominators with $2^{2^n}$, so the integers have $O(2^n+n)$ bits. Enumerating all records, all assignments and even rescanning the partial labels on each step is $2^{O(n)}$ including oracle calls on written addresses. Default to zero for bounded small lengths. This defines a single deterministic $\mathbf E^A$ bit $B^A$ independent of the future width and arity parameters. Its construction does not rely on finding the decomposition efficiently.

### 7.2 Mark bags, then close under least common ancestors

Take a circuit computing $B^A$ with gate bag size $w$. An output which is a constant or a raw literal is immediately split. Otherwise choose $m=3\lceil\log n\rceil$ free coordinates uniformly. The expected count of free raw pin occurrences is at most $2Sm/n$. Fix a set attaining at most this bound and fix the outside arbitrarily.

Root the decomposition tree. Mark one bag containing the output gate and one containing the receiving gate of each free raw pin. Close these marks under least common ancestors. There are at most $2(1+2Sm/n)$ marked bags after closure, since each added branching node has at least two children in the compressed tree spanning the original marks. Retain every gate in a marked bag, once. This gives at most
\[
                             a=2w(1+2Sm/n)
\]
retained gates. Multiple raw occurrences at the same gate can only help.

Each remaining tree component touches at most two marked bags. It can have at most one parent-side neighbor, and two downward marked neighbors would have an unmarked least common ancestor inside the component. A gate not retained has all bags in just one such component. Adjacent unretained gates belong to the same component. If a retained gate is adjacent to it, the retained gate occurs at a neighboring marked bag by connectedness. Thus any connected group of removed gates has at most $2w$ distinct retained neighbors. No free raw enters a removed gate.

Consider a pin of a retained gate supplied by a removed gate. Expand its upstream cone only until retained gates or fixed inputs. Every retained source encountered is an earlier gate, and all are among the at most $2w$ neighbors. Replace the **entire function** of those sources at that pin by a table of at most $4^w$ bits. Evaluate it on arbitrary source patterns if needed. Infeasible patterns are harmless. Different pins may use different subsets and tables. This works when a region both consumes and supplies retained values, since we use only the actual directed ancestors of each pin. The same induction proves correctness even with many interleaved oracle queries. All retained gates, including oracle calls, still have their true ordered pins and arities.

The total description length when $a\le n$ is at most
\[
                    O\big((1+a)r(4^w+w\log n)\big).              \tag{13}
\]
This counts the table, list and global reference names for **each** pin. In particular no constant-background pin gets silently deleted. If at least $m$ raw coordinates are unused, make those $m$ free and fix everything else. A constant record contradicts splitting that subcube. Consequently $2S>n-m$ and $1+2Sm/n=O(Sm/n)$.

If $S=o(n^2/[\log n\cdot wr(4^w+w\log n)])$, we have $a=o(n)$ and (13) is $o(n)$. The larger output fiber in this restriction contains at least $2^{m-1}\ge n^2$ points. Its record would be split, a contradiction. The argument works on any violating sequence, even with changing oracles. Hence uniformly
\[
             \boxed{S=\Omega\left(
             \frac{n^2}{\log n\cdot wr(4^w+w\log n)}\right).}    \tag{14}
\]
For example, if $r\le n^\alpha$ and $w\le c\log n$ with $\alpha+2c<1$ and $c>0$, the lower bound is $\Omega(n^{2-\alpha-2c}/\log^3 n)$ by a coarse estimate. This is polynomially superlinear. The number and depth of reused gates have no separate cap.

To obtain the single bit advertised at the start, reserve a mode bit. On the remaining inputs choose either the selector of §5.2 or $B^A$ by this mode. Hardwiring it preserves the same gate graph, price upper bound and arities when constants fill the original slots. In the selector mode use the data positions among the remaining inputs for $D$. Replacing $n$ by $n-1$ in the arguments does not change the asserted asymptotic bounds.

## 8. DAG loop 4 · escape tests and frontiers

**Vertex cost matters.** If a shared parity feeds every pin of a long lookup, freeing one raw can keep every pin active and perfectly correlated. The cut proof checks each announced input or a producing broadcast. The transfer proof uses the joint local dependence. An unchecked guessed separator bit can already change the final answer in a two-piece DAG. The probe measures this directly. The ladder of §5.1 has linearly many reached forks and is covered structurally by both improved arguments.

**Small numerical fan-out alone supplies no cheap partition.** Here is a graph obstruction with binary gates only. On $u$ ordered sites take a path and the edges $i\to\pi(i)$ of a permutation, reorienting nonloops forward and retaining multiplicity. There are permutations for which every set of size between $u/4$ and $3u/4$ has $\Omega(u)$ crossing edges. To prove it, if there are at most $c u$ path crossings there are at most $2\sum_{i\le cu}\binom{u-1}i$ choices of the set. For a fixed such set $I$ of size $l$, $\pi(I)$ is a uniform $l$-set. At most $cu$ permutation crossings imply $|I\triangle\pi(I)|\le cu$. The probability is at most $\sum_{i\le cu}\binom ui/\binom ul$. The denominator is at least $2^{\lfloor u/4\rfloor}$ by selecting one point from each of $\lfloor u/4\rfloor$ disjoint pairs and filling out the size from unused points. The two numerators have combined log at most $2u c\log(e/c)+O(\log u)$ for small fixed $c$, by the binomial bound. The union probability tends to zero.

Each site receives at most three earlier signals and introduces a distinct raw bit. Combine by a constant-size binary chain, retaining the path to the final output. Split up to three outgoing uses with a constant-size binary copy tree (e.g. projection gates), so internal fan-out is at most two. These connected site gadgets have constant size and total price $O(u)$. Removing $o(u)$ broadcast sources or $o(u)$ bounded-cost gate vertices compromises only $o(u)$ sites and their incident edges. If every piece had $o(u)$ distinct raws, the untouched sites could be grouped to a balanced cut with $o(u)$ crossings, impossible. This refutes a universal deduction of the structural cut from fan-out two. It gives no linear circuit for either hard mode. The example concerns cuts of the presented graph, with no assertion about better equivalent presentations or arbitrary semantic covers.

**Arity can defeat even a formula.** For the selector alone, choose $A$ to store that bit at identity addresses and a single $n$-pin gate suffices. For any fixed direct deterministic bit machine of time $O(2^{Kn})$ including the combined bit, choose a constant integer $c>K+2$, $c\ge 3$. At successive large $n$ run every row consistently with earlier commitments, fixing each new read. The total committed cells through the current runs and previous storage are $O(2^{(K+1)n}+2^n)$. Among $2^{(c-1)n}$ disjoint prefix banks on the $cn$-slice, at least one is untouched. Store all outputs there. Leave other cells available, filling unused bits arbitrarily at the end. All executed paths persist. Thus for some oracle a single $cn$-pin gate at depth one computes the machine eventually. Unknown constants in a linear arity allowance cannot be ignored. The proof does not locate a critical constant for the oracle-dependent bit.

**What remains.** For the graph criteria, sublinear arity on planar graphs and sublinear maximum bag cost are sufficient, while a sufficiently large linear arity is a real obstruction. The structural advantage already fails for the bounded-degree family above. The factor $4^w$ in (14) pays arbitrary truth tables on the interface, and (9) still works beyond that regime. These are frontiers of the proofs. We do not determine the minimum fan-out or depth of linear circuits for the constructed language. No arbitrary-depth unrestricted binary circuit bound is claimed. At the zero oracle such a result would in particular give an ordinary $\mathbf E$ superlinear lower bound.


## 9. Reproduction and limits

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_32c_multihead_pincer_sat_and_superlinear_mixed_dags/probe_seam32c.py)
~~~

The script rejects optimized execution. It uses the standard library, integer and rational arithmetic and a dedicated generator seeded with 320032. No project files are imported. The following counts are for the entire run in the saved order.

| Check | Observed |
|---|---|
| History and clauses | 21 unique postorders. Rejections included 8,254 leaf errors, 5,013 smaller seeds and 24 preimages at the stop. Packed dictionary clauses had 16 positive and 16 negative cases. |
| Batch access | 480 good and 96 deficient two-permutation toy graphs. A Hall witness was checked against matching. 5,120 adaptive lists included 1,280 repetitions. Name synthesis recovered 8,128 entries. |
| Cylinder calculation | 5,152 cylinder intersections, including 946 nontrivial monochromatic ones, and 262,144 syndrome rows. With a toy lookup seed and a constant seed, 184 full-image cylinders excluded 368 candidate fixed histories. |
| Physical crossing | 110 distinct two-head transcripts with 378 changes of omitted block and 532 epochs reading two blocks. Exactly 31 inputs accepted. Relaxing the replay to one omission type leaked 120 transcript-input pairs. |
| Adaptive checkpoints | 16 traces, 2,602 rectangle classes, 956 with both legs varying, 821 stem cases with changing opposite core. 336 multiplicity-scale tests. |
| Packed legs and decoding | 240 overlapping word splits, 3,803 projected patterns and 37 coordinates removed. 48 signed Walsh checks and 64 target masses. 80 independent-offset layouts survived both hit and collision tests. A separate affine sampling experiment had 2,496 hits, 5,568 misses and 254,080 collisions. The proof uses independent offsets. |
| Access failures | 74,924 read-once GIP evaluations, 10,795 pairs of diagonal equality paths with rejected crosses, 522 full-coverage windows. 48 oblivious checkpoint traces after repairing two conflicting epoch colors. |
| DAG cuts | 7,322 piece colorings, 6,600 simultaneous successes and 19,800 selector restrictions. 192 checked evaluations in 67 transcript rectangles, with 64 wrong answers possible when a check was dropped. 144 weighted bag cuts, 136 proper planar rung cuts in the independent search. |
| Transfers and splitter | 3,200 restricted evaluations checked all retained gates. Of 2,874 transfer tables, 529 varied. Reached-gate accounting used 15,311 reached gates and 13,891 positive excess occurrences across the trials. The small splitter covered 290 cells with initial mass $145/16384$. |
| Escapes and budgets | 4,096 ladder evaluations and 1,970 reached shared prefixes summed over masks. Minimum balanced cut costs 1 and 6 on the path and permutation examples. 508 stored rows replayed their original reads. The illustrative exponent mesh had 23 passing and 110 excluded forest budgets, and 78 strict clock inequalities against 91 without slack. |

The tests scale down the parameters. For example the coded-history check uses two possible seeds and the transfer test uses a bag tree with 31 nodes. The finite counts neither certify the asymptotic thresholds nor replace the existence proofs. The most consequential dependencies are the linear-size name verification in §1.2, the cost of conditioning on the two read sets in §3.2, and the requirement that every cut bit be checked in §§5–7.
