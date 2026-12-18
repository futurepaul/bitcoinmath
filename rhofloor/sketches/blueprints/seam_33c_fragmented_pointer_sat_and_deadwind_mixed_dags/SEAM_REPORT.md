# Seam 33C · Fragmented addresses, asymmetric replay and differential gate accounting

Stage 1 at `8e930a5776e0155a9e57bab58bb0bee205bf45de`. Arithmetic checks are in the [probe](probe_seam33c.py). All logs are binary except $\ln$, and $\mathrm e$ denotes the natural base. No priority claim.

## Results

**Adaptive SAT.** On the explicit binary-name encoding of 3-CNF in §3, let $t$ count individual bit probes, with one arbitrary address per step and $s$ bits of persistent state (log width, with a free level clock). For any nonuniform deterministic solver and even for a nondeterministic UNSAT solver with at most $g$ guessed bits along an accepting computation, put
\[
 d=\log\frac{T}{s+g+1}.
\]
When $d\to\infty$, the worst-case time at encoded length $T$ satisfies
\[
                 \boxed{t=\Omega(Td/\log d).}                    \tag{1}
\]
One successful short-guess path per yes instance suffices, with soundness on all paths. In particular, for **every fixed** $0\le\delta<1$, $s+g\le T^\delta$ gives
$\Omega_\delta(T\log T/\log\log T)$. This is $\omega(T\sqrt{\log T})$. Every address can depend on the current state and level. At $g=0$ a deterministic solver for either output convention suffices by flipping the final answer. The nondeterministic conclusion concerns verification of **UNSAT**, with the quantified guess bound. No unrestricted nondeterministic result is claimed.

**Mixed DAGs.** Use one direct deterministic $\mathbf E^A$ bit, for every Boolean oracle $A$, with a price $S$ of one per binary truth code and $j$ per ordered $j$-pin lookup of $A$. Let $r\ge2$ bound fan-in. Constants, repetitions, signs and unlimited reuse are allowed. There is no depth bound. Here are two independent criteria, neither requiring balanced separators.

* If one can evaluate with $s$ bits of registers and control and at most $L$ raw visits per paid raw pin, then
  $S=\Omega(nd/(L\log d))$ for $d=\log(n/(s+1))\to\infty$, $L\ge1$. Recomputing gates and input-dependent execution are allowed. For constant $L$ this is superlinear throughout $s=o(n)$. Section 5 gives the precise simulation, including synchronous and bounded-span consequences.
* For every gate one may choose a reference signal. Charge secondary pins by their cost of varying independently of this signal, as defined in §§6–7. If the sum of charges is at most $2SD$, $D\ge1$, then
  \[
     \boxed{S=\Omega\left(\frac{n^2}{D\log n\,(\log n+r/\log(r+1))}\right).}       \tag{2}
  \]
  For example, an arbitrary circuit in which, for each gate, all pin functions given one common signal depend individually on at most $n^\beta$ additional raws satisfies (2) with $D=n^\beta$. The common signal can change at each gate. This includes the purely wiring-based test in §6. For $r\le n^\alpha$, fixed $\alpha>0$, $\beta\ge0$, $\alpha+\beta<1$, the bound is $\Omega_\alpha(n^{2-\alpha-\beta})$. For binary gates it is $\Omega(n^{2-\beta}/\log^2 n)$. A semantic version permits **full-support** unate residuals, giving $\Omega_\alpha(n^{3/2-\alpha})$ for $0<\alpha<1/2$ and $\Omega(n^{3/2}/\log^2 n)$ at bounded arity.

All constants in the DAG results are uniform over $A$. Section 8 gives a single mode extension retaining the previous planar and treewidth exclusions, and examples with linear balanced separation cost and linear treewidth. There is no unrestricted superlinear Boolean circuit claim, SAT polynomial exponent, general word-RAM bound, or separation of $\mathbf P$ and $\mathbf{NP}$ here.

## 1. SAT loop I · force a branching computation, then attack the premise

Consider a complete binary tree with $M$ leaves. Each leaf is a $u$-bit pointer stored as the XOR of $h$ shares in distinct arrays. At each internal node combine both child words by a public $O(u)$-gate map, for example addition modulo $2^u$ with fixed bit permutations. Test the root. A Tseitin realization takes $O(Mhu)$ gates. Both children can affect every ancestor. A more ambitious variant follows an address computed at each node to retrieve another shared word.

**Referee test.** For a fixed layout, a depth-first BP accumulates a leaf one coordinate at a time from arbitrary arrays. The bit-probe cost is exactly $Mhu$ for all the leaves, with $O(u(1+\log M))$ live bits even for arbitrary public binary maps on words. The schedule can be hardwired. When an internal node makes an additional data-dependent lookup, retain the index and do $hu$ more probes. A height-$\log M$ tree still costs $O(Mhu)$ probes. This defeats the proposed stack obstruction when $u=O(\log M)$. Addition without permutations already gives a tight read lower bound for the entire root word, or for the predicate that the sum is zero on the all-zero input, since each input flip matters there. Distance between shares has no effect. General DAG pebbling would additionally need to exclude solvers that skip the prescribed evaluation.

**Pivot.** Put the branching in the *set of possible challenges*. One guessed collection of address pairs has to supply a long word simultaneously, with a product at every pair and an XOR across pairs. The addresses can be chosen **after** locating two free sets in a purported UNSAT computation. A missing word is public during that computation. The checker has no advice about the computation. The rate needed for the contradiction will come from the number of ways to change two parts of the same input.

## 2. SAT loop II · charge only a sample of the larger core

This is a modification of the decision-forest method of [Beame, Saks, Sun and Vee, §§4.5–4.7](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=18) used in Seam 32C §3. The new step is the two different sample counts in §2.3.

### 2.1 Setting and failed symmetric attack

On $D$ independent bits consider a conjunction of $e$ deterministic adaptive decision trees. On **every** input they jointly read every bit, each tree makes at most $kD/e$ probes, and $k$ is an integer tending to infinity. Write $F$ for the accepted set and $2^{-c}$ for its density. Take
\[
 q=1/4,\quad p=k^{-10},\quad e=\lceil k^4p^{-k}\rceil,\quad
 k\log k=o(\log D),\qquad c=o(Dp^k).                              \tag{3}
\]
The conclusion will be an embedded product inside $F$ with leg lengths $m,b\ge Dp^k/2$ and deficiencies $o(m),o(b)$, respectively. Deficiency of a set of $a$ bits is $a-\log|\text{set}|$. The legs may have very different lengths.

At a point $x$ independently color **trees** red, blue, neutral with probabilities $q,p,1-q-p$. A core is the set read only by trees of one indicated color. Let $R,B$ denote the two cores. For fixed colors the red stem is the assignment outside $R$, including its domain. It fixes the paths of all nonred trees. All completions of the stem have the same $R$ by total coverage. Thus red stems partition the entire cube into subcubes. The same holds for blue.

A full red stem need not determine $B$. For example a red tree reading $i$ can next read $j$ or $l$ according to that bit, while a blue tree reads $j,l$. Fixing $j,l$ still leaves two possible blue cores. Repeating independently gives $2^a$ possibilities for $a$ such switches. Also, with exactly $k$ distinct trees per bit and two equal probabilities $q$, the expected count read by red and blue with no neutral reader is $(2^k-2)D q^k$, compared with $Dq^k$ exclusive to red. A naive disclosure of all ambiguities fails even at tiny $q$. Knowledge of a regular multiplicity can help, but forcing concentration at one multiplicity is exactly where the quadratic-in-$k$ exponent entered the earlier method.

### 2.2 An asymmetric envelope

For fixed $x$ let $\nu_j$ count bits read by $j$ distinct trees and let $M(z)=\sum_{j\ge1}\nu_j z^j$. Then $\sum\nu_j=D$, $\sum j\nu_j\le kD$. On $0<z\le1$,
\[
 M(z)\ge Dz^k,\qquad zM'(z)/M(z)\le k.
\]
These follow from convexity and the nonpositive covariance of $j$ with $z^j$. A core of probability parameter $z$ has mean $M(z)$ and variance at most $(kD/e)zM'(z)$, since only coordinates sharing a tree can covary and a coordinate with $j$ readers has at most $jkD/e$ such neighbors including itself. The chance to deviate by more than half the mean is at most $4k^2/(e z^k)$.

Define $P$ to be all coordinates read by some red tree and no neutral tree. It is **known at the blue stem** since both red and neutral paths are fixed there. It contains $R$. Its excess over $R$ has expectation
\[
 M(q+p)-M(q)-M(p)
 \le ((1+p/q)^k-1)M(q)\le 8kp M(q)
\]
eventually, integrating the logarithmic derivative. Thus with probability at least $1/2$ for each $x$, both cores lie between half and three halves of their respective means, and $|P|-|R|\le k^{-6}|R|$. Indeed the last failure on $|R|\ge M(q)/2$ has probability at most $16k^7p$ by Markov.

Fix one coloring with this success on at least half of $F$, then fix $r_0=|R|, b=|B|$ on a subset $G$ of those points of density
\[
 \rho\ge 2^{-c}/(2(D+1)^2).
\]
Here $b\ge Dp^k/2$, $b/r_0\le3M(p)/M(q)\le12p$ since $j\ge1$. In particular $m=k^3 b\le r_0/2$ eventually. The actual sets may still vary with the input.

### 2.3 Count incidences in both directions

Choose incidences $(x,U)$ where $x\in G$ and $U$ is an $m$-subset of $R(x)$. There are exactly $\rho 2^D\binom{r_0}m$ incidences. Put $V=B(x)$. Use the following two families of alternatives.

* Red alternatives are points $y\in G$ agreeing with $x$ off $U$ and satisfying $B(y)=V$.
* Blue alternatives are points $z\in G$ agreeing with $x$ off $V$ and satisfying $U\subseteq R(z)$.

Every cross is accepted. In the combined input use $y$ on $U$ and $z$ on $V$, retaining $x$ elsewhere. A red tree replays $y$ because it avoided $V$. A blue tree replays $z$ because it avoided $U$. Neutral trees avoid both on the required paths. Induction over the queries of each tree proves replay even if other paths query entirely different positions. The cross need belong only to $F$.

**Red count.** In a red stem meeting $G$, $R$ is fixed. For each $U$ there are at most $2^{r_0-m}$ patterns on $R\setminus U$, then at most $\binom D b$ choices of $V$. Each resulting class with fewer than $\eta_R2^m$ points contributes fewer than that many bad incidences for this $U$. Summing the volumes of the disjoint stems bounds all red failures by
\[
             2^D\binom{r_0}m\binom D b\,\eta_R .
\]
There is no need to determine $V$ from the stem.

**Blue count.** In a blue stem meeting $G$, $V$ and $P$ are fixed, and $|P|\le(1+k^{-6})r_0$. For each $m$-subset $U\subseteq P$ the points of $G$ in this stem for which $U\subseteq R(z)$ form one class. It has precisely the blue alternatives for every one of its incidences with that $U$. Thus failures with fewer than $\eta_B2^b$ alternatives contribute at most
\[
             2^D\binom{\lfloor(1+k^{-6})r_0\rfloor}m\,\eta_B .
\]
This count permits different $R(z)$ inside the class. If $a=\lfloor(1+k^{-6})r_0\rfloor$ then
\[
 \binom a m/\binom{r_0}m
 \le(1+2k^{-6})^m\le 2^{4k^{-6}m}.
\]
Take $\eta_R=\rho/(4\binom D b)$ and $\eta_B=\rho\,2^{-4k^{-6}m}/4$. At least half the incidences survive both tests. For one survivor the deficiencies are bounded respectively by
\[
 c+O(\log D)+b\log(\mathrm e D/b)=o(m),\qquad
 c+O(\log D)+4k^{-6}m=o(b).                                      \tag{4}
\]
Indeed $\log(D/b)=O(k\log k)$, $m/b=k^3$, and $Dp^k=D^{1-o(1)}$. This proves the product assertion.

**Referee test.** Requiring the whole of $R(z)$ to stay fixed would replace the sample ratio by $\binom a{r_0}$. Its log can be of order $k^{-6} r_0\log k$ at the allowed excess. The factor $r_0/b$ can be exponential. Taking $m=b$ can instead lose the entire red leg in the first cost. Choosing a single sample *as a function of the red path within the stem* would also remove the $\binom{r_0}m$ factor from the incidence denominator without guaranteeing the same reduction in the numerator. The double count uses every sample. It requires no independence between the selected point and the path.

## 3. SAT loop III · make every fragmented bit addressable

### 3.1 Missing challenge

Take even $n$, $N=2^n$, $u$ the largest power of two at most $n/2$, $D=Nu=2^\ell$. There are $N$ private words of $u$ bits, collectively $X$. An address is an $\ell$-bit string, viewed as a cell number and an in-word index. Set
\[
       Q=2^{\lfloor n/64\rfloor},\qquad H=4\ell Q .
\]
For $2Q$ guessed $\ell$-bit offsets $a_i,b_i$ define the word
\[
 W_x(X)=\bigoplus_{i=1}^Q X[x\oplus a_i]\, X[x\oplus b_i],
 \qquad 0\le x<H.                                                \tag{5}
\]
Use zero-extended row numbers. The SAT question is whether some offsets produce the public $H$-bit challenge $y$. At each $X$ there are at most $2^{2\ell Q}$ outputs. In particular some $y$ is missing. Even a single fixed $y$ is missing on a fraction at least $1-2^{-H/2}$ of the cube by averaging. Fix such a $y$ **before** running the program. This direct range test dispenses with canonical histories. The guesses of the SAT formula incur no guess cost on a putative UNSAT solver.

### 3.2 A linear number of ordinary clauses

**Problem with a parity dictionary.** If only the XOR of each private word were available, a leg touching every bit in $a$ words could freeze every one of their parities at cost just $a$ bits of deficiency. Equation (4) only promises a vanishing *fraction* of bits. For (1) even at slowly growing $d$ we want individual bit access without building a gate for each private bit.

Use $B=2^{n/2}$ buckets of capacity $8B$. As in Seam 32C §1.2, choose eight permutations of the $N$ cells, each assigning consecutive runs of $B$ cells to successive buckets. Any set of at most $L=2QH\le N^{1/8}$ distinct cells can be assigned injectively to incident buckets for an appropriate fixed choice of the permutations. Indeed for $j$ fixed cells to land in the same prescribed set of $j$ buckets in all permutations costs at most $(j/B)^{8j}$, by sampling without replacement. The union bound over $1\le j\le L$ is at most $\sum_j [NB(L/B)^8]^j<1$. This excludes any deficient neighbor set. A maximum matching leaving a job unmatched would give such a set by following alternating paths from the unmatched job. Fix good wiring for this length. This is a family of inputs to an ordinary SAT solver, so uniform generation of the permutations is unnecessary.

**Bucket-specific equality.** Allocate $2^u$ consecutive aligned variable names for each bucket, disjoint from all other names. Guess one $u$-bit string $w$ per bucket and force its dictionary to be precisely the one-hot vector indexed by $w$. Use a binary prefix tree with root forced true and a child flag the conjunction of the parent flag and the appropriate signed bit of $w$. This costs $O(2^u)$ gates per bucket, $O(N)$ in total.

For each of a bucket's $8B$ slots corresponding to cell $i$, introduce a distinct flag and equate it by two implications to the dictionary variable whose low $u$ identifier bits are the private word $X_i$. All higher bits name the bucket. Thus the flag says $X_i=w$. The input has repeated copies of word bits wherever that cell occurs. **A probe of one encoded bit needs at most one probe of $X$**. The values of the dictionary variables are existential circuit wires, whereas the low identifier bits are part of the input.

Guess one slot per bucket, select its flag by a binary multiplexer, and require it true. Also compute the selected cell's true public $n$-bit name. For clarity, this last map on $\log(8B)$ slot bits costs $O(B)$ gates despite the arbitrary wiring. Use $v$ low-index patterns where $v$ is a power of two between $n/16$ and $n/8$. Precompute every Boolean function on these $\log v$ bits in $O(v2^v)$ gates using direct truth tables and shared minterms. Build all $8B/v$ high-index indicators by comparisons in $O(nB/v)$ gates. For each output name bit OR over the high indicators AND the corresponding precomputed function, costing $O(nB/v)$ more across all $n$ bits. These amounts sum to $O(B)$.

Now check each of the $L$ requests against the selected name-word pairs, demanding a matching cell and the requested bit of that bucket's guess. The cost $O(LB(n+u))$ is $o(N)$. Forming addresses, (5) and comparisons to $y$ also fit. Injective matching supplies all requested cells simultaneously, and unused buckets can select any slot and its true word. Conversely every selected word is forced to the input at its true cell. Repeated requests, multiple bits of the same word and address collisions are sound. There is no promise on offsets in the formula.

Encode binary truth gates by excluding each wrong row with a clause of at most three literals. Require the test output by a unit. This gives $O(N)$ clauses with $n+O(1)$-bit names. The encoding uses ordinary fixed-width explicit binary variable identifiers and signs, with delimited clauses of size at most three, a public header and padding to length $T$ (ignored final padding or repeated public units and bounded alignment padding). Choose the largest even $n$ fitting a sufficiently large fixed multiple of $Nn$ within $T$. Thus $D=\Theta(T)$ for all sufficiently large $T$. No arithmetic operation on a whole identifier is a single BP query. This construction uses the freedom to place variable names in clauses. An encoding permitting only private literal signs would need another packing argument.

### 3.3 Hostile completion of the challenge

Suppose the product of §2 consists entirely of inputs where $y$ is missing. In each leg repeatedly fix a pattern on $a>0$ remaining coordinates if its mass under the uniform distribution on the current leg exceeds $2^{-7a/8}$. This decreases deficiency by more than $a/8$. By (4) only a vanishing fraction is lost. The surviving two disjoint sets $I,J$ have sizes $D^{1-o(1)}$, and the two uniform sources are independent with every marginal atom on $a$ bits at most $2^{-7a/8}$. Other coordinates are fixed.

Take all offsets independently uniform. In a fixed row the number of ordered hits in $I\times J$ has mean $\mu=Q|I||J|/D^2\ge128\ell$ eventually. The chance of fewer than $64\ell$ hits is at most $2^{64\ell}\exp(-\mu/2)$ by the moment of two to the negative count. Union over $H$ rows. Also the chance of any collision among the $2QH$ addresses is at most $(2QH)^2/D=o(1)$, because positions sharing an offset index have distinct rows, and distinct offset indices are independent. Hence choose offsets with both successes. Independence of hits **after** conditioning is unnecessary.

For any nonempty subset $K$ of rows use every pair crossing $I,J$ in either orientation. Their number $a$ is at least $64\ell |K|$, with distinct endpoints. In the sign of the XOR over $K$ all other factors are local to one leg or constant. Absorb the local signs into signed measures $v,w$ on the two lists of cross endpoints, summing over other coordinates. Each has absolute sum at most one and largest absolute entry at most $2^{-7a/8}$, even if a local sign depends on those endpoints. Orthogonality of the rows of $((-1)^{z\cdot z'})$ gives
\[
 |\mathbb E(-1)^{\sum_{x\in K} W_x}|
 \le 2^{a/2}\|v\|_2\|w\|_2
 \le 2^{-3a/8}\le 2^{-24\ell|K|}.
\]
Expanding the $H$ target indicators gives probability at least
$2^{-H}(2-(1+2^{-24\ell})^H)>0$ of the entire specified word. This constructs one satisfying input inside the supposed missing product. The order of quantifiers matters. Only the *existence* of offsets for some completion is needed. The formula already contains every offset choice.

## 4. SAT loop IV · clocks, guesses and the remaining logarithm

If (1) fails, take a subsequence with $t=o(Td/\log d)$ and $d\to\infty$. Choose an integer $k\to\infty$ with $k\ge t/D+3$ and $k=o(d/\log d)$. Thus $k\log k=o(d)$ and $e$ in (3) is $2^{o(d)}\le D$ eventually. Negate a deterministic SAT answer or use an UNSAT verifier. Represent the guessed bits by a string of length $g$ padded with zeros if needed. If the head consuming guesses is external, record its position at boundaries. With a fixed string and position, each epoch is deterministic. Every nondeterministic choice must be paid in these binary guesses. A local path exhausting the string prematurely fails its check. A time step has to include or bound the transitions used in the computation, with a common padded clock.

Prepend a public sweep of $X$ to ensure coverage. Split the combined computation into $e$ nearly equal epochs, each of length at most $kD/e$ including rounding. Time is provided by the level and padding can use self-loops. Among the missing inputs for the chosen $y$, fix a common guess string and common boundary states, including acceptance, by pigeonhole. Each local tree starts at the prescribed state, reads adaptively, and checks its endpoint. Execute the whole tree even on an endpoint mismatch. The public initial sweep is independent of checkpoints, so even on inputs failing some check these trees cover $X$. Any input passing all checks gives an actual accepting run by concatenation. The conjunction has deficiency at most
\[
 c=O(1+g+e(s+\log T+1)).
\]
Here $g\le T$, and $t=O(T\log T)$ suffices for any extra clock or position fields. As $D=\Theta(T)$ and $p^k=2^{-o(d)}$,
\[
 \frac{g+e(s+1)}{Dp^k}=O(2^{-d+o(d)}),\qquad
 \frac{e\log T+1}{Dp^k}=T^{-1+o(1)} .
\]
Sections 2 and 3 now contradict one another. This proves (1). Equivalently the asymptotic assertion holds uniformly on divergent-$d$ sequences, since any vanishing ratio would furnish such a subsequence.

**Stress tests and boundaries.**

1. The proof only needs a cover by deterministic local trees after communication of $g$ global bits and the checkpoints. For example, one may allow arbitrary local nondeterminism after fixing an address policy that is a deterministic function of the local answers and declared endpoints. The leaf can test existence of a consistent local path with those addresses. Concatenation and coverage must still hold. For general nondeterministic paths, a guessed first probe of either of two coordinates has overlapping accepting subcubes on the all-ones input. Independent repetitions give exponential overlap. The two stem volume sums cannot simply be applied to those witnesses. No unrestricted UNSAT lift follows.
2. For fixed multiplicity $k$, the ratio of mean envelope size to mean red size is $(1+p/q)^k-(p/q)^k$. With constant probabilities it grows exponentially. With $p\ll 1/k$ the leak becomes small, but the blue mean $Dp^k$ now pays $\Omega(k\log k)$ bits in its exponent. In particular for $k$ a positive multiple of $\log D$ and $p\le1/k$ it tends to zero. Cyclic full scans realize the incidence profile with $k$ distinct readers per bit when split into aligned epochs. This is a limit of the envelope estimate, not a time upper bound for SAT.
3. The new input family is an ordinary SAT reduction. It does not yield a general oracle storage theorem at $R<k+1$, nor does it use a solver to define the range against which the solver is tested. Lifting a bit-probe lower bound to machines that fetch a whole name at once would lose a word factor.

## 5. DAG loop I · registers, long wires and recomputation

Use a mode bit selecting ordinary SAT on the remaining $n-1$ bits or the splitter below. SAT is in direct deterministic exponential time here. Even for a syntax allowing huge unused identifiers one can enumerate assignments to just the occurring names. Reducing from the first mode preserves the gate list by substituting constants.

In a topological schedule each earlier gate with a future use needs just one live register, however many destinations await it. For a fixed order the sum over positions of these live counts equals the sum over sources of the distance to last use (include an output terminal). Indeed each source occupies exactly that many positions. A gate with several dying inputs can recycle their storage. One cannot debit its input multiplicity as separate continuing wires.

**Failed packing.** A path carrying a running parity can feed a second rail at every step while continuing the first. With $P_i=P_{i-1}\oplus x_i$ and $Q_i=A(P_i,Q_{i-1},x_i)$, constant initial values, the width is bounded and there are linearly many forks. Conversely a single early signal with many distant uses has large total edge span and only one register. Even a bound on *average* live count leaves bursts where a register simulation could exhaust space.

**Repair.** Allow any deterministic evaluation using at most $s$ bits of persistent configuration, with each raw pin occurrence fetched at most $L\ge1$ times on any input. Include addresses, live gates, partial oracle arguments, routing tags, and any controller memory except a public BP level. A fixed instruction schedule can hardwire register names. A data-dependent schedule must admit a deterministic next-fetch or halt rule on the state at each fetch level, with all intervening computation included in that rule. In particular elapsed internal time cannot serve as uncharged memory. Oracle $A$ is fixed and can be included in the transition functions. The execution halts and returns the circuit's value.

There are at most $2S+1$ raw pin occurrences including an output terminal. The BP obtained by composing internal steps between fetches has time at most $L(2S+1)+O(1)$, space $s+O(1)$ and arbitrary addresses. Apply (1) to the SAT mode. For $d=\log(n/(s+1))\to\infty$ this yields
\[
                         S=\Omega(nd/(L\log d)).                 \tag{6}
\]
The harmless additive one can be absorbed since a constant or single literal fails on this mode. Only the total number of fetches is needed. Recomputations that use cached gates without additional raw reads have no probe cost.

* A fixed ordering with at most $w$ live gate outputs gives $s\le w+r+O(1)$, $L=1$. A bound $w$ on gate-edge span in that ordering suffices. Synchronous circuits with at most $w$ gates per layer and edges only to the next layer use $2w+r+O(1)$ bits even with arbitrary raw injections. If $w+r\le n^\delta$ for fixed $\delta<1$, (6) gives $\Omega_\delta(n\log n/\log\log n)$. These fixed orders can also be treated by older, stronger oblivious arguments.
* More generally (6) is superlinear whenever $L=o(d/\log d)$. Even if every one-pass implementation of the given graph needs many registers, recomputation can permit such a simulation. Section 8 gives a family having no small balanced graph separation. The proof uses the executed raw probes. It never partitions the gates into communicating halves.
* A high-arity call cannot in general keep just its output bit during assembly. Given a prefix followed by an equal-length suffix, the equality oracle distinguishes all prefixes by suitable suffixes. A one-pass exact argument assembler in this order needs at least as many state bits as the prefix length. The $r$ term above prevents a spurious lower bound for such calls.

## 6. DAG loop II · test the dead-wind inference on whole subcubes

For a pair of executions define the change flag at a wire to be the XOR of its two values. If a flipped input has no effect at the output, along any path from that input there is a first gate whose output flag is zero although a path input flag was one. **This does not certify that even one individual changed pin is insensitive.** With two copies of $x$ entering XOR the output is constant and each partial derivative is one at both addresses. The same happens on two distinct reconverging paths. At an AND on two input zeros neither single flip matters but flipping both does. An arbitrary oracle can place a unique exceptional answer at any untested address. Neither single-flip pruning nor assigning a permanent block to a gate on the basis of a pair is sound.

### 6.1 Test independence of signals instead

Let $m=3\lceil\log n\rceil$. Choose $m$ raw coordinates uniformly, fix the rest to independent fair bits, and consider all $2^m$ completions. Restrict the **actual gate functions**, including all oracle evaluations, to this cube. Constants and signed copies are free for the analysis. Two nonconstant wires are equivalent when their restricted functions are equal up to complement.

For each gate $v$ choose a Boolean reference $h_v$ on the full input before restriction. It need not be computed, can be constant, and can differ between gates. A pin with actual function $f$ is exceptional on this cube if it is neither constant nor $h_v$ nor its complement there. Denote the number at $v$ by $c_v$. Define its individual charge by
\[
        d(f,h_v)=\frac{n}{m}\Pr[\text{the pin is exceptional}].       \tag{7}
\]
Use the sum over **occurrences**. No independence assumption on the flags is made. It suffices for (2) that $\sum_{v,i}d(f_{vi},h_v)\le2SD$. In particular a randomly chosen cube has expected $\sum c_v\le2SDm/n$.

Here are conditions that imply the test without enumerating the circuit on every input.

* If $f(x)=F(h_v(x),x_J)$ for a fixed $J$ of size $a$, then $d(f,h_v)\le a$. A mask disjoint from $J$ makes $f$ a unary function of $h_v$. Different pins may have different $J$. A pin used as the reference costs zero.
* **Wiring version.** At a receiving gate choose one earlier signal as reference or use a constant. Trace each supplying expression backwards, treating occurrences of the chosen signal as a single formal bit. Count distinct raw labels in the remaining expression. Their number is a valid $a$ for that pin, for **all** truth tables and $A$. The same earlier signal can have paths of arbitrary length and multiplicity into all the pins. This is a local dependence test per receiver. It supplies no guessed values to the circuit and needs no global separator. For example, allowing one unrestricted pin and other pins with at most $n^\beta$ raw ancestors suffices. So does allowing all pins to have $n$ ancestors through a common signal and $n^\beta$ additional labels per pin.
* The test is amortized. An arbitrary collection of $J_*$ exceptional **pin occurrences** with no structure adds at most $J_* n/m$ to the charge. Equivalently it adds $J_*$ to the expected number of exceptions. This includes gates with no relation among their pins. The remainder of the proof cannot drop the backgrounds of such gates.

### 6.2 Why this can be stronger than counting reached forks

Even when one input flip travels to every branch, the resulting waves can agree up to sign throughout the cube. If every pin is constant or a signed copy of one nonconstant signal, the output is a constant or signed copy of that same signal for **every** oracle. It can be represented by referring to one actual earlier pin. This also works for constants introduced by cancellation. No identifier for the abstract $h_v$ ever needs to be written. The shortcut is justified by equality on all completions.

There is a further hazard with a star. Two distinct live signals at a $j$-pin call do not specify its constant pins, their signs or their order. Conversely the full list with a generic reference name per entry could cost $j\log n$ even with just one exceptional pin. The next loop prices both situations.

## 7. DAG loop III · effective checks and large oracle stars

### 7.1 Encode the surviving junctions

Keep a table of representatives for nonconstant functions up to complement as the restricted circuit is traversed in its original order. Initially the free raws have their own names. If all pins are constant or have just one nonconstant equivalence class, contract the gate to a constant or a signed name. If its output has already occurred up to sign, that too can be reused. No restriction on the time for finding these coincidences is needed for a lower bound.

At any remaining gate of arity $j$, there are at most $c_v+1$ distinct nonconstant classes, and $c_v\ge1$. Use the cheaper of two exact descriptions.

1. Write the function of those distinct representatives as a truth table, using at most $2^{c_v+1}$ bits plus the representative list. Evaluate the original code or oracle on each pattern including the true constants, repeats and signs. Infeasible patterns are immaterial.
2. Write the original code or original oracle call at its actual arity. Use a constant-size tag per pin for a fixed bit, a signed common representative, or a separate signed reference. If a nonconstant nonexceptional pin occurs, one such pin supplies the common representative. Otherwise use only separate references and constants. This takes $O(j)$ bits plus at most $c_v+1$ reference names, even with many copies of the common representative. Existence of the representative follows from an actual pin, independently of whether $h_v$ has a gate.

These representations are evaluated in topological order on the restricted inputs. Induction restores every represented wire exactly. With at most $n$ retained gates, references including signs cost $O(\log n)$ bits. Use self-delimiting gate types, unary list lengths and arities and fixed-width names among the first $2n+2$ possible sources, with an output reference. For $1\le c\le j\le r$,
\[
 \min(2^{c+1},j)=O(c\,r/\log(r+1)).
\]
For $c\ge\tfrac12\log(r+1)$ use $j\le r$, and otherwise use $2\sqrt{r+1}$. Thus the full description fits
\[
 O\left(\log n+\lambda\sum_v c_v\right),
 \qquad \lambda=\log n+r/\log(r+1).                             \tag{8}
\]
If the right side is $o(n)$ then the assumed gate count is automatic since each retained gate consumes at least one exception. A single high-fan-out signal can be a common representative at any number of later gates.

### 7.2 A direct bit defeating the descriptions

On $n$ inputs take all $3^n$ restrictions and all binary records of length at most $100n$ with the syntax just given. Permit circuits using both representations, ordered references, constants and signs. Ignore invalid records. Include both output fibers of each record as subsets of the full cube on that restriction. The evaluation uses the given oracle, even on constant inputs. Choose a table splitting every such fiber of size at least $n^2$.

For completeness the sum of probabilities of monochromatic events under independent fair labels is at most $3^n2^{100n+2-n^2}<1$ eventually. Successively fix labels in lexicographic order minimizing the remaining conditional sum, breaking ties toward zero. For a required monochromatic color the contribution is zero after a conflict, and otherwise $2^{-a}$ with $a$ unassigned entries in the fiber. One can clear denominators by $2^{2^n}$, using integers of $O(2^n+n)$ bits. Rescanning every record and every point for each label, including the time to issue the written oracle queries, takes $2^{O(n)}$ steps. Default to zero at bounded small lengths. This defines the splitter uniformly over all $A$, independently of the future arity, topology and reference choices.

If (2) failed on a sequence, choose a mask and background with $\sum c_v\le 2SDm/n$. By (8) the splitter circuit on the chosen cube has a record of length $o(n)$. Its larger fiber has size at least $2^{m-1}\ge n^2$, yet the target is constant there. This contradiction proves (2), including along sequences of changing oracles. In fact the proof forces $\sum_{v,i}d(f_{vi},h_v)=\Omega(n^2/(\lambda\log n))$ for **every** reference choice. This sharper form handles exceptional pin budgets directly.

### 7.3 From single changes to simultaneous changes

Two additional ways to certify (7) permit large raw support. For one pin write
$f(x)=F_{h_v(x)}(x)$ where $F_0,F_1$ are total Boolean functions. It suffices that both are constant on a restricted cube. They can be chosen separately per pin, with arbitrary total extensions off the corresponding reference fibers.

**Fractional certificates.** At $x$ give raw coordinates nonnegative weights with sum at least one on each set of flips changing $F_i(x)$. Let $C_i(x)$ be the minimum total weight. If the restriction through $x$ leaves $F_i$ nonconstant, its free set contains a changing block, so it has weight at least one. For uniform $x$ independent of the mask, Markov gives
\[
              d(f,h_v)\le \mathbb E_x[C_0(x)+C_1(x)] .
\]
One may use any feasible weights. This pays simultaneous changes, including a changing pair with no changing singleton. The mask through a uniform $x$ has exactly the required distribution.

**Unate slices.** If $F_i$ is monotone after fixed input sign changes, then its probability of varying is $O(m/\sqrt n)$. Undo the signs by symmetry. Sample a uniform permutation of the coordinates and independently $J\sim{\rm Bin}(n-m,1/2)$. Set the first $J$ coordinates to one, the next $m$ free, and the rest zero. This is exactly the required restriction, by exchangeability conditional on $J$. For a fixed permutation a monotone function on the prefix chain changes at most once. Its values at the two ends of the free interval differ only for at most $m$ choices of $J$. The largest binomial atom is $O(1/\sqrt{n-m})$ by the central binomial estimate (or multiply the even central probabilities by $(2i-1)/(2i)$ at step $i$). Monotonicity makes the endpoint test exact. The two slices may use different signs. Thus $D=O(\sqrt n)$ works when every pin admits such slices. One unrestricted pin per gate may always be made the reference. This allows arbitrary-depth combinations in which the other pins are full-support unate functions, even with unbounded fan-out. The condition concerns pin functions in the actual computation. The wiring test above needs no assertion about unateness of $A$.

**Escape.** For two unrelated parities on disjoint halves, a random $m$-set hits both with probability tending to one. The two signals then vary independently, and under any reference at least one is exceptional. A circuit can have linearly many such junctions. The analysis imposes no universal small bound on (7).

## 8. DAG loop IV · can a small graph separation explain the new cases?

### 8.1 A family with costly balanced separation

On $u$ sites use the cycle edges and the edges $\{i,\pi(i)\}$ of a permutation, keeping multiplicities. There are choices with $\Omega(u)$ crossing edges for every site set of size in $[u/4,3u/4]$. Indeed a cycle with at most $cu$ crossings specifies its set by one starting bit and at most $cu$ change locations. For a fixed set of size $l$ its permutation image is uniform among $l$-sets, and at most $cu$ permutation crossings imply symmetric difference at most $cu$. The union probability is at most
\[
       2(\sum_{j\le cu}\binom uj)^2/2^{\lfloor u/4\rfloor}.
\]
The denominator follows by choosing one item of each of $\lfloor u/4\rfloor$ disjoint pairs and completing the size from the other sites. The numerator has log at most $2cu\log(\mathrm e/c)+O(\log u)$ for small fixed $c$, so some permutation works. Loops may be omitted. This variant of the path construction in 32C §8 is used only to test the scope.

Take a binary parity chain $P$ of all $u$ raws, site gates $H_i=P\oplus x_i$, one binary receiver per nonloop edge with the corresponding two site signals as inputs, and a balanced binary tree combining the receivers to a single output. The binary codes can include lookups at arity two. This is a linear-price DAG with an incidence subdivision of the site graph. The site gates each introduce their own local raw. The common signal need not be parity for the structural test.

* No deletion of $o(u)$ vertices, or suppression of outgoing edges at $o(u)$ broadcast sources, leaves only components with $o(u)$ distinct local raws. Keep the surviving site vertices. Their components could otherwise be grouped into a balanced site set, with only $o(u)$ original edge crossings since each compromised site or receiver accounts for boundedly many. This contradicts expansion. Large fan-out at $P$ does not affect this argument. The same proof gives linear treewidth. In a decomposition with bags of size $o(u)$ assign unit site weight to one bag per site. A weighted centroid bag exists by walking toward a component of weight over half until none remains. Removing that bag leaves components with at most half the site weight by connectedness of each vertex's bags. Grouping to reach at least a quarter gives the same contradiction.
* For (6), store $P$ after one pass. Evaluate the tree in depth-first order, recomputing each needed site gate with the stored $P$ and its raw. A fixed schedule needs $O(\log u)$ live bits, with at most four visits to each site's raw pin and one to each parity-chain raw pin. There is no low-width requirement on the graph as presented.
* For (2), along the parity chain take the preceding signal as reference. Use $P$ at site gates, receivers and tree gates. Each receiver pin needs only one extra label. Each tree pin needs at most twice the number of receivers in its subtree. The sum over each tree level is $O(u)$, giving $D=O(\log u)$ for the whole graph. Yet every site signal has $u-1$ essential raw variables and linearly many shared signals are reached by almost every free mask. A charge for each reached fork would be linear already. The receiver expressions can also use $P$ along two nonidentical paths. This tests cancellation without granting a common-reference wire in the compressed record.

These **admissible presentations** compute their own functions. The target excludes such small presentations. One can rule out even a cheap unrolling explanation for the local criterion by replacing the parity chain with a sequence of Boolean diamonds. At each step send the preceding bit into two separate binary gates with the new raw and recombine their outputs, for example OR of the two disjoint cases for XOR. A doubling of syntactic paths at each step gives exponential unfolding. Every gate in a diamond still has a reference and at most one extra raw per pin. This assertion concerns the given unfolding. Equivalent cheaper presentations may exist.

### 8.2 One language and the exact comparison

For a single direct bit retaining the baseline classes, reserve two initial mode bits. On the remaining inputs use ordinary SAT, the splitter of §7.2, the selected generalized inner product of Seam 32C §5.2, or its §7.1 splitter, respectively. In the third mode select data by a mask, split it in order into a specified number of equal blocks and XOR their column products, returning zero on malformed parameters. In the fourth use the earlier splitting construction for records allowing local truth tables at mixed pins. Equivalently include that tagged syntax in §7.2 as well, increasing the record budget by a constant factor. The exponential clock persists. Hardwiring the mode keeps the original gate graph, prices and arities. For (7), one should use the pin functions on the **splitter mode**. A sufficient wiring or slice hypothesis on the full circuit persists on fixing this mode. For a purely distributional charge on the full cube there is at most a constant factor loss by conditioning the mask to miss the mode bits and the background to choose that mode. Use the same $m$ on the remaining $n-2$ inputs, which still satisfies the fiber size requirement.

By the prior results (Seam 32C §§6–7), the same language therefore retains $\Omega(n\log^2(n/r))$ on planar gate graphs with $r=o(n)$, and $\Omega(n^2/[\log n\cdot wr(4^w+w\log n)])$ for gate bags of size at most $w$. Those two inherited statements use the earlier proofs. Equations (6) and (2) are independent of them. For instance the union of the planar class, constant-treewidth class and the local wiring class with $D\le n^\beta$ for fixed $0<\beta<1-\alpha$, $0<\alpha<1$, $r\le n^\alpha$, has a uniform $\Omega_{\alpha,\beta}(n\log^2 n)$ lower bound (fix the constant treewidth cap). The site family lies beyond both earlier graph classes, and the wiring branch alone has the polynomial bound in (2).

Uniformity over oracles means the machine defining the bit may query $A$, and the constants of the bounds do not depend on $A$. It does not mean a fixed oracle-independent bit is hard for a lookup of unrestricted arity. An oracle can store any such table at the identity addresses. For $r=\Theta(n)$ the denominator in (2) already permits a linear answer. Neither cancellation nor time-space simulation removes that obstruction.

## 9. Reproduction and limits of the checks

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_33c_fragmented_pointer_sat_and_deadwind_mixed_dags/probe_seam33c.py)
~~~

The probe uses only standard-library integers and rational arithmetic for the tests and rejects optimized execution. The seeded instances use integer draws. Observed exit status was 0 with zero bytes on standard error.

| Experiment | Observations |
|---|---|
| Fragmented addition and coloring | 2,048 inputs per root value. Exact color enumeration gave 954 outcomes with mixed reads and 1,233 without. Both regular and tilted multiplicities occurred. |
| Adaptive replay | 30,858 incidences had both legs varying. All 201,238 tested crosses preserved the required traces, with 11,778 changes of the full red core and 6,953 crosses outside the thinned good group. Omitting the avoidance tests leaked 1,228 crosses. The independent stem enumeration encountered 22,570 infeasible samples. |
| Sample and clock budgets | A symbolic 200-bit example had three pass/fail combinations at the two actual binomial thresholds. Of 25 exponent choices, 12 had checkpoint room and 13 did not. The sample-ratio estimate failed in 272 deliberately oversized trials. |
| Dictionary and matching | 480 adequate and 96 deficient toy wirings. All 16,384 two-request answer sets agreed with direct access, including 2,048 repeats and 2,048 different bits of a common word. |
| Challenges and extraction | 5,304 present and 60,232 absent input-target pairs in the eight-bit single-pair range. A separate two-row layout check had 13,056 simultaneous successes and all three types of failure. Even-parity sources with local signs produced four masses with numerators 69,632, 65,536, 65,536, 61,440 over 262,144. |
| Differential certificates and records | Eight cancellation and eight joint-only responses. Across all three-bit functions and two mask sizes the feasible-weight bound had 24 equalities and 488 strict cases. Of 9,120 restricted gate checks, 1,215 used short tables and 3,387 kept ordered oracle calls. Erasing true background pins spoiled 1,593 such calls and was masked in 28. |
| Splitter and registers | 45 toy fibers, initial conditional sum $5505/32768$, six strict choices. A singleton made splitting impossible. Minimum balanced edge costs were 2 and 6 on the cycle and augmented cycle. Recalculation reproduced all 4,096 rows using exactly four visits per site pin. |

The small examples separate the logical tests. For instance the eight-bit range experiment has no asymptotic offset guarantee. The signed Fourier test uses a different pair of correlated sources. The finite checks do not certify the asymptotics or replace independent review of the asymmetric incidence argument, the SAT encoding or the circuit compression.
