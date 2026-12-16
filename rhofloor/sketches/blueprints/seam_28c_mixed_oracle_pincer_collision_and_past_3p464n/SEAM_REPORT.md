# Seam 28C · Directed separators, canonical holes and affine oracle storage

Stage 1, base `8e930a5776e0155a9e57bab58bb0bee205bf45de`. Paper arguments with [finite checks](probe_seam28c.py). The starting points are Seam 27C §§1–4 (sibling checkout at `e970b0e0db0df3332be0cdbcda2c8ec6cc585c3c`, especially its local test, two-row relaxation and two SAT lengths), [26C §1](../seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/SEAM_REPORT.md), [25C §1](../seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/SEAM_REPORT.md) and the [binary proof guide](../../../../b2-4n-floor-full/PROOF.md). No priority claim.

| Question | Result of the hunt |
|---|---|
| Full mixed price | **Lower bound $((5+\sqrt5)/2-o(1))n$**, about $3.61803n$, for one direct exponential-time machine uniformly over oracles. |
| Maximum arity $o(n)$ | **Lower bound $(11/3-o(1))n$** for the same machine. No depth or fan-out cap in either bound. |
| SAT with nondeterministic containment | **$K>dR$** suffices for unrestricted ordinary CircuitSAT time exclusion, also for co-nondeterministic containment. There is a single-valued missing word, even with many holes. |
| SAT with deterministic containment | **$K>\max(C,d^2(C-3))$** suffices at total price $Cn$ for unrestricted SAT, $C\ge3$. For just arity $Rn$ and subexponential size the deterministic test here still takes $K>d^2R$. |
| Attainment | One oracle simultaneously supports even direct nondeterministic clocks with maximum arity $(k+1)n-\log n+O(\log\log\log n)$ or, separately, total price $(k+2)n-\log n-\log\log n+O(\log\log\log n)$. |
| Adaptive parity tests | A separate layout on that oracle reaches arity $n+O(\log n)$ for an affine final answer after polynomially many adaptive linear tests, even with exponential query support. More generally $2^{\rho n}$ such tests give $(1+\rho)n+O(\log n)$. |
| Collision | **Open.** No general $R<k+1$ construction here. Even the improved nondeterministic implication leaves a gap of one in leading clock rate at $d=1$. No unconditional ordinary CircuitSAT time lower bound or P versus NP resolution follows. |

Logs are binary. A gate for any binary Boolean function costs one. An oracle gate costs its positive arity and returns one bit of the same $A$ on ordered pins. Constants, repetition, sharing and adaptive wiring are allowed. $W^A(s)$ means price at most $s$. A clock $K$ means $O(2^{Kn})$ on multitape machines including query writing, with erased query tapes for the upper constructions. A nondeterministic clock bounds every path. Containments are eventual per language. All constants in strict gaps may be rounded with rational slack.

## 1. Two directed capacities

**Theorem 1.** For every $A$, at all sufficiently large lengths, one deterministic direct $2^{O(n)}$ machine has the two price lower bounds in the table. For a fixed $3\le C$ strictly below the relevant coefficient, price $\le Cn$ is excluded using time $2^{Cn+o(n)}$ for rational $C$. The arity-restricted error may depend on the cap.

Here is the strategy. Local tests force nearly one private branch per input and control an excess of cycles. At a cut each side only has to hide more input bits than it *sends*. A second decomposition then uses spare connected components to internalize signals or to put equations on the more favorable side of a cut. This is where the extra saving beyond $7/2$ comes from.

### 1.1 Local test and invariant

We give the details needed from 27C so that the graph hypothesis in the new argument is explicit. Use ceiling $Cn$ with $C=4$ for the common machine, and write $L=\lceil\log n\rceil$, $k_0=\lfloor n^{7/10}\rfloor$, $M=\lfloor n^{9/10}\rfloor$.

On the region with the first $k_0+1$ coordinates zero put the first bit of the explicit sumset extractor of [Chattopadhyay and Liao, Theorem 1, PDF p. 2](https://arxiv.org/pdf/2110.12652#page=2), on the $N=n-k_0-1$ remaining bits with entropy parameter $\lceil\sqrt N\rceil$. We use the published theorem. Independent uniforms on any two sets of at least $2^{\lceil\sqrt N\rceil}$ points show that their sum, also with a fixed translate, cannot be monochromatic once the error is below $1/2$. Disjoint supports give arbitrary interleaved Cartesian products.

Outside this region use a disjoint test cube for every free set of at most $k_0$ coordinates and one changing edge per input. Their $2^{o(n)}$ total points allow greedy placement. A missed prefix coordinate can be set to one, and each previous point excludes just one outside setting from at least $2^{n-k_0-1}$. Extra tests of $2^{o(n)}$ points below can be placed the same way.

On each test cube split every cell of at least $2^{3L}$ points described by at most $M$ topological nodes, $M$ named pin occurrences and total oracle arity at most $Cn$. Allow free raw names, unary maps, constants, binary codes, oracle gates and bit tests on any nodes. A cell is the conjunction of the tests. Encode oracle backgrounds literally, other information including changes to named wires in $O(M\log n)$ bits. Under independent random labels the sum of probabilities of the two forbidden colors over these cells is at most $2^{Cn+o(n)+1-2^{3L}}<1$. Choose successive labels by the smaller conditional sum, evaluating each event as zero after conflict and $2^{-a}$ with $a$ unlabeled points otherwise. The two child sums average to the parent. Exact numerators with common denominator $2^{2^{k_0}}$ use $2^{o(n)}$ bits. Repeated scans, queries and label recomputation fit $2^{Cn+o(n)}$. Use zero elsewhere and a default on small lengths.

Prune to the output cone. Raw inputs are vertices with their own equations. All are essential. With original outgoing occurrence counts $f$, actual price $s$, oracle count $g$ and constant pin count $c_0$, the sum over vertices satisfies
\[
 W_0=\sum(f-1)_+=s-g-n+1-c_0.
\]
Sum nonconstant pin counts and subtract one use per nonoutput vertex.

For full arity take $H$ to consist of the output and vertices of total incident degree above $\sqrt n$. Absorb into $D$ these $O(\sqrt n)$ vertices and all predecessors having **original** fan-out one whose unique forward path leads through such vertices to $H$. On $V$ outside $D$ keep occurrences with both ends in $V$, with live fan-outs $f'$. Define
\[
 W=\sum_{V}(f'-1)_+,\quad J=\{u\in V:\text{some use goes into }D\},\quad \beta=|J|/n.
\]
Each member of $J$ had at least two original uses and loses at least one unit. Thus $W+|J|\le W_0$. Only $H$ can send from $D$ into $V$.

For sublinear arity instead keep every vertex in $V$. Exempt the outgoing occurrences of signals with original fan-out above $\sqrt n$ and put those sources in $H$. Their equations remain in the graph with $f'=0$. Set $D=J=\varnothing$. In both conventions the bits of $H$ can be disclosed throughout, and live incident degrees are $o(n)$.

**Local invariant.** Write $b=\lfloor n^{1/16}\rfloor$. Retain as roots the branches ($f'\ge2$), sinks ($f'=0$), vertices with $f>b$ and a least frequent residue class modulo $b$ of distances along the $f'=1$ paths to their first end of fan-out different from one. Only $o(n)$ relays of live fan-out one are retained. Assign each live raw input to the first root reached, possibly itself. Similarly a use leaving a root reaches a next root. A paid root is a branch, a relay or a sink with $f>b$. Let $B$ be the branches with at least one assigned raw, choosing one private raw there, $S\subset B$ all those of live fan-out two, and $T$ the other branches outside $B$. Then
\[
 |B|=n-o(n),\qquad
 |U|\le |P(U)|+o(n)\quad(U\subseteq S),                       \tag{1}
\]
where $P(U)$ consists of distinct next heads that are paid and outside $B$. The error is uniform. In particular $|T|\ge |S|-o(n)$.

Here are verification details. Free $O(n^{3/5}\log^2 n)$ raws and transmit at most that many selected live root occurrences up to next heads. Record $H$, the output and the specified stopping heads. Substitute these guesses on their uses, checking the computed values. Nonconstant activity follows the free paths and transmissions to stops or light sinks, by induction through the DAG. A path has at most $b$ interior vertices of original fan-out $\le b$. Transmitting roots and unguessed sinks in this test also have $f\le b$. The active vertices and occurrences entering $D$ fit $O((b+1)^2n^{3/5}\log^2 n)$. In $D\setminus H$ contract paths of one active input to unary functions of that input. With $a$ active entries including free reads, the fan-out-one forest has at most $a$ mergers and at most $2a$ active merger pins, by summing active arity minus one. No oracle gate needs copying. All guesses, names and nodes fit the menu. The resulting cell is the exact fiber, since the checked guesses restore every original value in topological order. A gain of $3L$ free bits over recorded bits contradicts splitting by pigeonhole.

Consequently $D$ contains $o(n)$ raws, by taking $\lceil n^{3/5}\rceil$ of them away from $H$ if possible. Linear losses at uncharged sinks or in multiple assignments to a paid root would give that many disjoint units of gain, using singles at the former and pairs at the latter and recording each touched paid root once. The paid nonbranches are $o(n)$ in number. This proves the assertion about $B$.

For (1) discard the $o(n)$ members of $S$ with $f>b$. If a linear violation remains, make a multigraph with one edge per selected source between its two next heads, identifying heads outside $P(U)$ to a dummy. A graph with $O(n)$ edges and linear positive excess of edges over vertices has a selection of excess at least $a=\lceil n^{3/5}\rceil$ on $O(a\log n)$ edges. Indeed prune degrees zero and one. With average degree $d$ bounded above two by a fixed margin, nonbacktracking walks of length $l$ starting at a uniform oriented edge and choosing uniform continuations have entropy at least
\[
 \log(2e)+(l-1)\log(d-1)
\]
for $e$ edges. The oriented edge stays uniform, and convexity of $z\log(z-1)$ gives the bound. Count loop orientations separately. At $l=O(\log n)$ sufficiently large there are more walks than three times the squared vertex count. A ball of that radius must have two nontree edges, since in a tree with at most one extra edge the ends and length allow at most the direct route and one route per cycle orientation. The tree paths to their endpoints and these two edges give excess one on at most $4l+2$ edges. Delete selected edges and identify their endpoints. With a nonempty accumulated selection, remaining excess including isolates is initial excess minus accumulated excess minus one. Each lifted selection adds at least its contracted excess. Iterate up to $a$.

For the selected sources $U'$ free their private raws and those of next heads $Y$ in $B\setminus U'$. Transmit both uses from each selected source. Guess $Y$, $P(U')$, $H$ and the output. The gain is at least $a-|H|-1$, impossible. This proves (1).

### 1.2 First escalation · directional counting and the binary issue

For any bipartition of equations let $n_i$ count unpinned raw inputs on side $i$ of the extractor region, and $m_i$ count distinct signals it sends across. Include the output on its own side and allow the $O(\sqrt n)$ exceptional bits throughout. If both $n_i-m_i$ are linear positive, the circuit fails. To prove this fix all opposite raw bits. There are at most $2^{m_i}$ outgoing records, so a uniform row has probability at most $2^{m_i+\lceil\sqrt N\rceil-n_i}$ of lying in a fiber smaller than $2^{\lceil\sqrt N\rceil}$. Keeping its sends fixed also keeps the opposite computation fixed by topological induction. A union bound gives a row passing both tests. Splice its two sets of variations using the fixed messages. All equations still hold and the output is constant on the product, impossible. This count does not assume independent transcripts.

At a random cut with left probability $x$ and $D$ on the left, a signal on $j$ independently placed pieces including its producer costs $x(1-x^{j-1})$ left sends in expectation. The analogous right cost uses $1-x$. In units of $n$, if the two old rows are $\sum y_j\le1+u$ and $\sum(j-1)y_j\le2+u$, the directional dual is
\[
 1-x^{j-1}\le 1-x^2+(j-3)x(1-x).
\]
This follows from decreasing forward differences, with equality at two and three. Both row multipliers are nonnegative. It yields $1-x^2+u(1-x)$ after division by $x$, attained at $y_3=1,y_2=u$. The boundary costs at most $\beta$ after division on the right. Independent placement alone still saturates at $u=1/2,\beta=0$. More colors do not reduce the sending obligation in this relaxation. A color of mass $x$ still has just the same normalized send cost to its complement in the symmetric distribution. Two colors must both retain uncertainty for the product contradiction by this route.

The [binary argument](../../../../b2-4n-floor-full/RhoFloor/FullB2Beyond3nFloor.lean) uses the potential `pot4n8d` with gate and equation count plus twice the number of pairs and four times the number of used unpaired parameters. It can move XOR into an affine system. At an AND-type head on two unpaired parameters it can impose a zero product, charge a pair and eliminate the head and a successor. A constant on one oracle pin need not remove its successor. Even four-bit parity retains three essential inputs. Charging only live pins would also lose the literal backgrounds required by the menu. Thus a direct four-per-variable inference at such a boundary is unsupported.

A valid hybrid is to replace oracle occurrences by binary implementations with cost overrun $E=\sum_v(\mathrm{size}_2(A_{j_v})-j_v)_+$, allowing constants. On the reserved cube the extractor disperses every flat of dimension $\lceil\sqrt N\rceil$ by summing two uniforms on the direction space and translating. The repository's `affineDisperser_b2_size_ge_4n_minus_8d` gives $s+E\ge4N-8\lceil\sqrt N\rceil$. This recovers four for $E=o(n)$, including all-binary circuits and sublinearly many bounded-arity calls. It gives little against linear-arity arbitrary functions. We next handle that case without any assumption on the truth codes.

### 1.3 Second escalation · spending spare components

Write $c=(|T|-|S|)/n$. Start an undirected multigraph $F$ with the unique live use of each fan-out-one source, both uses at $S$, and **one** chosen live use at each $B\setminus S$. If $t,s_2,z$ are the counts in a component of $T,S$ and live sinks respectively, its vertex count minus edge count is $t+z-s_2$. In particular each connected component has $t+z-s_2\le1$. The sum of positive edge excesses is $o(n)$. Apply (1) to the $S$ in the union of positive components. Their next paid heads outside $B$ lie there and except for $o(n)$ relays are in $T$.

The remaining signals, indexed by $T$ and $B\setminus S$, each have a list of endpoints consisting of the producer and its remaining live recipients, with repetitions. Lengths are $3+a_i$ with $a_i\ge0$. Write $e=\sum a_i/n$. There are $|B|+cn$ lists and
\[
                   W=2|B|+(c+e)n.                              \tag{2}
\]
In a limit along candidate circuits, $u=c+e\ge0$ and $u+\beta\le C-3$. We use convergent subsequences for bounded normalized counts throughout.

For clarity, the independent comparison in §1.2 is available here. Extend a spanning forest of $F$ to one of all live edges. Cut it into small pieces as below. The possible straddlers outside disruptions are just the lists, so $q\le |B|+cn+o(n)$. The sum of ranks minus one is at most $W+o(n)$, since the total number of uses is $W+|V|-\#\mathrm{sinks}$ and every uncut forest edge saves at least one, with a sink in each weak component. These are the two rows used above.

**New grouping rule.** Fix a slowly growing threshold $l$. Weights are one plus live incident degree plus the number of original uses going into $D$ in the full convention. They sum to $O(n)$ with maximum $D_* =o(n)$. A group of weight $\le l$ is small. Initialize with the components of $F$. Ignore lists of original length above $l$ in both operations and disclose their bits in full. Their number is $O(n/l)=o(n)$. Keep their $a_i$ in $e$ and allow $o(n)$ error for the ignored signals.

1. While a list has length above three and an endpoint in a small group, pair that endpoint with another endpoint, preferring a large one when available, and shorten by one. Join their groups if distinct and retain the second endpoint. Record that the two must stay together. This uses at most $a_i$ operations on list $i$. Long lists left over have only large endpoints.
2. Take any triple with at most one endpoint in large groups, counting occurrences. Unite its groups and remove the triple, recording that it is internal. Repeat until none qualifies. Every remaining triple meets at most one small group in at most one occurrence. Group sizes only increase.

Let $a$ be the total shortenings and $p$ the number of removed triples. An operation costs at most one or two component mergers respectively. The fact that large groups never have to be joined to each other by either operation will be important.

**Splitting large groups.** Initially large $F$ components can be represented by spanning trees on single vertices. A small group that first grows large by a union of small groups is a single bag of weight $\le3l$. When an operation attaches small groups to an already large one, put the new vertices in one bag of weight $\le2l$ attached to the bag of the old endpoint. Internal operations on small groups stay within their bag. This constructs trees of bags. A tree edge to a new bag accounts for only one joining operation. Each attachment to a given bag uses an endpoint occurrence there. An endpoint can be retained through at most $l$ shortenings since longer original lists were excluded. In a bag the number of original list incidences is bounded by its weight. Thus every bag has tree degree $O(l(D_*+l))$. Cutting trees bottom up whenever the residual subtree weight first reaches $l$ uses $O(n/l)$ cuts, and every resulting piece has weight $O(l^2(D_*+l))$. A cut in an originally large $F$ tree can also disrupt omitted edges. Each original component split with $b'$ cuts contributes at most $2b'$ disrupted occurrences plus its positive excess, by the spanning tree count. The total, including disrupted joining operations, is $o(n)$. Disclose every affected signal at $o(n)$ cost. Small final groups remain intact. One may retain the original shortened lists as bookkeeping for the random choices even when some operations are disrupted.

**Counting the small groups that earn a saving.** We need at least
\[
                        cn-a-2p-o(n)                            \tag{3}
\]
small groups which either meet two distinct remaining triples or can omit their sole outgoing list. For a final group define
\[
              d=t+z-s_2-a_{\rm here}-2p_{\rm here}.
\]
Each operation is counted in its final group. Initially $d\le1$ per group, and the number joined at once is at most the debit plus one, so $d\le1$ still. Sum $d-z$ over the groups. Large groups number $O(n/l)$ and groups with a sink have $d-z\le0$. Ignore groups touched by an ignored list **as producer** or containing one of the $o(n)$ unassigned or extra raws. Incoming ignored signals are known.

For a remaining small group with $d-z>0$, let $b_3$ count $B\setminus S$ producers there. At least $t+b_3-p_{\rm here}$ distinct lists still have producers there. They still meet the group because each shortened pair was united. With at most one incident triple this forces $s_2=b_3=a_{\rm here}=p_{\rm here}=0$ and $t=1$, by substituting $t+b_3\le1+p_{\rm here}$ into $d-z$. The group has no private raw. For every chosen private raw the path to its root is in $F$. Thus there is no raw at all here. The only remaining incidence is its own outgoing triple. Its bit follows from $H$ and the ignored signals by topological evaluation within the group. No send is needed for that bit given the already disclosed bits. This proves (3), even when its right side is negative. It uses acyclicity precisely at the one-incidence obstruction.

### 1.4 Third escalation · biased placement of the small groups

Place the large pieces independently left with probability $x\in[1/4,1/2]$, with $D$ on the left. Write $r=1-x$. Give all final small groups the same marginal $x$. Ordinary groups can use independent coins. For each group with two distinct incident triples, use two of them. Neither can have another small endpoint. The rule below is increasing in the left indicators and an independent auxiliary uniform per group. Define
\[
 A_y=1-y^2,\qquad g_y=\min\{A_y/2,2y(1-y)\},\qquad h_y=A_y-g_y .
\]
On either side of marginal $y=x,r$, the normalized cost of a triple is at most $A_y$, dividing expected sends by $y$. Indeed the probability all endpoints lie there is at least $y^3$. Increasing functions of independent coordinates are positively associated, as follows by conditioning on one coordinate at a time and using the one-variable identity $2\operatorname{Cov}(f,g)=\mathbb E[(f(X)-f(X'))(g(X)-g(X'))]$ with an independent copy. The same holds for decreasing functions. The producer still has marginal $y$ even if represented by a different endpoint after shortening, except for the already charged disruptions.

Here is the additional saving of at least $g_y$ across the two chosen triples.

* When a triple's other endpoints coincide, copy that piece. The triple alone saves $A_y$. When the two pairs share a piece, copy the shared piece. Each all-on-side probability is then at least $y^2$, saving $2y(1-y)$ together.
* Otherwise the four pieces are distinct. Each equal pair asks for its own side, and a split pair abstains. Grant unopposed requests. For opposite requests choose right with probability $p_0=\max(0,3x-1)$. With both abstaining choose left with probability
\[
       \lambda=\frac{x-2x^2+x^4+2x^2r^2p_0}{4x^2r^2}.
\]
These probabilities are monotone on the four-bit order since opposite requests and two abstentions are all on the middle layer. They give marginal $x$. The numerator and its difference from the denominator have the required signs on $[1/4,1/3]$ and $[1/3,1/2]$ by the Bernstein check below. The gains left and right divided by their respective marginals are
\[
             2xr(1-rp_0),\qquad 2xr(1-x(1-p_0)).
\]
For $x\ge1/3$, use $4xr\le1$ to get at least $A_x/2,A_r/2$ respectively, since the allowable probabilities of refusal are $(3x-1)/(4xr)$ and $(3r-1)/(4xr)$. For $x\le1/3$ the first gain is $2xr$ and $4r^2\ge1+r$ gives the second bound.

No two groups spend the same triple. A removed triple saves $A_y\ge2g_y$. A shortening uses at most $g_y$ of credit. For a remaining list still of length $3+j$, the further charge over $A_y$ is at most $y^2(1-y^j)\le j y^2(1-y)\le j h_y$. Since $g_y\le h_y$, the combined cost of shortenings and remaining long tails is covered by $h_y en$. An omitted sole triple saves the full $A_y$.

All these expectation bounds hold simultaneously up to $o(n)$ in some placement, as do the raw counts $yn+o(n)$. For example choose $l\to\infty$ so slowly that $l^5(D_*+l)=o(n)$. Changing a large-piece coin affects its own weight and at most that order of adjacent small groups of weight at most $l$ each. The largest influence bound is $O(l^3(D_*+l))$ and their sum is $O(ln)$, also allowing the individual tie coins. Summing squared bounds on reveal-martingale differences gives $o(n^2)$ variance. Chebyshev suffices for any fixed slack. The right boundary sends cost $\le r|J|$ in expectation before disclosing exceptions. The $o(n)$ fixed raw coordinates of the extractor region are harmless.

Combining (2), (3) and the gains, the expected send costs divided by $yn$ are bounded by
\[
 \boxed{\quad A_x+h_xu+o(1),\qquad A_r+h_ru+\beta+o(1).\quad}     \tag{4}
\]
Indeed before adding boundary cost one starts with $(1+c)A_y$, subtracts at least $2g_y p/n+g_y(c-a/n-2p/n)$, and pays at most $h_y(e-a/n)$ for the residual tails. This also explains the dual weighting of an excess pin versus a spare component.

### 1.5 Exact optimization and stress tests

If $\beta=0$, $x=1/2$ gives $3/4+3u/8$ on both sides. This proves the sublinear-arity claim. For full arity put $\delta=C-3$, $\tau=(\sqrt5-1)/2$ and suppose $\delta<\tau$. Use $\beta\le\delta-u$.

* For $0\le u\le1/12$ use the independent comparison at $x$ just above the solution of $u=x^2/(1-x)$ in $[0,1/4]$. At the solution the right-side limit on $\delta$ is $r^2+x^2\ge5/8$, so perturbation gives both strict margins, also at $u=0$.
* From $1/12$ to $1/9$ use (4) at $x=1/4$ or slightly higher at the upper endpoint. The left condition is $u<x^2/r^2$ and the right condition is $\delta<r^2+(1+r^2)u/2$. Its right-hand side at the lower endpoint is $9/16+25/384> \tau$.
* From $1/9$ to $1/4$ use $u=x^2/r^2$ with $1/4\le x\le1/3$, then increase $x$ slightly. The right limit is at least $31/50>\tau$ by the polynomial check below.
* From $1/4$ through $\delta$ when applicable, start at $u=2x^2/(1-x^2)$ with $1/3\le x<1/2$. The right limit becomes
\[
              \frac{x^2+(1-x)^2}{1-x^2}\ \ge\ \tau .
\]
Indeed the numerator minus $\tau(1-x^2)$ is $(2+\tau)(x-(1-\tau))^2$. Increase $x$ slightly again.

For explicit rational sign certificates, for a polynomial $P$ of degree at most $m$ substitute $x=a+(b-a)t$ to get $\sum p_i t^i$. Its Bernstein coefficients are $\sum_{j\le i}p_j\binom ij/\binom mj$ by binomial expansion. Positive coefficients suffice since the Bernstein basis is nonnegative and sums to one. The probe checks both pieces of the numerator of $\lambda$ and denominator minus numerator, and on $[1/4,1/3]$ checks
\[
 2r^4+(1+r^2)x^2-(31/25)r^2>0 .
\]
Thus a directed cut contradicts the extractor in every case. Passing to subsequences justifies the uniform leading bounds. This completes Theorem 1.

**What still saturates.** The directed numerical bounds at $x\ge1/3$ are exactly those of triple mass $1+u/2$ and separate boundary mass $\beta$. In a relaxation place this weight uniformly on triples of $m$ pieces with all three producer choices equally likely, and spread the boundary evenly to a fixed group. For a side of $i$ pieces the normalized internal send fraction per unit mass is $1-(i-1)(i-2)/((m-1)(m-2))$ for $i>0$. This tends to $1-y^2$. At $u=2/3,\beta=0$ no two colors both have slack. At $x_*=1-\tau$, $u_*=2x_*^2/(1-x_*^2)$, $\beta_*=\tau-u_*$ the side holding the fixed group needs mass strictly above $x_*$ and a second side needs strictly above $1-x_*$. Refining to more colors cannot supply both. This matches the directed **capacity relaxation**. Its symmetric producer choices do not certify a realizable DAG or tightness for circuits. A purely oracle three-bank topology with each raw used three times tests a different issue, since a few linear gates are absorbed into $D$ and the local menu can rule out their joint fibers. An arbitrary earlier answer can enter a later pack. Treating its pins as independent raw names would miss this case.

**A wider superlinear regime.** For a pruned circuit define $U_i$ as the number of uses of raw $i$ plus the sum of $(f-1)_+$ at all *internal* gates reachable from it. If
\[
                 \sum_i U_i=O(n^2/\log^2 n),                    \tag{5}
\]
one direct exponential-time table (per fixed constant bound) rules it out when arities are $O(\log n)$, with no total oracle-pin restriction. More generally allow larger arities with total $O(n)$ pins at such gates. Select the $\lceil\log(Kn)\rceil$ cheapest raws. After fixing the others, charge active uses through the DAG. Each active gate with $a$ active pins consumes $a$ and creates $f$ uses. Thus $\sum(a-1)\le\sum_{\rm selected} U_i=O(n/\log n)$ over reached gates. Contract unary paths, preserving branching by free reuse of a literal or constant. The remaining mergers have $O(n/\log n)$ active pins. Their names take $O(n)$ bits, and the literal backgrounds of the remaining oracle gates take $O(n)$ bits also. Enumerate all resulting tables on a dedicated cube for each possible free set and choose a gap, taking fixed $K$ large enough. The constant in the leading name bound is independent of fixed $K$ since $\log(Kn)\sim\log n$. This construction uses $2^{O(n)}$ time. In particular any number of uses at raws with total $O(n^2/\log^2 n)$ and $O(n/\log^2 n)$ internal excess fan-out suffice. This includes unbounded depth, unbounded maximum fan-out and superlinear total oracle pins, for example read-many formula trees with $\Theta(n^{3/2})$ bounded-arity oracle pins. The coverage is by a reachability condition. Constant oracle depth alone would include unrestricted binary circuits and is unresolved here.

## 2. A single SAT level for nondeterministic clocks

Use ordinary, explicitly encoded Boolean CircuitSAT at bit length $T$, allowing a self-delimiting header and trailing padding. A fixed exponent $d\ge1$ refers to deterministic time $O(T^d)$ for this problem. Write $D_K,N_K,\overline N_K$ for direct deterministic, nondeterministic and co-nondeterministic clock classes relative to $A$. The simulation hypothesis for any of these classes is *deterministic* mixed circuits with arity at most $Rn+o(n)$ and $2^{o(n)}$ gates eventually for each language. A single oracle is fixed within a hypothesis.

**Theorem 2.** If $N_K$ or $\overline N_K$ has that simulation for $K>dR$, unrestricted ordinary CircuitSAT has no such solver. In fact the same conclusion holds assuming the simulation just for the intersection $N_K\cap\overline N_K$ when the putative solver is correct on all lengths. For $D_K$ the corresponding sufficient inequality here is $K>d^2R$. For $D_K$ with price $Cn+o(n)$, $C\ge3$, a sufficient inequality for unrestricted SAT is
\[
                      K>\max(C,d^2(C-3)).                        \tag{6}
\]
For $N_K$ or $\overline N_K$ at that price replace $d^2$ in (6) by $d$.

### 2.1 First escalation · why the obvious nondeterministic search fails

At each length build a stretching function $F:\{0,1\}^h\to\{0,1\}^{2h}$ outputting the first $2h$ rows of a described mixed circuit, defaulting to zero on invalid codes. Take a rational $v>0$ small, a cap $G=\lceil2^{vn}\rceil$, rational $R'>R$, and direct topological records of padded length $h=O(G(n+1)^2)$ for $G$ gates on $n$ inputs with pins through $\lceil R'n\rceil$. Then $2h<2^n$ eventually. The machine uses this cap irrespective of the language-specific lower order term. It reads all slices through the cap directly. An ordinary evaluation circuit uses a scan of the earlier wires per pin and a binary multiplexer for each possible arity, per slot and row. This takes $\mathrm{poly}(n)G^2(G+2^{R'n})$ size and generation time, also counting pointers and sequential scans. Evaluating $\mathrm{poly}(h)$ copies or composing them with polynomial-time manipulations of $h$ bits still takes $2^{(\max(R',0)+O(v))n+o(n)}$ for a fixed polynomial. No SAT call gets an oracle gate.

A deterministic SAT solver can test a proposed hole by rejecting all preimages. Guessing a hole on each input independently does not give its bit language. For the two one-bit seeds mapped to $00,11$, the holes are $01,10$ and the coordinatewise existential word is $11$. Even satisfying-witness search for the positive membership test does not resolve this inconsistency. Complementing a deterministic solver costs no extra power but leaves the choice of the hole. Guessing a language circuit for a time-hierarchy machine presents another problem. The containment gives no certificate that this circuit is correct, and a general $A$-computation of length $2^{Kn}$ can read slices far beyond $Rn$. A hierarchy theorem alone supplies neither a short verifier nor an ordinary expansion of those extra oracle calls.

### 2.2 Second escalation · a short canonical postorder history

Use the postorder observation of [Zeyong Li, §1.2.3, PDF p. 5](https://arxiv.org/pdf/2310.17762#page=5), with the resource accounting in terms of **seed length**, separate from ordinary lookup cost. Here is a direct version.

Take a full binary tree of height $h+2$. In left-to-right order each successive sibling pair of leaves holds the two halves of the next $2h$-bit integer beginning at zero. These fit since $h+1\le2h$. Visit in postorder, left before right. At an internal node with children $u,w$ take the lexicographically first preimage of $u\Vert w$ under $F$. On the first failure output $u\Vert w$ and halt. There is a failure since even the first $2^h+1$ bottom pairs are distinct. This definition is deterministic and is never run in full.

Guess the stopping node, its two child labels, and one root label for each left sibling of the path to that node when the path goes right. Those complete subtrees, including the two children, are exactly the completed forest at the claimed stop. Within each tree the labels are forced downwards by applying $F$ and splitting. A violation has one of the following witnesses.

* A leaf has the wrong prescribed integer half.
* At a completed internal node a smaller seed has the same image as its claimed label.
* There is a preimage for the two child labels at the claimed stop.

Reject malformed guesses locally. To witness a violation choose a subtree, a path of length $O(h)$ and, if needed, an $h$-bit seed. Computing the requested labels takes one downward path. The ordinary violation circuit costs only $\mathrm{poly}(h)$ copies or elementary operations on top of the explicit interpreter. If there is no violation then each completed subtree is correct by induction from its leaves. All earlier nodes have succeeded and the stop fails. Thus the word is unique and absent, and the true history supplies a valid guess. In particular one may recognize either bit value by guessing the history and using **one negated deterministic SAT call**.

Choose the padded length $T_1=2^{\lceil B_1n\rceil}$ with $R<B_1<K/d$, choosing $R'$ and $v$ sufficiently close to $R$ and zero respectively. All construction and the one call fit the clock. Put the canonical word on the first $2h$ rows and zero elsewhere. Under a correct solver the resulting language and its complement have nondeterministic machines within the bound. Its eventual simulant is among the descriptions, a contradiction. For an $N_K$ hypothesis alone even correctness on infinitely many of these entire lengths suffices for a contradiction with the clocked bit-one machine. For $\overline N_K$ use the complement of the clocked bit-zero machine. At bad lengths there need be no relation between these two machines. For the intersection assertion use correctness everywhere.

This also distinguishes two oracle variants.

* With an ordinary NP oracle, the violation query itself suffices after the history is guessed. To make the **outer** computation deterministic with an ordinary NP oracle, unroll the assumed deterministic SAT algorithm inside a question about a successful guess. This costs rate $dR$, with no second deterministic SAT run.
* With an $\mathrm{NP}^A$ oracle the violation predicate before ordinary expansion has a verifier polynomial in $h+n$ with direct $A$ calls. Thus a nondeterministic outer machine with this oracle already obtains the word without a SAT hypothesis. A **deterministic** $\mathrm E^{\mathrm{NP}^A}$ machine can instead use ordinary SAT at the inner step under the assumed solver, and ask the outer question as above. Here $\mathrm{NP}^A$ queries may use normalized oracle-circuit satisfiability, which also includes direct queries and ordinary SAT. A containment for that deterministic clock therefore suffices at $K>dR$ as well. The notation $\mathrm E^{\mathrm{NP}^A}$ without a fixed clock allows all such $K$. No unconditional deterministic simulation of this last outer existential is being used.

### 2.3 Third escalation · deterministic expense and the wide-slice reduction

For a deterministic direct machine one may use the old prefix search. On a word of $h+1$ bits test membership by SAT on the interpreter. The outer SAT instance asks for a word extending the current prefix on which the clocked inner solver rejects. Choose **simultaneous** rates
\[
 R<B_1,\qquad dB_1<B_2,\qquad dB_2+v<K.
\]
Choose $v$ small enough also for the interpreter. Use padded lengths $T_i=2^{\lceil B_i n\rceil}$. Generate the inner template with variable output comparisons, compile its deterministic solver as a circuit and pad the outer instance. A $u$-step multitape computation can be compiled at cost $u\,\mathrm{polylog}(u+2)$ including sequential generation. Round up to a power of two, make halting absorbing and pass each tape window of radius $u$ about the starting head. Run two recursive halves, centering the second windows at the displaced heads, returning updated windows and displacements. Both subwindows fit. Binary-controlled shifts and masks for extraction and writeback take $O(u\log(u+2))$ per call plus polylogarithmic pointer overhead. The two-half recurrence gives the claim. Thus the second length suffices with strict slack, also for a solver rounded up to a nearby rational time exponent.

Try the zero extension and take one if it fails. The $h+1$ prefix tests cost rate $v+dB_2$. Correctness on the two lengths supplies a missing word, which contradicts simulation. This proves the $d^2R$ claim. The same two-length proof gives an error on a valid instance in every sufficiently late interval $[t,t^{d+\epsilon}]$ for fixed $\epsilon>0$, taking $B_2/B_1<d+\epsilon$ and the first $T_1\ge t$, whose overshoot is bounded by a constant factor. This is a sufficient test. It is not a necessity theorem for deterministic containment.

**Price improves the arity used in this test.** For a price ceiling $C'n$, $C'>C$ close enough, include the local menu of §1.1 on separate cubes. At cost $2^{C'n+o(n)}$ it forces
\[
        \text{maximum live oracle arity}\ \le (C'-3+\epsilon)n      \tag{7}
\]
for each fixed $\epsilon>0$ eventually, after pruning. Here is the extra argument beyond 27C.

Start by setting aside only $H$ of the full convention including the output. For a fixed large integer $b_0$ consider the residual graphs after $i=0,\ldots,b_0$ rounds of removing all current sinks of **original** fan-out at most $b=n^{1/(40(b_0+2))}$, rounded down. High fan-out sinks may stay. For each such graph (1) and hence $W\ge2n-o(n)$ still apply. To check this variant, use the new $b$ also in the relay proof. Newly removed vertices form at most $b_0$ layers leading only to earlier removed layers or $H$. Every active occurrence entering those layers can propagate through at most $1+b+\cdots+b^{b_0}$ vertices or occurrences up to constant factors. The earlier menu count multiplied by this factor still fits $M$. The same holds for free raws in those layers. Original $H$ values remain checked guesses. Nothing in the extraction needs a bound on $J$ here.

There are $O_{C'}(n)$ vertices and $o(n)$ high fan-out sinks. Choose $b_0$ so large that at one of these graphs the total number $z$ of sinks is below $\epsilon n/2$ eventually, by disjointness of the removed layers. If $v$ raw inputs and $q$ gates remain then $v=n-o(n)$. The live occurrences number $W+v+q-z$. Total input pins of those gates are at most their price plus $q$. Their price is therefore at least $W+v-z\ge(3-\epsilon)n$. Every linear-arity gate was in $H$, outside this charge. This proves (7), even for the **sum of the prices in $H$**.

Now choose $C'$ close enough and $\epsilon$ small, and use (7) in the preceding SAT constructions. Their extra rows fit on a disjoint cube with $O(v_{\rm rate}n+\log n)$ free bits, where $v_{\rm rate}$ is the arbitrarily small interpreter growth rate, or just $O(\log n)$ since the price here is linear. Use for example the latter choice with polynomial records. Give other rows of that cube value zero. This proves (6) and its nondeterministic counterpart. A supplied independent arity cap can always be used without a menu for the arity-only tests.

**Which SAT problem.** The ordinary unrestricted qualification in (6) matters. Under the input cap $\lceil\log T\rceil\lceil\log\log T\rceil$ the old deterministic price test $K>\max(C,d^2(C-1))$ remains available. On a logarithmic-dimensional test cube, depth-first discovery of the pruned circuit spends one pin for each newly named gate except the output and one for every raw. Raw discoveries need only a constant or a local name with $O(\log\log n)$ bits. At most $(C'-1)n+1$ other pins need $O(\log n)$-bit references, with leading coefficient one, including a separate flag for constants. Unary arities and syntax add $O(n)$, giving $h\le(C'-1)n\log n+O(n\log\log n)$. Check acyclicity on decoding. Both prefix tests then fit the cap at $B_1>C'-1$. The universal path and alternate seed in §2.2 need not fit this same cap. No transfer of its improved rate to the capped problem is presumed.

### 2.4 Exponents, advice and the limits of the collapse

| Eventual simulator | $d=1$ | $d=2$ | $d=3$ |
|---|---:|---:|---:|
| Arity $R$, $D_K$ | $R$ | $4R$ | $9R$ |
| Arity $R$, $N_K$, $\overline N_K$, or deterministic clock with $\mathrm{NP}^A$ access | $R$ | $2R$ | $3R$ |
| Price $C$, $D_K$, unrestricted SAT | $C$ | $\max(C,4C-12)$ | $\max(C,9C-27)$ |
| Price $C$, $N_K$ or $\overline N_K$, unrestricted SAT | $C$ | $\max(C,2C-6)$ | $\max(C,3C-9)$ |

All entries are strict lower thresholds for $K$. Equality, in particular $K=R$ at $d=1$, is uncovered. Integer thresholds round to floor plus one for the first covered clock. The nonuniform simulator has arbitrary wiring and no uniformity requirement. More nonuniform advice on the simulated side only strengthens a hypothesis that already includes the uniform machines.

For a deterministic SAT solver with $a(T)\le\alpha\log T+o(\log T)$ bits of length advice, the same tests work with $d$ replaced by $d+\alpha$. Pad all restrictions of one instance to one solver length with room for substitution. Try each advice string by descending through the input variables and verify the resulting witness directly. For these specific inner and violation circuits replay the given guesses using sequential slice scans for each requested lookup. For the outer instance simulate the very machine compiled there on the proposed word, with its preset cutoff. These verifications fit the construction rates with slack and avoid an assumption about arbitrary circuit-value algorithms on tapes. Bad advice cannot give a false positive. Correct advice works on yes instances. Here the number of free variables is $\mathrm{poly}(h+n)$ so the multiplicative loss beyond enumeration is swallowed by the chosen slack and small $v$. In the two-level version compile this uniform inner procedure before handling outer advice. With $o(\log T)$ advice there is no change to the leading thresholds. Arbitrary polynomial advice or merely nonuniform SAT circuits do not supply this uniform procedure.

Deterministic SAT plus a witness-search algorithm still lacks a search for a *negative* instance of the inner predicate. A deterministic $\Sigma_2$ circuit-quantifier algorithm of exponent $d$ would directly test a hole extension at rate $dR$. Existential certificates for unsatisfiability verifiable in time $O(T^a)$ with $a\ge1$ would suffice in the history construction at $K>aR$, by guessing the certificate for the violation circuit. The assumed deterministic solver supplies the rejection check at rate $dR$. A deterministic exponent bound for simulating all linear-time nondeterministic machines also applies by padding a quasilinear SAT verifier. For example guess wire values and sort the references by source for consistency, with polylogarithmic overhead. The literal claim $\mathrm{NP}\subseteq\mathrm{DTIME}(T^d)$ with one fixed $d$ for the entire class is already impossible by deterministic diagonalization. Enumerate machines on padded self-descriptions and complement the indicated machine after $T^{\lceil d\rceil+1}$ simulated steps. This is polynomial time even with polynomial universal overhead and differs from each proposed fixed-exponent decider on sufficiently long paddings. This fact gives no fixed-exponent separation for CircuitSAT itself.

## 3. How much can one oracle store?

**Theorem 3.** There is one Boolean oracle supporting, for each positive integer $k$, all of $N_k$ and hence all of $D_k$, with the two alternative leading rates in the opening table. The complementary class has the same rates allowing a final binary negation. The joint construction uses $O(n)$ calls and $O(n^2)$ binary gates in the arity layout. With only ordinary tasks $O(n)$ binary gates suffice. The price layout uses a single ordered coordinate projection.

The same oracle has another layout. For a fixed $\rho\ge0$ rational and nonnegative integer $a$, allow on each row at most $O(n^a2^{\rho n})$ adaptive parity tests of finite collections of oracle cells, followed by an affine Boolean answer in the cells. The coefficients and constant of the final affine form may depend on the preceding transcript. These are deterministic procedures with any fixed exponential time cutoff, charging the writing of support lists. On this class the maximum arity is at most
\[
               \lceil(1+\rho)n\rceil+(a+1)\lceil\log n\rceil+6,   \tag{8}
\]
using $O(n)$ nonadaptive calls and $O(n^2)$ binary gates. An ordinary query is a singleton test. Thus (8) includes general low-query machines, as well as long XORs of exponentially many answers, even when their support depends on previous parity tests. In particular the leading arity is one for polynomially many adaptive parity tests. Taking $\rho=k-1$ or $k-1/2$ realizes leading $k$ or $k+1/2$ under the indicated restrictions. This does not cover arbitrary $2^{kn}$-time computations at these smaller rates.

### 3.1 First escalation · full computations and a thinner schedule

Maintain a nonempty affine system of commitments on the bits of $A$. At finite stages these have finite support. A direct read may always be fixed to a consistent value. On a nondeterministic row, if any consistent completion allows any accepting path, select one and fix its queried values on that path. If no completion does, rejection persists. No efficiency is required in building $A$. The erased-query convention bounds the number of new commitments at lengths at least $t$ by charged writing time divided by $t$.

Use increasing integer stages $t$. For each ordinary task (machine, clock, multiplier and layout) at length $n$ use the stage
\[
            t=(k+1)n-\lfloor\log n\rfloor+2\lceil\log\log\log n\rceil
\]
at sufficiently large lengths. For a linear-test task take $t$ equal to the right-hand side of (8). Within one task the stages strictly increase eventually. Run an increasing initial segment of tasks with total charges at most $\log\log t$ for large $t$, charging at least one per task and covering its multipliers, $k$ and fixed parameters. Every fixed task is eventually included. Process coincident tasks sequentially. After the stage seal only lengths below $t$ using any satisfying completion. Retain every equation. All lengths are eventually sealed and hence all equations survive in the final oracle.

Just before any storage choice the rank of old constraints **projected as coefficient vectors onto positions of length at least $t$** is $o(2^t)$. To see this, ordinary tasks at stage $s\le t$ have at most a constant times their multiplier times $2^{(k+1)n}/t$ such computation commitments. Since $n\le s$ and $\log\log n\sim\log\log s$ uniformly for active tasks, the sum over that stage is $O(2^s/\log\log s)$. Linear-test commitments at stage $s$ cost at most the sum of multipliers times $2^s/n$ by (8), including one storage equation per row. The same or a smaller estimate holds for ordinary storage, which fixes one equation per row even in the multi-call layout. Uniformly $n\gtrsim s/(1+\log\log s)$ at large stages by the activation charges. Summing geometrically proves the claim. Sealing contributes zero in this projection, even when earlier storage lengths exceed a new one. The rank bound is by the number of generating equations with a nonzero projection.

For a solved system, use a basis of the projected coefficient space on the intended storage slice, and choose pivot columns. Every set of new prescriptions on distinct nonpivot coordinates is consistent. Indeed no nonzero vector of the projected space is supported entirely on those coordinates, so the added coefficient rows are independent modulo the old ones. More generally it suffices that every nonzero combination of new rows projects outside this old space.

For one projection use $j=t+n-\lfloor\log\log n\rfloor+O(1)$. Any set meeting all coordinate $n$-cubes in $j$ dimensions projects fully on every $j-n$ columns. Group its points by the first $j-n-2$ bits. In each group every pair of the remaining $n+2$ columns exhibits every pattern, so the columns are distinct. The size is at least $2^{j-n-2}\lceil\log(n+2)\rceil=\Omega(2^t)$. Hence there is a cube avoiding the pivots. Impose the computed word there. This gives the promised total price.

For maximum arity take length $t$ and $2n$ distinct prefixes of length $t-n$ with independent uniform XOR translations of the $n$ suffix bits. The available prefixes are plentiful for integer $k\ge1$. With pivot density $p=o(1)$ a fixed row hits only pivots with probability at most $(2p)^{2n}$, since at least half the prefixes remain at each draw. A union bound over rows gives a layout with a nonpivot per row. **In the affine setting one nonpivot alone is insufficient for a row XOR containing pivots.** We give the required stronger argument next. For example, a single old constraint fixing the XOR of two bits lets each bit vary but fixes the decoder that takes their XOR.

For the joint construction use instead the code below with zero linear part and the forced word as bias. With only ordinary tasks, commitments can all be made literal, including by fixing individual bits for each XOR. The extra $O(n)$ storage factor then multiplies only $2^n$ against the ordinary $2^{(k+1)n}$ scale. The random translations above work in this case, since all uncommitted cells are independent. Fill the free bits to give the desired XOR. Generating the $n$ negations once and performing the XORs uses $O(n)$ binary gates. Neither the random layout nor the affine code needs a uniform search for its wiring.

### 3.2 Second escalation · a sparse code transverse to previous equations

Here is the general construction, with its direct binary cost $O(n^2)$. Put $m=2^n$. Regard $\mathbb F_2^m$ as $2^{n-1}$ ordered pairs, indexed by $w\in\mathbb F_2^{n-1}$. Identify a pair with $\mathbb F_4$ in the basis $1,\omega$ with $\omega^2+\omega+1=0$. Use linear maps
\[
             (g z)_{w+b}=\omega^{a_0+\sum a_i w_i}z_w
\]
with $b$ binary and all $a_i$ in $\mathbb F_3$. The exponent uses the digit representatives 0 and 1. These maps form a finite group, since XOR by a constant complements selected digits. It acts irreducibly over $\mathbb F_2$. Given a nonzero vector in an invariant subspace, applying the difference between the identity and a phase controlled by one digit keeps just one digit half with invertible multiplication there. Use a complemented digit as needed. Repetition isolates a nonzero symbol. Global phase and translations now span everything.

For any two binary subspaces $U,V$ the uniform group satisfies
\[
                 \mathbb E_g\dim(gU\cap V)
                        \le \dim U\,\dim V/m.                    \tag{9}
\]
Indeed as a function of $U$ the left side is invariant and supermodular, since intersections with $V$ preserve meets and the sum of the two intersections lies in the intersection of the sum. Subtract the modular right side. Maximizers are closed under sums, so the largest maximizer is invariant. Both zero and the whole space give zero. Irreducibility rules out a positive maximum.

At length $t$ the previous computations and storage give the old projected coefficient space $W$, with $m=2^n$ consecutive bits per prefix bank. Order the banks and let $W_i$ be the projection to bank $i$ of the subspace of $W$ vanishing on all earlier banks. Their dimensions sum to $\dim W$ by rank-nullity. A bank is good if $\dim W_i\le m/2$. Since $\dim W=o(2^t)$, all but a vanishing fraction are good. Both ordinary schedules and (8) provide more than $3n$ good banks eventually. The prescribed row answers after tests have the form $b+FZ$, for oracle vector $Z$, $m$ rows of finite support and a constant column $b$. Here a parity test is fixed by a single equation chosen consistently, regardless of its support size. The final form is left symbolic. We seek a linear decoder $D$ on the current slice, imposing
\[
                             (F+D)Z=b .
\]
It suffices to eliminate every nonzero combination of rows whose projection could be in $W$.

Process all banks in order. Let $U$ be the subspace of row multipliers $\lambda$ for which the combination matches some member of $W$ on the prefix of banks already processed. Start with all multipliers. On a bad bank use zero decoder contribution and still check equality. On a good bank try zero and the contribution whose transpose on multipliers is $g$. Let $U_0,U_g\subseteq U$ be the two surviving spaces. A multiplier surviving both satisfies $g\lambda\in W_i$ by subtraction of the matching vectors. By (9) choose $g$ with intersection dimension at most $\dim U/2$. Therefore
\[
      \min(\dim U_0,\dim U_g)
       \le \tfrac12(\dim U+\dim(U_0\cap U_g))\le 3\dim U/4 .
\]
Choose the better option. After $3n$ good banks the residual dimension is below one since $2(3/4)^3<1$. Set remaining contributions to zero. This proves consistency, even when $F$ reads the bank being written and at other lengths. At (8) there are at least $64n$ banks and all but a vanishing fraction are good.

To decode a row, for each used bank read both bits of the translated pair. Its required linear combination is selected by the input's low bit and the ternary phase at its block address. Each phase is computable in $O(n)$ binary gates by a three-state recurrence. Input complements are shared and the results are XORed. This proves (8) with $O(n)$ calls and $O(n^2)$ gates.

### 3.3 Third escalation · adversarial reads, robustness and limitations

The linear mechanism can handle very long query lists. For example a row can take the parity of all cells in its own disjoint block of $2^{kn}/\Theta(n)$ cells (rounded down to a power of two) at length about $(k+1)n$ in the erased model, with suitably chosen constants. A binary counter for suffixes and full writing per cell fit the clock. Over all rows this physically touches $\Theta(2^{(k+1)n}/n)$ cells, but the final answers need no preliminary tests in (8). The rank proof permits arbitrary overlaps and reads of current and future storage. Conversely, on the path of all-zero answers an OR of $q$ independent bits requires $q$ parity tests to certify zero, since a smaller linear system leaves a nonzero vector. Allowing a final affine answer can save at most one test by evaluating that form. This is a limitation of worst-path linear descriptions. A constructor might force a different path.

Three obstructions should be distinguished.

1. **Literal prefix layouts.** All literal candidates with length $\le Cn$, $C<k+2$, can be defeated directly, as in 27C. Distribute their fewer than $2^{(C-1)n+1}$ prefixes by index modulo $2^{n-l}$ blocks of $2^l$ rows, $l=\lceil\log((C+2)n)\rceil$, for $C\ge1$. On the input's block enumerate just its assigned candidates and select a missing restriction by sorting. There are at most $1+2^{(C-2)n+l+1}$ candidates per block, generable directly from the index. The gap search fits $O(2^{kn})$ with strict slack, and every candidate loses a block. This concerns literal $A(p\Vert x)$ with no coordinate permutations.
2. **Arbitrary old commitments.** Suppose every word must be storable after any set of $O(2^{(k+1)n}/n)$ old cells has been prescribed, with an arbitrary fixed implied constant. At $R<k+1$ freeze all accessible slices to zero. There are $2^{2^{o(n)}}$ netlists under any fixed $2^{o(n)}$ gate bound, too few for $2^{2^n}$ words. Following a previously read seed, adaptive hashing and any rounds of XOR queries cannot escape the frozen slices. This even obstructs caps $(k+1)n-\log n-\omega(1)$. At $(k+1)n-\log n+O(1)$ with additive constant chosen for the budget, density is sufficiently small for the translated-bank argument on literal commitments. These are matching rates for that robust property. The same obstruction holds for preserving complete transcripts of chosen machines while independently requesting every target. A fixed direct machine can distribute all accessible cells at any fixed rate below $k+1$ over its $2^n$ inputs by residues, scan them and use their answers. The time per input fits by the same geometric estimate. Its real output word need not be an arbitrary target.
3. **Total price under arbitrary commitments.** The analogous leading robust threshold is $k+2$. For $s=\lfloor Cn\rfloor$, $C<k+2$, freeze through $\lfloor s/2\rfloor$, leaving at most one undecided call per netlist. Its address set is determined before the remaining choices. Let $J_0\ge n$ be an $O_C(n\log n)$ bit netlist bound. Circuits with at most $2^n-2J_0$ distinct undecided addresses already cover at most $2^{2^n-2J_0}$ words. Freeze each remaining cell through $s$ independently with probability $32J_0/2^n$. For any larger address set the probability of fewer than $2J_0$ hits is bounded by $2^{2J_0}\exp(-8J_0)$ by applying Markov to $2^{-\#\mathrm{hits}}$. A union bound and Markov on total cost give a choice of $O(2^{s/2}+J_0 2^{s-n})$ commitments leaving every netlist with that same word bound. This fits the budget above for $k\ge1$ and strict $C<k+2$. Summing over codes misses a word. At leading $k+2$ the single-projection argument suffices.

None of these arguments forces arbitrary direct languages to pay these robust rates. The old transcript and desired word may be correlated. Even ruling out $R=0$ with subexponential binary size uniformly for every oracle would, at the empty oracle, give an ordinary exponential-time circuit lower bound. There is no proof here that black-box optimality is optimality for the original question.

## 4. Collision ledger

The clock in a containment is on the input language. The exponent $d$ is on the ordinary SAT instance length. All exclusion thresholds are strict. The two upper layouts are separate.

| Regime | Unconditional statement | Sufficient for ordinary unrestricted CircuitSAT outside time $O(T^d)$ |
|---|---|---|
| Full price $Cn$ | For $3\le C<(5+\sqrt5)/2$ every oracle fails at any clock $K>C$. | Contain $D_K$ with $K>\max(C,d^2(C-3))$ or $N_K$ with $K>\max(C,d(C-3))$. |
| Same with sublinear arity | Every oracle fails below $11/3$ in the union of clocks. | A single positive clock with subexponential size and sublinear arity would exclude every fixed $d$ by the arity argument. |
| Arity $Rn$, subexponential size | One oracle reaches $R=k+1$ even on $N_k$. | $D_K$ with $K>d^2R$ or $N_K$ or $\overline N_K$ with $K>dR$. |
| Affine after limited parity tests | Leading $1+\rho$, including one for polynomially many tests. | The simulation hypotheses above require the full specified language class. The restricted encoding supplies no such hypothesis. |
| Growing rates | One oracle reaches leading price $k+2$ at all integer clocks. | A sequence with arity/clock tending to zero, or total price/clock tending to zero, suffices for all fixed $d$ and hence $\mathrm P\ne\mathrm{NP}$. |

The following entries are the infima of the **sufficient clock rates** in the indicated proofs at the constructed coefficients. Each triple is in order $d=1,2,3$.

| Attained $k$ | $C$ | $R$ | Price, $D$ | Price, $N$ | Arity, $D$ | Arity, $N$ |
|---:|---:|---:|---|---|---|---|
| 1 | 3 | 2 | 3, 3, 3 | 3, 3, 3 | 2, 8, 18 | 2, 4, 6 |
| 2 | 4 | 3 | 4, 4, 9 | 4, 4, 4 | 3, 12, 27 | 3, 6, 9 |
| 3 | 5 | 4 | 5, 8, 18 | 5, 5, 6 | 4, 16, 36 | 4, 8, 12 |

Put $p=d$ for nondeterministic and $p=d^2$ for deterministic containment. At $R=k+1$ the gap in clock rate is $(p-1)k+p$. At $C=k+2$ it is $\max(2,(p-1)k-p)$. These are differences of known bounds. One needs **more** than those differences to cross at fixed coefficients. At $d=1$ the gaps are one and two, respectively. The logarithmic price and arity savings do not bridge a linear difference in the exponent. The unrestricted lower bound leaves $4n$ open, and neither it nor the oracle constructions give an unconditional SAT exclusion.

## 5. Reproduction

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_28c_mixed_oracle_pincer_collision_and_past_3p464n/probe_seam28c.py)
~~~

The standalone Python probe uses the standard library, seed 2803 and exact arithmetic. It checks the resource settings. Some regression helpers are adapted from the 27C probe. The finite tests exercise the interfaces of the arguments. They do not implement the published extractor, establish asymptotic estimates by sampling or decide the complexity assumptions.

| Check | Observed result |
|---|---|
| Local and graph regression | 1,715 small multigraphs and 1,696 lifts with prior endpoints. 221 split cells, 62,720 disjoint product tests on a six-bit toy function. |
| Mixed circuits | 260 pruned DAGs, including all-binary chains in the price interval $[3n,4n]$, all-oracle fan-out-three raw banks, shared slices and wide gates. 3,206 exact interventions with 2,175 nonsingleton fibers and 528 active absorbed mergers. |
| Grouping and directions | 3,120 cuts and 1,090 fibers varying on both sides. 436 cases with more disrupted occurrences than tree cuts, 90 internalized triples, 81 shortenings and five flexible groups in the small unit-weight DAG tests. A separate exhaustive placement test covers 1,620 directional producer choices with shared neighbors and ties. |
| Rates | 2,480 tail tests, 200 complete-triple directed partitions, exact polynomial interval certificates and 60 schedule tests. |
| SAT | 1,120 recursive tape comparisons, 256 nested searches, 180 postorder histories including exhaustive guesses for the smallest examples. Joint $(B_1,B_2,K)$ mesh with 6,600 passing and 13,056 failing tuples. 1,024 advice searches. |
| Storage | 29,120 translated repairs, 150 literal diagonals. All 4,489 pairs of binary subspaces in dimension four for (9). 64 affine repairs with 124 partial reductions. Ten replays with 162 reads including adaptive accesses to previous decoder cells, and two decreases of storage length. |
| Nondeterministic paths | 8,658 accepting commitments and 1,467 persistent rejections with all final completions checked, including 1,302 histories with both outcomes. |

The finite grouping checks use small cutoffs to exercise the operations and charge identities. They separately check tree splitting and do not sample a limiting random graph. The algebraic signs and rank arguments above are needed for arbitrary sizes.
