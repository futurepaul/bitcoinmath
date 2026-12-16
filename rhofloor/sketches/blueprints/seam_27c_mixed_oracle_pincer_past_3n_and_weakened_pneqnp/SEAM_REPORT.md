# Seam 27C · Mixed oracle circuits, separators and clock dependence

Stage 1. Base `965b6986fba57ab822f927a6fb81d5359a0e8fef`. The starting points are 26C §§1.1–1.2 (sibling checkout at `a30ad4f1c300ab3254ec7551cb6f033ebcce85b7`), [25C §1](../seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/SEAM_REPORT.md), [24C §1](../seam_24c_universal_mixed_5n_oracle_and_nonlinear_cut_lists/SEAM_REPORT.md) and [23C §6](../seam_23c_escaping_ordered_covers_and_5n_oracles/SEAM_REPORT.md). The [probe](probe_seam27c.py) checks finite instances. The proofs are on paper. No priority claim.

| Question | Result here |
|---|---|
| Full mixed price | **Escalate.** One direct exponential-time oracle language beats every fixed coefficient below $2\sqrt 3=3.46410\ldots$ at all sufficiently large lengths, uniformly in the oracle. |
| Sublinear arity | **Escalate.** The coefficient becomes $7/2$ from below. Depth and fan-out are unrestricted. |
| Ordinary SAT with the 26C input cap | **Escalate.** For $C\ge 3$, one clock $K>\max\{C,d^2(C-1)\}$ suffices to exclude deterministic time $T^d$. These are sufficient exponents. Sharpness as a complexity implication is open. |
| Ordinary unrestricted CircuitSAT | **Escalate.** Maximum arity $Cn$ and even price $(1-\epsilon)2^n/n$ suffice for the all-clocks implication. With $2^{o(n)}$ gates, one clock $K>d^2 C$ suffices for the time conclusion. |
| Construction | **Escalate.** One oracle for all positive integer clocks $k$ with price $(k+2)n-\log n-\log\log n+O(\log\log\log n)$, and simultaneously arity $(k+1)n$ with polynomial gates. |
| Collision | **Open.** Neither construction crosses the corresponding sufficient SAT threshold, even for $d=1$. No unconditional ordinary SAT time separation or resolution of P versus NP follows here. |

All logs are binary. Price counts arbitrary binary truth codes at one each and a gate returning $A_j$ on $j\ge1$ ordered bits at $j$. Repetition, constants, arbitrary fan-out and adaptive wiring are allowed. There is one Boolean oracle. Direct clocks include writing queries. For the positive constructions we use the explicit erased-query convention of 23C §6.1. Eventual containment is per language. A clock $k$ means time $O(2^{kn})$ on deterministic multitape machines. Fixed numerical parameters in constructions may be taken rational, with strict inequalities allowing small rational slack.

## 1. A lower bound from two simultaneous tests

**Theorem 1.** There is one direct oracle machine of time $2^{O(n)}$ such that, for every $A$, its table has mixed price at least $(2\sqrt 3-o(1))n$. With maximum oracle arity $r(n)=o(n)$ the same table has price at least $(7/2-o(1))n$. The errors are uniform in $A$ (and may depend on the cap in the second case). In particular one can use $3.46n$ and $3.49n$, respectively, with strict lower bounds. A version targeting just one coefficient $C$ strictly below the appropriate endpoint runs in $2^{Cn+o(n)}$ time for $3\le C$.

Here are the three changes from the local argument. First use a small transcript test even **after** putting certain large gates aside. Next order groups of equations, including equations computing the private signals. A narrow separation of equations gives a product of sets of raw inputs. A single large product can be ruled out without enumerating the wiring. Finally move the separation through the whole order. The large factor of a product must change sides somewhere. This removes a loss from trying to bound the two factors separately at a fixed cut.

### 1.1 The table

For the common machine set the price ceiling to $Cn$ with $C=4$. A smaller targeted ceiling works unchanged. Let $L=\lceil\log n\rceil$, $k_*=\lfloor n^{7/10}\rfloor$. Reserve the region with the first $k_*+1$ bits zero for an explicit disperser on the remaining $N=n-k_*-1$ coordinates.

The only extractor input we need is [Chattopadhyay and Liao, *Extractors for Sum of Two Sources*, Theorem 1](https://arxiv.org/pdf/2110.12652#page=3). Take one output bit with min-entropy parameter $\lceil\sqrt N\rceil$ in each independent summand. The error tends to zero. Thus the bit is nonconstant on every $P+Q$ over $\mathbb F_2^N$ with both sets of size at least $2^{\lceil\sqrt N\rceil}$, by taking uniform independent summands. This includes Cartesian products on disjoint, arbitrarily interleaved sets of coordinates, with a fixed translate. The construction is explicit in polynomial time. We use this published theorem, without claiming an independent verification of its extractor construction.

Outside the region require one test cube per raw set of size at most $k_*$, with exactly that free set. Also require a separate changing edge per variable. They can all be disjoint. There are $2^{o(n)}$ points to allocate since $\sum_{i\le k_*} n^i 2^i=2^{o(n)}$. Each free set misses a prefix bit which can be pinned to one. Each earlier point forbids at most one outside setting, among at least $2^{n-k_*-1}$. Greedy search among the first $2^{o(n)}$ candidates suffices.

On each test cube, split every cell of size at least $2^{3L}$ in this menu.

* A cell is given by a topological list of at most $M=\lfloor n^{9/10}\rfloor$ nodes, with output checks on any nodes. Include constant and free input leaves, unary maps, binary codes and actual oracle gates. A check specifies a required bit. The assignments passing every check form the cell.
* Allow at most $M$ pin occurrences with a name rather than a constant and total oracle arity at most $Cn$. Store a raw string of background bits for the oracle pins. Store changes to named wires by position. Headers, lengths, codes, ordinary pins and all names together use $O(M\log n)$ further bits. This includes arbitrary constants at individual oracle pins. Guessed bits substituted as constants have no names.
* Hence there are at most $2^{Cn+o(n)}$ lists. Give random independent labels to the cube. The expected number of monochromatic heavy cells, counting each forbidden color separately, is at most $2^{Cn+o(n)+1-2^{3L}}<1$. Fix labels one by one by the smaller conditional expectation. A forbidden color contributes zero after a conflict, and otherwise $2^{-a}$ for $a$ unassigned points in the cell. The two child expectations average to the parent. The final violation count is an integer below one.

This takes $2^{Cn+o(n)}$ time even recomputing all cells for every bit. The common denominator $2^{2^{k_*}}$ and all numerators cost $2^{o(n)}$ bits. Outside the tests and region use zero. A default on finitely many small lengths suffices. Further disjoint tests of $2^{o(n)}$ points can be added in the complement, as in §3.

### 1.2 Removing a small set of gates

Prune a putative circuit to the output cone. All inputs are essential. Regard each raw input as a vertex with its own equation equating its signal to that input. Each gate also has one equation. Ignore constant-source vertices. Write $f(u)$ for outgoing occurrences, $s$ for pruned price, $g$ for oracle gate count, $c_0$ for constant pins. Then
\[
 W_0=\sum_u (f(u)-1)_+=s-g-n+1-c_0.
\]
Indeed all but the output have at least one use. This follows by summing arities and subtracting the number of nonoutput vertices.

Let $H$ consist of all vertices of total incident degree greater than $D$ (count pins with multiplicity), where $\sqrt n\le D=o(n)$. We may also include the output. There are $O(\sqrt n)$ such vertices. Include in $D_0$ the set $H$ and all vertices whose unique forward path enters $H$ through vertices of **original** fan-out one. Equivalently start with $H$ and repeatedly add a vertex of original fan-out one pointing into the set. Let $V$ be its complement. Inside $V$ keep only the occurrences with both ends there. Denote the new fan-outs by $f'$, and put
\[
 W=\sum_{u\in V}(f'(u)-1)_+,\qquad
 J=\{u\in V:\text{some outgoing occurrence enters }D_0\},
 \qquad \beta=|J|/n.
\]
Each member of $J$ had original fan-out at least two. Losing even one use drops its contribution by at least one. Hence
\[
                         W+|J|\le W_0.                            \tag{1}
\]
Signals from $D_0$ to $V$ can originate only in $H$. In particular the absorbed vertices outside $H$ are formula trees and cannot communicate back separately. Deleting every vertex that becomes unused and charging each resulting boundary bit by (1) without the original fan-out condition would be unjustified.

We prove the following facts about this particular residual graph. All little-oh statements also hold along any sequence of putative circuits.
\[
\begin{aligned}
 &D_0\text{ contains }o(n)\text{ raw variables},\\
 &\text{there are }n-o(n)\text{ distinct private branch roots }B\subseteq V,\\
 &S\subseteq B\text{ consists of the light private roots with }f'=2,\\
 &T=\{u\in V:f'(u)\ge2\}\setminus B,\qquad
             |S|\le |T|+o(n),\qquad W\ge2n-o(n).
\end{aligned}\tag{2}
\]
We will need a local version of the comparison for subsets of $S$.

**Short paths for the local test.** Put $b=\lfloor n^{1/16}\rfloor$. Keep as roots in $V$ every branch ($f'\ge2$), every sink ($f'=0$), and every vertex of original fan-out greater than $b$. Additionally retain relays among the $f'=1$ vertices. Give each such vertex its distance along the unique path to the first vertex of $f'\ne1$. Retain a least frequent residue class of these distances modulo $b$. There are $O(n/b)=o(n)$ retained vertices of $f'=1$, including the high fan-out exceptions. Between successive roots there are at most $b$ nonroots, all with original fan-out at most $b$. Call a root light if its original fan-out is at most $b$.

Assign each raw variable in $V$ to the first root reached, allowing the starting vertex itself. A wire leaving a root inside $V$ likewise has a unique next root. Call a root paid if it is a branch, a relay, or a nonlight sink. The other sinks have no remaining recipient in $V$. A private branch is a branch assigned at least one raw variable. Choose just one as its private variable. Retain the definitions of $B,S,T$ in (2).

**Why the menu still works.** In each use below there will be $O(n^{3/5}\log^2 n)$ free variables, and at most that order of deliberately transmitted root occurrences in $V$. Record guesses for all of $H$ and the output and for selected paid heads. Substitute guesses on their outgoing wires, checking the computed bits of those vertices. The only variation in $V$ follows the selected free paths and the deliberately transmitted occurrences to their next roots. At those ends it stops at a guess or a light sink, except for the indicated transmitting roots. All other inputs to this computation are constant under the intervention, by topological induction. This reasoning includes side inputs on paths and arcs back from earlier guessed heads into later selected roots.

The number of active path vertices, plus occurrences going from their interiors to $D_0$, is $O((b+1)^2 n^{3/5}\log^2 n)$. Guessed roots, even of huge original fan-out, supply constants. Unchecked transmitting roots and light sinks in this use have at most $b$ original outgoing occurrences each. The formula forest $D_0\setminus H$ may be long. With $a$ active incoming occurrences and free reads in it, it has at most $a$ gates combining two or more active inputs and at most $2a$ active pins there, by summing active fan-ins minus one. Contract one-active-input paths to unary maps for this outside setting, including paths ending directly at an $H$ pin. Each such forest output has only one destination. Guessed values from $H$ are constants even on other $H$ pins. Thus the number of active names, gates after compression, and guesses checked fits $M$ separately. The retained oracle gates are original occurrences, each used once. Their total arity is at most $Cn$.

These lists describe **exact** fibers. Any row of the guessed transcript passes the checks. Conversely, in topological order every passing row agrees with the original computation, since a guessed signal has been checked against its computed value. All passing rows have the guessed output. If the excess of free bits over recorded bits is at least $3L$, some fiber by pigeonhole contradicts §1.1 on the designated cube. No condition on the outside setting is needed.

In particular $D_0$ cannot contain $\lceil n^{3/5}\rceil$ raw variables, by freeing that many and recording $H$ and the output alone. The $H$ raw vertices themselves may simply be omitted from this selection, with a harmless $O(\sqrt n)$ adjustment. Among the other raw variables count losses by taking one per variable at a light sink, and all but one at each paid root receiving any. If there are linearly many losses, use singles at sinks and disjoint pairs at paid roots. At least half as many units are available. Choose $\lceil n^{3/5}\rceil$ units and record the touched paid roots as well as $H$ and the output. Each unit gains at least one bit before the $O(\sqrt n)$ overhead, a contradiction. Only $o(n)$ paid roots are nonbranches. This proves the first two claims of (2). It treats multiple mergers together.


### 1.3 Local graph excess and cycles

Let $P$ consist of the paid roots other than $B$. It has size $|T|+o(n)$. For $U\subseteq S$ let $P(U)$ be its distinct next heads in $P$. Uniformly over all subsets,
\[
                          |U|-|P(U)|\le o(n).                    \tag{3}
\]
Indeed if the left side is at least $\epsilon n$ for some fixed $\epsilon>0$ on a subsequence, form the multigraph of the two heads per member of $U$ on $P(U)$ and a dummy vertex for all other heads. It has linear positive excess.

Here is the extraction argument used from 26C §1.1, with its scaling made explicit. For $O(n)$ edges and excess bounded below by a positive multiple of $n$, one can obtain excess at least $a=\lceil n^{3/5}\rceil$ on $O_\epsilon(a\log n)$ edges. Remove degree-zero and degree-one vertices. The minimum degree is now at least two and average degree $d$ exceeds two by a fixed amount. A nonbacktracking walk of length $l$ starting with a uniform oriented edge and taking uniform allowed continuations stays uniform on oriented edges at each step. Count loop orientations separately. The entropy in bits is
\[
        \log(2e)+(l-1)\sum_v d_v\log(d_v-1)/(2e)
                   \ge\log(2e)+(l-1)\log(d-1),
\]
where $e$ is edge count. This follows from convexity of $z\log(z-1)$ on $z\ge2$. Entropy is at most log support by concavity of log. For $l=O_\epsilon(\log n)$ large enough there are more than three times the square of the vertex count in walks. Some radius-$l$ ball contains two edges outside a shortest-path tree. Otherwise between given ends there is at most one tree route avoiding the cycle and at most one walk for each orientation using the cycle, as length fixes winding. This includes loops and double edges. The two edges with the tree paths to their endpoints give excess one on at most $4l+2$ edges. After accumulating any nonempty selection delete its edges and identify all its endpoints. Residual excess including isolates is original excess minus accumulated excess minus one. Until reaching $a$ it stays linear. Lifting the next selection adds at most as many new vertices as it used after contraction. This proves the extraction.

For the selected roots $U'$ free their private variables and those of the external heads $Y$ in $B\setminus U'$. Record $Y$, $P(U')$, $H$ and the output. Transmit the two ordinary occurrences per member of $U'$ inside $V$. Heads at light sinks need no additional guess, including when their value enters the absorbed forest. The transcript gain is at least $a-|H|-1$, which proves (3) by the menu argument. Taking $U=S$ gives the comparison in (2). Nonlight private roots of residual fan-out two number $o(n)$, so
\[
           W\ \ge\ 2|B|-|S|+|T|-o(n)\ \ge\ 2n-o(n).
\]
In particular if $s\le(3+\delta)n$ then $\beta\le\delta+o(1)$ by (1).

**A cycle check needed later.** Form an undirected multigraph $F$ on $V$ using the unique live arc from each $f'=1$ vertex and both live arcs from every member of $S$. The sum of positive component excesses in $F$ is $o(n)$. To see this take the union of the positive components and let $U$ be the members of $S$ in it. Its excess is
\[
             |U|-\#\{\text{vertices there of }f'\ne1
                                      \text{ outside }U\}.
\]
Every next head in $P(U)$ belongs to that union, and except for $o(n)$ relays it is counted in the subtraction. Apply (3). In particular a spanning forest in $F$ may omit many edges in unicyclic components, but cutting $l$ forest edges across all components can expose at most $2l+o(n)$ arcs of $F$. Each split component contributes at most one additional edge plus its positive excess. Ignoring the cycles after cutting a spanning tree could otherwise invalidate the width bound.

### 1.4 Ordering equations

Start a spanning forest on the live graph with a spanning forest of $F$, then extend it using arbitrary live arcs. Cut $o(n)$ forest edges to get pieces of incident weight $o(n)$, giving each vertex weight one plus its original degree. Indeed root each tree and detach a subtree whenever the remaining weight below and including its current vertex first reaches $t$ in bottom-up order. Use $t\to\infty$ with $t(D+1)=o(n)$. Each detached piece weighs at most $(D+1)(t+1)$ and the number of cuts is $O(n/t)$. The final small pieces at roots require no cut.

For each $u\in V$ let $j_u$ be the number of distinct pieces occupied by $u$ and all its live direct recipients. This counts the producing equation too. Put $q=\#\{u:j_u\ge2\}$ and $R=\sum_u (j_u-1)$. We claim
\[
                  R\le W+o(n),\qquad q\le W-n+o(n).            \tag{4}
\]
Every uncut forest edge saves at least one from the original $\sum f'$ upper bound for $R$, since its occurrence is internal. The forest has $|V|$ minus the number of weak components in edges. Each weak component has a sink, and $\sum f'=W+|V|-\#\text{sinks}$. This proves the first inequality, even with many components. By the cycle check only $o(n)$ sources in $F$ can have $j_u\ge2$. If there are $z$ branches, the remaining candidates number at most $z-|S|$. Also $W\ge z+|B|-|S|-o(n)$ from the extra use at every private branch outside $S$ apart from the nonlight exceptions. This proves the second inequality.

Place $D_0$ first as one group. Order the other pieces by independent continuous uniform keys. At a cut with keys through $x$ on the left, a public signal is one whose producing equation and some consuming equation are on opposite sides, in either direction. The number is at most
\[
 |H|+\#\{u\in J:\ u\text{ on right}\}
       +\#\{u\in V:\text{the }j_u\text{ pieces straddle the cut}\}.
\]
The expectation of the second term is $(1-x)|J|$. For $j\ge2$ the straddling probability $1-x^j-(1-x)^j$ is at most $j x(1-x)$. In a cyclic ordering of the $j$ pieces, a split requires at least one left-to-right transition. Thus by (1) and (4) the expected bound divided by $n$ is at most
\[
          (3+2\delta-2\beta)x(1-x)+\beta(1-x)+o(1).              \tag{5}
\]
Only $j\ge2$ enters the last term in the count, so the coefficient uses $R+q$.

For any fixed margin above (5) one order works at every cut. At a fixed grid point the sum has variance $o(n^2)$, since changing a piece key changes the count by at most a constant times its weight. Reveal keys in order and sum the squared bounds on the orthogonal martingale differences, using total weight $O(n)$ and maximum $o(n)$. The same estimate holds for total weight of pieces in each fixed grid interval. Chebyshev and a union bound suffice on the finite grid. Between grid points the change is bounded by the weight in that interval times a constant. Choose the mesh sufficiently small first. This includes the cut just after $D_0$. The empty left side costs zero.

On $x\ge1/2$ the worst $\beta$ is zero, giving $(3+2\delta)/4$. On $x\le1/2$ use $\beta\le\delta+o(1)$ to obtain $(3x+\delta)(1-x)$, whose maximum for $0\le\delta\le1/2$ is $(3+\delta)^2/12$. Hence at $3+\delta<2\sqrt 3$ every cut can have at most $(1-\eta)n$ public signals for some fixed $\eta>0$.

For the arity cap a different treatment of high fan-out avoids the entire boundary term. Keep **all** producing equations, including the output, in $V$. Just exempt the outgoing occurrences of signals of original fan-out greater than $\sqrt n$, conditioning on those $O(\sqrt n)$ signals throughout. There is now no first group $D_0$ and no $J$. Use $f'=0$ at the exempted tails and the original fan-out elsewhere. The remaining incident degrees are at most $\sqrt n+\max(2,r(n))=o(n)$. In §1.2 the exempted vertices are paid sinks, whose outputs are guessed and checked. Every occurrence removed on this convention carries a guess. The same path proof applies with no absorbed forest at all. The two proofs in §1.3 still apply, including the $o(n)$ exceptions in $P$. Use remaining degrees for the weights of pieces. In (4) we still have $W\le W_0$, and (5) holds with $\beta=0$ since the exempted signals cost only $O(\sqrt n)$ everywhere. This proves the width assertion for $\delta<1/2$. Merely bounding the number of incoming pins of the original $H$ would not bound its expanded formula boundary.

### 1.5 Why a narrow order fails

Restrict to the $N$-dimensional disperser region, keeping the same equation order. At each cut record every public bit, plus the output bit. For any fixed realized record its fiber over the raw inputs is a Cartesian product on the two sides. Indeed take two satisfying computations with that record. On the left use all equations and values of the first and on the right those of the second. Every edge used across the cut has the prescribed value. The spliced assignment satisfies all equations, including raw equations, and evaluates to the prescribed output by acyclicity. This proves the full product identity on the projected raw coordinates. No causal ordering of the equations is assumed.

Take a uniform row of the region. For any two consecutive cuts the union of their public positions plus the output has size at most $(1-\eta)n+o(n)$. A single ordinary piece adds at most its weight. For the first move from the empty cut use the width bound of the new cut alone. Thus the probability of being in a joint fiber of size less than $2^{\eta n/3}$ is at most $2^{(1-\eta)n+o(n)+\eta n/3-N}$. There are $O(n)$ moves, so choose one row avoiding all such events.

At every cut through this row exactly one factor has at least $2^{\lceil\sqrt N\rceil}$ points. At least one does by the joint bound and at most one does by the extractor. Initially the large factor is on the right, finally on the left. At a right-to-left change the old left projection and new right projection each have fewer than $2^{\lceil\sqrt N\rceil}$ possibilities. The moved group contains $o(n)$ raw coordinates, including on the first move by (2). The joint fiber therefore has size at most $2^{2\lceil\sqrt N\rceil+o(n)}$, a contradiction. This proves Theorem 1.

### 1.6 Adversarial checks and limits of this proof

* **Image and merger tests.** A small image of the transcript on the whole cube indeed suffices to find a large fiber. It need not occur locally. The chain of pair XORs on a path of $a+1$ variables has all $2^a$ outputs and all fibers have size two. A cyclic degree-two graph can similarly have only one bit of loss. Multiple coincident private paths are instead pooled in §1.2, even at different kinds of gates. Replacing a binary gate by its unary restriction costs no name for the fixed pin. An oracle path with several active inputs requires the constant background and the actual function. Treating an arbitrary oracle as a canalizing gate is unsound, already for parity.
* **Three heads.** The 20 distinct triples on six heads have excess 14 but no positive excess on five or fewer edges. Even injective assignments of one representative per edge exist on every five. There are asymptotic versions. Choose $n$ independent uniform triples of distinct heads on $\lfloor\alpha n\rfloor$ vertices for constant $0<\alpha<1$. For $3\le t\le\lfloor\alpha n\rfloor$ the probability of any $t$ edges in at most $t$ heads is at most $\binom nt\binom{\lfloor\alpha n\rfloor}t(t/\lfloor\alpha n\rfloor)^{3t}\le (O_\alpha(t/n))^t$. Summing through sufficiently small constant times $n$ gives $o(1)$ by first splitting at $\sqrt n$. Thus positive global excess alone cannot support a local hyperedge charge. These are incidence examples. There is no claim they compute the target. In the actual mixed probes three packs can read all the inputs in different orders, including a pack receiving earlier answers. The proof charges their equations even if they are nonlinear.
* **Hierarchical peeling.** An ordered list with two banks of $m$ named signals joined by a permutation has $m!$ possible matchings. Splitting the list into batches while keeping the same names globally leaves log cost $\Omega(m\log m)$. Even a common OR can erase all those matching distinctions semantically. The separation argument only guesses *values* of crossing signals, using identities in the proof without paying to enumerate them. It never guesses all the lists.
* **A dual price certificate.** In the relaxation with $y_j$ units of $j$-piece signals ($j\ge2$, in units of $n$), put $u=\delta-\beta\ge0$ in the limit. The rows are $\sum (j-1)y_j\le2+u$ and $\sum y_j\le1+u$. Giving each row multiplier $x(1-x)$ dominates every straddling coefficient, by the cyclic transitions proof. The distribution $y_3=1,y_2=u$ attains the dual value $(3+2u)x(1-x)$ exactly. This is the linear-programming certificate for this relaxation. A stronger result needs information beyond these two rows or a different use of the public signals.
* **Saturation of the scalar bound.** In a relaxation take all triples of $l$ equal pieces with uniform weight of total one, and boundary weight $\delta/l$ per piece to a group placed first. At any cut with $i$ pieces left of the separation after that group, the exact crossing weight is $3i(l-i)/(l(l-1))+\delta(1-i/l)$. Every order approaches the same maximum $(3+\delta)^2/12$. At $\delta=1/2$ this is $49/48$. With no boundary and rank-two weight $\delta$ spread uniformly over pairs in addition to the triples, the limit is $(3+2\delta)/4$. This certifies the loss of the weighted relaxation, including its optimization over order. It gives no matching mixed oracle construction, and does not rule out exploiting the origins of the pieces or another decomposition.
* **Small caps and depth.** With arity at most two one can replace every oracle occurrence by its binary truth code at no increase. The ordinary $4n-8d$ bound for dimension-$d$ affine dispersers is available in the repository's [full binary proof](../../../../b2-4n-floor-full/PROOF.md). Applying it on the reserved region at $d=\lceil\sqrt N\rceil$ gives $4n-o(n)$ there, since a $d$-flat is itself a translate of a sum of two $d$-spaces. For a separate superlinear example with a cap on arity and depth, a depth-$h$ output can see at most $\max(2,r)^h$ raw variables by induction. If this is below $n$, essentiality excludes every size. More substantively, with bounded internal fan-out $F\ge2$ and depth $h$, the restriction argument of 23C §6.3 gives a direct $2^{O(n)}$ exclusion even at superlinear price if the **total oracle pin cost** is $O(n)$ and $s F^h\log^2 n=O(n^2)$. Indeed the $\lceil\log(Kn)\rceil$ least frequent raws have $O(s\log n/n)$ outgoing occurrences, and only $O(s F^h\log n/n)=O(n/\log n)$ reachable wires. After restriction replace other signals by constants and discard unreachable gates. Names cost $O(n)$ in total, and binary gate counts among remaining gates are bounded by reachable wires. For sufficiently large constant $K$ enumerate the $2^{O(n)}$ tables on that cube and take a gap, separately on disjoint cubes for every free set. This includes, for example, $s=n^{5/4}$ with $F^h\le\sqrt n$. It does not imply an unrestricted superlinear price.

## 2. How far a clock can actually be compressed

### 2.1 One oracle and simultaneous clocks

**Theorem 2.** There is a single $A$ with the following two representations simultaneously for all positive integer clocks $k$, eventually for each machine.

1. One ordered projection of length $j=(k+2)n-\log n-\log\log n+O(\log\log\log n)$, paying that total price.
2. Queries of length $r=(k+1)n$, with $O_k(n/\log n)$ nonadaptive gates, $O_k(n^2/\log n)$ total pins and at most $n+O_k(n/\log n)$ binary gates. More generally $r=(k+1+\epsilon)n$ rounded up allows any fixed integer number $q$ of calls with $q\epsilon\ge1$, including equality.

One can include the normalized oracle-circuit SAT queries of 23C §6.1. Fixed positive rational clocks and positive rational slacks can be included as well, rounding lengths up. No use of a variable polynomial-time verifier exponent at a fixed normalized clock is intended.

**Schedule.** A task is a clocked machine, its constant multiplier and a layout choice. Process stages $t=\lceil(k+1)n\rceil$ in increasing order. For each task at most one $n$ occurs per stage. Activate a growing initial list with sum of multipliers (at least one each) bounded by $\max(1,\log\log t)$ at large stages. Include fixed parameters in the list charges so that active $k,1/k,q$ (when fixed) are at most this bound. These changes only delay activation. For each active task compute every row with its cutoff, committing direct answers as needed. For the normalized SAT oracle, if any completion allows a witness, choose one and freeze its evaluated cells. Otherwise no persists. These decisions survive later stages. The cost per witness in cells of length at least $t$ is bounded by written query length divided by $t$.

Through stage $t$ all computation commitments of length at least $t$ therefore number at most
\[
                    O(2^t(\log\log t)/t).                      \tag{6}
\]
This uses the geometric sum over earlier stages and counts each long cell at its original writing cost. Prior storage uses only $2^{t-\omega(\log t)}$ cells in total. For instance active $k\ge1/\log\log t$ gives $n\le t/(1+1/\log\log t)$ and even polynomial overhead per stage is harmless. Seal **only through length $t-1$** at the end of stage $t$, keeping every individual commitment above it. Every length is eventually sealed. Sealing through the largest storage length of a completed task would jeopardize other clocks. Several machines or layouts at a stage can be stored sequentially.

**Coordinate cubes.** At $j=n+t-\lfloor\log t\rfloor-\lfloor\log\log t\rfloor+2\lceil\log\log\log t\rceil+O(1)$ use the 25C covering estimate. A hitting set of all $n$-dimensional coordinate cubes in $j$ coordinates projects fully on each $j-n$ columns. Partition by the first $j-n-2$ columns. In each part all pairs of remaining columns must exhibit all four patterns, so its $n+2$ columns must be distinct. At least $2^{j-n-2}\lceil\log(n+2)\rceil$ points are required. This dominates (6) since $\log n\sim\log t$ uniformly here. Also $j\ge t$ eventually. Store the forced word on a free cube, with the coordinate order hardwired. This proves part 1, including the clocks two and three with prices below $4n$ and $5n$.

**Several queries.** At length $r\ge t$ let $p$ be the fraction committed. Pick $q$ random distinct prefixes of length $r-n$ and independent uniform $n$-bit translations $a_i$. On row $x$ read suffixes $x+a_i$ over $\mathbb F_2$. For a given $x$ the chance of hitting only committed cells is at most $(2p)^q$. Indeed after any previous choices the remaining prefixes hold at most the original total committed mass and still number at least half the initial count. At $r=t$ take $q=\lceil4n/\log t\rceil$. Then $2p\le t^{-1/2}$ eventually. For $r=\lceil(k+1+\epsilon)n\rceil$ one has $2p=O(2^{-\epsilon n}(\log\log t)/t)$. In either case $2^n(2p)^q<1$. Prefixes are plentiful by the schedule. Thus every row has a free address for some layout. All addresses across rows and columns are distinct. Fill remaining bits on a row so the XOR of the answers has the forced value. Generate the $n$ negations once, select literals by wiring and add $q-1$ XOR gates. The random translations matter since a single committed suffix across all prefixes defeats the analogous fixed-suffix argument.

### 2.2 What the failure of storage proves

For each $k$, literal unpermuted prefix-only storage has the sharp leading threshold $k+2$ under this normalization. In the lower direction at $C<k+2$ take a slightly larger $C'<k+2$. Distribute the fewer than $2^{(C'-1)n+1}$ possible prefixes across all $2^{n-l}$ blocks of $2^l$ inputs by index modulo block count, $l=\lceil\log((C'+2)n)\rceil$. On each block sort the restrictions of the assigned candidates and take a gap. There are at most $1+2^{(C'-2)n+l+1}$ candidates per block. Their indices are generable directly from the high input bits, so the block computation with polynomial overhead fits the clock. Every candidate fails. Prices below essential arity are trivial. This is the 23C §6.2 argument.

More generally if arbitrary commitments of order $2^{(k+1)n}/\sqrt n$ must allow storage of every word, the sharp leading figures are $k+2$ for total mixed price and $k+1$ for maximum arity with polynomial gates. For the latter, below $k+1$ freeze every accessible slice to zero. There are $2^{\mathrm{poly}(n)}$ netlists at any fixed polynomial budget, too few for all words. At equality the several-query proof applies with $p=O(1/\sqrt n)$. For total price use [24C §1.2](../seam_24c_universal_mixed_5n_oracle_and_nonlinear_cut_lists/SEAM_REPORT.md). At $s=\lfloor Cn\rfloor$ freeze through $\lfloor s/2\rfloor$, leaving at most one unfrozen call per circuit. Write $J_0=O_C(n\log n)$ for a description bound at least $n$. Each circuit has at most $2^n$ distinct remaining addresses independent of completions. For those with more than $2^n-2J_0$ addresses, freeze randomly with probability $32J_0/2^n$. The probability of fewer than $2J_0$ hits is at most $2^{2J_0}\exp(-8J_0)$ by the moment of $2^{-\#\mathrm{hits}}$. Union bound and Markov give a choice costing $O(2^{s/2}+J_0 2^{s-n})$ cells leaving every circuit at most $2^{2^n-2J_0}$ words. This fits below the stipulated commitments when $C<k+2$. At equality an untouched literal prefix suffices.

The unrestricted lower bound in §1 uses the actual oracle to construct a failing word. The absent words for arbitrary commitments here have no such time guarantee. Correlation between forced answers and commitments is precisely the gap in trying to turn the storage obstruction itself into a mixed lower bound at $k+2$.


## 3. The clock required by the SAT argument

Use ordinary explicitly encoded circuits with a self-delimiting header and optional zero padding. Invalid descriptions are rejected. As in 26C the small-input problem has at most $b_T=\lceil\log T\rceil\lceil\log\log T\rceil$ inputs at bit length $T\ge4$. All lower-bound instances below are valid, including their padding. A deterministic solver is clocked, with arbitrary behavior allowed on lengths where it is incorrect.

### 3.1 Fixed total price

**Theorem 3.** Let $C\ge3$, $d\ge1$. For one $A$ suppose every direct clock-$K$ language has mixed price $Cn+o(n)$ eventually, with
\[
                        K>\max(C,d^2(C-1)).                     \tag{7}
\]
Then the small-input ordinary problem has no deterministic time $O(T^d)$ solver. More precisely each proposed solver errs on a valid input in every sufficiently late interval $[t,t^{d+\epsilon}]$ for every fixed $\epsilon>0$. For $d=1$ the interval exponent can therefore approach one. The same time exclusion applies to ordinary unrestricted CircuitSAT, since every constructed instance meets the cap.

There are two expenses. The local rejection of wide gates is paid once at exponent $C$. The two SAT levels operate on a smaller alphabet of descriptions and need exponential rates arbitrarily close to $C-1$ and $d(C-1)$ for their instance lengths.

**Wide gates.** Choose rational $C'>C$ sufficiently close, and $a>C'-1$ so that $C'<K$ and $d^2 a<K$. Rounding the price to $C'n$ covers the language-dependent lower order term. Include the changing edges and the menu of §1.1 at ceiling $C'n$ on our table. Its construction takes $2^{C'n+o(n)}$ time. The purely local part through (2) applies at every fixed ceiling, even above four. In particular if an oracle gate has arity $j>an$, include it in $H$ as it already exceeds $\sqrt n$. In $V$ all surviving occurrences enter other gates, so
\[
                  W\le 2(C'n-j)<2(C'-a)n.
\]
This contradicts $W\ge2n-o(n)$ with fixed slack. Thus one only needs the slices up to $\lfloor an\rfloor$ for the **nested** test. If a maximum arity bound $Rn$ is given independently, one can skip the menu and use just changing edges, taking the sufficient threshold $d^2\max(R,C-1)$ instead whenever it improves (7).

**Short descriptions.** Allocate a further disjoint cube on $l=\lceil\log(n\lceil\log n\rceil^2)\rceil$ coordinates, so $2^l$ dominates every fixed multiple of $n\log n$. Traverse a pruned ordered netlist from its output by depth-first discovery. Each gate except the output consumes one discovery pin. All $n$ raw inputs occur, consuming another $n$ discoveries. Encode their first occurrences by a constant value on the cube or one of the $l$ free names, at $O(n\log(l+2))$ bits. Preserve their distinct IDs for references even if their values coincide. Of the remaining pins at most $C'n-n+1$ need explicit references, by the same count as for $W_0$. Encode topological validity by checking the decoded DAG, and store arities in unary, flags, constants and truth codes in $O_{C'}(n)$ bits. Hence a fixed computable padded description length
\[
                    h\le(C'-1)n\log n+O_{C'}(n\log\log n)       \tag{8}
\]
suffices. A fixed array of counts with ceilings in this estimate will do, or simply take $h=\lceil a' n\lceil\log n\rceil\rceil$ for a rational $C'-1<a'<a$. Invalid codes give the zero word. The only necessary acceptance conditions are syntactic, including arity and price. Every candidate under consideration has a code. The machine need not test whether a decoded circuit really depends on all original variables.

**What (8) saves and costs.** The leading term is sharp for describing all restrictions of pruned circuits with essential raw inputs, even binary ones, before imposing the further tests. Here are details. For any fixed $0<\rho<C-1$, set $m=\lfloor\rho n\log n\rfloor$. Realize arbitrary labels on the first $m$ rows of this cube, using $m/(\log n-O(\log\log n))+o(n)$ binary gates. Use $B=2^{\lceil4\log\log n\rceil}$ low positions per high address. Form low and high minterms by prefix trees at $O(B+2^l/B+l)$ gates. In groups of $w=\lfloor\log n-8\log\log n\rfloor$ low minterms form every subset XOR at cost $O(B2^w)$ by a simple recurrence. For each of $\lceil m/B\rceil$ active high addresses combine one mask per group, AND with the high minterm and XOR the resulting terms. Rounding and row costs fit the stated error. Add parity of all outside variables, adjusted for the given setting, at cost $n+O(l)$. To ensure essentiality of the free bits on arbitrary words, use one of the outside variables as a control to select between the lookup and parity of the free variables with a constant offset, followed by outside parity. One can choose the offset to keep the control essential while preserving its designated branch, since at most one offset cancels its parity change on every row. This gives $2^m$ distinct restrictions. This counting example does not show that a SAT proof must retain all these witnesses after applying other tests.

**A quasilinear unrolling.** A fixed multitape machine running $u$ steps on at most $u$ input bits has a Boolean circuit of size and construction time $u\,\mathrm{polylog}(u+2)$, including ordinary pointer encoding. Round the running time up to a power of two and make halting absorbing. For each tape pass a window of radius $u$ around the starting head, returning all updated windows, state and signed head displacements. Run the first half recursively on central subwindows. For the second half center its windows at the displaced heads, which are at distance at most $u/2$ from the original centers. Both windows fit. Extract and write back the updated subwindows by shifts with binary-controlled powers of two and masks in $O(u\log u)$ gates per level for a call of length $u$. Use a constant transition at one step. The recurrence is $2S(u/2)+O(u\log(u+2))$. Generating the regular arrays sequentially with offset arithmetic and recursively computed sizes takes only polylogarithmic extra factors on tapes. The circuit can accept symbolic input bits. No table of all instantaneous configurations is generated.

**Two SAT lengths.** Read all actual slices through $\lfloor an\rfloor$ by direct queries. The inner ordinary instance on $h$ variables tests whether a proposed $(h+1)$-bit word occurs on the first $h+1$ rows of the extra cube. A Boolean interpreter of size and generation time $2^{an}\mathrm{poly}(n)$ suffices. Decode in polynomial time, then for every possible slot and arity and each requested row use a hardwired lookup by the address with a multiplexer tree. The syntactic checking and choosing earlier wires take polynomial time with no large table. The extra symbolic word only affects the output comparisons. With $a<B_1<K/d^2$ rational, pad to $T_1=2^{\lceil B_1n\rceil}$. By (8), $h+1\le b_{T_1}$ eventually.

Given a prefix, the outer instance guesses $h+1$ bits extending it and accepts if the assumed solver **rejects** the corresponding inner instance. Wire the variable bits into the inner encoding, and unroll the solver by the preceding paragraph. This uses size and construction time $T_1^d\,\mathrm{polylog}(T_1)$ for fixed integral $d$, with arbitrarily small exponent slack available more generally. Pad to $T_2=2^{\lceil B_2 n\rceil}$ with $dB_1<B_2<K/d$. The input cap holds again. All padding and solver time cutoffs can be fixed before any answers are obtained. For real exponents round upward within the strict slack.

Try a zero extension at each step by running the solver on the outer instance, and take one if it reports no. Correctness on the two lengths suffices to find a missing word by $2^h<2^{h+1}$. Put it on the requested rows, using zeros elsewhere on that cube. The machine is defined even on errors. Its direct running time fits $2^{Kn}$, since there are only polynomially many prefix tests. Infinitely many $n$ with correctness on both lengths contradict eventual containment for this one language. For the interval claim choose the constants so $B_2/B_1<d+\epsilon$, and use the first $T_1\ge t$. Consecutive first lengths have bounded ratio. For every fixed $\epsilon$ the languages and thresholds can depend on that choice.

Thus (7) is an infimum of sufficient rates in these estimates. In particular the thresholds for $d=1,2,3$ are $C,4(C-1),9(C-1)$ respectively, with **strict** inequalities. For integer clocks the first covered integer is floor plus one. The two nested deterministic exponents multiply. Padding to $2^{Bn}$ covers only $(B+o(1))n\log n$ guessed bits. The sharp description count explains the term $C-1$ in this method. Neither that count nor the cost of compiling a solver proves an optimal complexity-theoretic $K_0$, or a converse at equality.

### 3.2 Separating arity from the number of gates

**Theorem 4.** Suppose a single clock $K$ over $A$ is eventually simulable with maximum arity $Rn$ and $2^{o(n)}$ gates per language (binary and oracle together). If $K>d^2R$, ordinary unrestricted CircuitSAT is outside deterministic time $O(T^d)$, with the preceding dense-scale conclusion. In particular a single such arity cap for all of direct $\mathrm E^A$ implies $\mathrm P\ne\mathrm{NP}$. A linear total pin budget with arbitrary polynomial binary size suffices. Allowing polynomially many calls of that maximum arity is more general.

Here is a quantitative version that also accounts for the number of search calls. For a fixed $0\le\nu<1$ it suffices to have at most $2^{\nu n+o(n)}$ gates, maximum arity $Rn$, and
\[
               K>d^2\max\{R+2\nu,3\nu\}+\nu .                  \tag{9}
\]
Choose rational $v>\nu$, $R'>R$ within the strict margin, $v<1$. Use the upper cutoff $G=\lceil2^{vn}\rceil$, covering all the language-specific bounds eventually. Direct padded records have $h=O(G(n+1)^2)$ bits with one pointer per pin. Eventually $h+1<2^n$. The interpreter on the first $h+1$ rows has size and generation time
\[
             \mathrm{poly}(n)\, G^2(G+2^{R'n}).
\]
Indeed use $G$ topological slots, pad each to $O(n)$ pins, select each wire by scanning $O(G+n)$ possibilities, and at each slot use all arity lookups. The $O(Gn^2)$ rows cost only another factor $O(Gn^2)$. Construction can scan the slice file once per lookup and use regular arrays for wire selection. There is no need to compute an unspecified language-dependent majorant.

Take rational rates $B_1>\max(R'+2v,3v)$ and $B_2>d B_1$ with $v+d B_2<K$. The two SAT lengths and search of §3.1 apply without the small-input cap. There are now $2^{vn+o(n)}$ prefix tests, paid by the last summand of (9). For the interval claim take $B_2/B_1$ arbitrarily close to $d$ from above. Taking $\nu=0$ proves the stated theorem.

**A larger price variant.** Even a price bound $(1-\epsilon)2^n/n$ at maximum arity $Rn$ works for unrestricted SAT if
\[
                      K>d^2\max(R+2,3)+1.                       \tag{10}
\]
In the all-clocks version one may allow a different fixed positive $\epsilon$ per language. In particular a common arity coefficient and eventual price $o(2^n/n)$ suffice for $\mathrm P\ne\mathrm{NP}$. Fix $h=2^n-1$ and ask for the entire missing word. Discovery from a pruned output now names raw inputs directly, with at most $s+1$ nondiscovery pins through price $s$. There are $s-g+1$ such pins at actual price $s$ with $g$ oracle gates, since only gate discoveries are subtracted. Each costs at most $n+O(1)$ bits at this scale. The remaining syntax uses $O(s+n)$ bits, including unary arity headers. Thus every such price eventually fits the same $h$, regardless of fixed slack. Direct outputs have short special codes.

For explicit resource bounds put $G=2^n$. Decode a depth-first string in $\mathrm{poly}(n)G^2$ tape time by scanning a list of at most $G$ records for each operation. Give a gate an ID at discovery and its evaluation number at completion. Back references must be to finished gates. Use an ordered stack to close children, check arities and record the resulting topological wires. Pad to $G$ slots and default to zero on failures. The algorithm can accept all valid short strings fitting these limits and need not know $\epsilon$. Unroll this decoding once by the window construction. Then use the same interpreter cost bound as above, now with $G$ rows. Padding and search work with $v=1$ by (10). The first-order price here is close to ordinary binary lookup universality. To check the scale, split the $2^n$ positions into $B=2^{\lceil4\log n\rceil}$ low positions per high address, take groups of $n-\lceil8\log n\rceil$ low minterms, and use exactly the subset-XOR construction of §3.1. High and low minterm banks, row rounding and mask generation cost $O(2^n/n^4)+\mathrm{poly}(n)$ beyond the main $2^n/(n-\lceil8\log n\rceil)$ term. Thus a fixed multiplicative allowance above one on this scale would admit every word even without the oracle.

The small-input qualification is material. Even the first $n^2$ rows can carry arbitrary words via polynomially many gates by one minterm per one. Thus an interpreter covering this full class on those rows needs at least $n^2$ description bits. On just $O(n\log n)$ rows there need not even be a hole. Reading all short slices pays for the lookup but cannot by itself fit the guesses under $b_T$. For a fixed total pin cap the polynomial-size class is included in the arity-only claim, without an assertion that arbitrary individual gate sizes are uniformly known. For all clocks and a language-dependent polynomial degree, a fixed small positive $v$ covers all the polynomial degrees.

### 3.3 Quantifiers, growth and advice

Let $C(k)$ be the eventual leading price allowed at each integer clock, with one common oracle and an optional $o(n)$ term per language. The single-clock contradiction can use **any** one $k$ satisfying (7) at $C=C(k)$, with constants inflated slightly if necessary. Coefficients below $2\sqrt3$ are already impossible for sufficiently large clocks with $k>\max(3,C(k))$ and fixed slack to the endpoint, by the targeted Theorem 1. In applying (7) one may always inflate to at least three.

* If $\liminf_{k\to\infty} C(k)/k=0$, the small-input problem is outside P. For every fixed exponent there is an appropriate clock. The same conclusion for unrestricted SAT holds with an arity function of liminf ratio zero, even at the price of (10), as $(k-1)/\max(R(k)+2,3)$ is then unbounded. Neither implication needs a computable rate of convergence or an effective oracle construction. For each exponent one witnesses the strict inequalities with finitely many rational constants.
* For $C(k)\le\alpha k+o(k)$ the large-$k$ test excludes exponents with $d^2\alpha<1$. At the slope boundary an additive term matters. For $d>1$ the actual sufficient test eventually reduces to $C(k)<1+k/d^2$ together with $C(k)<k$. For $d=1$ it is $C(k)<k$. For the arity-only theorem use $R(k)<k/d^2$. If the liminf ratio is positive the rates covered by these tests are bounded, absent a vacuous impossible hypothesis at some small clock. A conclusion for every polynomial exponent is then missing.
* In the all-exponent conclusions logarithmic advice can also be removed. For a purported polynomial algorithm with logarithmic advice, pad restricted instances of a single original input to the same polynomial length. Try every candidate advice, use the algorithm to descend through restrictions seeking a witness, and verify the witness directly. Correct advice at that length succeeds on every satisfiable input, and no advice creates a false witness. The enlarged length accommodates the original input count. This yields an ordinary polynomial algorithm, a contradiction. This argument does not preserve a fixed exponent $d$.

There is no proven nonimplication from arbitrary computable growth to $\mathrm P\ne\mathrm{NP}$. Theorem 2 gives an unconditionally true hypothesis at $k+2$ and at arity $k+1$ with polynomial gates. Proving the corresponding general implication there would itself prove the ordinary separation. Conversely disproving it there would imply equality. What fails provably is the clock inequality and, for the stated storage models, the stronger robust extension property below their thresholds.


## 4. Head-to-head comparison

Here the clock is in the exponent of the direct language and $d$ is the time exponent for the **ordinary** SAT problem. All thresholds in the right column are strict. An additive $o(n)$ allowance can be absorbed into a strict leading margin.

| Regime | Unconditional result | Sufficient hypothesis for ordinary time exclusion |
|---|---|---|
| Total mixed price $Cn$ | Every $A$ fails for $C<2\sqrt3$ in the union of clocks. At $3\le C<2\sqrt3$ a clock $K>C$ suffices for failure. | One $A$ containing one clock $K>\max(C,d^2(C-1))$ for $C\ge3$ gives small-input SAT exclusion. |
| Same with $o(n)$ arity | Every $A$ fails for $C<7/2$ in the union. | The independent cap version uses $K>d^2(C-1)$ for $C\ge3$. |
| Arbitrary $2^{o(n)}$ gates and arity $Rn$ | One $A$ attains $R=k+1$ with just $O_k(n/\log n)$ calls and $O(n)$ binary gates at each $k$. | One clock $K>d^2R$ suffices for unrestricted SAT exclusion. |
| Price $(1-\epsilon)2^n/n$ at arity $Rn$ | At $(1+\epsilon)2^n/n$ even binary circuits cover every word eventually. | One clock $K>d^2\max(R+2,3)+1$ suffices for unrestricted SAT exclusion. |
| Clock-dependent coefficients | One $A$ attains price coefficient $k+2$ and arity coefficient $k+1$ simultaneously. | Liminf ratio zero suffices in the respective regimes for exclusion from P and hence $\mathrm P\ne\mathrm{NP}$. Even different oracles for the witnessing clocks work for this last inference. |

At the total-price construction $C=k+2$ the infimum in (7) minus the attained clock is
\[
           \max(2,(d^2-1)k+d^2).
\]
At the arity construction $R=k+1$ the corresponding difference is $(d^2-1)k+d^2$. These are gaps between proofs. Crossing requires going strictly beyond the stated differences at the same coefficient.

| Attained $k$ | Price coefficient | Arity coefficient in the other layout | Price clock threshold for $d=1,2,3$ | Arity clock threshold for $d=1,2,3$ |
|---|---|---|---|---|
| 1 | 3 | 2 | 3, 8, 18 | 2, 8, 18 |
| 2 | 4 | 3 | 4, 12, 27 | 3, 12, 27 |
| 3 | 5 | 4 | 5, 16, 36 | 4, 16, 36 |

For example the $<3n$ construction at exponent one does not provide the exponent greater than three for the direct coefficient-three exclusion. The full lower bound leaves $3.5$, $4$, and unbounded coefficients open. The $4n-o(n)$ binary specialization uses an additional theorem. Sharpness of the separator relaxation or of arbitrary-table storage cannot settle the unrestricted oracle question. The remaining leading-rate issue is whether a common oracle can support a sequence of clocks with a vanishing ratio of accessible arity to clock and subexponential gates, or analogous total price. No such construction or general impossibility is obtained here.

## 5. Reproduction

From the worktree root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_27c_mixed_oracle_pincer_past_3n_and_weakened_pneqnp/probe_seam27c.py)
~~~

The standalone probe uses the standard library, seed 2703, exact integer and rational comparisons, and checks the stated resource settings. The finite tests use small parameters in place of the asymptotic cutoffs. They test the mechanisms and keep the theorem dependencies separate.

| Probe | Observed results |
|---|---|
| Graph and charge | 1,715 nonempty multigraphs on three labeled vertices through seven edges. 1,696 lifts with prior endpoints. The complete triple family first has positive excess with six edges. At 4,096 edges and 2,048 heads the expansion union bound through 63 selected edges is below $10^{-5}$. |
| Mixed circuits | 215 pruned DAGs including wide packs, fan-out-three sources, repetitions and shared oracle slices. 3,293 exact interventions, 2,258 nonsingleton fibers, 358 tests with active merging inside absorbed forests, 58 with internal transmissions. The three conventions were 971 unabsorbed, 1,186 absorbed and 1,136 with only high fan-out signals exempted. |
| Ordering | 3,645 separator checks, 3,788 fibers varying on both sides, 159 cases where disrupted sources outnumbered tree cuts. All projected product identities and movement bounds held. The rank probabilities passed 1,271 rational tests. The full scalar test passes $3.4641$, fails $3.4642$, and exceeds one by $1/48$ at $3.5$. |
| Labeling | Conditional expectation split 221 cells with the five-bit table `0x26296`, first row in the low bit. A six-bit quadratic toy split all 62,720 tested disjoint five-by-five products on three coordinates per side. This tests the product interface alone. |
| Clock and coding | 1,120 recursive window comparisons, 256 two-level holes, 215 discovery counts, 4,096 packet lookups, 60 padding and time checks. A separate 215 DAGs survived discovery and re-decoding, 156 with back references, plus 49 rate and large-price checks. Additional stress tests cover the selector for essentiality, exact transition inequalities and gaps. |
| Storage | 29,120 translated two-bank repairs, including all 256 four-cell patterns meeting every literal prefix. Minimum hitting size five for the 24 coordinate squares. Six adaptive stage replays including a decrease in storage length, 150 literal diagonals and exactly 15 surviving words among the tested projections under five fixed zeros. |

The finite routines do not implement the published extractor or search over asymptotic machines. The comparison with ordinary SAT remains conditional throughout.
