# Seam 24C · Mixed oracle prices, nonlinear lifetimes and total descriptions

Starting revision b83ebaee33c72235da140740cfe4d1316bff9f96. The frozen reference [23C](../seam_23c_escaping_ordered_covers_and_5n_oracles/SEAM_REPORT.md) is at **11fe92c0def809cda636c21a4d54aecabaedcc9e** in its own checkout. The relative link is a source locator at that commit. Also used [22B](../seam_22b_explicit_short_list_enp_charged_screening/SEAM_REPORT.md) §§1,4–6 and [22A](../seam_22a_dual_fourier_past_1p185_and_paired_3n/SEAM_REPORT.md) §§1.4,2,5. The [probe](probe_seam24c.py) checks finite instances. No priority claim.

* **ESCALATE** the mixed lower bound. For every fixed $D>0$ and every Boolean $A$, some $\mathrm E^A$ language beats $2n+D n/\log n$ at every sufficiently large length. A three-variable obstruction permits at most one first merger. A restriction to the last inputs to branch charges the remaining wiring to the excess over $2n$.
* **KILL** arbitrary-table storage after arbitrary sparse commitments below the normalized $2+c$ threshold, even with mixed wiring. **MUTATE** unrestricted all-clocks $5n$. I get a stronger shared-advice consequence of collapse and neither a contradiction at five nor an oracle achieving any universal constant.
* **KILL** the proposed free relay under the actual cone rule. **ESCALATE** a charged zero-crossing simulation with explicit overhead, a sharp asymptotic universality cost, a zero-crossing obstruction to read-once covers and an index-free singleton at a smaller nonlinear budget. **MUTATE** the bare cut at the two original prices. Neither the overhead nor the read-once barrier decides that singleton.
* **KILL** unrestricted unbounded-fan-in gate count already at depth three with literals. **ESCALATE** a deterministic Hamming-distance construction for polynomial approximations, allowing unlimited affine depth and also a restricted number of wide gates. This separates gate count, wire count and binary depth.
* **ESCALATE** an encoding-independent $\Omega(b)$ product and rank obstruction for some exact prefix, even with relative count slack in a specified model, and a legal-pointer obstruction for every nonempty zero prefix under folding. **KILL** a universal lower bound for a prescribed first bit or for zero prefixes under arbitrary total encodings. Counts, including hardness under reductions, depend on the fibers.

All logs are binary. Limits concern integer lengths tending to infinity. Oracle and ordinary descriptions below are finite binary strings. The oracles themselves need not be computable.

## 1. Mixed circuits at full width

At length $n$, $W^A(s)$ permits arbitrary two-input truth functions at price one and gates $A_j$ of price $j\ge1$, reading the $j$-bit slice of one Boolean oracle. Each returns one bit. Constants, fan-out and repetitions are allowed. The total price is at most $s$, with no additional cap. Nonuniform circuits may depend on all of $A$. Put $\mathcal E_A=\mathrm E^{\mathrm{NP}^A}$, with the union over all exponential clocks. This includes direct $\mathrm E^A$ computations. Containment at $Cn$ means one coefficient for all languages, with the threshold length allowed to vary.

### 1.1 The last branches

**Theorem.** Given any fixed $D>0$ there is one deterministic exponential-time oracle machine such that for every $A$, at every sufficiently large $n$ its table has mixed price strictly greater than
\[
                         2n+D n/\log n.                         \tag{1}
\]
One may replace $D$ by a larger integer for the proof. The clock depends on $D$. This statement does not give a single language beating all the second terms.

Here are the restrictions required of the table. A subcube for $S$ means one outside assignment with every member of $S$ free. Put $k=\lceil\log(Kn)\rceil$ for a sufficiently large fixed integer $K$ chosen below.

1. For each ordered triple of distinct inputs $x,y,z$ include a subcube giving the function $(1-z)x+zy$. In particular all inputs are essential.
2. For each $k$-set include a subcube missing a menu of restricted mixed circuits specified below. Allow a separate outside setting for this test.

Use disjoint subcubes. There are $2^{O(\log^2 n)}$ points altogether. Each prior point forbids one outside setting for the next subcube. There are at least $2^{n-k}$ settings, so greedy allocation works. A polynomial number of scans per point or even quadratic work in the total point count fits the clock.

Suppose a circuit of price $s_0$ within (1) computes the table. Prune to gates reaching its output, which must be internal. If $g$ is the number of oracle gates, let $r$ count the sum of $f-1$ at each input and nonoutput gate of fan-out $f$, plus the number of pins fed directly by constants. Fan-out counts occurrences. Subtract $n+\#\mathrm{gates}-1$ from the total fan-in to get
\[
                         r=s_0-g-n+1.                           \tag{2}
\]
In particular $s_0\le3n$ eventually.

Follow each input along its unique wire until it branches, meets another such path, or reaches the output. More precisely, a branching input stops immediately. Send marks on unique wires. At a gate receiving exactly one mark continue it only at fan-out one. At a gate receiving at least two marks stop all of them before considering fan-out. Call this a merger. Only continuing marks propagate. All stopped single marks at branching vertices, including raw inputs, have **distinct** stopping vertices.

**At most one merger.** Order the vertices topologically, raw inputs first. If there were two mergers, choose $x,y$ entering the earlier and $z$ entering the later. All paths from each of $x,y$ go through the earlier merger. No path from $z$ reaches it, since $z$ has only a single path up to its later merger. After all other inputs are fixed the output factors as $H(B(x,y),z)$ for one bit $B$. As $(x,y)$ varies this gives at most two pairs of values at $z=0,1$. The required triple has four. This argument allows branching and reconvergence above the earlier merger and arbitrary oracle functions.

A merger with at least $k$ marks is excluded by including the following first part of the menu. Keep $k$ of its variables. The inputs they supply at the merger are unary maps of their respective variables, the other inputs are constants and the postprocessing is unary. For large $n$ such a merger must be an oracle gate. Include all these tables for arities through $3n$. At most
\[
                       4(3n+1)2^{3n}(1+12nk)^{k+1}
\]
possibilities suffice by naming pins, variables and maps. Thus there are $L\ge n-k$ single marks stopped at branching vertices, allowing also one stopped singly at the output.

Take the **last $k$** of these $L$ vertices in topological order and free their input variables. Let $R$ be the excess fan-out on all branching vertices from the first of those $k$ onward, including that vertex. Then
\[
                R\le r-(L-k)\le Dn/\log n+2k+1.                 \tag{3}
\]
Before their respective stops these variables have unique paths. Any side input on a path before the earliest selected stop is constant under the restriction, since none of these variables has yet branched or merged. A later selected path may acquire side signals from earlier selected branches. **Keep those interactions.** The following compression counts them.

For the specific outside assignment, discard all vertices unreachable from the free variables, supplying constants for their pins into the rest. Use structural reachability, even if some remaining gate happens to be constant. In this graph every reachable nonoutput vertex still has all its outgoing wires. Every reachable branching vertex occurs at or after the earliest selected stop. With $l_v$ the number of reachable predecessor occurrences of a reachable gate $v$, the edge count gives
\[
                    \sum_v(l_v-1)\le k-1+R.                     \tag{4}
\]
Indeed all $k$ free sources and all but the output among the reachable gates supply one outgoing wire plus the excess. Each $l_v\ge1$. There are at most $k-1+R$ gates with $l_v\ge2$, with at most $2(k-1+R)$ reachable pins into them in total. Contract all one-reachable-pin chains to unary maps. A chain may branch, in which case label each eventual pin with its composed unary map from the last retained gate or source. Keep a final unary map too. This construction counts all influences, including any from an earlier selected branch into another selected path.

For clarity a second menu can use $H=\lceil Dn/\lfloor\log n\rfloor\rceil+3k+2$ retained gates and $2H$ named pins as upper bounds. Use a topological list, unary arities, binary truth codes or oracle flags, and a constant or named flag and a constant bit at each pin. The total arity is at most $6n$. Each named pin also gets two unary bits and a pointer of $\lceil\log(k+H+2)\rceil$ bits. Include one output pointer and unary map. Including a unary list length gives the following sufficient budget for all large $n$.
\[
          30n+8H+(2H+1)(2+\lceil\log(k+H+2)\rceil).              \tag{5}
\]
For example use at most three bits per pin besides the arity coding and named payload, and at most seven bits per gate for header and arity terminator. Reject bad pointers, types and totals. Formula (5) is at most $(40+4D)n$ eventually for every fixed $K$. This uses the number of **named pins** and only the total arity bound to pay for side constants.

Choose $K=50+5D$ with integer $D$. The sum of the two menu sizes is below $2^{2^k}$. Enumerate both on the given oracle, sort the $2^k$-bit tables and take the first gap. Outside the allocated cubes use zero. The number of cubes, table lengths, evaluation, sorting and allocation all fit $2^{O_D(n)}$ time. This completes the construction and the contradiction. In particular exact $2n$ is excluded. The logarithm in (3) matters. At $5n$ the excess may pay for linearly many named pins with logarithmic pointers.

**Sharp scale for one local test.** For each fixed $K$, any prescribed restriction on one such $k$-set can itself occur in an all-essential circuit of price $2n+O_K(n/\log n)$ with no mergers and those inputs last to branch. Use (9) below on the free inputs to realize the prescribed table, since $2^k=O_K(n)$ and $k\sim\log n$. In parallel make parity of all $n$ inputs, first copying each by $x_i\land x_i$ and then XORing, at price $2n-1$. Use a three-gate multiplexer controlled by one outside variable to return the prescribed table on its pinned value and parity otherwise. The control is essential because a second outside bit varies freely on the parity side and is ignored on the other side. All other inputs are essential on the parity side. All raw fan-outs are at least two and the raw inputs can be ordered as stipulated. This does **not** realize all the tests at once. It shows why a menu for just one last-branch restriction, even with essential arity, cannot give a fixed improvement of the leading two this way.

### 1.2 A limit on forcing that is robust to internal wiring

Consider the following **extension property**, stronger than realizing the outputs of the particular forced computations. After arbitrary commitments of at most $R_n$ individual Boolean cells, can every target $n$-table be realized by some completion and some price-$s$ mixed circuit? All the circuits and the completion may depend on the target. Even a different completion for each target is allowed.

**Obstruction.** For every $s=\lfloor Cn\rfloor$, $C\ge1$ fixed, there are commitments of at most
\[
         2^{\lfloor s/2\rfloor+1}+O_C(n\log n\,2^{s-n})          \tag{6}
\]
cells for which a table is absent from the union over all completions. Moreover one can arrange that a $1-o(1)$ fraction of tables are absent.

Freeze all lengths through $\lfloor s/2\rfloor$ to zero. At most one remaining oracle call is possible in each circuit. On each row its address is determined independently of all remaining cells. The output is a unary function of the answer on that row. This remains true with unrestricted precomputation, internal fan-out and postprocessing. A circuit with no such call has no free addresses. Let $U=2^n$ and let $J=O_C(n\log n)$ be an integer upper bound on the log of the number of circuit descriptions, increased to at least $n$. Such a bound follows from at most $s$ gates, $2s$ pins and topological pointers. For each circuit let $S$ be its set of distinct remaining addresses, $|S|\le U$.

Freeze each as yet free cell through length $s$ independently to zero with probability $p=32J/U<1$ eventually. If $|S|\le U-2J$ the number of free addresses is already small enough. Otherwise the expected hit count $\mu$ is at least $16J$. For a count $X$, $\Pr[X<2J]\le 2^{2J}\mathbb E2^{-X}\le 2^{2J}e^{-\mu/2}$. A union bound over $2^J$ circuits gives probability $o(1)$ of any failure. With probability at least $1/2$ the number of new commitments is at most twice its expectation, at most $2p2^{s+1}$. Fix a successful choice. Each circuit can produce at most $2^{U-2J}$ tables under all completions, hence the union occupies at most fraction $2^{-J}$. This proves (6).

**Matching leading endpoint for this property.** Fix $c>0$, $R_n=\lfloor 2^{(1+c)n}/\sqrt n\rfloor$. For every $1\le C<2+c$, (6) is $o(R_n)$, since $C/2<1+c$ and $C-1<1+c$. For $C\ge2+c$ there are eventually more than $R_n$ literal prefixes of length $s-n$ at slice $s$. One is untouched, so it stores the requested table. For $C<1$ even essential arity fails eventually by (2). Thus the robust leading transition is exact. The same proof allows a fixed positive multiplicative change of $R_n$.

To relate this precisely to 23C §6.1, use deterministic time $O(2^{cn})$ with explicit erased tapes for queries to satisfiability of circuits with $A$ gates, each arity paid in writing. At stage $n$ force all rows for a growing initial machine segment of summed clock constants at most $\sqrt n$. If a yes witness is possible choose it and freeze the evaluated cells, otherwise no persists. Freeze direct answers too. This inductively preserves all prior computations. Through this stage the cells of length at least $s$ frozen by computations number at most $\sqrt n\sum_{i\le n}2^{(1+c)i}/s=O_C(R_n)$ with the constant also allowed to depend on $c$. Earlier completely sealed slices are shorter, since $s$ strictly increases in the positive regime. At $C\ge 2+c$ choose distinct fresh prefixes for these machines, write their forced tables and seal all lengths through $s$. Start sufficiently late. This proves mixed sufficiency including $5n$ at $c=3$. A single oracle for all clocks works at any strictly increasing storage length $s(n)$ with $s(n)/n\to\infty$, by scheduling at most $n$ machines of exponents at most $\sqrt{s(n)/n}$, or using the running tail infimum of that ratio to make the schedule nondecreasing. The through-stage bill is then $2^{o(s(n))}$, absorbing constants into exponents.

For fixed $C$ a high-clock computation can read every accessible cell. More strongly (6) rules out a universal arbitrary-table repair of the sparse-commitment argument below its endpoint. **The absent table in (6) has no stated fast constructor.** The commitments and forced targets in an actual construction may be correlated. This is why (6) is not a mixed lower bound at $5n$.

### 1.3 What recursion actually buys

Assume for this subsection $\mathcal E_A\subseteq W^A(Cn)$ for one $A$ and one fixed positive integer $C$ (increase a real coefficient if necessary). The ordinary consequence in 23C §6.5 is **oracle-free**. Here is a refinement that saves on the number of independent descriptions, also when all languages are considered together.

**Shared interpreter theorem.** Under this assumption there is a fixed deterministic oracle interpreter $I^A(i,x,h_n)$ and **one** sequence of advice strings, common to all machine indices $i$, such that

* each fixed clocked $\mathcal E_A$ machine is simulated correctly on every sufficiently large length,
* $|h_n|=o(n\log n)$ and every oracle query in the simulation has length $o(n)$,
* the interpreter runs in $n^{O(\log n)}$ time. For any fixed $\epsilon>0$ the two little-oh bounds may instead be replaced by $\epsilon n\log n,\epsilon n$ and the time by a polynomial depending on $\epsilon$.

Here time is for valid advice and fixed indices, and one may enforce a common quasi-polynomial cutoff. For **every** shared simulation with this cutoff, $|h_n|/n\to\infty$. The upper and lower bounds leave a gap.

First, for a fixed $\mathcal E_A$ procedure on $(z,x)$ with $|x|=m$, $|z|\le Dm$, time $2^{O(m)}$, every $x$-slice has price $\le Cm$ simultaneously for all large $m$. Otherwise enumerate $z$, form each entire table and ask $\mathrm{NP}^A$ for a circuit agreeing on it. On the expanded input all rows can be checked in polynomial time. Output the addressed bit of the first failing table, or zero if none. This one language contradicts the assumption at infinitely many lengths. On success find the first circuit by bitwise prefix extension with the same kind of query. Use fixed-length padded descriptions of $O_C(m\log(m+2))$ bits. This is the first-failure argument. Queries to different polynomial verifiers can be combined in one satisfiability oracle by recording their polynomial computation, with Boolean oracle calls as gates.

Here is the **one-child** recursion. Given one language $T\in\mathcal E_A$ at width $v=(C+1)m+r$, $0\le r\le C$, use the last $m$ bits for the above slices. Make a single child $T'$ with common width
\[
       u=Cm+\lceil 5\log(m+2)\rceil+c_C
\]
strictly increasing in $m$, with $c_C$ large enough. In one tag store the bits of the first slice description indexed by $r$, the $Cm+r$ prefix and a bit index. Use zero on failure. In the other tag store $A(y)$ for $|y|\le Cm$, using the injective code $0^{Cm-|y|}1y$. Pad unused positions canonically and use zero elsewhere. All small exceptional widths may use a fixed convention. Both computations fit $2^{O(u)}$ with the allowed queries. In particular $T'$ is fixed, independent of the input length.

For all large $v$ a fixed polynomial-time procedure with access to **one** table $T'_u$ computes $T_v$. Retrieve the description and look up the answer to each of its oracle calls using the second tag. The procedure is independent of the identity of $T$, including at deeper levels. At each step $u/v\to C/(C+1)$. Fix $\alpha$ strictly between that ratio and one. For fixed $j$ the bottom width is at most $\alpha^j v$ eventually and tends to infinity. All the finitely many thresholds apply. Supply **just one** mixed description for the bottom language by the original assumption. The total advice cost apart from parameters is $O_C(\alpha^j v\log(v+2))$, the maximum arity at most $C\alpha^j v$ and the evaluation time at most $v^{O_C(j+1)}$. Copies of the bottom circuit all use the same description. This argument would lose its advice bound if different independent circuits were sent at every call.

For each fixed $q$ take $T$ to be the tagged union of the first $q$ machines of a fixed enumeration with explicit clocks, padding the tag to $\lceil\log(q+1)\rceil$ bits. This is one language, with $v=n+\lceil\log(q+1)\rceil$. The interpreter needs only $q,j,C$ and the bottom description. For the little-oh version take $q=j$ growing arbitrarily slowly. More explicitly for each $j$ choose a strictly increasing threshold beyond which the construction for that $j$ works and the width estimates hold, increasing it to at least $2^j$. Take the largest eligible $j$ at $n$. These thresholds need not be computable. For the polynomial version fix $j$ sufficiently large, then increase $q$ by the same threshold argument with $q\le\log n$. This proves both versions. Unrolling and substituting direct truth-table lookups of total size $2^{o(n)}$ for all accessible oracle slices gives ordinary circuits of size $2^{o(n)}$, even for $A$ itself. To see the time overhead explicitly, a clocked machine can be simulated by recording successive configurations of polynomial size in the clock, selecting the appropriate lookup by length and address at each query. Polynomial blowup preserves this exponent.

Conversely fix $I$ with the cutoff and any positive integer $B$. For each $i\le n$ enumerate all strings of length at most $Bn$ and compute the $n$-tables of the clocked interpreter with index $i$. A missing table exists by counting. Choose the first gap in the **joint** list of all these tables. This is one $\mathrm E^A$ machine taking $2^{O_B(n)}$ time. Its fixed index eventually occurs and must be simulated, so the common advice must then exceed $Bn$. This works for every fixed $B$, with possibly different indices. This lower bound concerns the length of common advice, even though the clock used to diagonalize may vary with $B$.

**Why the direct diagonalizations stop.** Enumerating even $2^{\sqrt n}$-gate ordinary netlists by their pointers has exponent of order $\sqrt n\,2^{\sqrt n}$, well beyond $O(n)$. The quasi-polynomial interpreter narrows that enumeration to $2^{o(n\log n)}$ possibilities at the actual advice length, still outside the $2^{O(n)}$ guarantee by the lower bound above. Checking one table's membership by a single existential question is legitimate. Choosing an absent completion of a prefix by asking for a table such that **every** netlist fails introduces another quantifier. For example, with an existential-then-universal oracle on expanded inputs one could find a missing table by exactly this prefix search, already for arbitrary $A$ at price $Cn$. First failure also cannot enumerate arbitrary advice of length $\Theta(n)$ in time exponential in $m=n/\log n$. None of these observations is a lower bound on all possible search algorithms. As a conditional test, if stretch-one circuit range avoidance has a polynomial-time NP-oracle solver, then no such $A$ exists. Read all slices through $Cn$, form the ordinary evaluator on $O(n\log n)$ description bits with lookups and one copy per row, and truncate to one more output than input bits. The construction, solver and extension by zeros fit $\mathcal E_A$. The missing table contradicts containment. No such solver is assumed. For background on the higher-quantifier diagonal and the relation to range avoidance see [Korten–Pitassi, introduction](https://eccc.weizmann.ac.il/report/2024/076/download/#page=2). The small-arity comparison in 23C §6.6 invokes [Tomar, Theorem 8.1](https://arxiv.org/pdf/2612.00720#page=127) with its network hypotheses. The unrestricted proof of (1) invokes neither those hypotheses nor an avoidance algorithm.

**Disposition.** The exact coefficient two is now on the negative side even for direct Boolean-query time. The robust extension test and the recursive conclusion leave general mixed $C>2$, in particular five, unresolved here.

## 2. Nonlinear lifetimes at short-table width

For the rest of the report take $s=5N$ or $\lceil N^{11/10}\rceil$ and
\[
 a=\lceil\log(s+N+2)\rceil,\quad b=(2s+1)a+4s,\quad
 d=\lceil\log(2b)\rceil,\quad M=2^d,\quad Q=2^{\lfloor\log N\rfloor},\quad P=M/Q .
\]
There are $d$ address bits, not $N$. Write $B_N$ for the $M$-bit truth tables computed with at most $s$ charged binary gates, constants and arbitrary fan-out. All sixteen truth codes cost one, **including XOR**. The $b$-bit syntax uses two $a$-bit pointers and a four-bit truth code per slot and an output pointer. Invalid codes can mean zero. Thus $|B_N|\le2^b\le2^{M/2}$. Eventually $4as<M<4b$, $M\le16sd$, $a/d\to1$, $P=o(N)$ and $N=o(M)$. A deterministic singleton must print one missing table within $2^{O(N)}$ time. A list can spend the same total time on many entries provided some entry misses. The constructions below work eventually.

Use blocks of $Q$ rows in lexicographic order or a family of at most $2^{O(N)}$ orders enumerable within the clock. In one order keep specialized cones as in 22B §4 and 23C §4. From the output recurse to **both** sources at every retained gate. One may stop at any original wire constant throughout the block, substituting its actual value. The lifetime of a retained gate extends from first through last block retaining that ID, including gaps. A nonlinear gate is one with an $xy$ term in its binary algebraic normal form (ANF). In the bare class only nonlinear lifetimes count against $w$ across each consecutive cut. There is no feature index. Unless stated otherwise $w=\lfloor CN/a\rfloor$ for fixed $C>0$, or zero.

### 2.1 What an XOR relay does

For a fixed circuit and order the minimum crossing count at **all** cuts simultaneously is obtained by stopping at every constant wire. Induct on the traversal from the output. Every nonconstant wire reached by this rule is reached and retained by any allowed traversal, apart from raw sources. Thus a gate is retained exactly when there is a path from it to the output all of whose wires, including the endpoints, are nonconstant on that block. This characterization is about the original values. It allows cancellations making an intermediate wire constant.

In particular if a nonlinear value is used via an XOR chain over two blocks with all these wires varying and retained, its **own** interval crosses. Inserting $g\oplus0$ never hides $g$. Where a combination becomes constant the traversal may stop, but only its single constant survives at that stop. Replacing all such stops by constants leaves an ordinary affine-product circuit on that block with exactly the retained nonlinear gates as a product upper bound. Products may use arbitrary affine combinations of earlier retained values. For example $g=xy$, $h=g\oplus z$ on each block with $x,y,z$ free and $h$ the output forces $g$ across every cut. A rule counting only the type of the last wire spanning a scheduled gate partition would be different. With that rule an identity XOR per nonlinear gate can supply all later uses, at one extra charged gate per copy site if shared there. This does not prove a same-price simulation under either rule.

**A working relay with a cost.** For lexicographic blocks let $t$ of $S$ gates be nonlinear. Leave any $w'\le t$ of them shared. There is an equivalent circuit with nonlinear crossing at most $w'$ and price at most
\[
                S+(3P-2)(t-w')+2P+d.                            \tag{7}
\]
Make the $P$ selector minterms on the high bits by prefix trees. They and their ancestors are constant on whole blocks. In topological order replace each remaining nonlinear operation by $P$ copies with the same two sources, AND each with its own selector and XOR all masked outputs. This costs $3P-1$ in place of one. All unselected masks are constant zero, so a copy and its mask need be retained on at most their own block, regardless of later sharing. The XOR combiners and all the old affine wiring can be used globally. In particular for $t=o(N/a)$ the extra price at $w'=0$ is $o(s)$. This is an actual simulation with slack. When the number of replicated gates is comparable to $s$, (7) is not a price-$s$ bound.

If "unbounded XOR" also means **free** XOR, every table is realizable even at $w=0$ and nonlinear price $o(s)$. On each block make high and low minterms of the $\log Q$ free bits split nearly equally. For each high row AND its minterm with an arbitrary free XOR of low minterms. XOR the results, mask by the selector and XOR across blocks. Total nonlinear price $O(P\sqrt Q+P+d)=o(s)$. This explicitly resolves the alternate price convention.

### 2.2 Sharp price for covering the entire cube

With charged XOR and fixed $d,Q$ as above, vary the circuit budget temporarily. The minimum budget sufficient for **all** $M$-bit tables with zero nonlinear crossings in lexicographic order is
\[
                            (1+o(1))M/d.                         \tag{8}
\]
For a general lookup on $v$ bits with $k\ge1$ outputs, split the $2^v$ positions into $A_0$ high rows and $B_0$ low columns, powers of two. Put $J=\lceil B_0/L\rceil$. Make all high and low minterms by prefix trees. In each packet of at most $L$ low minterms make all subset XORs by separate balanced trees. For each output and high row XOR one chosen value per packet, AND with the high minterm and XOR over rows. Sufficient total and nonlinear bills are
\[
 G=2(A_0+B_0)+v+JL2^L+kA_0(J+1),\qquad
 G_\times=2(A_0+B_0)+kA_0.                                      \tag{9}
\]
The per-output last step uses at most $A_0(J-1)+A_0+(A_0-1)$ gates. Negations are affine.

For (8) take $v=d,k=1$, $B_0=2^{\lceil4\log d\rceil}$, $L=d-\lceil 8\log d\rceil$. Then $JL2^L=O(M/d^4)$ and $A_0(J+1)=(1+o(1))M/d$. Crucially, make high minterms starting with the block selector bits. Every prefix gate through the selector is constant on each block. Every longer minterm and every final row AND is zero outside one block. Only low minterm gates need replication by (7), costing $O(PB_0+P+d)=o(M/d)$. All packet XORs remain shared. This proves the upper bound.

For the lower bound prune to the output and visit both sources of every reachable gate in a depth-first traversal, naming gates in discovery order. Encode whether each source occurrence discovers a new gate, descending immediately if it does. Of $2t$ occurrences for $t\ge1$ gates exactly $t-1$ discover a new gate. Each of the remaining $t+1$ names one of at most $t+d+2$ objects. With truth codes, flags and length, the description costs at most $(t+1)\lceil\log(t+d+2)\rceil+O(t+\log(d+2))$ bits. Direct outputs fit separately. Thus for every fixed $\eta>0$ costs through $(1-\eta)M/d$ fail to cover by counting, even without a cut. The same estimate at $s$ gives at most $2^{(1+o(1))sd}$ tables where $sd/M\le1/4+o(1)$. In particular no subspace of dimension $M-O(N)$ fits. The count does not produce a short uniform list.

### 2.3 Zero crossings still defeat the ordered argument

Here is a self-contained transfer of the uniform projections idea of 23C §§2–3. **Even at zero nonlinear crossings**, there is a binary linear space of tables within either original charge, of dimension at most $M/2048$, uniform on every set of at most $\theta M$ coordinates for one absolute $\theta>0$. Its dimension is consequently also $\Omega(M)$.

Put $\gamma=2^{-12},\delta=2^{-20}$, $h=2^{48+\lceil 2\log d\rceil}$, $v=d-\log h$, $R=2^v$, $k=\gamma h$. Take $h$ shifts $t_i$ on $\mathbb F_2^v$ with nontrivial character averages in absolute value at most $\delta/2$. For independent uniform shifts the failure probability is at most $2R\exp(-h\delta^2/8)=o(1)$, by applying $\cosh u\le e^{u^2/2}$ to each sign sum and minimizing the exponential-moment bound. Take a $k\times h$ binary matrix $H$ with no nonempty column dependence of size at most $\delta h$. The expected number of these for independent fair entries is at most $2^{-k}(e/\delta)^{\delta h}=o(1)$, using $\sum_{j\le\delta h}\binom hj\le \delta^{-\delta h}(1+\delta)^h$. Both searches including tests cost $2^{\mathrm{poly}(d)}$.

On the $M$ edges $(u,i)$ joining left $u$ to right $u+t_i$ emit
\[
                   H_i^T(z_u+z'_{u+t_i})
\]
with independent uniform $k$-bit vertex labels. Any row dependency in this linear map has density $e_0>0$ and touches vertex fractions $p,q\le e_0/\delta$ by local distance. The edge fraction between the touched sets is at most $pq+(\delta/2)\sqrt{pq}$, by subtracting indicator means, diagonalizing the average of shifts on the character basis and applying Cauchy–Schwarz. Hence $e_0\le (e_0/\delta)^2+e_0/2$ and $e_0\ge\delta^2/2$. Full projection rank through $\theta M$ with $\theta=\delta^2/4$ proves uniformity by equal fibers. Dimension is at most $2Rk$.

For the two label lookups use (9) with nearly equal halves of the $v$ bits and $L=\lfloor v/4\rfloor$. Computing the shifts and columns by minterms of $i$, combining addresses and labels and taking the inner product adds only $\mathrm{poly}(d)$ gates. Thus total cost is at most $(8\gamma+o(1))M/d$, and the nonlinear count is $O(\sqrt M\,\mathrm{poly}(d))=o(N/a)$ at both prices. Apply (7) to all products. There is room since $M\le16sd$ eventually. All words now have zero nonlinear crossings even for the same fixed lexicographic blocks. This also shows why allowing unconstrained identities between affine wires is consequential despite §2.1.

For completeness, suppose $H_0$ nondeterministic graphs cover these words by paths assigning each coordinate exactly once. Allow adaptive orders but require every accepting splice through a common state to be legal. Suppose each graph has at most $2^{M-\Delta}$ words and at most $2^W$ vertices at each boundary of pieces of $\theta M$ bits (bit boundaries or compatible blocks). At a vertex the assigned set is fixed by any accepting suffix. For a sequence of boundary states all piece assignment sets have their Cartesian product accepted by splicing. With $T=1/\theta$ some adjacent pair therefore permits at most $2^{\theta M-\Delta/T}$ assignments. For a uniform space word the event of matching any one such pair has probability at most $2^{-\Delta/T}$. Union over at most $H_0 T2^{2W}$ pairs gives
\[
                      \Delta\le T(2W+\log(H_0T)).                \tag{10}
\]
Thus $W+\log H_0=O(N)$ precludes $\omega(N)$ saving in this model already at $w=0$. Repeated queries with a consistency check invalidate the splicing argument.

### 2.4 An index-free positive result and its limit

Let $t_j$ count retained nonlinear gates in block $j$. Every admissible circuit satisfies
\[
                     \sum_j t_j\le t+w(P-1),                     \tag{11}
\]
where $t$ counts its distinct nonlinear gates. Charge one first occurrence and at most one more per crossed cut. The following algorithm needs no description of any affine wiring and works even with free affine operations.

**Theorem.** Fix any enumerable family of at most $2^{O(N)}$ block orders as above. One deterministic $2^{O(N)}$ singleton avoids every table admitting specialized cones in an allowed order with
\[
                       \sum_j t_j\le P\sqrt Q/8.                 \tag{12}
\]
Actual charge and affine fan-out are unrestricted. More generally the constant $1/8$ can be any fixed rational below one.

Choose rational constants $0<c<\beta<1$ where $c$ bounds the normalized sum. At most $(c/\beta)P$ blocks have $t_j>\lfloor\beta\sqrt Q\rfloor$. On other blocks use $m=\lfloor\beta\sqrt Q\rfloor$ products padded with zeros. A gate $a+bx+cy+xy$ takes one product with the rest affine. Expand all affine wires up to each product's operands and the output. With $d$ raw variables, constants and earlier products, the mask length is
\[
                 B_m=2\sum_{i=0}^{m-1}(d+1+i)+d+1+m
                     =m^2+2m(d+1)+d+1 .
\]
In particular $B_m/Q\to\beta^2$. Enumerate all masks per block. For exceptional blocks use the full cube. Sum over orders and exception sets the product of local prefix counts on the specified rows in each block. Multiplicity counts masks separately. Local counts take $2^{O(Q)}\mathrm{poly}(M)$ time. A free block contributes two to the power of its number of unspecified positions. Initial mass has log at most
\[
        O(N)+P+M-(1-c/\beta)P(Q-B_m)<M .
\]
At each bit in original order the two child masses sum to the parent. Choose a smaller child. At length $M$ the integer mass is below one. This proves the theorem. It also covers unstructured local affine masks with a large total description, and any additional class whose prefix counts can be added while keeping total mass below $2^M$.

For example at $w=0$, (11) gives this result for $t\le cP\sqrt Q$. But $s/(P\sqrt Q)=\Theta(\sqrt Q/d)$ diverges, as does $w/\sqrt Q$ at fixed positive $C$. Even all tables separately have blockwise product counts $O(\sqrt Q)$ by the free-XOR construction. The actual affine charge remains essential. No assertion here that (11) at the requested bare parameters implies (12), that all $B_N$ fit the bare class at identical cost, or that a $2^{O(N)}$-time singleton against that full class has been found.

## 3. Polynomial approximation and the meaning of depth

### 3.1 Unbounded fan-in gate count fails at depth three

Allow unbounded AND, OR and parity with input literals, charging one per gate. On $d$ bits **every table** has a depth-three AND/OR circuit with at most $2^{\lfloor d/2\rfloor}+2^{\lceil d/2\rceil}+1$ gates. For every low assignment make its blocking clause, false only there. For each high row make the conjunction of its high literals and the clauses for its zero entries. OR these rows. Input negations, if charged, add at most $d$ gates and one level. This is $o(s)$ at both prices. Even a size bound $N^{11/10}$ for tables at the linear scale includes everything. The number of incoming wires in the middle layer can be of order $M$. This construction does not have binary charge $s$ in general. With binary fan-in, the proposed $D=o(\log N/\log\log N)$ already satisfies $2^D\log(d+2)=o(N)$, so unroll all trees and enumerate their truth codes and leaf labels. The whole family of descriptions has $O(N)$ bits per member, and sorting finds a gap.

There is another issue even if all wires are charged. At the matching scale a depth-four circuit with at most $s$ wires can realize **every** function of the first $v=d-10$ bits for large $N$. Use (9) with $B_0=2^{\lceil4\log v\rceil}$, $L=v-\lceil8\log v\rceil$, $k=1$. Rearrange (9) by grouping equal choices. At level one make high and low minterms. At level two, for each low packet and each subset of it, make **both** the XOR of that subset of low minterms and the XOR of the high minterms of rows choosing exactly this subset in that packet. At level three AND each pair. At level four XOR all results. Empty sums may be omitted together with their pairs. On any input only its actual packet and high row can contribute. In a fixed packet the high rows partition by choice, so all high-side XORs together use at most $A_0J$ pins over all packets. Minterms use at most $A_0v+B_0\log B_0$ pins, low-side XORs at most $JL2^L$ and the last two layers at most $3J2^L$. The sum of these upper bounds is $(1+o(1))2^v/v<s$ since $M\le16sd$ eventually. With negation gates add another level and $O(d)$ wires. At **binary** charge the same function family fits by (9), with depth $O(d)$ using balanced XORs.

Consequently a universal approximation by degree $r\le v/2-2\sqrt v$ polynomials over $\mathbb F_2$ with at most $1/16$ relative error is impossible even for this last wire-charged constant-depth class. On $v$ bits the dimension $\sum_{j\le r}\binom vj$ is at most $2^v/16$ by the variance $v/4$ of a fair binomial and Chebyshev. A radius-$m/16$ ball in $m=2^v$ bits has size $\le(16e)^{m/16}<2^{m/2}$ by the binomial bound, so some table has no such approximant. Ignored inputs do not help, by averaging over their settings. This also rules out a distribution of such polynomials with error at most $1/16$ at every point.

### 3.2 A positive, genuinely repeated-use construction

Let $q=\log Q$, $r$ be the greatest nonnegative integer with $r\le q/2$ and $(q-2r)^2\ge16q$ for large $N$, and $e=\lfloor Q/16\rfloor$. Allow an enumerable $2^{O(N)}$ family of partitions of the $M$ positions into $Q$-point affine $q$-flats with given affine coordinates, including lexicographic blocks. The following avoids all words having, for some partition, degree-$r$ block approximants agreeing within $e$ errors on **at least half** the blocks. Different blocks can use unrelated polynomials.

In one block the multilinear coefficient count is $R=\sum_{j=0}^r\binom qj\le Q/16$. Indeed monomials form a basis by the triangular subset evaluation matrix, and the binomial estimate above applies. A prefix count with multiplicities can be computed in two ways.

* Enumerate error masks of weight at most $e$. Subtract a mask on the prescribed positions and solve the resulting affine equations on the coefficients. Count $2^{R-\mathrm{rank}}$ when consistent, zero otherwise.
* Enumerate the coefficients. If $u$ discrepancies are already forced on the prescribed rows and $h$ rows are free, add $\sum_{j=0}^{e-u}\binom hj$, with the empty sum zero.

These count the same pairs, including repeated representations. Multiply over blocks, taking the full cube on exceptions, and sum over exception sets of size at most $P/2$ and the allowed partitions. Initial log mass is at most
\[
               O(N)+P+M/2+(M/2)(1/16+1/2)<M .
\]
Integer counts have polynomial bit length. Recomputing for each successive bit and taking the smaller child gives a singleton in $2^{O(N)}$. No guessed error pattern for the entire word is needed. Each individual affine system may use arbitrary linear combinations of rows and the same bits may be inspected many times.

A global degree-$r$ polynomial with error at most $M/32$ suffices for coverage. Affine substitution does not increase degree and fewer than half the blocks can have more than $Q/16$ errors. A pointwise probabilistic approximation with error at most $1/32$ suffices by averaging. Here are explicit circuit hypotheses implying it.

* Allow arbitrary affine wiring at arbitrary depth. Arrange nonlinear gates in levels with no within-level nonlinear dependencies. If the maximum AND/OR fan-in at level $i$ is $b_i$, exact degree is at most $\prod_i b_i$. This covers binary nonlinear depth at most $\lfloor\log r\rfloor$ even when XOR depth is unlimited.
* At any selected levels with $m_i$ gates replace large ORs of a vector $z$ by $1+\prod_{j=1}^{t_i}(1+L_j(z))$, with independent random binary linear masks. This always gets zero right. On any fixed nonzero vector the failure probability is $2^{-t_i}$. Use complements for AND. Exact small gates can still be used. With fresh masks, a union bound on the first wrong gate gives pointwise error at most $\sum_i m_i2^{-t_i}$ over randomized levels. The degree multiplier at those levels is at most $\min(b_i,t_i)$, and at other levels $b_i$. Thus error sum at most $1/32$ and product of multipliers at most $r$ give the claimed construction. For instance one wide nonlinear level with up to $2^{\lfloor q/3\rfloor}$ gates and arbitrary affine preprocessing and readout qualifies eventually, taking $t=\lfloor q/3\rfloor+5$.

This goes past the tree argument in allowed affine depth and fan-in. It is not a better unrestricted binary depth threshold. Already one level with $s$ wide gates makes the displayed union-bound choice $t\ge\log(32s)>r$. The preceding wire-count example also shows a real approximation obstruction, beyond that choice of proof. General matching-scale wire-bounded constant depth is left open here. The impossibility at ordinary unbounded-fan-in **gate** count is absolute.

## 4. Total evaluators, comparators and counts

Let $U:\mathbb F_2^{b'}\to B_N$ be total and onto, with no rejected strings. Write $f_p(u)=[U(u)_{[|p|]}=p]$ and $C(p)=\sum_u f_p(u)$. The order is fixed. Use $b'=b$ except when discussing general encodings. For complexity statements assume polynomial-time uniform evaluation with polynomially bounded description length and unary $N$. Exact count is in $\#\mathrm P$ by guessing the string. Membership means positive count. The maps constructed below decode to actual valid netlists, allowing multiple names and unused records.

In the counting model of 22A, $\mathrm{MC}$ counts binary products with affine operations free. Raw rank $u_0$ is the rank of the raw homogeneous parts in both operands of all products of a triangular circuit. With $t$ products, degree is at most $t+1$. Eliminate product variables in reverse order, reducing squares first. Substituting an affine-times-affine expression for one variable raises any squarefree monomial length by at most one. Also degree is at most $\max(1,u_0)$, since all product values depend on only $u_0$ independent raw forms, and a final affine summand adds at most degree one. Thus large degree obstructs both branches of the specific 22A §1.4 bound
\[
                   \min\{u_0,(2287t-766u_0)/2000\}.             \tag{13}
\]
Indeed $u_0\le2t$ makes the second exponent at least $755t/2000$. This tests a running-time guarantee. It supplies no counting-time lower bound.

### 4.1 A fiber obstruction independent of the syntax

**Joint evaluation.** For any $b'$, even arbitrarily large, outputting the whole vector $U$ needs at least $M-\log|B_N|$ products. Indeed write the readout as an affine function of the input plus $Gz$ for the vector $z$ of product values. In the quotient by the column space of $G$ the image is an affine space. It contains zero and every projected unit vector because the original image contains zero and all minterms. Thus the quotient image is the whole quotient, of size $2^{M-\mathrm{rank}(G)}$, and $\mathrm{rank}(G)\le t$. This argument alone would allow the hardness to be spread over many output bits. The next bound applies to a single bit testing a prefix.

**Theorem.** Let $K_l$ be the number of distinct length-$l$ prefixes in the image of any such $U$. For each $0<\eta<1$, at least $(1-\eta)K_l$ occupied prefixes have
\[
                       C(p)\le 2^{b'}/(\eta K_l).
\]
For each of those prefixes, any Boolean predicate on a uniform finite binary cube (even with a different number of variables) whose density is positive and at most $F C(p)/2^{b'}$ has degree at least
\[
                          \log K_l+\log\eta-\log F.              \tag{14}
\]
In particular the predicate can be the exact comparator, or a new one with multiplicative density accuracy. At least one occupied prefix has the same bound with $\eta=1$ by taking a minimum.

The count assertion is averaging. A nonzero degree-$e$ Boolean polynomial has density at least $2^{-e}$. Take any top monomial, fix all other variables arbitrarily and its coefficient remains one. Each resulting $e$-cube has odd weight by summing the ANF. This proves (14). More generally $t$ arbitrary affine-product equations with hidden variables and a nonempty projected solution set give density at least $2^{-2t}$ **in the affine projection of the background affine system**. For each equation $Z=AB$ fix $A$ to its value $a$ at one common solution and impose $Z=aB$. This leaves an affine subspace of codimension at most $2t$ in the background space, hence also after projection by rank-nullity. For a full background projection this gives the same order of obstruction for exact existential predicates. An arbitrary count normalization or signed decomposition need not have this property.

In this problem one can take $K_l=2^l$ all the way through $l=\Omega(b)$. For example take $l=M/64$ at sufficiently large lengths, prescribe those entries arbitrarily by making a lookup on $d-6$ low bits and repeating it. Apply (9) with the small low part of §2.2. Its bill is $(1+o(1))M/(64(d-6))<s$. At every shorter prefix truncate a prescription. Hence at $l=M/64$ a majority of the single-output prefix comparators require $\Omega(b)$ products and raw rank for **every** total encoding, regardless of padding. The same holds for predicates with upper multiplicative slack $F=2^{0.49q_i}$ whenever $q_i\le l$, since the positive density condition is mandatory under two-sided multiplicative accuracy. At a full table we also have $K_M=|B_N|\ge 2^{M/64}$.

An arbitrary walk can visit exceptional prefixes. A number representing an approximate probability need not be computed as the probability of **any** small predicate. Equations (13)–(14) do not preclude factored counts, a sum of weighted instances, preprocessing to remove trivial variables or a different prefix selection rule. For comparison, choosing a minimum among estimates in $[C(pz),F_i C(pz)]$ over $q_i$-bit children multiplies mass by at most $2^{-q_i}F_i$. Starting at $2^{b'}$, $b'+\sum_i\log F_i<M$ forces the final integer to vanish. At $b'=b$, $F_i=2^{0.49 q_i}$ suffices. The clock also requires affordable choices, for example enumerating $q_i=O(N)$ with $2^{O(N)}$ work per estimate.

**The price on an actual shrinking walk.** Suppose every step enumerates the children of length increment $q_i\le D_0N$ for a fixed constant $D_0$ and chooses a minimum of estimates in $[C(pz),2^{0.49q_i}C(pz)]$. Stop the argument at the first boundary $l\ge M/128$. Eventually $l\le M/64$ since $N=o(M)$. Every prefix there is occupied. The multiplicative recurrence gives
\[
                  0<C(p)/2^{b'}\le 2^{-0.51l}.
\]
Thus even an estimate for the **chosen** child at this boundary, if computed as $2^{b'}$ times the uniform acceptance probability of a Boolean predicate, requires degree at least $0.51l-0.49D_0N=\Omega(b)$. This holds for every encoding and every tie rule. It uses no suppression of zeros and no assumption about where a rare fiber lies. The proof also works for any walk with that cumulative shrinkage and positive estimates of that accuracy at the boundary. Conditional sampling within the parent, multiplying by a separately known small normalization, or only implementing an argmin can evade the premise. A separately normalized conditional probability may have just $O(q_i)$ bits in its negative log.

### 4.2 All codes valid, all zero prefixes hard as predicates

Use the original $b$ bits and IDs $0,1$ for constants, then $d$ raw inputs and then $s$ topological gate slots. Interpret each $a$-bit pointer modulo its number of available sources, including for the output. Every string now describes a legal circuit. Every original legal pointer is represented directly. The following restriction works under **any** folding or extension agreeing on the legal strings.

Choose a power of two $B=2^u$ with $B\asymp s/\log s$ and $B>d+2$. Reserve the first $2B$ slots. Set all gates with IDs in $[B,2B)$ to constant one except for ID $2B-1$ which is constant zero, and all other reserved gates to constants. In each remaining slot let one pointer run over that bank by fixing the high bits and freeing $u$ low bits. Independently in each slot the selected value is $1+\prod_{j=1}^u x_{ij}$. AND these values along a chain, starting at constant one. Output the last gate. All records and all choices are legal. The table is constant across **addresses**. For every $1\le l\le M$ the zero-prefix test on this restriction is
\[
              1+\prod_{i=1}^{s-2B}\left(1+\prod_{j=1}^u x_{ij}\right).
\]
It has degree exactly $(s-2B)u=(1-o(1))s\log s$ by disjointness. Complementing covers every all-one prefix as well. Thus there is a direct $\Omega(b)$ obstruction at the first bit and on the entire zero path with no validity product. Even the free pointer values are ordinary binary addresses to actual, earlier gates. The restricted count itself factors immediately.

More generally, if some table extending a nonempty $p$ costs $g$ and $s-g\ge\epsilon s$ for fixed $\epsilon>0$, insert its relabeled circuit after the reserved bank, use $s-g-2B-1$ chain slots and XOR the last chain bit with its output. The restriction matches $p$ exactly when the chain is zero. Thus **every** such comparator has degree $\Omega_\epsilon(b)$. This includes every nonempty prefix through $M/64$ by the lookup estimate in §4.1. Changing behavior just on the previously invalid codes cannot evade this test.

**How much counting is easy for folding?** For fixed $l$ one can aggregate the states of the first $l$ rows exactly. Use a histogram of available $l$-bit words at each step. Under ordinary modular folding the IDs $0,\ldots,r_i-1$ have one extra pointer preimage where $r_i=2^a\bmod m_i$ and $m_i=d+2+i$. A plain histogram does not in general specify the first $r_i$ IDs. There is, however, a different total folding for which the histogram is exact even with fixed-length fields. Send every out-of-range pointer to ID zero. Weight the zero bin by adding $2^a-m_i$ extra choices. Start with raw and constant columns and a single empty history. For each ordered pair of bins multiply the two pointer multiplicities (sampling with replacement), then for each of 16 codes append its pointwise result by incrementing the corresponding bin. Sum counts at equal histograms. The output pointer uses the analogous weighted count for the requested bin. Induction counts every string exactly once, including disconnected slots. With at most $(s+d+3)^{2^l}$ histograms per layer the algorithm fits $2^{O(N)}$ whenever $2^l\log(s+d+3)=O(N)$, and is polynomial for each fixed $l$. This folding also satisfies the chain lower bound. For either folding the exact formula for a one-row **one** test at address $x$ is
\[
  2^{b-a}\left(w_1+\sum_{j=1}^d w_{1+j}x_j+
                  \tfrac12\sum_{i=0}^{s-1} w_{d+2+i}\right),     \tag{15}
\]
where $w_i$ counts output-pointer strings sent to ID $i$. Each gate's selected truth bit is fair conditional on all earlier records and current pointers. This proves (15). The all-zero prefix of length one uses the complement. These examples directly distinguish high predicate degree from difficult counts.

### 4.3 Why arbitrary total encodings change the fixed-prefix answer

We can keep **exactly $b$ bits**. The depth-first encoding in §2.2 fits in a fixed core of
\[
            L=(s+1)a+6s+O(\log(s+d+2))
\]
bits for large $N$. Store the length and output type, discovery flags, gate codes and nondiscovery IDs, with zero padding on canonical descriptions. A deterministic decoder always produces a legal netlist. On a malformed traversal choose the constant-zero circuit, otherwise topologically renumber and pad. This is a total convention, with no rejected strings in any count. Every function has a canonical traversal. There are $h=b-L=\Theta(b)$ spare bits. At finitely many small lengths use the modular decoder.

Use $d+1$ of the spare bits to name either the position of the first one of the table, numbered $0$ through $M-1$, or the all-zero outcome for all codes $\ge M$. Decode the core. If its table has the named outcome, return that circuit. Otherwise return the corresponding unit-vector table or zero. A minterm on $d$ inputs fits the budget. This is polynomial time since $M$ is polynomial. Every string gives a valid circuit with its named outcome and every table of $B_N$ is attained. For **all** $0\le l\le M$,
\[
                C(0^l)=(2M-l)2^{b-d-1}.
\]
The comparators use just the tag, with $O(d)$ products by binary comparison. For the first bit alone one can even make it an affine tag by giving the desired first bit explicitly and substituting the corresponding constant on mismatch. Thus a designated first-bit or zero-path lower bound cannot follow from surjectivity alone.

### 4.4 Hardness with and without a variable prefix

**One fixed uniform total encoding with hard variable-prefix counts.** Here is a separate construction, again with $b$ bits and image exactly $B_N$. At length $N$ use the $h$ spare bits as a switch. If all zero, decode the $L$-bit universal core. Otherwise interpret the first $N$ core bits as a padded acyclic Boolean verification circuit $F$ with an encoded number $m\le N$ of inputs, and the next $m$ bits as $z$. Require canonical syntax, with malformed codes producing zero. On $F(z)=1$ emit the first $r=N+1$ bits $p=1\,\mathrm{code}_N(F)$ followed by zeros. On failure emit zero. To produce a legal netlist, put these $r$ bits in a power-of-two lookup of length $<2r$ or equal to $r$ when possible, use zeros for the rest of that lookup and gate it by the high zero minterm. In (9) with the small low part this costs $O(N/\log N+d)=o(s)$. Fix the finite exceptions in the encoding. The syntax for $F$ can be any explicit self-delimiting list followed by zero padding, so every finite circuit can be encoded with $N$ polynomial in its size and $m$.

For a valid code write $Z$ for its number of satisfying assignments. No other code produces that prefix in the switched part, whence
\[
       C(p)=Z\,U_*+R,\qquad U_*=(2^h-1)2^{L-N-m},\qquad
                         0\le R\le2^L .                         \tag{16}
\]
Since $h/N\to\infty$, $U_*/2^L>2^{0.98r}$ eventually. Integer division recovers $Z$ exactly. This gives $\#\mathrm P$ hardness by a polynomial-time one-query metric reduction. Indeed an arbitrary polynomial witness predicate can be unrolled into a polynomial-size deterministic Boolean circuit on its witness bits by recording successive configurations. Use fixed-length witnesses with a unique padding convention. Counting those assignments counts the witnesses. An estimate between $C(p)/F_*$ and $F_*C(p)$ with $F_*=2^{0.49r}$ distinguishes $Z=0$ from $Z\ge1$ by the gap in (16). One can compare squares or use an integer separating threshold, e.g. $2^{L+\lceil r/2\rceil}$ for large $N$. Thus a polynomial-time approximation would decide SAT. Applying the same reduction to verifiers with at most one accepting witness already gives hardness for every language in UP, with the corresponding promise on the encoded verifier. The gap also covers the one-sided convention. It gives no worst-case exponential time bound. Indeed the simulated $N$-bit witness search itself fits the printer's clock. This is **one** encoding and these prefixes are variable. It proves no such hardness for ordinary folded pointers.

**All zeros.** For a fixed uniform evaluator on $(1^N,0^r)$ there are only polynomially many different queries of length at most $n$, each with a polynomial-bit answer. Their exact answers can be given as polynomial advice. Consequently Turing hardness for SAT (or an analogous unambiguous problem) would put that problem in $\mathrm P/\mathrm{poly}$, and metric or Turing hardness for all $\#\mathrm P$ functions gives $\#\mathrm P\subseteq\mathrm{FP}/\mathrm{poly}$. This applies to algorithms guaranteed to work with any allowed approximation, since exact answers are allowed. Positivity is trivial because the zero table occurs. For a **fixed decision test** on these queries, SAT many-one hardness would even give $\mathrm P=\mathrm{NP}$. Here is the sparse-language argument. Maintain a list of restrictions of a SAT instance with at least one satisfiable iff the original is satisfiable. Branch on the next variable, then prune. If the target has at most $p$ possible yes strings within the polynomial output length bound for reductions of pairwise disjunctions, take $p+2$ formulas and reduce the disjunction of the first with each other. Equal outputs permit dropping one of the corresponding other formulas, since either the first is true in the satisfiability sense or the two others have identical satisfiability. Distinct outputs force the first unsatisfiable by sparsity. Iterate until at most $p+1$ remain. All lengths and list sizes are polynomial, and at the end check the constants. The restriction to a fixed decision test excludes carrying an extra arbitrary threshold as part of the target instance.

If the **evaluator itself** can be supplied with $F$ as a parameter, the switched construction instead takes only witness bits and outputs zero on success and one on failure, keeping the universal branch. Then even $0^1$ gives the gap and integer recovery, with unit $(2^h-1)2^{L-m}$. This is a different input model. At fixed folded pointers and general zero-prefix lengths I have neither a hardness reduction nor a full-clock count algorithm. The easy tag encoding and the sparse-query qualifications rule out several proposed inferences from the chain example.

## 5. Reproduction and scope of the finite evidence

From the checkout root, with assertions enabled, run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_24c_universal_mixed_5n_oracle_and_nonlinear_cut_lists/probe_seam24c.py)
~~~

The standard-library script uses seed 2403. It checks one pinned CPU by cardinality, the 1 GiB address-space cap, niceness, warnings and disabled bytecode. It uses exact integer comparisons. The following were observed in the pinned run.

| Test | Result and interpretation |
|---|---|
| Mixed circuits | 2,800 sampled DAGs with one shared oracle per trial, pruning and repeated pins. On 1,098 trials with at least two mergers the earlier pair had at most two response pairs for the chosen later variable on the sampled restriction. 2,623 restricted replays agreed with contraction, including 49 gates with multiple reachable pins at selected stops. Sixteen finite menu budget checks. |
| Sparse commitments and recursion | In a toy family of 19 one-call address patterns on ten rows, freezing six of twelve cells left just 180 of 1,024 possible tables over all completions. This tests the distinct-address lemma on that family. All 8,960 literal repairs with three committed cells out of sixteen worked. 300 tagged-child reconstructions using sampled one-gate menus and 144 numerical width contractions. |
| Nonlinear cuts | 680 block simulations with zero or some products kept shared, including 217 original circuits crossing a nonlinear cut. Identity relays preserve the crossing and cancellation allows a stop. On four local inputs 65,536 padded one-product descriptions gave 1,152 tables, including every binary operation on any two affine inputs. |
| Large parameters | For $N=2^{512},2^{1024},2^{2048}$ in linear then power order, the triples $(d,\lfloor10^4 S_{\rm routed}/s\rfloor,\lfloor10^3 S_{\rm full}d/M\rfloor)$ were $(526,140,1161),(575,137,1147),(1039,132,1084),(1139,113,1077),(2064,128,1045),(2266,83,1041)$. The first price uses (7) on the two balanced lookups and extras in §2.3. The second uses (8)'s construction. Only integer bills were materialized. The finite boundary comparison here uses $N/2^{48}$, leaving the cost calculations at $Q=N$. |
| Depth and approximations | All 65,536 four-bit-input tables were reproduced by the depth-three circuit with shared clauses. In addition 600 sampled tables passed the grouped depth-four calculation and its pin budget. At block size 16, degree one, error one, three blocks and five orders, 1,755 local count checks agreed by affine solving, coefficient enumeration and direct multiplicities. The walk produced the 48-bit word 0x000002372088, first position in the low bit, with at least two bad blocks in each order. The finite orders may permute rows arbitrarily because local coordinates are supplied directly. The OR error law was checked on 8,448 input-mask tuples. |
| Total evaluators | At $N=6,s=1,a=4,d=5$ all 65,536 codes per folding gave 112 tables. Degrees for zero lengths $1,2,4,8$ and a smallest full fiber were $13,14,15,14,15$ for fallback to zero and $12,12,13,13,13$ for modular folding. A two-gate toy with $d=2,a=3$ gave zero-table masses 3,940,784 and 2,732,736 respectively. The histogram counts for the first folding and (15) agreed with direct evaluation. |
| Restrictions and counts | Four-bit legal bank indices gave degrees 8, 12, 16 on chains of two, three, four slots. The retagging test used a toy image enlarged by the unit vectors. Sixteen two-witness-bit verifier functions passed the switched count recovery and both extreme approximation inequalities. 120 skewed full-projection walks passed 389 boundary checks, with final exact predicate degrees nine through ten on ten input bits. |

During development the single-slot test caught a field width of three where the actual formula requires four. The large-scale tests also caught that $\theta M$ need not yet reach $N$ at the sampled linear sizes. The final script checks the smaller finite boundary stated above. The asymptotic compatibility at $Q=N$ uses $M/N\to\infty$.

**Remaining questions.** The central open cases in this investigation are the fully wired universal $5n$ oracle and the charged bare-cut singleton at both prices. The three-variable and counting arguments raise the mixed lower bound, but the arbitrary-commitment obstruction does not diagonalize over all correlated oracle constructions. The zero-crossing simulation has a price and the index-free positive result uses a smaller aggregate budget. For ordinary folded descriptions, full-length zero-prefix counting remains separate from the predicate and artificial-encoding results.
