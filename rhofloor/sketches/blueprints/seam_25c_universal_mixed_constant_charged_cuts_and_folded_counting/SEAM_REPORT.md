# Seam 25C · Mixed branching graphs, prices for reuse and natural folded counts

Base `8c8aa4ef6d71f977b50814af282c53db9f37af48`. This paper uses [24C](../seam_24c_universal_mixed_5n_oracle_and_nonlinear_cut_lists/SEAM_REPORT.md), [23C](../seam_23c_escaping_ordered_covers_and_5n_oracles/SEAM_REPORT.md) and the [finite probe](probe_seam25c.py). All logs are binary except $\ln$. Statements about prices hold for all sufficiently large integer lengths. No priority claim.

| Question | Verdict here |
|---|---|
| 1a, one machine for every Boolean oracle | **ESCALATE** to $>3n-O(\log^2 n\,\log\log n)$ at every sufficiently large length. The clock is fixed. |
| 1b, upper direction | **ESCALATE** subleading savings and a non-prefix layout at the normalized fixed clock, including a price below $3n$ at exponent one. **MUTATE** correlated forcing below $2+c$ and every constant for all clocks. |
| 2a, charged cuts | **ESCALATE** to a sharp leading deterministic threshold with a per-crossing wire bill, including both requested budgets. **MUTATE** the original once-paid bare cut. These bills differ even at zero nonlinear width. |
| 2b, depth four | **ESCALATE** the full static universality threshold to $M/(d-\Theta(\log d))$ and the per-crossing singleton up to its own leading threshold. **MUTATE** deterministic avoidance at the two static prices. |
| 3a, normalized sampling | **KILL** small-product or small-raw-rank samplers covering the actual parent, and low-degree exact child tests even on the parent promise. **ESCALATE** deterministic direct estimates for relatively large fibers. |
| 3b, ordinary counts | **ESCALATE** both foldings to exponentially accurate deterministic relative estimates for *all* zero lengths, and give the exact state frontier of fallback histogram enumeration. **MUTATE** general exact counting and variable-prefix hardness. |

## 1. Full-width mixed circuits

Use 24C §1. Every ordinary binary truth gate costs one. A single-answer call to $A_j$ costs $j\ge1$. All gates can feed all later gates, with constants, repetitions and arbitrary fan-out. Write $W^A(s)$ for price at most $s$.

### 1.1 The new bound

**Theorem 1.** Put $L=\lceil\log n\rceil$, $J=\lceil\log(L+2)\rceil$ and $E=L^2J$. There exists a single deterministic oracle machine running in $2^{O(n)}$ time whose $n$-table for every $A$ is outside
\[
                           W^A(3n-E).
\]
The length threshold can be taken independent of $A$. In particular this excludes every fixed coefficient below three for $\mathrm E^A$, thus also for $\mathrm E^{\mathrm{NP}^A}$.

The key is to retain a small set of named branches even if some supply the side inputs of others. We will freeze the answers at their **external** heads only. This permits using both outgoing edges of each selected branch in a multigraph argument.

**Graph lemma.** An undirected multigraph with at most $3n$ edges and excess at least $3E/4$ contains a subgraph of at most $25000 n/L$ edges with excess at least $3L$. Excess means edges minus vertices, counting only used vertices unless a vertex set is specified. Loops count twice toward degree, parallel edges are separate.

First, in any graph of at most $3n$ edges and excess at least $E/2$, find a connected subgraph of excess one and at most $8064 n/L^2$ edges.

* Keep the components of positive excess and iteratively prune degree-one vertices. Write $e\ge E/2$ for the resulting excess. Every remaining component has a vertex of degree at least three. Suppress all degree-two vertices into paths, keeping their positive edge lengths, allowing a path that returns to the same vertex. This preserves excess and the sum of lengths is at most $3n$. The number of remaining vertices is at most $2e$ since $\sum(\deg-2)=2e$.
* Drop edges of length greater than $12n/e$. There are at most $e/4$ of them, so the remaining excess is at least $3e/4$. Prune degree-zero and degree-one vertices. This cannot decrease excess. The remaining graph has $v\le2e$ vertices, $m$ edges, minimum degree at least two and mean degree $D\ge2+3/4$.
* Take $r=10\lceil\log(e+2)\rceil$. There is a radius-$r$ ball with two edges outside a shortest-path tree. To see this, walk for $r$ edges starting on a uniformly random oriented edge and thereafter uniformly among all continuations except the reverse of the edge just used. Distinguish the two orientations of a loop. Each step is uniform on oriented edges by summing the $1/(\deg x-1)$ transition probabilities at each tail $x$. The log number of possible walks is at least the entropy
\[
 \log(2m)+(r-1)\sum_x \deg(x)\log(\deg(x)-1)/(2m)
 \ \ge\ \log(2m)+(r-1)\log(D-1).
\]
Here use the chain rule, then Jensen for $z\log(z-1)$, convex on $z\ge2$ by differentiation. Support bounds entropy by Jensen for log applied to reciprocal probabilities. The walk count exceeds $3v^2$ eventually, since $(7/4)^2>2$. But in a tree or unicyclic ball there are at most three nonbacktracking walks of a given length between fixed ends. A walk confined to a tree is simple. One using cycle edges has forced tree access and exit, and the length fixes the distance around the cycle once the orientation is chosen. This includes loops and double edges. All walks from a given start stay in its ball, proving the claim.
* Take the two extra edges and the tree paths from their ends to the center. This gives excess one in at most $4r+2$ edges. Expand the suppressed paths. Their interiors are disjoint, so excess is preserved. Length is at most
\[
          504n\lceil\log(e+2)\rceil/e\le8064 n/L^2.
\]
Indeed $\log(e+2)/e$ decreases with $e>0$, rounding costs a factor at most two, $e\ge E/2$ and $\log(E+2)\le4J$ eventually.

Now accumulate a set of edges starting empty. While its excess is below $3L$, delete the chosen edges and identify **all** their endpoints to one vertex, retaining every remaining edge including any resulting loops. For a nonempty set the residual excess on that vertex set equals the initial excess minus the chosen excess minus one. Thus it is still at least $E/2$ eventually. Apply the preceding construction and lift just its edges back to the original graph. Each previously unused vertex of the lift is a vertex of the contracted subgraph. There may be many different old endpoints, but they were already charged. Hence the chosen excess increases by at least one. After at most $3L$ iterations the edge count is at most $24192 n/L$. This proves the lemma.

### 1.2 A table test for one large transcript fiber

Put $K=\lfloor100000 n/L\rfloor$. Give a separate restriction to each set of at most $K$ raw variables, with all other raw variables pinned. Eventually $K=o(n)$, and the number of such sets is $2^{o(n)}$ since $\sum_{i\le K}\binom ni\le(en/K)^K$ when $K\le n$ (here $e$ in the binomial estimate is Euler's number). Use also the triple tests and large-merger exclusions of 24C §1.1 with price cap $3n$ and $k_0=\lceil\log(10n)\rceil$. Their one-oracle menus have log size at most $3n+o(n)$. These are the only imported lower-bound tests. Allocate all cubes disjointly as in 24C. Each previously used point forbids one outside setting for the next cube and only $2^{o(n)}$ points are used in total. Greedy search fits the clock. Use zero off the allocated cubes.

On each $k\le K$ cube consider the following **lists of formulas**.

* There are at most $3K$ ordered roots. Each is an ordered formula with binary truth codes and actual oracle gates $A_j$, or just a leaf. Across the list there are at most $3n$ internal nodes and $6n$ pins.
* Leaves are constants, free raw variables, or names of **earlier roots**. Allow at most $4K$ nonconstant leaf occurrences in total, counting even repeated names. A root may have a prescribed output bit or no test. The cell is the set of free assignments passing every prescribed test.

There are $2^{O(n)}$ choices. In preorder write constant-size types, truth bits if needed, unary arities and constant leaves individually, using $O(\log(n+2))$ extra bits only at named or raw leaves. Even a separate $O(\log n)$ header per root fits since $K\log n=O(n)$. Evaluate on the whole cube. Forbid constancy on every cell of size at least $2^{3L}$. Under independent fair labels the sum of bad-event probabilities is at most $2^{O(n)+1-2^{3L}}<1$. Choose bits by conditional expectation. For each possible constant label on a cell, a contradicted event contributes zero, otherwise it contributes two to the negative number of unassigned points in the cell. The two child sums average to the parent. All denominators divide $2^{2^k}$ with $2^{o(n)}$ bits up to a constant addition. Enumeration, scans and exact additions fit $2^{O(n)}$ including oracle writing costs. This uses the actual oracle, with the same slice at every occurrence. Independently chosen arbitrary functions at unbounded arity would invalidate the enumeration. Use fixed default answers at any exceptional small sizes, e.g. if $K>n$ or a test fails. The algorithm can cap its work at a sufficiently large fixed exponential.

### 1.3 From a circuit to the test

Assume a successful circuit of price $s_0\le3n-E$. Every input is essential by the triples. Prune it. Let $g$ count oracle gates. By 24C (2), the sum of fan-out minus one over raw and nonoutput vertices, plus the number of constant pins, is $s_0-g-n+1$. The unique-wire marks of 24C stop singly on at least $n-k_0$ distinct **branching** vertices, since there is at most one merger, it gets fewer than $k_0$ marks, and at most one single mark can stop at the output. Each such vertex has a private raw variable following a unique path to it. This includes a raw branching vertex with path length zero. Attach that variable to the vertex.

Contract the circuit to branching vertices and the output. At each internal retained vertex take the formula obtained by descending through nonbranching gates and stopping at branching vertices, raw inputs or constants. These formulas partition the original gates because a nonbranching gate has exactly one outgoing occurrence. Raw branching vertices read their own variable. Each outgoing occurrence of a branching vertex gives one edge to the root of the formula using it. Multiple occurrences remain separate. A private raw variable is read just at its attached vertex, either directly or in its root formula. Other raw inputs can be pinned.

Let $B$ be all singly marked branches, $S\subseteq B$ the ones of fan-out exactly two, and $T$ all remaining retained vertices **outside** $B$, including the output. Write $m=|S|$, $h=|B\setminus S|$, $v=|T|$. Charging one per branch and an extra unit at each high branch gives
\[
      m+h\ge n-k_0,\qquad m+2h+v-1\le s_0-g-n+1,
      \qquad m-v\ge 3n-s_0+g-2k_0-2.                         \tag{1}
\]

Make a multigraph on $T$ and one dummy vertex. For **each** $u\in S$ put one edge between its two heads in the contracted circuit, replacing each head in $B$ by the dummy. This allows even two dummy ends. The graph has at most $n$ edges and excess at least $m-v-1\ge3E/4$ eventually. Apply the graph lemma. Let $U\subseteq S$ correspond to the selected edges. In the actual directed circuit let $Y$ be the set of heads of edges from $U$ in $B\setminus U$, and $Z$ those in $T$. Internal edges of $U$ require no additional head. In particular
\[
             |U|-|Z|\ge3L,\qquad |U|+|Y|\le3|U|\le K .
\]

Free exactly the private raw variables of $U\cup Y$ on their designated cube. Record the transcript on $Y\cup Z$. Some transcript has a fiber of size at least $2^{|U|+|Y|-|Y|-|Z|}\ge2^{3L}$. We now check that this entire fiber is a cell of §1.2 and is monochromatic.

Intervene by replacing the **outgoing** values of $Y\cup Z$ with the guessed bits. Every other retained vertex outside $U$ and these heads now has a value independent of the free inputs. Indeed the only free reads are at $U\cup Y$ and every edge leaving $U$ ends at a frozen head. This is a topological induction even if a head supplies side inputs to later selected branches. Retain the formulas of $U\cup Y\cup Z$ in topological order. Substitute constants for the intervened signals and the outside values, and earlier root names for the signals from $U$. Leave the designated private variables free. Test just the roots in $Y\cup Z$ against the guessed bits, using the **computed** root values for these tests. By induction a row with the guessed transcript passes, and a passing row has that transcript in the original circuit. This proves equality of the sets. There are at most $3|U|$ roots. There are $2|U|$ name occurrences and $|U|+|Y|$ free reads, at most $3K$ together since $|U|+|Y|\le K$. The formula nodes and pins fit because they came from disjoint pieces of the original circuit. The output cannot lie in $U$, so it is either frozen or constant under the intervention. This contradicts the test.

No independence, invertibility or limitation on the depth between the selected branches is required. This proves Theorem 1. It does not exclude $3n$ itself. At that price (1) need not force a graph with positive excess. Branches with three outgoing occurrences in general would need three ends in the construction.

### 1.4 A fixed-clock upper endpoint beyond literal prefixes

Use the explicit erased-tape normalization of 23C §6.1. For every fixed positive rational $c$ there exists a single Boolean oracle for which **every** deterministic $O(2^{cn})$ machine with direct queries and the normalized oracle-circuit satisfiability queries is eventually computed by one call of length
\[
        j(n)=(2+c)n-\log n-\log\log n+O(\log\log\log n).       \tag{2}
\]
In particular at $c=1$ the price is below $3n$, and at $c=3$ it is below $5n$. This covers a universal simulation with that actual time cutoff. Taking a union over arbitrary verifier conventions at a fixed exponent would change the statement.

Here is the additional freedom. For a slice of length $j$, put $k=j-n\ge2$. If a set of fixed cells meets every coordinate $n$-cube, its rows projected to any $k$ columns contain all patterns. Partition by the first $k-2$ columns. In each part every pair among the remaining $n+2$ columns must exhibit all four pairs. In particular these columns are distinct, requiring at least $\lceil\log(n+2)\rceil$ rows per part. Therefore
\[
                  R\ge 2^{k-2}\lceil\log(n+2)\rceil              \tag{3}
\]
is necessary to hit all storage options. This saves a factor of order $\log n$ over the literal-prefix guarantee.

For example round up $(2+c)n-\log n-\log\log n+2\log\log\log n$ at large lengths. Its increments before rounding exceed one eventually. Reuse the witness-preserving forcing in 24C §1.2, with summed clock constants at most $\log\log n$ at stage $n$. Through this stage computation commitments at lengths at least $j(n)$ number at most
\[
                     O_c(2^{(1+c)n}(\log\log n)/n).
\]
Earlier sealed slices are shorter. This is little-oh of (3). After each table is stored add its whole cube to the commitments. Even $(\log\log n)2^n$ such cells in total are negligible in (3). Thus a disjoint free cube exists for each machine, and hardwiring its fixed coordinates suffices. Seal through $j(n)$ and continue. It is possible even to block **every literal prefix** at that slice before storage by committing one cell per prefix wherever needed, another $2^k=o(2^k\log n)$ cells. Machine computations have already been preserved. This demonstrates the layout change even in the presence of prefix hits.

This still uses arbitrary-table repair. It does **not** evade the arbitrary-commitment kill of 24C below the leading $2+c$. For all clocks the unconditional interval left here starts at $3$ and has no finite upper endpoint proved. The $c=1$ price and Theorem 1 are consistent even numerically, since the subtracted polylogarithm in the lower bound dominates the saving in (2). If the stronger all-clocks $\mathrm E^{\mathrm{NP}^A}$ collapse held at any constant, 24C §1.3 would still give one shared interpreter with advice $\omega(n)$ and $o(n\log n)$, and ordinary size $2^{o(n)}$. First-failure search there uses the NP oracle. We do not infer it from just direct $\mathrm E^A$ containment. The oracle of (2) is clock-specific, so it meets neither all-clocks hypothesis by this proof.

## 2. Static charge, crossings and short lists

Use $s=5N$ or $\lceil N^{11/10}\rceil$, $a=\lceil\log(s+N+2)\rceil$, $b=(2s+1)a+4s$, $d=\lceil\log(2b)\rceil$, $M=2^d$, $q=\lfloor\log N\rfloor$, $Q=2^q$, $P=M/Q$. Thus $M\ge 2b$, $M<4b$, $a/d\to1$, $q/d\to1$ or $10/11$, $N=o(M)$ and $P=o(N)$. Binary gates include charged XOR. The unbounded basis has AND, OR, parity and literals, with one static wire per pin, including input pins. Constant functions are allowed. A singleton is one missing $M$-bit word printed deterministically in $2^{O(N)}$ time.

### 2.1 The static universality price

**Theorem 2.** For the static wire price the minimum budget covering all tables at depth four is
\[
                  \frac{M}{d-\Theta(\log d)}.                   \tag{4}
\]
The same bounds hold at any larger allowed depth. The lower bound has denominator $d-2\log d+O(1)$. With binary gate charge, the zero nonlinear crossing threshold for lexicographic blocks has denominator $d-\Theta(\log d)$ as well, with lower-bound denominator $d-\log d+O(1)$. In particular neither static class is universal at either original price. Prices $o(M/d)$ cannot be universal, and any fixed factor above $M/d$ suffices. These bounds do not give the finite minimum. On the algorithmic side, at static prices $O(N/\log N)$ both kinds of codes below have length $O(N)$ and their number is $2^{o(M)}$. Enumerating their tables and sorting for a gap is already a deterministic singleton algorithm without any restriction on reuse.

For a connected output cone with $w$ wires and $g$ internal gates in the unbounded basis, remove nullary constants as sources and prune, so $g\le w$ for a gate output. Traverse in discovery order as in 24C §2.2, now encoding also the ordered arities in unary and signs if needed. Exactly $g-1$ pins discover gates. With a direct-output option the log count through positive budget $W$ is bounded by
\[
 O(W+\log(d+2))+
 \max_{1\le g\le W}(W-g+1)\log(g+d+2).                         \tag{5}
\]
Roundings, flags, truth types and the header fit the additive term. Even a constant bit from a discarded set of pins at a parity gate is covered. For $W\asymp M/d$ this is at most
$W(\log W-\log\log W+O(1))$. Indeed for $g\le W/\log W$ use the pointer length directly. Otherwise put $x=g\log W/W\ge1$. The log is $\le\log W-\log\log W+\log x+O(1)$ and subtracting $g$ pointers saves at least $Wx/2$ for large $W$. The supremum of $\log x-x/2$ is finite. Testing budgets of the form $M/(d-2\log d+C)$ for sufficiently large fixed $C$ gives the claimed lower bound. For binary gates use the $g+1$ nondiscovery names of 24C and $\log g\le d-\log d+O(1)$ at this scale.

For clarity the depth-four upper bound uses 24C §3.1 at **full width** $v=d$. Write $B=2^{\lceil4\log v\rceil}$, $A=2^v/B$, $l=v-\lceil8\log v\rceil$, $J=\lceil B/l\rceil$. Form high and low minterms, group the low columns into packets of at most $l$, then for each packet and each subset make two parity gates. One selects those low minterms, one the high rows with precisely that subset of ones in this packet. AND the pair and XOR across all pairs. At each input the selected row and packet give exactly its truth bit. Omit empty groups. The wire bound
\[
             Av+B\log B+AJ+J(l+3)2^l                          \tag{6}
\]
is $2^v/l+O(2^v/v^3)$ for large $v$, since $B=O(v^4)$ and $2^l\le 2^v/v^8$. This gives (4). For binary gates use 24C (9) with the same parameters, and replicate low minterms by 24C (7) to ensure zero nonlinear crossings. The extra $O(PB+P+d)$ fits $O(M/d^3)$ here. The high minterms start with the selector bits, exactly as in 24C.

**Order caveat.** In the base report 24C §2.2 gives the lexicographic leading one. A claimed leading $7/64$ for universality with arbitrary order cannot apply to this same static charge. Even an order chosen after seeing the table just certifies a property of a circuit. Ignoring the certificate, the discovery count still bounds the image of *all* circuits. An order used as an external free permutation of the truth table would change that image and the model.

### 2.2 A deterministic threshold when crossing wires pay

Here are explicit bills to disambiguate “charged”. Use the block cones of 24C with no public feature index. On a block one can stop at a constant wire and substitute its value. For binary charge an object is a retained gate. For unbounded wire charge an object is a pin occurrence carrying a nonconstant signal to a retained gate. Constant input contributions are folded into the gate type (a parity flip, an identity or an absorbing constant). Count the physical gate or pin once in the static bill $S$, including constant pins in the wire model. For each object add one per cut strictly between its first and last uses, meaning a use in blocks $i$ and $j>i$ pays for all $j-i$ boundaries. Denote the sum of these increments by $X$. This is a charge on **all** crossing objects, including the affine ones. A binary variant charges every physical pin and every crossing pin with the same wire rule. A retained nonconstant gate of positive arity needs at least one varying pin. The result also applies to higher bills charging additional constant pins. A separate bare nonlinear width condition can be imposed for the lower bound. The binary pin variant is covered by the wire lower bound using the finite alphabet of binary truth codes, including unary simplifications.

**Theorem 3.** Under either binary gate or unbounded wire charge with $S+X$ as above, one deterministic $2^{O(N)}$ singleton avoids all cones of price
\[
                  S+X\le(1-\eta)M/q                            \tag{7}
\]
for any fixed rational $\eta>0$ below one. It works simultaneously over any $2^{O(N)}$ orders enumerable in that time. Taking $\eta=1/8$ covers both $S\le s,X\le s$ and $S\le s,X\le 2s$ eventually since $3sq/M\le3/4+o(1)$. More generally the deterministic result needs only the sum of block uses, which ignores gaps. At lexicographic order universality costs $(1+o(1))M/q$ even with zero nonlinear crossings for binary gates, and at depth four for unbounded wires with the nonconstant pin convention.

**Proof of avoidance.** On a block let $u$ count retained gates or varying pins respectively. We can prune constants before charging and remove gates reachable only through constant stops. The residual circuit on the $d$ raw columns has that local price or less, with an affine flip option and arbitrary constants. In particular many incoming constants at a wide gate need no list of names. Summing $u$ over blocks gives at most $S+X$. No information on sharing or wiring between blocks need be sent.

For a given order enumerate local budgets $u_j\ge0$ with sum within (7), truncating each to $Q$ since we can always use the full cube at that point. There are at most $(Q+1)^P=2^{o(N)}$ vectors here, since $P=O(N^{1/10}\log N)$ at worst. At $u\le\lfloor 2Q/q\rfloor$ enumerate the discovery codes through $u$ gates or wires. By the binary bound or (5), the log of their number is at most
\[
                    u(q+O(1))+O(q+\log(d+2)).
\]
This also covers direct outputs. For larger $u$ enumerate the $Q$-bit words instead, at log cost $Q<uq$. A code can be checked for acyclicity and evaluated on its block in polynomial time. For a prescribed original prefix count consistent local labels, retaining multiplicities. Multiply over blocks and sum over vectors and orders. The initial mass has log at most
\[
               O(N)+O(Pq)+(1-\eta)M(1+O(1/q))< M .
\]
The two child counts sum exactly to the parent, so taking a smaller one at every step ends at integer mass zero. All inner enumerations and also their products in running time fit $2^{O(N)}$ since $Q\le N$. Count bit lengths are polynomial. This proof uses neither block labels supplied by the circuit nor a bound on nonlinear products. The construction also works at a static price $S$ when a separate hypothesis gives the same aggregate use bound.

**Second-order saving.** In fact replace the right side of (7) by
\[
             M/(q-\lfloor (c-1/2)\log q\rfloor),\qquad
       c=1\text{ for gates},\quad c=2\text{ for wires}.         \tag{7a}
\]
The integer floor can be computed by comparing squares and integer powers. The log local count is at most $u(q-c\log q+O(1))+O(q)$ uniformly. For $u\le 2^{q/2}$ even the unoptimized pointer length is at most $q/2+O(1)$ since $d=O(q)$. For $2^{q/2}<u\le2Q/q$ the gate bound uses $\log(u+d+2)\le q-\log q+O(1)$, and the optimization after (5) applies with $W=u$, saving another $\log q-O(1)$ for wires. For larger $u$ use $Q$ bits. The new mass estimate saves $\Omega(M\log q/q)$, exceeding $O(N+Pq)$ since $M/q=\Omega(N)$ and $Pq=o(N)$. Thus the finer bound works even over the allowed order families. For simultaneous avoidance take the sum of the two masses.

**Sharpness at the leading scale.** For binary gates use a private lookup (24C (9) with $v=q$ and the parameters of (6)) on each block. Gate the result with its high selector and XOR the masked results in a binary tree. Unselected masks stop at zero. All selectors are constant on each block. Only the final affine tree may cross, costing at most $O(P^2)$ including the extra bill. The selector construction costs $O(P+d)$ statically. These terms are $o(M/q^2)$ and the private costs sum to $(1+o(1))M/q$. No nonlinear gate crosses.

For depth four use a separate copy of (6) per block on the $q$ low bits, adding the $\log P$ selector literals into every high minterm at level one. Merge all final XORs into one. Outside the block all high minterms in its copy are zero and all paired AND outputs stop at zero. Each pin into the common final XOR carries a varying signal on at most one block. Pins within a copy cannot be used elsewhere in the minimal cones. Thus $X=0$ under the wire rule, and the extra $PA\log P=o(M/q^2)$ with $A=Q/B$. Both private upper constructions cost $M/(q-O(\log q))$ or less, so together with (7a) they also place the respective universality thresholds at $M/(q-\Theta(\log q))$. If one charges even each constant summand of the final XOR anew on every block, the avoidance proof still works but this last upper calculation need not.

**Scope and strict enlargement.** Add the prefix masses of 23C §4 (indexed $\mathcal D$) and 24C §2.4 (any fixed normalized cap below one) to the mass for (7). Each has log at most $(1-\epsilon)M$ eventually for a positive constant depending on its parameters, so one printer avoids the union. For $\eta=1/8$ this is a strictly larger *word* target than the union of $\mathcal D$ and the $1/8$ cap. Indeed arbitrary words on the first half of the blocks, zero elsewhere, fit (7) by the private construction. There are $2^{M/2}$ of them. The whole static binary class has log size $\le(1/4+o(1))M$. In 24C §2.4 use $\beta=1/2$ for the $1/8$ cap, giving log mass at most $(1/4+(3/4)(1/4)+o(1))M=(7/16+o(1))M$. The two classes together cannot cover the half-cube. This strictness uses the wider avoidance budget in (7), with no assertion of strict word containment inside $B_N$.

**What remains static.** The 24C rule charges each physical gate once and imposes only the nonlinear width, even if the same affine wiring is reached on every block. It does not enforce (7). For example a long chain of XORs with zero on one varying low bit uses no nonlinear gates, with uses equal to $P$ times its length. For wires use a chain of binary parities with a constant and a varying input. This example concerns the bill on a representation, not the least bill on its word. At positive $X$-price the construction uses the crossings paid for. If only pins of nonlinear gates pay and affine crossings remain free after static purchase, it is the **static** gap that remains. There is no inference from the information bound (5) to a deterministic singleton at the two static budgets. Depth four with unbounded wires and larger depths have this same unresolved avoidance question. No unrestricted $\mathrm E^{\mathrm{NP}}$ superlinear separation follows here.

## 3. Ordinary folded descriptions

Keep exactly the $b$ bits of 24C. Each of $s$ topological records has two $a$-bit pointers and one uniform four-bit truth code. The output pointer has $a$ bits. Constants are IDs zero and one, then come the $d$ raw columns and the gates. At a pointer with $m$ available IDs, take the integer modulo $m$, or send every invalid value to zero (fallback). Eventually $D=2^a\ge d+s+2$. Let $F_p$ be the set of strings producing prefix $p$ and $C(p)=|F_p|$. The default row order is lexicographic. No switch, validity filter or supplied verifier will be used.

### 3.1 Conditional obstructions

At the first boundary $M/128\le l\le M/64$ on the shrinking walks of 24C §4.1 every visited parent satisfies
\[
            0<C(p)\le 2^{b-0.51l}.                             \tag{8}
\]
The same boundary applies if using estimates between the true ratio and $2^{0.49q_i}$ times that ratio, with positive step sizes $q_i=O(N)$ and choosing a minimum. Ratios sum to one at each occupied parent. All prefixes through $M/64$ are attained. We use one more quantitative fact from that proof. Every such prefix has an extension costing
\[
            g\le (1+o(1))M/(64(d-6))\le (1/8+o(1))s            \tag{9}
\]
by the repeated lookup, using $M<4b$ and $a/d\to1$. Consequently
$\log C(p)\ge b-a-g(2a+4)$ by fixing those records and the output only, leaving all other slots unrestricted.

**Theorem 4.** Let a total deterministic circuit $G$ map some number of uniform bits to $b$ bits. Suppose its image is **exactly** $F_p$, for a parent as in (8). No equality of probabilities inside the support is required. With free affine operations over $\mathbb F_2$, the number $t$ of binary products and the raw rank $u$ of their operands satisfy
\[
                 t\ge b-a-\log C(p),\qquad
                 u\ge (3/4-o(1))b .                           \tag{10}
\]
This includes any sampler with full support and no leakage, e.g. pointwise two-sided multiplicative approximation of the conditional uniform law. Random coins have fixed finite length for each instance. One can also read (10) simply as a constraint on surjective encodings.

Write $G(x)=c+Bx+Hz(x)$ with $z$ the product vector, and let $V$ be the affine span direction of its image. Projection modulo $\operatorname{im}H$ gives a whole affine space of dimension at least $\dim V-t$. Thus $\log C(p)\ge\dim V-t$. Use the lookup of (9) once in the first $g$ slots, then separately renumbered in the last $g$ slots, with all other slots arbitrary. These disjoint placements show that $V$ contains all the record axes, so $\dim V\ge b-a$. This gives the first inequality, which is $\Omega(b)$ by (8).

For raw rank let $K_0$ be the common kernel of the raw homogeneous operand parts. Product values are unchanged by translations in $K_0$, by induction. Hence $BK_0$ is contained in the translation stabilizer
\[
              \mathcal H_p=\{h:F_p+h=F_p\}.
\]
The image is a union of at most $2^u$ cosets of $BK_0$, so $u\ge\log C(p)-\dim\mathcal H_p$.

Here is a stabilizer bound for the actual syntax. Choose a power of two $B_0\asymp s/\log s$ with $w=\log B_0$. After the first $g$ records take the first aligned bank of $B_0$ consecutive gate IDs starting at a multiple of $B_0$. There are $s-g-O(B_0)$ slots after the bank. Allow a translation only in the low $w$ bits of **both** pointers of each such slot. No nonzero translation in this subspace stabilizes the parent. Pick a changed pointer in slot $i$. Set its value to the first bank ID, and set the slot's truth code to project that pointer. Point the final output to $i$. The original and translated addresses are distinct bank IDs, both legal. Use copies of the lookup output and its complement at the respective IDs. Nothing before the end of the bank changes, and the other translated fields cannot affect that projected output. Since $p$ is nonempty, membership changes. Thus
\[
          \dim\mathcal H_p\le b-2w(s-g-O(B_0)).
\]
Combining this with (9) and $w/a\to1$ gives the second inequality of (10). In particular substituting the sampler's own product and rank costs into 24C (13) does not give an $O(N)$ exponent.

**Exact child comparison on the promise.** Suppose $p$ is any prefix and $pz$ a proper extension of length at most $M/64$. Even if correctness is required only on $F_p$, a Boolean circuit on the original $b$ bits testing membership in $F_{pz}$ needs degree $\Omega(b)$. Start with a lookup realizing $pz$. On the first row after $p$ XOR its value with a chain bit, using an equality minterm for that row and an AND and XOR. For the chain use the legal aligned bank of 24C §4.2 (all ones except the last zero), and $s-g-O(B_0+d)$ slots, each ANDing the currently selected bank bit into a product initialized at one. Reserve slots for the final patch. All unused bank or padding choices are fixed, and every free assignment is legal and stays in $F_p$. The comparator on this subcube is exactly
\[
             1+\prod_i(1+\prod_{j=1}^w x_{ij}),
\]
of degree $w(s-g-O(B_0+d))$ with the actual slot count in place of the rounded expression. The unique full monomial cannot cancel. This proves the claim even without support assumptions on a sampler.

The sampler and promise-test bounds concern different maps. In particular neither implies a degree bound for a number computed by arithmetic and division, a sampler allowed to drop support, a variable-length randomized algorithm, or an argmin alone. Nor is a worst-case mixing time proved. The next algorithm directly estimates numbers.

### 3.2 Truncating the actual random ancestor cone

**Theorem 5.** With no change to either folding, there is a deterministic $2^{O(N)}$ algorithm returning lower bounds $L(p)$ for $C(p)/2^b$, with the following additive errors uniform in the row order and prefix (including full length).
\[
\begin{array}{c|c}
 \text{fallback} & 2^{-\Omega(N/\log N)}\\
 \text{modular} & 2^{-\Omega(N^2/(s\log^2 N))}
\end{array}                                                     \tag{11}
\]
The order must be available in the clock. For **every** zero prefix, including the entire zero table, the same orders of error hold *relatively*. For lexicographic arbitrary prefixes we get exponentially small relative errors through a sufficiently small constant times the respective exponents. In particular ordinary conditional ratios whose parent and child lie in this range can be estimated directly. At full length an additive estimate alone need not certify even positivity.

Use $H=\lfloor N/a\rfloor$. Read the output pointer and explore only its ancestor records, memoizing each encountered slot and abandoning the branch on encountering more than $H$ distinct gates. Enumerate fields when first exposed and weight every completed branch by $2^{-a-(2a+4)i}$ if it read $i$ records. The condition to explore another record depends only on revealed pointers. Unread records are completely free. Thus this is exact on retained branches. Counts can use common denominator $2^b$. The search costs at most $2^{a+(2a+4)H}\mathrm{poly}(M,b)$ up to polynomial factors for aborted branches. Its total discarded probability, also computable by subtraction, bounds every error. We give finite tail bounds explaining the two exponents.

**Fallback.** Use a larger unfolding with a fresh independent copy at every repeat. The original cone embeds by expanding only the first visit to each ID. Generate the original random fields on first visits and independent extra fields elsewhere. For a subtree starting at slot $i$ (slots numbered from zero), the generating function $f_i$ of the number of gates, evaluated at $z=257/256$, satisfies
\[
 f_i=z(1+y_i)^2,\qquad y_i=D^{-1}\sum_{j<i}(f_j-1).
\]
Each earlier gate has exactly one name, all other choices terminate. While $0\le y_i\le1$,
$y_{i+1}\le(1+4/D)y_i+(z-1)/D$.
Iteration from zero through $s\le D$ gives $y_i\le (z-1)(e^4-1)/4<1$, proving the bootstrap. In particular $f_i<5$. Whatever the output pointer, the probability of more than $H$ gates is at most $5(256/257)^H$.

**Modular.** An $m$-way modulo pointer has extra names only in its initial segment. Its cumulative distribution dominates uniform on IDs $0,\ldots,m-1$ in the direction of **smaller** IDs. By inverse cumulative sampling with independent uniform real $U$ on $[0,1)$ each selected ID is at most $\lfloor mU\rfloor$. Here a gate whose ID is $m$ has $m$ predecessors including raw and constant sources. Write $D_1=d+2+s$ and $h=\lfloor H/2\rfloor\ge1$. At most $h$ distinct IDs are below $h$. For visits at or above $h$ unfold repeats as before and dominate by a root of real size $D_1$, each child of size its parent times an independent $U$. Count only nodes of size at least $h$. Descendants of an ID below $h$ are also below it. The comparison works recursively even with the varying modulus.

For completeness, at time $t=\ln(D_1/h)$ the real tree consists of a root born at zero and two child waiting times per birth, each independent exponential of rate one since $-\ln U$ has that law. More exactly there are initially two pending children. Each birth replaces one pending child by two. From a single pending child the population $Y(t)$ has law
\[
                 \Pr[Y(t)=j]=p_0(1-p_0)^{j-1},\quad
                 p_0=e^{-t}=h/D_1,\quad j\ge1 .
\]
Indeed with $j$ pending the next birth has rate $j$ by independence and memorylessness. The displayed probabilities solve $P'_j=(j-1)P_{j-1}-jP_j$ with the unit initial state (take $P_0=0$). These equations follow also by integrating over the time of entry into state $j$ and survival there. They determine each finite state in turn and sum to one, excluding explosion. With two initial children the node count including the root is $Y_1+Y_2-1$ for independent copies. Consequently a safe discarded mass bound is
\[
             2(1-h/D_1)^{\lfloor(H-h)/2\rfloor}.                \tag{12}
\]
This follows by the union bound, allowing $h$ additional small IDs. Since $D_1=\Theta(s)$ and $H=\Theta(N/\log N)$ this proves (11). Real variables are used only for the proof. The algorithm is finite and rational.

**Ratios and coverage.** Every zero prefix has probability at least $1/D$ from the direct zero output. More generally let $E_*$ denote $H$ for fallback and $H^2/D_1$ for modular. The error is at most $2^{-c_*E_*}$ eventually for a fixed sufficiently small rational $c_*>0$. All probabilities $\ge2^{-c_*E_*/2}$ therefore have relative error $\le2^{-c_*E_*/2}$. To cover **all** lexicographic prefixes of length $r=\lfloor\gamma E_*\rfloor$ use a lookup on the low $\lceil\log r\rceil$ bits, repeating its word and padding the unused rows. As $\log r=\Theta(\log N)$ for fixed $\gamma>0$ at either scale, this needs $O(r/\log N)$ slots by 24C (9). Fix those records and the output. The log probability loss is $O(r)+a$ with an eventual absolute implicit constant independent of the fixed $\gamma$ (use $\log r\ge(\log N)/2$ eventually). Choose $\gamma$ small enough. Shorter prefixes inherit the bound. This argument also gives relative accuracy on extensions at much larger lengths whenever a similarly cheap witness exists.

For positive parent and child estimates within relative error $\epsilon<1/2$ from below, their quotient lies between $1-\epsilon$ and $1/(1-\epsilon)$ times the true ratio. Alternatively use $[L(p),L(p)+\text{discarded mass}]$ and divide opposite endpoints for a certified interval when the denominator stays positive. This works with separately normalized probabilities and no parent sampler. It certifies all the zero-to-zero ratios. At the boundary (8) the available universal error guarantee is much larger than the fiber probability. There is no guarantee of a complete shrinking walk.

### 3.3 Exact state frontier for fallback histograms

For $l$ rows put $R=2^l$. At layer $i$ the raw histogram is fixed and the multiset of $i$ produced columns has at most $\binom{i+R-1}{R-1}$ possibilities. The transition is 24C §4.2 with $D-m$ extra names for the zero bin, two ordered draws with replacement and the sixteen truth codes. Unused records remain included. One can process only reachable states and use polynomial overhead per generated transition by scanning the nonzero bins. Keys can be sparse lists of at most $d+2+s$ words of length $l$. Sorting or merging with comparison costs polynomial overhead per entry even on a tape. Thus a sufficient exponent is
\[
             O\big(\log N+\log\binom{s+R-1}{R-1}\big).           \tag{13}
\]
This is a sharper upper bound than $O(R\log s)$.

For full enumeration of these reachable histograms the exact $2^{O(N)}$ frontier for unbounded sequences of lengths is
\[
          R=O(N)\quad(s=5N),\qquad
          R=O(N/\log N)\quad(s=\lceil N^{11/10}\rceil).         \tag{14}
\]
These conditions mean uniform asymptotic bounds along the sequence. Sufficiency follows from (13) and $\binom xy\le(ex/y)^y$ (handle $R=1$ separately).

For necessity assume the indicated bound fails along a subsequence with diverging ratio. If $l> \lfloor(6/5)\log N\rfloor$, project onto just that many rows. Distinct projected histograms force distinct full histograms. Write $l'$ for the truncated length and $R'=2^{l'}$. Make the individual row indicators on these rows by equality tests on $d$ bits, using $O(l'd)$ gates. Split the rows into two halves and generate every subset mask on either half by OR, using $O(l'2^{\lceil l'/2\rceil})$ more gates. This is $o(s)$. Each of the remaining $t=s-o(s)$ slots independently produces **any** of the $R'$ words by one OR of the corresponding two masks, using direct legal pointers. All $\binom{t+R'-1}{R'-1}$ histograms occur, up to adding the same fixed bank. One can leave one spare slot if desired. In the linear case $R'/N\to\infty$ along the subsequence, so log size is at least $t\log((t+R'-1)/t)=\omega(N)$. In the power case project further to at most $\lfloor(21/20)\log N\rfloor$ rows if necessary. Still $R'\log N/N\to\infty$, and $\log(t/R')\ge(1/20-o(1))\log N$. Use the lower bound $(R'-1)\log((t+R'-1)/(R'-1))$. Both binomial lower bounds follow by multiplying the ratios in the product formula. This proves (14) for materializing all these states. It is no lower bound on the counting problem itself.

The same reachable-histogram obstruction holds for modular folding because the direct names still work. The sufficiency proof need not hold. Take the actual linear parameters $N=16,s=80,a=7,d=12$. At the output $D=128,m=94$ and the extra names go to IDs zero through 33. Set gates to constants. Swapping a zero and a one between gate IDs 33 and 34 preserves the histogram but changes the output-one count by one pointer name. Thus this histogram does not suffice even for the terminal weight in general.

The ordinary exact counts are in $\#\mathrm P$. The sparse-query qualifications in 24C §4.4 still apply to all zeros. We have neither a variable-prefix $\#\mathrm P$/SAT/UP reduction for these foldings nor a general exact algorithm in the printer's clock at $l=\Theta(M)$. Full-length high relative precision on the zero path, for example, need not resolve one-unit differences between exponentially large counts.

## 4. Reproduction and scope of the finite checks

From the checkout root use the following command.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/probe_seam25c.py)
~~~

The standard-library probe uses seed 2503, integers and exact fractions. It rejects optimized execution, requires warnings as errors and disabled bytecode, checks the 1 GiB soft address-space limit and niceness at least ten, and requires exactly one CPU by affinity cardinality. The pinned run reported niceness ten. The finite tests exercise the arguments, including collisions and boundary cases. The asymptotic claims rely on the proofs.

| Test | Observed results |
|---|---|
| Multigraph | All 923 nonempty multisets of up to six edges on three labeled vertices including loops. 873 contained a connected excess-one subgraph. Uniform oriented steps, entropy powers and unicyclic walk counts checked where applicable. On 180 additional graphs with long subdivisions, an isolated cycle and a pendant tree, 1,138 contractions with 1,138 heavy path removals across iterations. |
| Named roots | 402 pruned mixed circuits, with actual common oracle slices within each trial. Across 5,339 selected sets, 885 included private external heads, 153 included high-fan-out private external heads, 609 had internal edges, and 2,855 had more free bits than transcript bits. Replaying the compiled list on every row recovered the heaviest fiber exactly and its output was constant. |
| Label choice and storage | On six free bits, 287 overlapping heavy cells with named reuse were split by the word 0x66aa (first position in the low bit). A separate adaptive test excluded 4,096 two-stage protocols. At $n=2,j=4$ the 24 coordinate cubes had minimum hitting size five by enumeration. A literal-prefix hitting set still allowed all 16 tables on a fresh coordinate cube. |
| Wires and lists | All 65,536 four-input tables reproduced by a grouped lookup with maximum 49 pins in the tested layout. 270 blockwise reconstructions with selector literals checked constant stops and zero pin crossings. In a two-order toy with four blocks of four bits and total binary local price one, the shrinking walk missed all 6,354 distinct words with 0x006d. |
| Prices | At $N=2^q$ for $q=510,1020,2040,4090$, both scales, the floors of 1,000 times the static full-width bill (6) divided by $M/d$ were $(1161,1148),(1084,1077),(1045,1041),(1024,1022)$ in linear then power order. The corresponding private wire ratios using $M/q$ were $1164,1085,1045,1024$ in thousandths at both scales. These are construction prices, not optima. |
| Folding | Two-slot toys with $a=3$ and $d=1,2$ checked all prefix intervals and all truncations by exact summation. At $d=2$ the full zero counts were 3,940,784 and 2,732,736 for fallback and modular. Keeping one live gate gave respectively 3,846,144 and 2,654,208, with 245,760 codes discarded in each case. Fallback histogram DP agreed. 5,421 mask multisets in the two-half reachability tests and 44 exact cone-tail comparisons. |
| Conditional tests | All 255 nontrivial low-bit shifts on two pairs of toy pointers broke the parent symmetry. Chain lengths one through five gave promise degrees $2,4,6,8,10$. A separate ten-bit one-slot toy had support size 640, affine dimension ten and trivial translation stabilizer for both foldings. The span and kernel inequalities were checked on 160 random triangular product maps. |

The toy pointer lengths are independent of the asymptotic sizing convention except where actual parameters are explicitly specified. The mixed tests use small local analogues, never a computation at the eventual size needed by the graph bounds.

**Open endpoints.** The full-width lower bound leaves exact three, five and the existence of any all-clocks linear-price oracle unresolved. At short-table width the unresolved static case allows arbitrarily long reuse after paying once for the affine wiring. For natural folded counts the remaining issue is a numerical method on rare parents, or a hardness result for the actual counts with variable prefixes. Full-support sampler bounds alone do not settle that question.
