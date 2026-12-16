# Track 116 · Proof draft for Seam 25C

The parameters follow the [frozen report](../../blueprints/seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/SEAM_REPORT.md).
Logs in prices are binary. Entropy can use natural logs throughout. The
[brief](TRACK116_BRIEF.md) prints every formal signature and the
[status](TRACK116_LEAN_STATUS.md) gives the acceptance contract.

## 1. One procedure for all oracles

### Circuit price and normalization

A binary truth table costs one. A single-answer oracle gate with $j>0$
pins costs $j$. Its answer is the same function of its ordered arguments at
every occurrence. A call with no pins can be replaced by the constant
$A([])$. Any ordinary gate or oracle answer can be reused downstream.

Remove vertices outside the output cone. Let $b,g,a,c$ count binary
gates, calls, total call arity and constant pins. Let $n_0$ count inputs
actually read. With $I$ the nonoutput vertices, including used raw inputs,
the two counts are
\[
 |I|+1=n_0+b+g,\qquad \sum_{i\in I} f_i+c=2b+a.
\]
Thus $\sum(f_i-1)+c+g+n_0=s+1$ at $s=b+a$. Occurrences pay separately
even when they have equal values. `exact_schedule` uses Track 112's
priced occurrences. `exact_incidence` and `pruned_identity` check the
identity both before and after dropping unit contributions.

Retain the output and the vertices with at least two outgoing occurrences.
Each remaining gate has a unique outgoing occurrence. Follow it repeatedly
to the first retained vertex. Topological order gives termination, and
the unique successor gives a partition by the reached vertex. A retained
gate belongs to its own part. Unfold each part down to constants, raw
leaves and occurrences of retained sources. A retained raw vertex has
one trivial piece reading its own input. Consequently each used raw input
has one read. For an unused input assign a dummy read at the output on a
slot that the expression ignores. One inert command can accommodate all
these dummy assignments. A raw output can be represented by its trivial
piece. A constant output can be routed through a single constant binary
gate, which is below the price ceiling at the large lengths considered.

Here is the precise interface to `Ledger`. Number pieces by their
topological order. Put the postfix command sequence of each into a
separate segment delimited by 31. Code 0 pushes the assigned Boolean
leaf. Codes 2 through 17 pop two values in the original argument order.
For a call, issue one code 1 per pin after producing its children, then
code 18. This places no pending arity across a nested call. Literal
values reside in the constant bit array. For every name put its slot
in the source's outgoing set. Repeated names have distinct slots. The
source index is less than the owner of each such slot. The owner function
counts preceding delimiters. `piece_partition` counts every gate position
exactly once. A formula induction shows that the stack suffix at exit
is unchanged and the leading value is the gate output. The reversed
pop order is restored at every gate.

There are at most $3n$ gates, $6n$ pins, $3n$ arity ticks, $n$ additional
trivial reads and at most $4n+1$ retained vertices. These fit in $32n+1$
slots with padding. Inert slots and empty pieces may be filled arbitrarily
subject to their evaluation equations. The set of distinct raw owners has
size at most $n_0+1$. These observations supply the fields of `Ledger`.
The kernel argument allows additional command streams and needs only the
stated incidence, location and order clauses. This normalization from
arbitrary gate syntax to the piece presentation is a paper construction.

### A small subgraph with positive excess

Edges have distinct identities and one or two distinct endpoints. This
represents loops and any multiplicity. The Lean proof of `graph_lemma`
uses a direct ball argument. No suppression, length classes or simplicity
assumption are needed.

Write $e=L^2J$, $D=\lfloor12n/e\rfloor+1$, $j=3J$. For any residual
edge set satisfying $D|E|>(D+1)|V|$, maximize
$D|E'|-(D+1)|V'|$ over subsets, counting only used vertices. Since the
maximum is positive, truncating the difference at zero is harmless.
Deleting all edges incident to $B\subseteq V'$ removes at least $|B|$
vertices. By maximality at least $(1+1/D)|B|$ edges touch $B$.

Each radius-$r$ ball has a set of fewer edges than vertices connecting
its points to the center. The inductive certificate `TreeBall` says every
set of $k$ points can be covered together with the connecting endpoints
by at most $rk$ tree edges, on at most one more vertex than those edges.
On expanding the ball, choose one reaching edge per new vertex. It has
an old endpoint and cannot serve a second new vertex. When attaching
a subset, charge only genuinely new edges. This proves the certificate
even for singleton endpoints. If more edges than vertices lie in a
ball, two edges outside the tree and the connecting paths from their
at most four endpoints give positive excess on at most $4r+2$ edges.

Otherwise the next ball has cardinality at least $(1+1/D)$ times the
current cardinality, since it contains all incident edges. Integer
growth gains at least one per step, and every $D$ steps at least
double the size. At radius $(j+1)D$ this forces $2^jD$ vertices,
exceeding the original edge count. Here $e\le2^{3J}$ and $De>12n$.
The search therefore finds positive excess.

After choosing $W$, delete it and identify its endpoints at a single
new vertex. Residual endpoints plus the old endpoints number at most
the initial vertex count plus one. On lifting, newly charged vertices
inject into the contracted endpoints by the uncollapsed names. Hence
one unit of excess is gained without paying again for old endpoints.
`accumulate` uses the stronger slack $(D+1)(|V|+k)<D|E|$ to repeat
this $k$ times. For $k=3L$, $4|V|+3e\le4|E|$, $|E|\le3n$ and
$e\le n$, the checked cost is $|W|L\le25000n$.

The report's entropy calculation is checked separately. Removing one
reverse flag leaves $\deg(v)-1$ equiprobable choices. The two flags of
a loop are distinct. `stationary` sums the incoming weights,
`entropy_chain` expands reciprocal path probabilities, and
`support_entropy` uses concavity of log. The second derivative of
$z\log(z-1)$ is $(z-2)/(z-1)^2$ on $z\ge2$, yielding
`jensen_degree`. Thus uniform oriented-edge marginals yield the growth
term $\log(D_{mean}-1)$ per continuation. The direct ball proof supplies
the graph conclusion independently of the random-walk presentation.

### From branches to a window

Use $K=\lfloor100000n/L\rfloor$ and $l=3L$. A window consists of free
raw inputs $F$, selected roots $U$ and tested heads $H$. The reads of
$F$ and all destinations of $U$ lie in $U\cup H$. The output lies
outside $U$. We require $|H|+l\le |F|\le K$ and at most $2K$ outgoing
occurrences from $U$.

Track 112's `first_merger` and `no_large_merger`, bundled by
`marked_pair`, handle arbitrary reconvergence via agreement of every
remaining signal. The new proof can bypass separate merger tests.
If at least $l$ raw reads repeat an owner beyond the first read at that
owner, take $l$ such extra inputs and a representative for each of their
owners. Freeze just these owners and take $U$ empty. This window costs
at most $2l$ free reads, including any dummy reads.

Otherwise let $B$ be the raw owners excluding the output, $G$ all
branches and $S$ the degree-two members of $B$. Then
\[
 2|B|+|G\setminus B|\le \sum_{v\in G}(f_v-1)+|S|.
\]
There are at least $n-3L-1$ owners in $B$. For each member of $S$ make
one edge between its heads, mapping every head in $B$ to a dummy.
The two heads can coincide. `select_window` derives the graph slack
from $s+e\le3n$ at $L\ge128$. For the chosen edges $U$ let $Y$
be heads in $B\setminus U$ and $Z$ heads outside $B$. Free one
representative per vertex of $U\cup Y$ and test $Y\cup Z$.
Only $|Z|$ can reduce the gain from $|U|$. The graph lemma gives the
required $3L$ surplus and $3|U|\le K$.

### Exact fiber and deterministic splitting

Pin all inputs outside $F$ to zero. The largest transcript fiber has
size at least $2^l$. Choose a representative row $y$. In the compiled
test freeze outgoing values outside $U$ at their values on $y$.
At each tested head recompute its equation and compare to its frozen
value. A passing row has a candidate trace $z$ agreeing with that of
$y$ outside $U$. Induct on the root order. The equations are explicit
on $U\cup H$. Elsewhere all free reads are absent and no predecessor
belongs to $U$, so the equation follows from the trace on $y$.
Conversely a row with the same transcript agrees with $y$ everywhere
outside $U$ by the same induction, using the transcript at tested roots.
It passes and its output agrees with $y$. This also covers a head whose
outgoing value is used again by a later selected branch.

The menu contains the shape, the frozen pin and trace bit arrays, the
three membership masks, at most $K$ raw-slot pairs and at most $2K$
source-slot pairs. `named_leaf_cost` counts occurrences, including
repetitions. `substitution` and `menu_recovery` prove exact equality
of the compiled cell and the fiber. The interpreter uses the supplied
oracle at every call. Free variation of the truth functions at large
arity would destroy the count. `menu_count` gives $2^{1000000n}$ at
the stated large sizes. `sublinear_cut` proves $K=o(n)$ and $KL\le100000n$.

We test cells on the entire table. Pinning is part of membership, so
overlaps between cubes need no allocation. Let $R$ be the unassigned
positions. Each monochromatic event on $S$ contributes zero if already
contradicted and $2^{|R\setminus S|}$ otherwise. This counts completing
words and is the usual expectation scaled by $2^{|R|}$. Child counts add
exactly to the parent. The number of signed events is less than
$2^{2^{3L}}$ and only cells with at least $2^{3L}$ positions are tested.
Initial bad mass is below $2^{2^n}$. Lexicographic assignment, choosing
the smaller child with ties fixed, leaves integer mass zero. This splits
the recovered monochromatic cell, a contradiction.

One oracle program enumerates the menu using masks and padded vectors.
For each membership test it may enumerate all $2^{32n+1}$ guessed
traces, checking the equations with direct queries. The scans over rows
and assignment stages each cost $2^n$. Weight arithmetic uses at most
$2^n+1000000n+O(1)$ bits by `label_precision`. Polynomial scans, query
writing, exact additions and bit updates per tested row are bounded by
$2^{10n}$ eventually. `description_clock` bounds the resulting product
by $2^{1000045n}$. Finitely many shorter lengths can use a default output.
The program and the threshold are independent of $A$. Since $L^2J=o(n)$,
this excludes every fixed coefficient below three. The exact endpoint
three and an all-clocks upper bound remain open.

## 2. Fixed-clock storage

Put $j=n+k+2$. In a slice meeting every coordinate cube, fix any
assignment to the first $k$ columns. For any two of the remaining $n+2$
columns, each of the four pairs must occur. In particular two such
columns differ. Their patterns inject into the binary words on that
part, so each part has at least $\lceil\log(n+2)\rceil$ rows.
Summation gives $2^k\lceil\log(n+2)\rceil$ committed rows. Below this
threshold `fresh_coordinate` supplies two distinct further fixed
columns, their bits and a filling preserving all old values. The
unfixed $n$ coordinates carry the input in order.

Take the ceiling of $(2+c)n-L-u+2\log u$ with $L=\log n$ and
$u=\log L$ in this section. `storage_capacity` lower bounds the
threshold by $2^{(1+c)n}u^2/(4n)$. For **P3-1**, at
$n=2^{2^u}$ the ceiling on the number of rows in each part is
$2^u+1$. Dividing by $2^{(1+c)n}/n$ gives
$(u^2/4)(1+2^{-u})$ before rounding the address length. This is exact
at the powers of two used for $u$ in the probe, when the unrounded
address length is integral. Further upward rounding can only improve
capacity. At $u=8$ the answer is $257/16>16$. The probe's $16$ is a
strict lower bound.

Follow the erased-tape forcing convention of 23C and 24C. Enumerate
machines at the fixed rational exponent with total active clock constants
at most $\log\log n$. Commit all direct answers used by their runs.
For a positive satisfiability query preserve one witness computation.
A negative query is answered only when no extension can make it positive.
This is a construction of an oracle and need not be an efficient search.
Erasure charges the full query length on each use. At lengths at least
$j(n)$ the accumulated commitments from computations on all inputs
through stage $n$ are therefore at most
$O_c(2^{(1+c)n}\log\log n/n)$ by geometric summation. The ceiling
schedule eventually increases by at least one every stage. Earlier
sealed slices cannot collide. At most $(\log\log n)2^n$ new storage
cells and even $2^{k+2}$ additional hits on all literal prefixes are
negligible. Apply the free-cube bound after each storage operation,
then seal the slice. Every fixed machine enters permanently at some
stage. At $c=1$ the saving is positive and smaller than $L^2J$ from
the exclusion, so the two prices do not overlap.

## 3. Static wires and paid crossings

Take $s=5N$ or $\lceil N^{11/10}\rceil$,
$a=\lceil\log(s+N+2)\rceil$, $b=(2s+1)a+4s$,
$d=\lceil\log(2b)\rceil$, $M=2^d$, $q=\lfloor\log N\rfloor$,
$Q=2^q$ and $P=M/Q$. Then $2b\le M<4b$, $Q\le N<2Q$,
$P=O(N^{1/10}\log N)$ and $Pq=o(N)$.

### Discovery and full width

Prune the connected output cone and substitute nullary constants.
A gate-output traversal discovers each gate other than the root at
exactly one pin. With $W$ physical pins and $g$ gates this leaves
$W-g+1$ names. Repeated references are still pins. Encode ordered
arities in unary, gate kinds, signs and discovery flags using a fixed
number of bits per pin. Include $g$ and a direct-output option in the
header. One can use $16W+8d$ flag bits at this scale. A decoder allocates
a gate on discovery, records references and checks acyclicity, then
evaluates in topological order. For a fixed $g$ the name alphabet has
$g+d+2$ members. A header identifies $g$, so a fixed-length padded payload
of the largest required width suffices. This count ignores depth entirely.

Put $r=\lceil\log d\rceil$, $B=d-2r+6$. For $W$ at most
$M/(B+18)$ the inequalities $4W\le B2^B$ and $2(d+3)\le2^B$ hold
eventually. With $a_g=\lceil\log(g+d+2)\rceil$, there is nothing to
save when $a_g\le B$. Otherwise set $t=a_g-B-1$. Then
$2^B(t+1)\le 2^B2^t\le 2(g-1)$, so paying the extra bits on $W$
names costs at most the $B$ bits saved on each of the $g-1$ discoveries.
This is `pointer_bound`. The total including flags is below $M$ by
`static_gap`. The binary analogue uses $g+1$ nondiscovery pointers
and has denominator $d-\log d+O(1)$.

For the depth-four construction let $B=2^{\lceil\log(d^4)\rceil}$,
$A=M/B$, $l=d-\lceil\log(d^8)\rceil$, $J=\lceil B/l\rceil$.
Make high and low minterms on the first level. For every packet and subset
make two parities, one selecting its low columns and the other its high
rows. AND the pair, then XOR all pairs. Exactly one row class matches
the selected high row in each packet. Only the packet of the actual low
column can contribute. The last packet may be padded with empty positions.
The input pins, both parity inputs, AND pins and final parity inputs cost
\[
 Ad+B\log B+AJ+J(l+3)2^l.
\]
The $AJ$ term follows by partitioning high rows once per packet.
`packet_parameters` proves this bill times $d-8r-1$ is at most $M$
under $d\ge128$ and $8r+1\le d$. Together the bounds give
$M/(d-\Theta(\log d))$ at depth four and at any greater allowed depth.
They leave the finite optimum undetermined.

**P3-2.** The [Track 112 occupancy argument](../track112_seam24c_mixed_2n_plus_nlogn_bare_cuts_and_total_evaluators/TRACK112_PROOF_DRAFT.md)
uses the majority and at most $M/128$ exceptions on $M/64$ prescribed
positions in arbitrary order. Its $7/64$ coefficient is for that partial
prescription. Full-table universality prescribes all $M$ outputs.
A favorable order does not alter which function a static circuit computes.

### Which reuses pay

On each block, substitute constant signals and discard the subcone behind
each constant stop. Absorb constant parity inputs in a flip, and constant
AND or OR inputs in an identity or absorbing output. For binary gates
count retained gates. For unbounded gates count nonconstant incoming pin
occurrences on retained gates. Distinct occurrences from a shared source
are distinct objects. Each physical object is purchased once in $S$.
For every object used on both sides pay one per cut in $X$, including
affine gates and affine pins. Every use except the first injects into a
paid cut immediately preceding it. All intervening gaps are paid as
well. Summing proves $\sum_j u_j\le S+X$. A chain of affine relays
on one varying bit realizes $P$ times its static use with no nonlinear
width. Thus once-paid bare cuts have no such aggregate implication.

### The deterministic missing word

**P2-1.** Fix any uniformly enumerable admissible family of orders first.
Use its enumeration algorithm as part of the printer. For each order
enumerate the budget vectors of total price at most $B$. Truncate entries
at $Q$ since all local words are then available. The vector count is at
most $2^{(q+1)P}$. At local price $u\le 2Q/q$, discovery codes have
length $u(q+O(1))+O(q+\log(d+2))$. A direct output and parity flip fit
in the header. Above that cutoff use the full $Q$-bit word menu.
Local evaluation and pruning yield a covering product of these lists.
Within each list, different codes for one word keep separate indices.

A `Box` associates each original position with a block and supplies a
list of local codes per block. For a prefix in original order, filter each
list by its assigned positions. Multiply the lengths and sum over boxes.
Exactly one factor splits on appending a bit, hence the two child counts
add to the parent. If the index costs $T$ bits and each local count is
at most $2^{u_j(q+c)+h}$, initial mass is at most
$2^{T+B(q+c)+Ph}$. At $Bq\le(1-\eta)M$, fixed $\eta>0$, absorb the
$Bc$ and $T+Ph$ terms in the slack by `fixed_slack`. The smaller child
rule now descends to an integer strictly below one. `counted` rules
out every covered word. There is no enumeration of combinations of block
codes. Each block list can be scanned independently. The longest local
scan costs $2^{O(Q)}$, the index costs $2^{O(N)}$, and exact integer
lengths and the number of prefix steps are polynomial. `singleton_clock`
checks the product bound. Taking $\eta=1/8$ covers $S\le s,X\le2s$
at both requested scales by `scale_bills`.

For finer slack the same optimization with $q$ in place of $d$ saves
$2\log q-O(1)$ bits per wire in the large local regime, or
$\log q-O(1)$ per binary gate. For $u\le2^{q/2}$ the raw pointer width
already suffices. The surplus at denominator
$q-\lfloor(c-1/2)\log q\rfloor$, with $c=1,2$ respectively, pays for
the index. Matching leading upper constructions use private $q$-bit
lookups. For wires insert block selectors in the high minterms and merge
the final parities. Outside the block the paired outputs stop at zero.
For binary gates mask each lookup and XOR the results. The extra
$O(P^2+P+d)$ is negligible. No nonlinear gate crosses.

The quantifier reversal fails already for one adaptive order on the
power scale. Given a proposed deterministic printer, run it, then sort
the original rows into ones followed by zeros. The permutation is
enumerable in the same exponential time. At most one block is mixed,
so the output stops on every other block. Every object has at most one
live block and $X=0$. The full-width lookup computes this particular
table at $Sd/M=1+o(1)$. Here $\log s=(11/10)\log N+o(1)$ and
$d=\log s+O(\log\log N)$, so $Sq/M\to10/11<19/20$. This violates
order-independent avoidance at $\eta=1/20$. The permutation certifies
constant stops. The circuit still computes the table in original order.

The three prefix masses can be added to include the older indexed and
normalized-cap targets. For the $1/8$ cap these cover at most
$2^{(1/4+o(1))M}+2^{(7/16+o(1))M}$ words by the earlier bounds.
Arbitrary tables on the first half of the blocks, zero on the other half,
fit the private construction at the new $7/8$ price fraction. They supply
$2^{M/2}$ possibilities. The exponential gap survives the lower-order
terms by enlarging $7/16$ slightly, giving strict enlargement in words.
The deterministic singleton for a once-paid bare cut at the two static
prices remains open.

## 4. Conditional support and actual folded counts

### Products and stabilizers

Let $F=F_p$ be a nonempty parent of cardinality $C$ with
$C^{100}2^{51l}\le2^{100b}$ at $M/128\le l\le M/64$. The lookup on
the low $d-6$ bits uses $g\le(1/8+o(1))s$ slots by $M<4b$ and
$a/d\to1$. Both folds accept direct legal addresses. Fix its records
and output pointer to obtain $C\ge2^{b-a-g(2a+4)}$. Place it separately
in the first and last $g$ records, renumbering pointers. For each record
axis one placement leaves that axis free. The projected difference span
therefore has dimension $b-a$.

Write the full-support map as $G(x)=c+Bx+Hz(x)$ with $t$ products.
On record coordinates the linear map obtained by freeing $z$ contains
every unit vector in its range by the two placements. Hence it is
surjective there. Each image word supplies at most $2^t$ translates,
so $C2^t\ge2^{b-a}$. The product bound follows, including
$100(a+t)\ge51l$. This uses only support, irrespective of the weights
of individual outputs.

For raw rank $u$, equality of the raw homogeneous operand coordinates
forces identical product values in triangular order. The resulting
difference of outputs stabilizes the support by translation. Choose a
power-of-two bank of size $B_0=2^w\asymp s/\log s$ starting at the
next aligned gate ID after the lookup. Allow shifts only in both low
pointer fields of slots after the bank. Choose one changed field, put
the aligned address there, set the slot to project this field, and point
the output at that slot. One bank entry copies the lookup and the changed
entry complements it. The low-bit shift cannot leave this legal bank.
Neither the bank nor the output pointer changes. A nonempty parent
distinguishes the two outputs. This realizes the projection hypothesis
of `bank_stabilizer` by taking the first prescribed bit and coding every
bank entry as a copy or a complement.

For $r=2w(s-g-O(B_0))$ shift bits, choose a preimage for each support
word. Send a word and a shift to its raw address and shifted word. A
collision would exhibit a nonzero stabilizing shift. This proves
$C2^r\le2^u2^b$. Since $w/a\to1$, the lower support bound yields
$u\ge(3/4-o(1))b$. A sampler permitted to drop support need not obey
these arguments.

On the promise of the parent, patch the first newly prescribed row of a
proper extension by XOR with the aligned-bank chain. That patch preserves
the parent, and the child test equals one exactly when the chain vanishes.
The resulting polynomial is $1+\prod_i(1+\prod_j x_{ij})$. Track 112's
degree restriction theorem gives the full number of free bits, linear in
$b$. This does not bound the degree of an arithmetic quotient.

### Deterministic first exposure

There are $D=2^a$ possible output names and $16D^2$ possibilities per
gate. IDs zero and one denote constants. Raw columns come next and gate
records follow in topological order. An address at modulus $m$ is reduced
modulo $m$ or sent to zero if invalid. Both choices preserve every valid
name. Start from the output and keep a set of seen gate IDs. The greatest
pending ID is a deterministic function of these records and the starting
set. At a fresh ID enumerate both pointer fields and the truth code.
A repeated reference returns the memoized record. At most
$H=\lfloor N/a\rfloor$ distinct records may be exposed. If an unseen one
is still needed at this point, drop that branch.

`estimate_exact` proves by induction that this search sums the retained
test over precisely the full strings extending the currently exposed
records. Each fresh slot partitions a cylinder into equally sized
subcylinders. On termination all required predecessors are seen, so
topological induction gives identical output on all completions.
With $i$ records read, the weight after normalization is
$2^{-a-(2a+4)i}$. The output field is enumerated separately. Unread
disconnected records are included. Common denominator $2^b$ suffices.
The search uses at most $2^{a+(2a+4)H}$ times polynomial work,
bounded in the printer clock by `search_clock`. Subtracting the retained
mass for the constant true test from one gives the discarded mass.

### Both tails

Unfold repeated occurrences with independent fresh fields after the first
visit. Generate the original fields on first use. The distinct-ancestor
search embeds in this larger independent tree because each record is
requested using earlier observations only.

Under fallback, every earlier gate has exactly one address and all other
choices terminate. At $z=257/256$ the independent subtree generating
function is $f_i=z(1+y_i)^2$, with $y_0=0$ and
$y_{i+1}=y_i+(f_i-1)/D$. For $0\le y_i\le1$,
$4y_{i+1}+1/256\le(1+4/D)(4y_i+1/256)$.
Since $(1+4/D)^D\le e^4<81$, this closes through $i\le D$.
Markov gives discarded probability at most $5(256/257)^H$.

There is a discrete alternative to the continuous birth argument for
modular folding. At modulus $m$ the first $k$ IDs have
$k\lfloor D/m\rfloor+\min(k,D\bmod m)$ names. Thus inverse cumulative
sampling chooses an ID no larger than the uniform ID using the same
uniform variate. Couple recursively, expanding repeats independently.
Put $h=\lfloor H/2\rfloor$ and charge at most $h$ small distinct IDs.
Only the larger IDs need to be dominated.

For a uniform draw below $m$ let $X_m$ count the large nodes including
the draw if large, $p_m(i)=\Pr(X_m=i)$ and $T_m(k)=\Pr(X_m>k)$.
At $m=h$ the count is zero. Passing from $m$ to $m+1$ adds one possible
draw, whose count is one plus two independent copies of $X_m$. Its tail
at $k$ is $\Pr(X_m+X'_m\ge k)$. If $T_m(i)\le q^{i+1}$,
$q=1-h/m$, conditioning on the first child gives the upper envelope
\[
 E_k=T_m(k)+p_m(k)+\sum_{i<k}p_m(i)q^{k-i}.
\]
Since $E_0=1$ and $E_{k+1}=qE_k+(1-q)T_m(k)$, this is at most
$q^k(1+k(1-q))$. Average with the previous $m$ draws. The tangent
bound for the $(k+1)$st power at $q$ gives
$T_{m+1}(k)\le(q+(1-q)/(m+1))^{k+1}$. This is `finite_population`.
For the output draw use a dominating root at $D_1=d+2+s$ and two children.
The union bound in `two_children` gives discarded mass at most
$2(1-h/D_1)^{\lfloor(H-h)/2\rfloor}$.

These bounds decay as $2^{-\Omega(N/\log N)}$ and
$2^{-\Omega(N^2/(s\log^2 N))}$, respectively. Both exponents dominate
$a$. On every zero prefix the direct output name zero gives probability
at least $1/D$, even at lengths zero and $M$. Therefore multiplying the
absolute bound by $D$ preserves exponential decay. `zero_relative`
makes this conversion with exact integer arithmetic. At any larger fiber
of mass at least $1/B$ the analogous factor is $B$. A repeated lookup
on $\lceil\log l\rceil$ low coordinates fixes only $O(l)+a$ bits for
lexicographic lengths up to a sufficiently small constant times the
corresponding exponent. For positive parent and child estimates within
relative error $\epsilon<1$ from below, divide opposite endpoints to
get factors $1-\epsilon$ and $1/(1-\epsilon)$. This reasoning cannot
certify rare arbitrary parents at the sampler boundary.

### Exact finite counts and histograms

For $d=2,a=3$ use the four-row words $0,15,10,12$. Tabulate slot zero
by its resulting word. At slot one separate address pairs touching
slot zero. Sum the independent cases with multiplicity $1024$ for the
unexposed record. Sum the dependent cases using the first-slot histogram.
The output field uses modulus six. There are 15 dependent pairs at
modulus five, so the discarded count at one live slot is
$15\cdot16\cdot1024=245760$ in each folding.

| Folding | Zero table | Retained at one slot |
| --- | ---: | ---: |
| Fallback | 3,940,784 | 3,846,144 |
| Modular | 2,732,736 | 2,654,208 |

For $l$ rows put $R=2^l$. Fallback adds extra names to the zero bin.
Ordered independent draws, a truth code and a single-bin increment give
the exact DP. The multiset space at layer $i$ has
$\binom{i+R-1}{R-1}$ elements. Sparse bins, sorting and merging take
polynomial overhead per generated transition. Hence the exponent is
$O(\log N+\log\binom{s+R-1}{R-1})$.
The linear case fits for $R=O(N)$ by the binary sum. The power case
fits for $R=O(N/\log N)$ by raising $s+R$ to $R-1$.

For necessity, project onto at most $\lfloor(6/5)\log N\rfloor$ rows,
or $\lfloor(21/20)\log N\rfloor$ in the power case. A divergent
ratio to the stated threshold survives this cap. Build individual row
indicators and subset masks separately on the two halves. The bank
uses $O(ld+l2^{\lceil l/2\rceil})=o(s)$ gates at the capped length.
Every subsequent slot can OR two legal masks into any word. Thus all
multisets of the remaining $t=s-o(s)$ slots occur up to adding the
fixed bank. The integer inequality $a^k\le\binom nk$ for $ak\le n$
gives superlinear log size using $k=t$ in the linear case and $k=R-1$
in the power case. In the latter case $\log(t/R)\ge(1/20-o(1))\log N$.
This is a frontier for materializing all histograms. It gives no
general complexity lower bound for exact counting. Modular folding
also has the lower obstruction, but swapping gate IDs 33 and 34 at
$D=128,m=94$ preserves the histogram and changes the output weight.
