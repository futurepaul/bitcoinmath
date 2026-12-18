# Seam 31C · Same-slice collisions and superlinear mixed price

Stage 1. Paper arguments and a [standalone finite probe](probe_seam31c.py), based at `8e930a5776e0155a9e57bab58bb0bee205bf45de`. Starting points are 28C §2 (commit `69ce9671194eb85801eb2b63332f58927efa7ba8`) and 30C §§5–6 (commit `f720fc84e19f91d45ab9ea4306ad5debbf79bba5`) in the sibling checkouts. No claim of priority. In particular, the restricted SAT consequences below have easier proofs on other instance families. The issue here is whether the **range-avoidance instances themselves** force a collision.

| Result | Scope |
|---|---|
| One oracle stores whole tables with short two-party transcripts at arity $n+O(\log n)$ using $O(n)$ gates | Arbitrarily deep local computation, even reading the entire storage slice. The two sides can have arbitrary internal correlations. |
| Actual collisions | Polynomial-size AND/OR solvers of depth $o(\log T/\log\log T)$, and UNSAT verifiers with small rectangle covers on separated data. Both tests apply to ordinary Boolean 3-CNF SAT. |
| Quantitative communication obstruction | A family of ordinary range-membership instances needs $\Omega(T/\log T)$ bits for nondeterministic certification of nonmembership. A single sequential input head gives $t(s+\log T)=\Omega(T^2/\log T)$. |
| Mixed price, arbitrary fan-out, every oracle | An $\mathbf E^A$ bit excludes a product-of-arities regime including binary depth $(2-\epsilon)\log n$. With $L\ge2$ layers of arbitrary AND/OR aggregation and intervening arbitrary bounded-input computations it gives stretched-exponential price bounds, even with exceptional oracle calls anywhere. See (6)–(8). |
| Arbitrary-depth formulas and some shared DAGs | Price $\Omega(n^{2-\alpha})$ for fan-in cap $n^\alpha$, fixed $0<\alpha<1$, by (9). Raw fan-out is free. |
| Limits | No exclusion of general polynomial-time SAT, random-access logspace SAT, general $\mathrm{NC}^1$ or $\mathrm{TC}^0$ SAT. No unconditional superlinear result for unrestricted binary DAGs. A single sufficiently long oracle call precludes a uniform superlinear price bound for the unrestricted mixed model. |

Logs are binary. An occurrence of an arbitrary binary truth code costs one. A gate reading the same Boolean oracle $A$ on $j\ge1$ ordered pins costs $j$ and returns one bit. Constants, repetition, arbitrary sharing and acyclic wiring are allowed. Rate $R$ means eventual deterministic mixed circuits of $2^{o(n)}$ gates and arity $\le Rn+o(n)$ per language. A direct clock $K$ is $O(2^{Kn})$ on every path, including writing queries on an erased query tape. Use $D_K,N_K,\overline N_K$ for the corresponding deterministic, nondeterministic and complementary classes. There is no efficiency requirement on choosing the oracle or the simulating circuits.

## 1. First collision test · count cells, then keep the computation shallow

### 1.1 The equality case is a separate question

Suppose a task on $n$-bit inputs uses at most $B n^a2^{qn}$ distinct addresses across **all** rows and paths for each completed oracle. The computation between reads can be unrestricted within its clock. There is simultaneous storage for countably many such tasks at
\[
 t=\lceil\max(1,q)n\rceil+(a+10)\lceil\log(n+2)\rceil .
\]
Here $a$ is a nonnegative integer, $B\ge1$ and the rates can be fixed rationals. For each row choose an accepting computation over some allowed completion if possible, then fix the queried bits. Failure persists. Every path chosen so far still works on a common completion, so the **union** bound applies even though the paths were chosen sequentially. Deterministic machines and complements are included. The count concerns actual oracle reads, including any used to determine subsequent addresses.

At increasing $t$ process a growing initial list with total $1+B+a+\lceil q\rceil$ charges at most $\log\log t$ eventually. Active $n$ are $\Omega(t/(1+\log\log t))$, and each task occurs at most once per stage. Thus all literal charges through $t$, including $O(n2^n)$ storage bits per table, sum to $o(2^t)$ by geometric summation. Seal only through the current stage. For each table choose $4n$ distinct prefix banks on the slice, with independent XOR translations of their $n$-bit suffixes. At each draw the conditional probability of hitting a fixed bit in a given row is eventually below $1/4$. Union bound over the rows. Their pools are disjoint, so set the last free bit in each pool to give the required XOR. Count all these settings, including the other free bits used in the pools. This proves the claim. The same argument works at a prescribed stage with an aggregate $o(2^t)$ allowance, including prior commitments.

This saves a full exponent when rows share their reads. In particular $2^{(1-\epsilon)n}$ distinct reads suffice for rate one. But a complete read through positive length $r$ uses $2^{r+1}-2$ distinct cells. Taking $t=r$ leaves **zero** choices in this literal argument. Taking $t>r$ hides storage from the interpreter. A leading rate alone cannot resolve the direction of an additive gap.

There is a simple unconditional obstruction for the one-bank submodel. At length $r\ge n$ take all maps $x\mapsto A(p\Vert x)$, with $2^{r-n}$ choices. Read the same slice on every input. Take $r-n+1$ rows, assuming they fit, and output a missing word on them, zero elsewhere. A sequential sort of these prefixes takes $2^r\operatorname{poly}(r)$ time including the reads. This defeats every literal bank. It says nothing about arbitrary $2^{o(n)}$-gate decoders. Sections 2–3 give positive and negative results **at the very same slice** for stronger decoders.

### 1.2 A parallel version of the canonical history

Here and below ordinary SAT uses explicit topologically ordered netlists or a list of clauses of at most three literals with binary identifiers. Allow a delimited core and ignored padding. Repeated units on a fresh public variable can supply padding inside the list. For clauses of exactly three positions repeat a literal. Every varying data bit can occur as the sign of a dedicated unit fixing a variable. Other uses reference that variable. A binary gate equation is enforced by four clauses excluding the wrong output on each input pair. An assignment to the original inputs has a unique consistent gate extension. This gives ordinary FormulaSAT, also with balanced binary AND and OR trees of logarithmic depth, and ordinary CircuitSAT.

At cap $r=O(n)$ and gate bound $G$, pad descriptions to $h=O(G(n+1)^2)$ bits for $G\le 2^n$, and suppose $2h<2^n$. Define $F_A$ on all $h$-bit seeds by the first $2h$ row values, invalid descriptions giving zeros. A fixed interpreter uses multiplexers on previous wires and the tables through $r$. Wiring for each possible arity can be included. The size and sequential generation cost for evaluation are $2^r\operatorname{poly}(h+n)$, including scan and pointer overhead. Indeed each of polynomially many slots, pins, rows and possible arities uses a scan of at most $O(G+2^r)$ entries with names of polynomial bit length. Generate the regular multiplexer levels in indexed order. Only the data units need vary with $A$.

Use the postorder construction of [Zeyong Li, Algorithm 1, PDF p. 8](https://arxiv.org/pdf/2310.17762#page=8), [Lemmas 3.7–3.8, PDF p. 9](https://arxiv.org/pdf/2310.17762#page=9) and [verification, PDF p. 10](https://arxiv.org/pdf/2310.17762#page=10), as in 28C. In a full binary tree of height $h+2$, consecutive pairs of leaves are the halves of successive $2h$-bit integers starting at zero. In left-first postorder assign the least preimage of the two child labels, stopping at the first failure. There are more than $2^h$ distinct bottom pairs. Guess the stop, both children and the roots of left siblings passed on right turns. These $O(h^2)$ bits specify the completed forest. Every downward step applies $F_A$ and takes a half. A violation consists of malformed data, a wrong leaf, a smaller preimage in the forest, or any preimage at the stop. A path and one candidate seed suffice. Induction from the leaves verifies all earlier successes and fixes the failed word uniquely if there is no violation. Denote it by $Y(A)$.

The violation test is ordinary SAT of length $2^r\operatorname{poly}(h+n)$, including all encodings. All string manipulations outside interpreter calls can use polynomial-size Boolean circuits on strings of length polynomial in $h+n$. No run through the exponential tree is required.

* Guessing the history and accepting on ordinary UNSAT works for **either color** of a requested bit. A correct uniform UNSAT verifier of exponent $a$ gives both nondeterministic clocks for $K>aR$ using $r=\lceil R'n\rceil$, $R'>R$ and $G=2^{\lfloor vn\rfloor}$ with sufficiently small $v>0$. More precisely choose $R'+O(v)<B<K/a$ and pad to $2^{\lceil Bn\rceil}$. All choices can have rational slack.
* For a nonuniform circuit solver, compile its negated inner verdict with the guessed history as **variables** into an ordinary outer SAT instance asking for a valid history of color one. This is done separately in parallel for every row. Only the outer solver touches the varying signs as a computation on $A$. The entire inner solver is just fixed syntax in that instance. There is no expansion into an OR of $2^{O(h^2)}$ shallow tests. No prefix dependency remains. Independently guessing an arbitrary missing word for each row would fail already for the image $\{00,11\}$.

### 1.3 Live collision with a low-depth solver

Suppose ordinary 3-CNF SAT has polynomial-size AND/OR/NOT circuits of depth $o(\log T/\log\log T)$ at all large lengths $T$. Push negations to literals by computing both polarities. Take $G=2^{\lfloor n/4\rfloor}$ and $n\le r\le 2n$. The two lengths above can be padded to powers of two with exponents fixed constant multiples of $n$, uniformly in $r$. Both are $2^{O(n)}$ since the first solver has polynomial size, including conversion of unbounded gates to binary trees. Thus all $2^n$ rows of $Y$ extended by zeros have aggregate size $S=2^{O(n)}$ and depth $D=o(n/\log n)$ as functions of the table cells. Use upper bounds common to the whole range of $r$.

Here is the finite form of 30C §5 needed to permit the **exact** cap. Let $w=\lceil\log(16(S+2^n))\rceil$, $p=1/(64w)$ and $P=p^D$. Apply independent restrictions to still free variables level by level. A child decision tree of height $\le w$ gives both width-$w$ normal forms by its paths. An OR combines the DNFs, an AND combines the CNFs. By [Thapen, Lemma 1, PDF p. 2](https://arxiv.org/pdf/2202.05651#page=2), the chance of height at least $w$ after one fresh restriction is at most $(9/64)^w$ per node. The same restriction is shared by all rows. Condition only on earlier levels, and union bound over $S$ nodes. Literals start the induction. Independent restrictions leave a binomial count on the storage slice of mean $P2^r$. Chebyshev bounds failure to retain half by $4/(P2^r)$. Sample all rounds even on failure.

Choose $r=n+\lceil\log(1/P)\rceil+5\lceil\log(n+2)\rceil=n+o(n)$. Fix feasible paths to settle the rows at cost $\le w2^n$. At least $P2^r/4$ cells remain free. Take $\lceil16n/P\rceil$ aligned banks of highest free density and translate the suffix in each independently. The probability some row has no free position is at most $2^n\exp(-4n)$. Encode by XOR as in §1.1. This circuit uses $2^{o(n)}<G$ gates, including literal generation. Its arity is exactly $r$. Completing the oracle preserves every solved bit, yet this very description maps to $Y(A)$, a contradiction.

This proves an unconditional restricted SAT exclusion. In particular depths through $\sqrt n$ in this calculation fit inside the earlier $n+O(n^{7/8})$ allowance. Polynomial size at the inner level matters for the two lengths. A small-depth **instance** alone would place no such restriction on its solver. A logarithmic-depth binary parity tree can retain every unfixed variable. Thus the same switching calculation does not reach general $\mathrm{NC}^1$ or even one unrestricted XOR test.

## 2. Second collision test · unrestricted local work with limited communication

Split every positive slice by its first bit into a left and a right table. Include any empty address among the fixed data. A rectangle is a Cartesian product of sets of left and right completions. A table task at length $n$ uses finitely many cells and has a cover by at most $2^{c(n)}$ rectangles on each of which its **whole output table** is fixed. Sets need not be subcubes or disjoint. For instance $b$ bits of interaction per row, including the result, give $c\le b2^n$ by intersecting transcript rectangles. A protocol leaf is a rectangle because each message with the previous ones fixed constrains just one side. Covers for both colors of each row work too, charging the logarithm of the total number of choices per row. Shared certificates can be much cheaper.

**Storage theorem.** One oracle simultaneously stores any countable list of such tasks with $c(n)\le Bn^a2^{qn}$ at the $t$ of §1.1, using $O(n)$ gates per table and maximum arity $t$. In particular a polynomial number of exchanged bits per row gives rate one for every clock. The oracle can depend on the list. For a clock class the theorem applies to its members with this interface, including arbitrary local scans, arbitrary local parity and adaptive messages. The hypothesis is about behavior on the possible completions. A cover only of the finally chosen oracle would be vacuous.

### 2.1 Thin out concentrated coordinates

Use uniform measure on finite strings. Deficiency is minus log density. At any finite stage use a product of uniform distributions on two sets $X,Y$ with combined deficiency $D$. Extend supports with independent fair bits as necessary.

On one side fix a nonempty subset $I$ of remaining coordinates to a pattern of probability greater than $2^{-7|I|/8}$ whenever such a marginal exists. On the remaining cube the deficiency drops by more than $|I|/8$. Iterate to termination on both sides. At most $8D$ positions are fixed in total. Counting those positions back in the original coordinates, deficiency is at most $D+7D=8D$. Every marginal on $l$ of the other positions has maximum atom at most $2^{-7l/8}$. The choice of positions can depend on the rectangle. Uniformity within the resulting sets is preserved.

### 2.2 A joint decoder on a dense rectangle

Write $N=2^{t-1}$ per side. Suppose $D\le N/2^{18}$ before the previous operation. Pair corresponding positions. At most $8D$ pairs meet a fixed coordinate. A row will have $Q=16(n+1)$ pairs with fewer than $Q/4$ damaged. Choose distinct aligned prefix banks in the paired array with independent translations of the $n$ suffix bits. Provided that previously reserved positions plus the whole request use at most $N/2$, the conditional chance of damage in any next position of a given row is at most $16D/N\le1/256$. Thus failure for a row is at most $\binom{Q}{Q/4}256^{-Q/4}\le 2^{-Q}$. For several tables take decreasing $n$ so earlier banks are unions of current banks. All rows in all chosen tables have disjoint pools. A union bound suffices for the schedule below.

On each row return the inner product modulo two of its two $Q$-bit lists. This is one AND per pair and an XOR tree. Address wiring just selects constants and literals once negations are generated. Even very long individual addresses do not increase the gate count.

Here is why correlations within either side cannot spoil simultaneous storage. For a nonempty subset $I$ of rows, let $l=\sum_{i\in I}Q_i$. The selected lists on each side have point probabilities at most $2^{-7(3l/4)/8}$. For their probability vectors $u,v$ use the matrix $H_{xy}=(-1)^{x\cdot y}$ on $l$ bits. Orthogonality follows by pairing terms differing at a nonzero coordinate. Hence
\[
 \left|\mathbb E(-1)^{\sum_{i\in I}D_i}\right|
 =|u^\top H v|\le 2^{l/2}\|u\|_2\|v\|_2
 \le 2^{-5l/32}.                                                   \tag{1}
\]
Here $D_i$ is the decoder bit and $\|u\|_2^2\le\|u\|_\infty$. No independence between rows was assumed. Expanding the indicators of $M$ prescribed bits by signs gives probability at least
\[
 2^{-M}\left(2-\prod_i(1+2^{-5Q_i/32})\right)\ \ge\ 2^{-M-1}         \tag{2}
\]
whenever the product is at most $3/2$. It suffices that $\sum_i2^{-5Q_i/32}=o(1)$, as in one large table or the simultaneous schedule. This argument uses both independent sides. Marginal entropy on a single side would not justify an XOR of its own correlated positions.

### 2.3 Keep the unsealed tail rectangular

Process the increasing stages and slowly growing initial lists of §1.1. At stage $t$ intersect with a rectangle from each active cover retaining at least a $2^{-c(n)}$ fraction of current mass. This settles the tables. Apply §2.1 **once to the batch**, then §2.2. The total bank request is $\sum_n 16(n+1)2^n$ counting multiplicity. It is $o(N)$ by the $t$ schedule. Both the damage union bound and the sum for (2) tend to zero, since each active $n=\Omega(t/(1+\log\log t))$.

Seal the current slice **all at once**. The event of correct decoding can be nonrectangular. Average over complete settings of this slice under fair measure. The density of the allowed rectangle times the success probability is the average density on the remaining coordinates, counting unsuccessful slice settings as zero. Some successful setting therefore increases deficiency by at most $M+1$ from the restored rectangle. Fix it. What remains is a rectangle, since the test used only the sealed bits.

For clarity about the iteration, writing $D_t$ for deficiency **after** sealing, the crude recurrence $D_t\le8(D_{t-1}+\sum c)+M+1$ alone would be too costly. Use the following accounting instead. Retain the list of all positions fixed in restoration until their slices are sealed. Work in the free coordinates, where their removal **reduced** deficiency by at least one eighth per position. Let the potential be free-coordinate deficiency plus one eighth per such outstanding position. Intersection with the covers costs at most $\sum c$. Restoration does not increase potential. In the averaging argument use fair measure on **only the still free coordinates of the current slice**. Earlier fixed bits are already part of the decoder backgrounds. Sealing costs at most $M+1$ and drops the charge of the fixed positions there. Thus the potential is at most the cumulative cover and storage charges, $o(2^t)$ by §1.1. The number of damaged positions, including old ones, is bounded by eight times the pre-restoration potential. This proves the induction, starting with all cells free. At finite stages all constraints have finite support. Subsequent choices preserve them and every cell is eventually sealed.

### 2.4 Canonical-history collision at full coverage of the slice

Use $r=n+10\lceil\log(n+2)\rceil$ and $G=2^{\lfloor vn\rfloor}$ with small $v>0$. Split **all** read slices by leading bit. Put the two sets of data units into disjoint blocks of the ordinary instance. Everything else, including a proposed history, is public. Suppose for each history the UNSAT cases of the violation instance have a rectangle cover of log size at most $T^\beta$, $\beta<1$, on these two data blocks. A deterministic protocol also gives such covers. Guessing one history for the **whole** table gives a monochromatic cover of log size
\[
                 O(h^2)+T^\beta .                                \tag{3}
\]
Completeness and the uniqueness proof in §1.2 give coverage and monochromaticity. Malformed guesses are excluded. The rectangle cover can be entirely nonuniform.

Pad to $T=2^{\lceil Bn\rceil}$ with $1+O(v)<B$, $\beta B<1$, $2v<1$. These inequalities are simultaneous by choosing $B$ first, then $v$. For a claimed uniform time exponent $a\ge1$ and any $K>a$, also take $aB<K$. This places both bit machines inside the clock and (3) strictly below $2^n$ eventually. Section 2.3 with $q=1,a_{\rm storage}=0$ stores them at **exactly $r$**, with fewer than $G$ gates. The interpreter includes that decoder. This contradicts range avoidance. Even without a runtime promise, the cover alone is impossible. For a single length the same proof just takes one large rectangle, and needs no infinite oracle.

In fact on this family, writing $N=2^{r-1}$, a cover with log size $\le N/2^{19}$ for every history is impossible for all sufficiently large $n$. The history cost is $o(N)$, so (1)–(2) apply. One may fix all earlier slices to zero before starting. Conversely revealing one side of the remaining slice and a result bit costs $N+1$. This pins down the scale of the obstruction for the canonical table, up to constants. It also explains why an assertion that the **query set** by itself forbids compression would be wrong. Two machines can make precisely the same one-round exhaustive read. One can have an output determined locally on one side, while the canonical computation, if implemented, needs large two-sided covers. The proof leaves general polynomial-time processing of a joint table open.

## 3. Third collision test · a linear-size range test and sequential space

### 3.1 Bypass the history when one certificate suffices

Keep only the inner-product decoders in the range. At address length $t$ let
\[
 N=2^{t-1},\quad \ell=3\lceil\log t\rceil,\quad m=2^\ell,\qquad
 Q=2^{\lceil\log(16(\ell+1))\rceil}.
\]
On each side partition the $N$ cells into $Q$ equal consecutive groups of aligned $m$-bit banks. A seed selects one bank and an $\ell$-bit XOR translation in each group, shared across sides. Its length is $Q(t-1-\log Q)<m$ eventually. Compute an $m$-bit word of inner products. On every pair of tables some $m$-bit word $y$ is missing.

The grouped layout still works in every rectangle of deficiency at most $N/2^{18}$. After restoration the damaged fraction is at most $2^{-15}$. At most $Q/64$ groups have damaged fraction above $1/256$. Sample independently within each group. For $Q/4$ or more damaged positions in a row, at least $3Q/16$ would have to come from the better groups. The union bound is $2^Q256^{-3Q/16}=2^{-Q/2}$ per row. Some layout works simultaneously, and (1)–(2) with $m$ rows give every prescribed $y$ somewhere in the rectangle.

Make an ordinary instance asking whether a seed outputs $y$. For each group select all $m$ bits of the chosen bank by parallel binary multiplexer trees. Across both sides these use $2Qm(N/(Qm)-1)$ two-to-one selectors. Translate by controlled swaps along each of $\ell$ digits and take the inner products. The latter operations cost $O(Qm(\ell+1))=o(N)$. Thus there are $O(N)$ binary gates, $O(N)$ clauses and $O(N\log N)$ encoded bits. Each private bit appears in a single sign, with the other literals of the unit repeated if needed. The full topology, the public target and all variable identifiers are public. One can use general clauses of size at most three so no sign need be repeated.

For each $y$ consider any cover of its UNSAT inputs by rectangles entirely contained in those inputs. If every cover could be chosen with log size $\le N/2^{19}$, their union over $y$ would cover all pairs with log size $\le m+N/2^{19}\le N/2^{18}$. One rectangle of density at least $2^{-N/2^{18}}$ would forbid its own $y$ for **all** seeds, impossible. Consequently for some $y$ even nondeterministic communication for UNSAT costs $\Omega(N)$. The matching upper bound sends one table. Here there is no bit language assembled from unrelated missing words. Membership in the ordinary range is the SAT problem itself.

### 3.2 The computational consequence

Choose $N$ a power of two of order $T/\log T$ with a sufficiently small constant. Put $\Omega(T)$ public padding between the left and right private blocks, using repeated public units if necessary. Pad the total to $T$. The proof works for every sufficiently large padded length. For CircuitSAT use two blocks of gates outputting hardwired data and the same public check. The 3-CNF version is already a bounded-depth formula under unbounded AND/OR, and balancing the formula gives logarithmic depth with binary nodes.

Consider a sequential read-only input tape with **one** head, initially at the left, and $s$ bits of work space. Use a conventional fixed number of work tapes whose contents and head locations can be described in $O(s+\log T)$ bits, and finite control. Let $t_{\rm run}$ bound time on every branch. Simulate locally until the head reaches the other private block. Public regions can be simulated by the current party. Each handover costs a configuration, and after entering one private block a switch to the other traverses the gap. There are $O(1+t_{\rm run}/T)$ handovers. For a nondeterministic verifier, local choices can be existential. A proposed sequence of boundary configurations is feasible exactly when each party can realize its segments. This is a rectangle, and the segment checks can enforce crossing direction and a halt. No synchronization of hidden tapes or private guesses across a boundary is allowed outside the transmitted configuration. For a clocked decider a running counter, if needed, costs $O(\log T)$ in the polynomial-time regime. Larger time already suffices for the claimed bound.

At least one accepting computation on some positive UNSAT instance must reach the far block, or the acceptance relation has a one-sided cover of constant log size. Hence $t_{\rm run}=\Omega(T)$. We obtain
\[
              t_{\rm run}(s+\log T)=\Omega(T^2/\log T).           \tag{4}
\]
This excludes $O(T^d)$ deterministic SAT at space $O(T^\epsilon)$ when $d+\epsilon<2$ in this model, including fixed subquadratic time and log space. It also applies to nondeterministic UNSAT verification and gives the analogous bound on passes times configuration length for scans with bounded handovers. The two-sided communication conclusion holds independently of the machine model.

A second independent input head parked in the other block, direct indexing or storing both blocks as paid work data changes this calculation. With random access the simulation may switch at every step. Merely taking the queries obliviously in a round, or reading all cells once before unrestricted local postprocessing of the combined answers, supplies no small-cover guarantee. This is a model-specific lower bound. Neither (3) nor (4) places all of $N_K\cap\overline N_K$ in the storage theorem.

## 4. Mixed price, first escalation · a table on every restriction

Fix an integer $C\ge 4$. We construct one direct $\mathbf E^A$ language $f_C^A$ for all the exclusions below with budget $C$. Thresholds can be uniform over $A$. Large enough fixed $C$ handles any one fixed constant in the linear allowances. No restriction is put on the truth tables of $A$.

**Menu.** Include the additional syntax of §7 from the beginning. For each restriction of the $n$ raw coordinates (all $3^n$ choices), enumerate descriptions of length at most $B_C n$ for the following cells on its free coordinates.

* List some exceptional calls. For each specify its positive arity, a claimed bit and an ordered binary decision tree on free raws per pin, including constant trees. Require the actual oracle value on those pins to equal the claim.
* Describe a final ordered formula of binary truth codes and oracle calls, with decision trees at leaves, and require a specified output bit. A single tree suffices if there is no final formula.

Use unary arities with terminators, prefix node types, fixed four-bit binary codes, and $\lceil\log(m+2)\rceil$ bits per raw test label on $m$ free variables. Delimit ordered trees by their arities. Invalid records can be ignored. The length is at most
\[
  40\big(1+J+P+(1+\lceil\log(m+2)\rceil)I\big),                  \tag{5}
\]
where $J$ is exceptional pin count, $P$ final formula pin count, $I$ total decision nodes. Indeed the outer trees with $P$ edges have $P+1$ nodes, and a forest of $I$ binary tests on $b$ roots has $2I+b$ nodes. One can use three-bit types and one-bit leaf constants. Take $B_C=1000(C+1)$.

Choose a truth table splitting every listed cell of size at least $n^2$. For independent labels, the sum of probabilities of monochromatic events, counting two colors, is at most $3^n2^{B_C n+2-n^2}<1$ eventually. Choose bits successively by the smaller conditional sum. Each event costs zero after conflict and otherwise $2^{-a}$ with $a$ unfixed labels in its cell. Exact numerators over denominator $2^{2^n}$ have $2^n+O_C(n)$ bits. Even recomputing all cells and events at each step by sequential scans and direct queries takes $2^{O_C(n)}$ time. Use a default for small lengths. The menu includes **all outside settings**. A random restriction below can select its own background.

### 4.1 An elementary first consequence

Cut out a final formula of $P\le Cn$ pins, allowing the use of an unfolded tree even when the circuit shares nodes. Suppose each leaf function has a decision tree of depth at most $b$. A simple sufficient condition for exclusion is $b\log n\log\log n=o(n)$. This also applies to $P=0$. The leaf depth can be much smaller than the actual number of wires in the leaf subcircuit.

For the proof choose $m=3\lceil\log n\rceil$ uniformly located free variables and set the rest to an arbitrary word $x$. In a read-once-along-path decision tree of height $b$, the expected number of internal nodes left after pruning fixed queries is at most
\[
                \sum_{i=0}^{b-1}p(1+p)^i=(1+p)^b-1,\qquad p=m/n .
\]
Repeated tests along a path can first be removed. At level $i$ there are at most $\binom{i}{j}$ paths with $j$ deviations from $x$ by following the prescribed agreement or disagreement at each node. All deviations and the tested variable must be free. The probability is at most $p^{j+1}$ by sampling without replacement. This argument holds for every $x$, including a choice biased by other gate values. Only $O_C(n/\log(m+2))$ decision nodes are needed in some restriction under the displayed condition. Formula (5) fits. A majority output cell has more than $n^2$ points, a contradiction.

### 4.2 Weighted path depth, with no fan-out condition

Suppress unary gates by composing their constant or signed literal behavior into adjacent pins, allowing a sign bit per occurrence in (5), or pushing output negations to a signed edge. This changes the menu by a constant covered by (5). For the remaining graph let $r\ge2$ bound fan-in and $W$ be the maximum over directed paths of the product of gate arities, binary gates contributing two. Path products count occurrences even for repeated arguments. If $r\le n$ and
\[
                      r W\log n\log\log n=o(n^2),                  \tag{6}
\]
there is no such circuit of **any price** for $f_C^A$.

Unfold from the output, tracking the product $w$ of expanded arities on the current path. Expand a gate while $wr\le n$. Stop also at literals. Each leaf has weight $1/w\ge1/n$, with total weight one by splitting at each gate. Thus there are at most $n$ leaves and at most $2(n-1)$ formula pins. An unexpanded nonliteral has $w>n/r$ and can be evaluated by a decision tree of height at most $W/w$ by querying the leaves of its remaining unfolding. This proves (6) by §4.1. In particular it covers binary depth $(2-\epsilon)\log n$ for any fixed $\epsilon>0$, even with unbounded fan-out and unrestricted mixing of binary oracle calls. There is no price or multiplicative fan-out term here. With large $r$, stopping at the first product crossing can overshoot sharply. It is better to use §4.1 directly if the actual upper tree is economical.

## 5. Mixed price, second escalation · depth reduction with exceptional gates anywhere

### 5.1 The class and the price bound

Allow a final formula as in §4 and mark $g$ other exceptional oracle occurrences in the DAG, of total pin count $J$, with $J+P\le Cn$. The marked gates may depend on one another through arbitrary portions of the intervening circuit. Replace their **uses** by guessed constants, retaining their input cones. The outputs now of interest are all $J$ original pins and the at most $P+1$ formula leaves. The final formula is downstream, with no feedback. One may always omit it and take the single original output as a leaf.

For every guess allow the remaining network to have these layers, with unrestricted sharing.

1. Initial functions on the raw variables have decision-tree height at most $b_0$.
2. At level $i=1,\ldots,L$ take any ANDs or ORs of previous functions or their complements, followed by arbitrary functions each depending on at most $b_i$ of these aggregation outputs. Take $b_i\ge1$. Constants, projections, skipped layers padded by identities and signs are harmless. More generally the arbitrary functions before the last level may use decision trees of height $b_i$ on the aggregation outputs. At the last level require the stated bound on **number of arguments**.

Let $S$ bound the total number of aggregation gates for each guess. An AND or OR here can be any binary tree of those gates, with the actual binary price. Other gates or subnetworks, including arbitrary oracle gates, can appear in every intervening block. A product-of-arities bound on paths across the block suffices for $b_i$ by unfolding. It suffices to have the representations after guessing, even if the original presentation is different. When deducing price from $S$, require an actual decomposition with $S\le s$ for price $s$, or an explicit upper estimate in terms of $s$. The results below use disjoint paid aggregation trees, allowing reuse of their outputs. Signs may be regarded as free, which only strengthens the exclusion.

Put $m=g+3\lceil\log n\rceil$, $w=g+\lceil\log(8(S+1))\rceil$. For $L\ge1$ a sufficient condition for impossibility is
\[
 \boxed{\quad
 128\cdot 64^L \left(\prod_{i=0}^L b_i\right)
 w^{L-1}(g+1)m\lceil\log(m+2)\rceil\ \le\ n .\quad}              \tag{7}
\]
For $L=0$ use $128 b_0 m\lceil\log(m+2)\rceil\le n$, with no $g+1$ or size factor. No condition involves fan-out. In particular with $L\ge2$ fixed, $S\le s$, product of the $b_i$ at most $n^\alpha$ and $g=O(1)$,
\[
 \log(s+2)=\Omega_{C,L}\left(
    (n^{1-\alpha}/(\log n\log\log n))^{1/(L-1)}\right)
                                                                    \tag{8}
\]
for fixed $\alpha<1$ (the constant can also depend on the bound on $g$). This is a superpolynomial price result. For $g\le n^\gamma$, (7) excludes prices through $2^{n^\sigma}$ whenever
\[
             \alpha+2\gamma+(L-1)\max(\gamma,\sigma)<1 .
\]
For example take three aggregation layers, $g\le n^{1/10}$, product at most $n^{1/5}$ and $\sigma=1/4$. The sum is $9/10$. The exceptional pins may be split among polynomially many gates, including gates above and below an aggregation. The ordinary blocks may themselves contain many oracle pins with no combined linear allowance. A simpler two-layer case permits a linear-arity final oracle on top of DNFs of arbitrary functions on $\le n^{1/3}$ raw bits. It requires $\log(s+2)=\Omega((n^{2/3})/(\log n\log\log n))$. Choosing the final oracle as the whole final formula just charges its pins once.

### 5.2 Switch all but the last level uniformly

For the first aggregation use survival probability $1/(64b_0)$, and for each subsequent one $1/(64wb_{i-1})$ at level $i$. Sample all masks in advance, giving unretained variables independent fair values. Through level $L-1$ demand height below $w$ for every aggregation under every guess. The next block composes at most $b_i$ such trees along a path, of height at most $wb_i$ altogether. Use the width argument and the switching lemma of §1.3. The total failure probability before the last level is at most $2^g S(9/64)^w<1/8$. The final mask, included in the sampling, leaves a binomial number $N'$ of live raws with mean
\[
       \mu=\frac{n}{64^L w^{L-1}\prod_{i<L} b_i}.
\]
The chance of $N'<\mu/2$ is at most $4/\mu$. No independence of the switching and survival events is used. By (7) there are enough live variables to select $m$ even at half the mean.

### 5.3 The last level only needs an average over pins

The final level is charged differently. A uniform upper bound on the maximum over $S$ gates would lose an extra factor close to $\log S$.

Condition on any successful earlier rounds. For each of the $J+P+1$ possible pins or leaves and each of $b=b_L$ argument positions, take the maximum $H_j$ of the last switching heights at that position over the $2^g$ guesses. Pad missing arguments by constants. The gates at the position may differ with the guess, but they are fixed before the last restriction. Thus
\[
                       \Pr(H_j\ge u)\le \min(1,2^{g-2u}).
\]
The represented bit at this pin for any guess has a tree of height at most $\sum_{j=1}^b H_j$. Repeat queries along a path can be suppressed. At this point different occurrences need not have independent trees.

When $N'\ge\mu/2$, take a uniform assignment $x$ of the live variables and independently choose $m$ of them to remain free, pinning the rest to $x$. Use the **actual** exceptional bits of $x$ as the guess. The calculation of §4.1 applies conditional on the last restriction and on this particular $x$, with $p=2m/\mu$ as an upper bound. It gives expected cost at a pin at most
\[
             (1+p)^{\sum H_j}-1\le b^{-1}\sum_{j=1}^b ((1+p)^{b H_j}-1).
\]
Hence no union bound over guesses is needed in this pruning step. Set $a=(1+p)^b$. By (7), $pb(g+1)\le1/(64\lceil\log(m+2)\rceil)$. Summing the tails gives
\[
 \mathbb E(a^{H_j}-1)
 \le a^g-1+(a-1)a^g 2^{-g-2}/(1-a/4)
 \le 8pb(g+1).
\]
Indeed $a^g\le\exp(pbg)<2$, $a^g-1\le2pbg$, $a-1\le2pb$ and $a<2$. Bound the cost by zero on a survival failure, taking this expectation **without conditioning on survival**. Similarly give zero cost to earlier failures. Thus the expected total number of decision nodes on successful trials, with failure assigned zero, is at most $(Cn+1)/(8\lceil\log(m+2)\rceil)$. With probability at most $1/8$ it exceeds $(Cn+1)/\lceil\log(m+2)\rceil$. For $L=0$ take $\mu=n$ and use §4.1 directly with height $b_0$ for each pin and guess, giving the same bound. No randomness at an earlier stage is needed in that case.

### 5.4 Preserve the fiber, including the checks

Conditional on the final free coordinates and their outside assignment, the remaining $m$ bits of $x$ are uniform. There are at most $2^{g+1}$ vectors of actual exceptional values and output color. The probability of landing in a fiber of size below $n^2$ is at most $2^{g+1}n^2/2^m\le 2/n$. This uses the unconditioned choice of $x$ on the cube. Do not condition on the tree size before applying this bound. Together with the earlier failure bounds there exists a successful trial of small description length and a heavy fiber.

For that trial list the pruned trees computing the exceptional inputs with uses replaced by guesses. Require equality at **every marked oracle gate** against its guessed bit. Include the final formula evaluated on its pruned leaf trees and require its color. These conditions hold precisely on the desired fiber. One direction substitutes actual bits, and the other follows by induction in topological order, restoring each marked gate as encountered. The guess bits can be baked into the trees and need only be listed once for the equality tests. The number of decision nodes just proved makes (5) less than $B_C n$. The menu splits this heavy monochromatic cell, a contradiction. This proves (7).

In particular this proof can pay the fixed backgrounds of $\Theta(n)$ **total** exceptional pins, including repeated and constant pins. It uses no cut order, separator, or independent placement of wires. For low-depth aggregation the power $1/(L-1)$ comes from retaining the last level as random trees. The argument gives sufficient conditions. It establishes no general optimality result for the functions $f_C^A$.

## 6. Third mixed escalation · adversarial tests and genuine limits

1. **Raw thinning fails at computed pins.** Make a binary parity on all raws and feed the same result to all $j$ pins. Take the oracle to distinguish the two uniform strings. Leaving even one variable free keeps all $j$ pins nonconstant. Under Bernoulli survival $p$ the expectation is $j(1-(1-p)^n)$, in contrast to $pj$ on distinct raw pins. More generally even if one raw feeds every pin the survival indicators can be identical. Neither independent pin concentration nor erasing the oracle's literal backgrounds is valid.
2. **Exceptional answers cannot just be announced.** With a single lookup at the output an unchecked guess already supplies either answer on the whole cube. The probe tests the equivalence of the checked fibers with direct evaluation and separately counts errors when checks are omitted. A table fixed independently of $A$ can itself be stored at arity $n$ using the identity wiring. The menu's oracle dependence is necessary in this class.
3. **A single unrestricted lookup suffices for a counterexample.** Fix *any* direct deterministic machine of clock $K$. At stage $n$ take $r=\lceil(K+3)n\rceil$. Run every row, using existing commitments first and fixing all further reads consistently. The cumulative count of computation and storage commitments is $O(2^{(K+1)n}+2^n)$, including any reads made in advance at length $r$. There are $2^{r-n}$ disjoint prefix banks. Some bank has no commitments. Put all $2^n$ answers there. Fill unused cells after all stages or seal below each completed $r$. Ignore finitely many initial stages. Every row stays correct and the chosen oracle admits price $r$ with a single depth-one gate. Thus restricting only depth, number of calls, fan-out or number of oracle layers, while admitting all constant multiples of $n$ as arities, cannot give the requested uniform superlinear separation for a fixed direct $\mathbf E^A$ machine. This example changes the linear allowance with the machine. For (7) the machine is chosen **after** fixing $C$.
4. **Large aggregation regimes.** Even with no oracle, depth-two unbounded AND/OR with literals represents every table by its DNF in price $O(n2^n)$ after binary expansion. The power of $\log S$ in switching has a further test. Parity on $b^{L-1}$ inputs has depth $L$ AND/OR circuits of size $2^{O_L(b)}$ for fixed $L\ge2$. Compute both polarities on groups of $b$ by DNF and CNF. At the next stage use a parity DNF of group outputs with the lower formulas in CNF, merging the adjacent ANDs, and dually for CNF. Iteration adds one level each time. Parity retains decision depth equal to the number of free variables. With $g=0$ and all $b_i=1$, a universal reduction to tiny trees at asymptotically larger polynomial exponents of $\log S$ would have to confront this example. This tests the simplification method. It gives no such upper bound for the constructed language.
5. **Unrestricted DAGs remain.** If the ordinary binary part is unconstrained and there are no oracle gates, a superlinear result even in that special case would give an ordinary $\mathbf E$ superlinear circuit lower bound by taking the zero oracle. Here (6) limits products along paths, and (7) limits the computation between aggregations after the exceptional uses are replaced. Neither hypothesis follows from bounded oracle depth.

## 7. Fourth mixed escalation · unbounded depth and unequal fan-outs

Here is the second syntax for the splitter of §4. It provides a price bound for formulas with polynomially growing oracle arity and a sufficient condition for DAGs. The starting observation about reachable fan-out excess is related to 28C §1, equation (5) there.

Keep the $g$ guesses, $J+P\le Cn$ and terminal pins of §5.1. Replace the uses of the marked gates by constants and consider the residual DAG supplying the terminals. Count terminal occurrences in fan-outs. Let $R_0$ count raw uses. For each residual gate $v$ let $f_v$ count its outgoing occurrences and $d_v$ count distinct raw ancestors, ignoring the substituted edges. Let $r\ge2$ bound residual arities. There is no depth or aggregation hypothesis. With $m=g+3\lceil\log n\rceil\le n$ define
\[
 U=\frac{m}{n}R_0+\sum_v(f_v-1)_+\min(1,md_v/n),\qquad
 \lambda=\log(n+2)+\frac{r}{\log(r+1)}.
\]
Then every such computation of $f_C^A$ satisfies
\[
                            \lambda U=\Omega_C(n).                \tag{9}
\]
The minimum in this charge saturates on a shared gate, however many raw ancestors reach it. Only the surviving mergers below need a table or an oracle address.

Choose a uniform $m$-set of free raws, and mark all reachable occurrences, allowing multiple active pins even if their signals coincide or cancel. Write $a_v$ for the number of active inputs to a reached gate. Summing its consumption and production of active wires gives
\[
 \sum_{\rm reached}(a_v-1)+\#\text{active terminals}
 \le \#\text{uses of free raws}+\sum_{\rm reached}(f_v-1)_+ .
\]
The right side has expectation at most $U$, by the union bound on reaching each gate. Take a set realizing at most $U$ and any outside setting. This marking works for **every** guess. Some actual vector of exceptional bits and color has a fiber of at least $2^{m-g-1}\ge n^2$ eventually. Use that guess.

Replace all inactive signals by their values under substitution. Contract gates with one active input to a constant or a signed reference, allowing free reuse. For a merger with $a\ge2$ active pins out of $j$ keep the ordered list of the $a$ references and take the cheaper of two data records.

* Use the original gate with the other pins fixed, paying $O(j)$ bits for the mask, arity and constants.
* Use its explicit truth table in the $a$ ordered arguments, paying $O(2^a)$ bits. This allows every possible oracle background when few pins remain.

For $r\ge2$, $\min(r,2^a)=O((a-1)r/\log(r+1))$. For $a\ge\frac12\log(r+1)$ use the first term, adjusting a constant for bounded $r$. Otherwise use $2^a\le\sqrt{r+1}$ and $\log(r+1)=O(\sqrt r)$. Also $\sum_{a_v\ge2}a_v\le 2U$. If $\lambda U=o(n)$ the total merger count is $o(n)$, so all signed references to free raws, constants or earlier mergers cost $O(\log n)$ bits each. Terminal data need a constant-size type per position plus references only on active positions. Encode the mergers in topological order with unary active arities and data type flags, then supply the terminal values in order. The extra cost is $O(\lambda U)$ beyond the $O(Cn)$ fixed syntax, with the same ample $B_C$ in §4. One tag distinguishes this syntax from (5). Testing the cell still takes $2^{O_C(n)}$ time. As in §5.4 check each exceptional gate at its actual arity. The fiber would be split. Applying this contradiction to any sequence with $\lambda U/n\to0$ proves (9) uniformly.

For $g=0$ and internal fan-out at most one, $R_0\le2s+1$ gives
\[
                  s=\Omega\!\left(\frac{n^2}
                      {\log n\,(\log n+r/\log(r+1))}\right).
\]
Thus for any fixed $0<\alpha<1$ and $r\le n^\alpha$ the price is $\Omega(n^{2-\alpha})$, even with unbounded raw fan-out and unrestricted depth. At $r\le n/\omega(1)$ this is superlinear by the displayed bound (split at $\sqrt n$). Total oracle price need not be linear. The result persists for DAGs with $\sum_v(f_v-1)_+\min(1,md_v/n)=o(n/\lambda)$ at $g=0$. At linear $r$ the formula bound can fall to linear. No extension through that endpoint is asserted.


## 8. Reproduction and limits of the checks

Run from the checkout root.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_31c_live_pincer_collision_and_superlinear_mixed/probe_seam31c.py)
~~~

The script uses integers and rational numbers, exhaustive finite cases and deterministic draws seeded with 310031. It rejects optimized mode and checks the resource settings. It needs no other project file.

| Check | Observed finite results |
|---|---|
| Rectangles and restoration | 5,042 sources, 114 Walsh bounds and 152 point masses. Of 40 damaged layouts, 34 had full support. Eight two-stage sealing operations carried eight fixed bits in total across stage boundaries. |
| Encoding | Eight interactive transcript cases with a successful seal. 256 successful sparse-read layouts and 128 obstructed ones. 4,096 exhaustive escapes from literal banks. 32 adequate joint layouts out of 224. 6,400 grouped decoder comparisons plus six large integer budgets. |
| History and ordinary SAT | 36 accepted histories checked against direct postorder. Rejection counts of 34,033 for leaves, 16,656 for smaller seeds and 27 at the stop. In the small two-bank test the largest fixed-history rectangle had 36 of 256 pairs, and the largest fixed-word rectangle had 48. The ordinary clause test had 412 satisfiable and 612 unsatisfiable cases. |
| Clocks and communication | 4,092 one-head runs. 1,435 passing and 165 excluded tuples on a rational clock mesh with an illustrative $12v$ overhead. The asymptotic proof chooses slack for the actual polynomial template independently of this mesh. |
| Switching and congestion | 4,374 weighted canonical restrictions, 729 successive restriction pairs, 152 feasible and 360 unavailable shallow layouts, 11,520 conditional tree averages, 240 tail calculations. 47 passing and 97 excluded depth budgets. |
| Mixed simulation | 5,120 point tests in 640 groups with 1,971 false positives if equality checks were dropped. The small splitter had 32 distinct heavy cells and initial mass $7/16$. Of 240 DAG unfoldings, 89 repeated frontier nodes. |
| Counterexamples and routing | All six raw positions in the duplicated parity example, 256 literal tables, 62 oracle-dependent rows and 3,152 parity-layer evaluations. Restricted routing reproduced 10,920 rows using 7,937 full records, 795 local tables and 3,802 unary contractions across the tested circuits and masks. 130,816 arity-cost comparisons. |

The small tests use scaled dimensions. They check the witness predicates, masks, encodings, arithmetic and failure cases, not the infinite oracle construction or the asymptotic theorems. In particular the finite splitter enumerates a small family of cells on four raw bits. It does not run the exponential machine at the theorem's threshold. The strongest claims to review independently are the outstanding-position accounting in §2.3 and the order of conditioning in §§5.3–5.4. The two collisions both use structural restrictions on the solver. The step from small distinct-read counts to arbitrary joint processing of the exact storage slice remains unavailable.
