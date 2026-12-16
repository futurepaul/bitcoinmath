# Seam 26C · A final segment past three, affine measurements and two folded tails

Base `cd5f345cbc8439162ed4c465ac9b5f529ca1aa98`. The starting points are [25C](../seam_25c_universal_mixed_constant_charged_cuts_and_folded_counting/SEAM_REPORT.md) §§1–4, [24C](../seam_24c_universal_mixed_5n_oracle_and_nonlinear_cut_lists/SEAM_REPORT.md) §§1, 2, 4 and [23C](../seam_23c_escaping_ordered_covers_and_5n_oracles/SEAM_REPORT.md) §6. The [probe](probe_seam26c.py) is finite evidence. All arguments below are independent of external conjectures. No priority claim. Logs are binary except $\ln$, and asymptotic statements are eventual.

| Attack | Verdict | Extent |
|---|---|---|
| 1a | **ESCALATE** | For every fixed positive integer $D$, one direct-query machine beats $3n+D n/\lceil\log n\rceil$ at every sufficiently large length for every $A$. In particular take $D=1$. |
| 1b | **ESCALATE** a necessary condition, **MUTATE** existence | Even direct all-clocks containment at any common constant forces dense scales of failure of polynomial algorithms for ordinary circuit SAT with only $\lceil\log T\rceil\lceil\log\log T\rceil$ inputs at encoding length $T$. |
| 2a | **ESCALATE** a simultaneous singleton for a rank restriction, **MUTATE** the bare singleton and list | Rank loss by a sufficiently large constant on the block matrix suffices, with arbitrary affine changes of the whole word. A separate obstruction applies to tests by linear equations up through $(1-o(1))sd$ independent answers. |
| 2b | **KILL** full coverage at either price | The linear measurement threshold is sharp to leading order even with zero nonlinear crossings. Full coverage at the higher asymptotic scale $M/d$ is consistent with failure at both actual budgets. |
| 3a | **KILL** a class of routing reductions, **MUTATE** unrestricted hardness | At rank $t=\Theta(M)$ within (4), every consistent linear prescription has mass at least $2^{-t-o(t)}$. This limits even unions of many routed subcubes. |
| 3b | **ESCALATE** both estimators, **KILL** their universal relative extension | The new discarded exponents are $\Theta(H\log(s/H))$ and $\Theta(H\sqrt{H/s})$, respectively, $H=\lfloor N/a\rfloor$. Both are tight even for error on zero for the specified procedures. They miss every indicated shrinking-walk parent. §3.5 gives a conditional way past this limitation. |

## 1. Mixed oracle circuits

Use arbitrary binary truth codes at cost one, and $A_j$ on $j\ge1$ ordered pins at cost $j$, one output bit. All gates may feed any later gates. Constants, repetition and fan-out are allowed. One Boolean oracle supplies all occurrences. Price $\le s$ defines $W^A(s)$. Direct $\mathrm E^A$ allows a deterministic $2^{O(n)}$ clock including query writing. Nonuniform netlists need no uniform method of discovery.

### 1.1 Keeping the last unmarked branches

**Theorem 1.** Write $L=\lceil\log n\rceil$. For each fixed positive integer $D$ there is one deterministic machine $T_D$ and a threshold $n_D$ such that
\[
 \forall A\ \forall n\ge n_D:\quad
 (T_D^A)_n\notin W^A(3n+D n/L).
\]
Its time is $2^{O_D(n)}$. One can dominate any fixed real multiple of $n/\log n$ by increasing $D$. There is no union of unbounded $D$ inside this machine.

The incidence estimate of 25C gives no positive excess at price three. Merely asking for a subgraph of higher positive excess need not help, as even a path has none. The change is to **compute** a final segment of unmarked branches inside the cell test. Its heads can be removed from the multigraph for the price of one output bit, even if the segment has outgoing edges to marked branches earlier or later than other selected vertices in the ordering. Such edges go forward in circuit time. Any extra fan-out that could make the segment expensive already improves the original incidence estimate.

**Two tests fixing the private variables.** For each ordered triple of distinct raw inputs $x,y,z$ require a restriction giving $(1-z)x+zy$. All raw inputs are essential. For every $k_0=\lceil\log(10n)\rceil$ raw set require another restriction outside all unary postprocessings of one $A_j$, $j\le4n$, with all pins fixed except at most $k_0$ pins each fed by a unary map of one free variable. The number of tables is at most
$4(4n+1)2^{4n}(1+16nk_0)^{k_0+1}<2^{2^{k_0}}$.
This overcounts by allowing a choice of arity, background bits, and a list of pin changes. A gap is obtained by enumeration and sorting. Disjoint allocation with the other tests is addressed below.

Suppose a circuit of price $s_0\le3n+D n/L\le4n$ computes the required word. Prune everything outside the output cone and henceforth use $s_0$ for the remaining price. With $g$ oracle gates and $c$ constant pins,
\[
 \sum_{\rm branches}(f-1)+c=s_0-g-n+1.                         \tag{1}
\]
Here $f$ counts outgoing occurrences, and branches have $f\ge2$. Sum all fan-ins and subtract one for every nonoutput gate and every raw variable. The output is an internal gate.

Start a mark at each raw variable. Stop a single mark at a branch (including a raw branch) or the output. Otherwise forward on the unique wire. At a gate receiving two or more continuing marks stop all of them before checking fan-out, calling this a merger. If there are two mergers, choose $x,y$ at the earlier and $z$ at the later one in topological order. All influence of $x,y$ passes through the earlier merger and $z$ cannot reach it, by uniqueness until its own stop. On the triple restriction the two answers as $z$ varies would therefore have at most two possible pairs as $x,y$ vary. The required four pairs contradict this. At a merger with at least $k_0$ marks, free $k_0$ of them. Their paths to the merger are unique and disjoint. Side signals into those paths and the other merger pins are constant on this cube, and the final result is unary in the merger. This violates the second test, since the merger must then be an oracle gate. Thus at least $n-k_0$ branches are singly marked, allowing one single mark at the output.

Keep the branches and the output. At each kept gate make its formula through nonbranches, stopping at raw variables, constants and other kept vertices. These formulas partition the gates by unique outgoing occurrences at nonbranches. A raw branch has its own one-leaf formula. Every outgoing occurrence from a branch has one head, the kept vertex whose formula uses it. Each singly marked branch has its own private raw variable read only in its formula. This includes a raw branch itself. The private variables are all distinct. Other inputs will be pinned.

Let $B$ denote the set of these singly marked branches, $S\subseteq B$ those with exactly two outgoing occurrences, and $T$ all remaining kept vertices outside $B$, **including the output**. Put $m=|S|$, $v=|T|$. Define the extra fan-out
\[
 F=\sum_{\rm branches}\big(f-2-[u\in B\setminus S]\big)
\]
where $u$ is the branch summed over. Equation (1) gives
\[
 2|B|-m+v-1+F+c=s_0-g-n+1,\qquad
 m-v\ge F-Dn/L-2k_0-2.                                        \tag{2}
\]

**Small excess extraction.** In a multigraph of at most $n$ edges with excess at least $2n/L$ one can select at most
$(4L+1)(64L^2+2)=o(n/L)$ edges of excess at least $4L$. Excess is edges minus used vertices. Extra isolated vertices in a lower bound do no harm.

Here are details to cover uneven degrees. With excess still at least $n/L$, prune vertices of degree zero and one. Excess does not decrease. The remaining $v'$ vertices and $m'$ edges have minimum degree two and average degree $b_0\ge2+1/L$ since $v'\le 2n$. Count nonbacktracking walks of $r=16L^2$ edges, distinguishing orientations of loops. A uniform initial oriented edge followed by uniform choices excluding the reverse stays uniform on oriented edges at each step. Each possible next oriented edge from $x$ has $\deg(x)-1$ eligible predecessors each contributing $1/(2m'(\deg(x)-1))$. The log of the walk count is at least
\[
 \log(2m')+(r-1)\sum_x\deg(x)\log(\deg(x)-1)/(2m')
 \ \ge\ \log(2m')+(r-1)\log(b_0-1).
\]
The first inequality follows by averaging log reciprocal walk probability and using concavity of log. The second uses convexity of $x\log(x-1)$ for $x\ge2$ by differentiation. Since $(1+1/L)^L\ge2$, the count exceeds $3(v')^2$. Some ball of radius $r$ has at least two edges outside a shortest-path tree. Otherwise a walk from its center is confined to a tree or unicyclic graph. For fixed endpoints there is at most one simple tree route avoiding the cycle and at most one route of the prescribed length per orientation using cycle edges. Access and exit through trees are forced and the length determines the winding. This covers a double edge or a loop as well. The two extra edges and the tree paths to their ends have excess one in at most $4r+2$ edges.

Accumulate such sets, deleting all chosen edges and identifying all used endpoints to one vertex before each new extraction. On the contracted vertex set including possible isolates, remaining excess is the original minus the chosen excess minus one when nonempty. While short of $4L$ it is at least $n/L$ eventually. A lift adds at most as many new vertices as the chosen contracted subgraph has vertices, so the gain is at least one. This proves the selection bound.

**Choice of the final segment.** Set $a_0=\lceil (D+4)n/L\rceil$. If $F\ge a_0$, let $R$ consist of the output alone. Otherwise let $R$ consist of the last $\min(a_0,v)$ vertices of $T$ in a topological order restricted to $T$. Thus all heads out of $R$ are in $R$ or $B$, and
\[
 |R|\le a_0,\qquad \sum_{u\in R} f(u)\le 3a_0
\]
with $f=0$ for the output. If $R=T$ and $F<a_0$, take any $4L$ vertices $U$ of $B$. Their total fan-out is at most $12L+F$. Otherwise make the graph on $T\setminus R$ and a dummy point, with one edge for each $u\in S$ joining its two heads and mapping every head in $R\cup B$ to the dummy. By (2) its excess is at least
\[
 m-v+|R|-1\ \ge\ F+|R|-Dn/L-2k_0-3\ \ge\ 2n/L .
\]
Choose $U\subseteq S$ by the extraction. Its members have exactly two occurrences each.

In both cases take the heads out of $U\cup R$, keeping as $Y$ just those in $B\setminus U$ and as $Z$ just those in $T\setminus R$. The latter can only be reached in this one step from $U$. Thus
\[
 |U|-|Z|\ge4L,\qquad
 |U|+|R|+|Y|+|Z|+\sum_{u\in U\cup R}f(u)\le K,\qquad K=20a_0.  \tag{3}
\]
The second bound uses $|Y|+|Z|\le\sum f(u)$ over $U\cup R$, and the extraction size is eventually $\le a_0$. The first case $R=T,F<a_0$ has $Z$ empty. This also covers a circuit with almost all private branches of fan-out three.

**Menu and contradiction.** Give every set of at most $K$ free raw variables one dedicated cube. For a cube of $k$ variables enumerate lists of at most $K$ ordered roots, each a formula or leaf, with at most $4n$ gates and $8n$ pins in total. Leaves are constants, free raw variables or earlier root names. Allow $2K$ nonconstant leaf occurrences altogether. Use binary truth codes and actual $A_j$. Each root can have a prescribed output bit or be unchecked. A cell consists of the assignments satisfying all checks.

Preorder types, unary arities, constant leaves and truth bits cost $O(n+K)$ bits. Root boundaries and named leaves cost $O(K\log n)$ more. Thus at most $2^{O_D(n)}$ lists need be scanned. Split every cell of size at least $2^{3L}$ by labeling its points with both bits. Indeed for independent labels the sum of monochromatic event probabilities is at most $2^{O_D(n)+1-2^{3L}}<1$. Assign labels successively taking the smaller conditional expectation. For either forbidden label on a cell the contribution is zero if contradicted and otherwise two to the negative number of still unassigned points there. The two child expectations average to the parent. Common denominator $2^{2^k}$ and the sum need $O(2^k+O_D(n))$ bits. At the end the number of violations is an integer below one.

Allocate all these cubes and the earlier tests disjointly. Since $K=o(n)$, $\sum_{i\le K}\binom ni\le(en/K)^K=2^{o(n)}$ eventually, with $e$ Euler's number (weight the binomial expansion by $(K/n)^i$). Total points are $2^{o(n)}$. For each next cube a prior point excludes one outside setting among at least $2^{n-O(K)}$, so greedy allocation works. Even repeated scans, recomputing every cell on each assignment step, writing queries, exact arithmetic, sorting and building the entire output fit $2^{O_D(n)}$. Use zero outside the cubes and a fixed default on any small exceptional lengths, with a sufficiently large exponential cutoff.

Free the private variables of $U\cup Y$. Record the bits at $Y\cup Z$ **and at the output**. Some transcript has a fiber of size at least $2^{|U|-|Z|-1}\ge 2^{3L}$. Replace outgoing signals at $Y\cup Z$ by their guesses. Every vertex outside $U\cup R\cup Y\cup Z$ is constant under this intervention by topological induction. There are no free reads there and every outgoing edge from $U\cup R$ stays within the retained set. Keep precisely these four sets of roots in order, substituting the outside constants and frozen signals. Name the earlier roots from $U\cup R$ as needed. Check the **computed** values at the frozen heads and output. By the same induction an actual row of the transcript passes, and every passing row agrees with the original circuit throughout. Thus the cell is exactly the monochromatic fiber. The nonconstant leaves count at most the free reads plus outgoing occurrences of $U\cup R$, covered by (3). Formula disjointness supplies the other bounds. This contradicts splitting and proves Theorem 1.

This answers exact three. A final segment of $\epsilon n$ arbitrarily wired roots would have a naming allowance of order $n\log n$ in this argument. The proof gives neither a larger leading coefficient nor a superlinear price. The normalized exponent-one upper construction of 25C has no conflict with a machine of a larger fixed clock.

### 1.2 All clocks and a sparse-input SAT consequence

**Theorem 2.** Suppose there is a single $A$ and a common $C$ with $\mathrm E^A\subseteq W^A(Cn)$ eventually per language. Consider the ordinary language of satisfiable explicitly encoded Boolean circuits of bit length $T$ on at most
\[
                       b_T=\lceil\log T\rceil\lceil\log\log T\rceil
\]
inputs, with a minimum size convention $T\ge4$. Allow arbitrary trailing zero padding after a self-delimiting encoding. For **each** deterministic polynomial-time algorithm $P$ there is an integer $k\ge1$ such that for every sufficiently large integer $t$, $P$ errs on some valid instance between $t$ and $t^k$ bits inclusive. Thus this explicit ordinary NP problem, decidable deterministically in $T^{O(\log\log T)}$ by enumeration, is outside P. In particular the collapse implies $\mathrm P\ne\mathrm{NP}$. The dense-scale conclusion concerns errors, with no asserted density of bad inputs within any one length.

**Proof.** Increase $C$ to an integer. Choose a computable fixed padded length $h=O_C(n\log(n+2))$ to encode every netlist of the indicated price by topological records, flags and $O(n)$ pointers for all pins. Invalid strings give zero. Read all slices through $Cn$ by direct queries. On the first $h+1$ inputs the $h$-bit evaluator is an ordinary explicit circuit of size $2^{O_C(n)}$. For instance unroll the polynomial-in-the-expanded-data deterministic interpreter with a separate configuration for each step, selecting lookup cells by equality gates and ORs. The clock bounds the number of tape positions needed, and each update costs a polynomial in that clock. Use the same construction for polynomial-time algorithms below.

For $y$ of length $h+1$ build an inner SAT instance with $h$ inputs asking if some description gives $y$ on those positions. Choose one integer $B$ so large that at $t_n=2^{Bn}$ the instance fits, padded to exactly $t_n$, and $h+1\le b_{t_n}$. The length can be independent of $y$. On a proposed prefix of the missing word, form an outer SAT instance on $h+1$ inputs checking the prefix and **rejection by $P$** of the inner instance generated from the guessed $y$. This uses polynomial size and construction time in $t_n$, including the fixed clock of $P$. Pad to $t_n^j$ for a sufficiently large fixed integer $j$. This also meets the input cap. Run $P$ on the outer instance to ask if a zero extension of the current prefix has a missing completion, taking one otherwise. There is a missing word by cardinality. If $P$ is correct on the two padded lengths the search finds one. Extend it by zeros.

This defines a single direct $\mathrm E^A$ machine, with arbitrary behavior permitted when the answers are erroneous. Correctness on both lengths even for infinitely many $n$ contradicts eventual containment. For an arbitrary large $t$ choose the first $t_n\ge t$, so $t_n<2^B t$. Then $t_n^j\le t^{j+1}$ eventually. This proves the claim. It also precludes a guaranteed solver with $O(\log T)$ advice. To eliminate such advice if guaranteed at all large lengths, try all advice strings, construct a witness by fixing inputs and querying the purported solver with the same advice, then check the witness. One may reserve polynomial padding to keep every restricted query at a common length by wiring input constants, with enough input allowance. Correct advice produces a witness whenever one exists.

The obstruction is ordinary and uses only direct containment. It does not assume a first-failure search with $\mathrm{NP}^A$. With the stronger $\mathrm E^{\mathrm{NP}^A}$ hypothesis one would have **both** this ordinary separation and the subexponential ordinary upper bounds of 24C §1.3. We have no construction at any fixed common constant and no unconditional contradiction above the range of Theorem 1. Language-dependent constants and one oracle per normalized clock have different quantifiers.


## 2. Once-paid affine wiring

At both $s=5N$ and $s=\lceil N^{11/10}\rceil$ put
\[
 a=\lceil\log(s+N+2)\rceil,\quad b=(2s+1)a+4s,\quad
 d=\lceil\log(2b)\rceil,\quad M=2^d,\quad
 q=\lfloor\log N\rfloor,\quad Q=2^q,\quad P=M/Q .
\]
Thus $4as<M<4b$, $a/d\to1$, $M\le16sd$ eventually, $N=o(M)$, $P=O(N^{1/10}\log N)$, $P^2=o(N)$ and $Q>N/2$. A table has $d$ inputs. All binary gates cost one, including XOR. A block order permutes the $M$ positions into $P$ consecutive groups of $Q$. Starting at the output in each block, stop optionally at any wire constant throughout the block and otherwise retain the gate and recurse on both pins. A nonlinear gate has a product term in its two-input algebraic normal form. Its interval runs from first through last retention including gaps. The bare restriction bounds only the number of these nonlinear intervals straddling each boundary, typically by $\lfloor CN/a\rfloor$ with fixed $C>0$, or by zero. The static bill counts every physical gate once, with no price for interval length.

Orders certify circuits on their original rows. They cannot freely rearrange a decoded table. Every simultaneous printer below is for **each fixed** family uniformly enumerable, with its data, in $2^{O(N)}$ time. The printer may depend on that enumeration and its time bound. This quantifier matters. Even a family of one permutation, computed by first running a given $2^{O(N)}$ printer, can take its word to an interval of ones followed by zeros.

### 2.1 How much linear information can the static price fit?

**Theorem 3.** Every consistent binary linear system on the $M$ positions of rank
\[
           t\le s(d-\lceil16\log d\rceil-1)                     \tag{4}
\]
has a solution by a price-$s$ circuit with **zero** nonlinear crossings in lexicographic order. The circuit can have depth $O(d)$. This includes arbitrary rows prescribed in advance and any consistent final path of an adaptive linear interrogation. Conversely the minimum rank at which a consistent system can exclude even the unrestricted price-$s$ image is at most $sd+O(s)$, even using coordinates only. Thus the first missing rank is $(1+o(1))sd$ for either class, also for any intermediate word class. A family containing lexicographic order and any allowed nonlinear width gives such an intermediate class.

**Upper limit on coverage.** For $j$ gates in a pruned circuit name gates in depth-first discovery order from the output. Among $2j$ ordered pins exactly $j-1$ discover a new gate. All remaining pins need only name one of $j+d+2$ objects. Including direct outputs the number through price $s$ is at most
\[
 U=d+2+\sum_{j=1}^s 16^j\binom{2j}{j-1}(j+d+2)^{j+1}.
\]
Cycles, unused names and duplicates only overcount. Hence $\log U\le sd+O(s)$, and $\lfloor\log U\rfloor+1$ coordinates have some missing setting eventually. In particular at both prices the log image is at most $(1/4+o(1))M$. This excludes full-table universality without any assumption on orders or widths. It also rules out deriving universality from reuse of a physical nonlinear gate. Under the cone rule its retention on two blocks would itself consume width between them.

**Simultaneous linear synthesis.** Discard dependent equations. Regard the $t\times M$ constraint matrix as $A=M/B$ successive packets of $B=2^{\lceil4\log d\rceil}$ columns indexed by the low address bits. Let $g_i$ be the gain in rank on appending packet $i$ to the preceding packets. Their sum is $t$. We will need only two libraries of masks on $B$ positions, the identity and one common ordered binary $B\times B$ matrix of masks.

If $g_i=0$ take no masks. If $g_i+2d\ge B$ and $g_i>0$, take the identity. Otherwise take the first $g_i+2d$ masks of the common matrix. To see existence, generate its masks independently and uniformly. Modulo the span of all prior original columns the image of each mask under packet $i$ is uniform on dimension $g_i$. The chance of failing to span is at most $(2^{g_i}-1)2^{-g_i-2d}$ by testing every nonzero linear functional. Summing over packets gives less than one, even with the same matrix in all of them. Inductively these images together generate the original span. Solve for arbitrary right side by elimination and form in each packet the corresponding XOR of its designated masks. Library search takes at most $2^{B^2}\mathrm{poly}(M)$ time if desired.

Put $L_0=d-\lceil16\log d\rceil$. Make the $A$ high minterms starting with the block selector bits. Prefix AND gates through the selector are constant on blocks, and longer prefixes vanish off one block. Use an extra selector tree for the following low bank. Build each low minterm privately per block, AND each copy with its selector and XOR the masked copies. This costs at most $2P+d+P(4B+d)$ including that selector tree. In any block the unselected masks stop at zero, so even if a low minterm is used throughout the table its private nonlinear gates do not cross. All these trees can use input negations at affine cost. Make the two mask libraries by XOR, and in consecutive groups of at most $L_0$ masks make every subset XOR. A prefix of a library can use the final partial group by choosing zeros on omitted entries. XOR just one such result per group for each high row, AND with its high minterm, and XOR across high rows. Every one of these last ANDs vanishes outside its own block. All sharing beyond the private masks is affine or constant on blocks. Balanced XORs give the depth claim.

A sufficient bill, with $c_0=2d$, is
\[
 2A+2P+2d+P(4B+d)+2B^2+
 2\lceil B/L_0\rceil L_0\,2^{L_0}
 +\lceil(t+A c_0)/L_0\rceil+3A.                                \tag{5}
\]
Indeed at most $t+A c_0$ masks are designated with multiplicity, and rounding the number of groups costs at most one per row. Since $B\le Q$ eventually the high minterms include all block selector bits. The terms beyond $t/L_0$ cost $O(M/d^4)+O(P\,\mathrm{poly}(d))=o(s/L_0)$. This proves (4). The same construction at $t=M$ shows coverage at $(1+o(1))M/d$, recovering the leading scale of 25C. The distinction between that scale and either actual $s$ is essential.

Taking the indicator constraints on an arbitrary set of $t$ positions need not force zeros elsewhere. Requiring all those additional zeros would consume rank. A linear path here means a transcript of values of linear forms, each possibly chosen from preceding replies. Solving the final equations replays that path, without any uniform choice of solution before the questions are known.

### 2.2 A singleton by counting multiple annihilators

**Theorem 4.** Fix a uniformly enumerable family of at most $2^{cN}$ transformations, for a fixed integer $c\ge1$. Each is a given invertible affine map on the $M$ truth bits, followed by reshaping into an $m\times k$ matrix, $mk=M$, $m\le k$. Maps and shapes can vary. There is a deterministic $2^{O(N)}$ printer simultaneously avoiding all transformed matrices of rank at most $m-e$ for integer parameters supplied per map within the clock and satisfying
\[
  1\le z\le e\le m,\qquad zm=O(N),\qquad
                 z(k-m+e-1)\ge(c+2)N.                         \tag{6}
\]
In particular for the original $P\times Q$ blocks one can take $z=e=4(c+2)$ eventually. This covers a rank restriction on the actual output with completely free lifetimes. For near-square shapes $m\asymp k\asymp\sqrt M$, every fixed fractional rank loss $e=\lceil\epsilon m\rceil$, $0<\epsilon<1$, works with $z=\lceil 2(c+2)N/(\epsilon m)\rceil$ eventually. Use rational constants. Families of row permutations, affine masks and changes of linear coordinates are all allowed.

For a matrix $V$, count ordered $z$-tuples of independent vectors in its left kernel. If the rank is $\le m-e$ the count is at least
\[
             J(e,z)=\prod_{i=0}^{z-1}(2^e-2^i)\ge2^{z(e-1)}.
\]
Give each independent tuple mass $1/J(e,z)$ on the set of words it annihilates. This is an affine system of rank $zk$ since the vectors are independent, the columns are disjoint and the map invertible. Under a uniform word the total expected mass per map is at most
\[
              2^{zm-zk}/J(e,z)\le 2^{-z(k-m+e-1)}.
\]
Add the masses across all maps. A word having even one forbidden representation has mass at least one. The initial expectation is below one. Count affine solutions after any prescribed prefix by binary elimination, giving zero or two to the nullity. Set each bit to minimize conditional expectation. Enumerating tuples costs $2^{O(N)}$ and even recomputing all counts at every step fits the clock. Exact denominators need only polynomial bit length, since there are polynomially many possible pairs $(e,z)$. This proves the claim. The factor $J$ matters for nearly square shapes.

For example a static circuit may return an indexed mask plus
\[
               \bigoplus_{i=1}^{P-e} u_i(\text{block})\,v_i(\text{position}).
\]
No descriptions of the $u_i,v_i$ are used, and the affine wiring may be reused on every block at no additional cost. This includes arbitrary sums with block coefficient vectors spanning dimension at most $P-e$. An $O(N)$-bit choice of additional errors can be included in the mask index with $c$ adjusted. At the other end, for any **preassigned** constant $e$ one can enumerate all $2^{eQ}$ masks supported on the first $e$ blocks. Some mask zeros those rows of any given word. This explains the dependence on the enumeration constant even for translations alone.

### 2.3 Why the rank test cannot be forced on the bare class

Here is a stronger obstruction than exhibiting a long redundant chain. Even with arbitrary changes of affine coordinates in Theorem 4 and **all** the indicated tests at once, for the displayed block and near-square choices a successful singleton can itself be constructed **inside** the zero-crossing class. Thus neither every representation nor even every easy word suffers the rank loss. We give details because an arbitrary invertible change of coordinates can make the tested forms dense.

First build a uniformly samplable binary linear space of easy words with uniform projections on $\theta M$ coordinates. We include the needed argument of 24C §2.3. Take $\gamma=2^{-12}$, $\delta=2^{-20}$, $h=2^{48+\lceil2\log d\rceil}$, $v=d-\log h$, $R=2^v$, $k'=\gamma h$. Choose shifts $t_i$ on $v$ bits, $1\le i\le h$, with all nontrivial character means at most $\delta/2$ in absolute value. Independent uniform shifts fail with probability at most $2R\exp(-h\delta^2/8)$ by applying $\cosh x\le\exp(x^2/2)$ to the exponential moment of each sum of independent signs and optimizing. Choose a $k'\times h$ binary matrix $G$ with no dependence of between one and $\delta h$ columns. The union bound for independent fair entries is $2^{-k'}(e/\delta)^{\delta h}=o(1)$, using the binomial expansion at $\delta$, with $e$ Euler's number. Both choices can be found by search and checks in $2^{\mathrm{poly}(d)}$.

At position $(u,i)$ put $G_i^T(z_u+z'_{u+t_i})$ for independent uniform $k'$-bit labels at each vertex of two copies of the $R$-point space, with $G_i$ column $i$. A row dependence selects a positive fraction $\rho$ of edges $(u,u+t_i)$ with at least $\delta h$ selected incidences per touched vertex. The two touched fractions $p,q'$ are at most $\rho/\delta$. The average of shifts has eigenvectors the character signs, orthogonal by summing any nonconstant character, with the nonconstant eigenvalues bounded by $\delta/2$. Splitting off constant vectors and using Cauchy–Schwarz, the fraction of edges between the touched sets is at most $pq'+(\delta/2)\sqrt{pq'}$. Thus $\rho\le(\rho/\delta)^2+\rho/2$, so every projection on at most $\theta M$ positions, $\theta=\delta^2/4$, has full row rank. This gives exact uniformity.

To check room in $s$, each of the two $k'$-output label lookups splits $v$ bits into $A'=2^{\lceil v/2\rceil}$ rows and $B'=2^{\lfloor v/2\rfloor}$ columns. Make minterms on each half. Group column minterms into sets of $\ell=\lfloor v/4\rfloor$ and make all subset XORs, selecting one per group for each row and output. AND each resulting row sum with its row minterm and XOR. This uses at most
\[
 2(A'+B')+v+\lceil B'/\ell\rceil\ell2^\ell
                + k'A'(\lceil B'/\ell\rceil+1)
\]
gates. Computing the shift and column values from $i$, adding and taking the inner product cost $\mathrm{poly}(d)$ by minterms. Together these cost $(8\gamma+o(1))M/d$ with only $O(\sqrt M\,\mathrm{poly}(d))$ nonlinear gates. To remove crossings, replace each nonlinear gate, in topological order, by $P$ copies on its original (already routed) sources, each AND-masked by a separate block selector, then XOR the masked outputs. This adds at most $(3P-2)$ gates per nonlinear gate and $2P+d$ for selectors. Off-block masks stop at zero. Since $P\sqrt M\,\mathrm{poly}(d)=o(s)$ at both scales, the resulting price is below $s/4$ eventually.

Next every word of weight $\le\eta M$ for some fixed rational $\eta>0$ fits below $s/2$ with zero crossings. Use a low packet of power-of-two length $C_1d\le B<2C_1d$ and compute its minterms by the same private masking as (5). Make all subset XORs through size $j=\lfloor\beta d\rfloor$, costing at most $j(e B/j)^j=o(M/d)$ for sufficiently small fixed $\beta>0$ after fixing $C_1$. In each high row split its ones into groups of at most $j$. AND each chosen subset XOR with that row minterm and XOR across all groups. There are at most $M/B+\eta M/j$ groups, so the price is at most $4M/B+2\eta M/j+o(M/d)$. First take $C_1$ sufficiently large, then $\beta$ sufficiently small, then $\eta$ sufficiently small using $M\le16sd$. The nonlinear crossing check is unchanged.

XOR the random label word with independent noise of bit probability $\eta/2$. For any nonzero binary linear form the mean of its sign is zero at weight at most $\theta M$, and has magnitude at most $(1-\eta)^{\theta M}$ otherwise by noise independence. Hence any rank-$r$ system holds with probability at most
\[
                2^{-r}+(1-\eta)^{\theta M}.
\]
Indeed expand the indicator as the product of $(1+\text{signed character})/2$ over independent equations. The chance that the noise weight exceeds $\eta M$ is exponentially small, since the expected two to its weight is $(1+\eta/2)^M$ and $\ln 2>1/2$. Add that bad event to the tuple mass in §2.2. For the two indicated regimes $zk=O(N)$ as well as $zm=O(N)$. Summing the extra errors over at most $2^{O(N)}$ tuples and maps costs $o(1)$. Initial expectation is still below one.

Derandomize over the label bits and then the noise bits. After any partial setting each character expectation is a product of a sign, zero if there is any free fair input in its support, and the appropriate power of $1-\eta$. The expansion has $2^{zk}=2^{O(N)}$ terms per tuple. The noise tail uses just binomial sums. Exact arithmetic and weighted conditional expectation fit $2^{O(N)}$. The chosen noise is sparse and the final XOR is affine, proving the assertion. This argument also defeats covers by $2^{O(N)}$ individual affine systems of sufficiently large constant times $N$ in rank, by testing just that many independent equations in each. It does not defeat general unions of exponentially more affine systems with a separately efficient counting algorithm.

**Another necessary consequence of a bare printer.** For the lexicographic split into high and low address bits of lengths $\lceil d/2\rceil,\lfloor d/2\rfloor$, use the low minterms as the unit-vector input to a linear XOR circuit for the corresponding $2^{\lceil d/2\rceil}\times 2^{\lfloor d/2\rfloor}$ matrix of a word. Here take contiguous high bits beginning with all the block selectors. Select its output by high minterms, ANDs and an XOR. Make low minterms private and recombine as above. The extra price is $O(P\sqrt M+d)=o(s)$ and the nonlinear width is zero. Thus any missing word even for this one order requires linear circuit size $>s-O(P\sqrt M+d)$ for its matrix. A short list would give such a matrix somewhere on the list. Full rank alone plainly permits the identity matrix when square.

We obtain no unrestricted once-paid singleton or list from these conclusions. The alternatives of universality at $s$ and existence of a fast deterministic printer do not form a dichotomy. In particular (4) and (6) constrain two different strategies for exploiting the static price.


## 3. Natural folds and rare parents

Keep the exact $b$-bit syntax. IDs zero and one are constants, followed by $d$ raw columns and then $s$ gates. Slot ID $m$ has two independent $a$-bit pointers with $m$ available predecessors and a four-bit truth code. The output has one pointer with $s+d+2$ available IDs. Write $D_0=2^a\ge s+d+2$ eventually. A pointer name in $[0,D_0)$ is taken modulo the available count, or invalid names all give zero. Legal names work unchanged. All $2^b$ strings count, even with dead slots or repeated inputs. For a word $p$ write $C(p)$ for its prefix count and $\pi(p)=2^{-b}C(p)$. Unless stated otherwise rows are lexicographic. $N$ is unary for ordinary complexity claims. Both counts are in $\#\mathrm P$ by guessing all bits and checking the rows.

### 3.1 How much room is there for a hidden verifier?

**Theorem 5.** Under either fold, every consistent rank-$t$ linear prescription as in (4) has probability at least
\[
                        2^{-t-O(s\log d)}.                     \tag{7}
\]
For $t=\Theta(M)$ the resulting lower bound is $2^{-(1+o(1))t}$. In particular this holds for **every** prefix of length $l$ between $M/128$ and $M/64$, even on arbitrarily chosen distinct rows. In that interval at most fraction $2^{-u}$ of the prefixes can have probability above $2^{-l+u}$ for $u\ge0$. Thus a crude log estimate $-l$ has additive error $O(s\log d)$ on all but an exponentially small fraction. This typical estimate need not resolve the much smaller requested step slack.

**Proof.** Prune the implementing circuit (5) to a reachable ordered DAG of $g$ gates of depth $O(d)$, with
$g\le t/L_0+O(M/d^4)+O(P\,\mathrm{poly}(d))$.
Give each layer of size $w_i$ a consecutive interval of gate slots in order of increasing depth, within the first $g$ slots. Every permutation inside each interval gives a legal implementation. All $\prod_i w_i!$ settings of the fixed fields, including the output, are distinct. Indeed the output ID pins down the root, then its ordered pointer names pin down both children. Induction over the reachable paths recovers the assignment of every gate ID even in the presence of equal subfunctions. This is why we prune before counting. Use direct names, leaving all other records free.

For $g>0$, summing $\log(w!)\ge w\log w-O(w)$ (integrate log) and using convexity gives a gain of at least $g\log(g/O(d))-O(g)$ bits. The log loss is at most
\[
 a+(2a+4)g-g\log g+O(g\log d)
 \ \le\ dg+O(s\log d)\ \le\ t+O(s\log d).
\]
Here $a=\log s+O(1)$, $d=\log s+O(\log d)$, $g\log(s/g)=O(s)$, and $d/L_0=1+O(\log d/d)$. A direct output costs just $a$ bits of fixing. The last claim is averaging. This proves (7). At the specified interval $M/64\le (1/8+o(1))sd$ by the upper rounding bound $M<4b$.

**Routing obstruction.** Let a proposed signal occupy a union of at most $2^v$ subcubes fixing at least $k$ bits each, possibly with additional tests. More generally only its probability bound $2^{v-k}$ is needed. If
\[
             k-v\ge l+\epsilon M
\]
in the interval above for fixed $\epsilon>0$, deleting all its contributions changes $C(p)$ by at most a $2^{-\epsilon M+O(s\log d)}$ fraction. For every $q_i\ge1$ the original and deleted counts then admit a **common** approximation even in the one-sided interval $[C,2^{0.49q_i}C]$. For example take the larger count. This rules out reading satisfiability just from the required relative effect of this signal on an otherwise fixed background. The background may itself depend on the instance. This does not rule out extracting low bits of an exact integer, cancellation between queries, exploiting dependence of the background, or much larger unions of placements.

For contrast, inside a specified subcube one really can count any witness predicate. Choose $N$ polynomially large in the size of an ordinary Boolean verifier circuit and its number of witness bits. For each witness bit configure a slot to project a pointer whose low bit is free and whose other bits are zero. It selects ID zero or one. Implement the verifier with fixed legal fields on the resulting constants and point the output there. Fix every other field. The count for prefix $1$ on this subcube is exactly the number of witnesses. A variable prefix can also be used by ANDing the verifier value with a fixed lookup for any prescribed nonzero prefix in the interval, using (5) with room left for the verifier. For a contiguous prefix one can just use identity masks in each touched packet, rounding its length up by less than $B$. This is polynomial-time wiring. The polynomial-time verifier of a general counting problem can be unrolled as in §1.2. These are counts **with extra restrictions on the description**, and the subcube with only the witness bits free is in the negligible regime above. Neither decoder in the actual question takes such a restriction as input. No conclusion of $\#\mathrm P$, SAT or UP hardness for the original numbers follows. Positivity alone is constant throughout the interval.

### 3.2 Two larger guaranteed regimes

Let $H=\lfloor N/a\rfloor$. Use
\[
       E_f=H\log(s/H),\qquad E_m=H\sqrt{H/s}.                   \tag{8}
\]
Here $H\to\infty$, $s/H\to\infty$, $d=o(H)$ and $E_m/\log s\to\infty$ at both scales.

**Theorem 6.** There are deterministic $2^{O(N)}$ algorithms computing lower bounds on $\pi(p)$ for all lengths and all row orders available in that clock. The additive error is at most $2^{-\Omega(E_f)}$ for fallback and $2^{-\Omega(E_m)}$ for modular. For the specific algorithms the error on the **whole zero table** is at least $2^{-O(E_f)}$ and $2^{-O(E_m)}$, respectively. These scales also describe the exponents of the relative errors on that table. The old general guarantees of 25C had exponents $H$ and $H^2/s$ up to constants. Each new exponent improves by a diverging factor.

The estimates are relative to within $2^{-\Omega(E)}$ for every $\pi(p)\ge2^{-\lambda E}$ with $\lambda>0$ small enough, $E$ the appropriate exponent. This includes every zero prefix, and for lexicographic order *every* prefix through $\lfloor\lambda' E\rfloor$ for some fixed $\lambda'>0$. In particular fallback now handles every prefix of a sufficiently small constant times $N$ at the power budget. Constants in the time bound allow $H$ to be multiplied by an arbitrary fixed positive integer, giving the corresponding estimates with that $H$.

**Fallback algorithm.** On the queried rows keep the histogram of available bit columns. Count a slot against $H$ exactly when **both drawn columns are nonconstant** on those rows, regardless of its truth code or equality of the columns. Include all slots, even dead ones. Stop a history on the $(H+1)$st such slot. For each state and slot, add $D_0-m$ names to the zero bin for drawing, use ordered pairs with replacement with their multiplicities, and sum over all sixteen truth codes. Append the resulting column to the original histogram. Keep the count charged so far as part of the state. Apply the same draw weights at the output. This computes exactly the retained probability by induction, with denominator $2^b$. Handle an empty prefix directly.

The histogram has at most $2+2d+2H$ distinct columns. A slot not charged can only give a constant or copy or complement one existing column. Every new pair up to complement comes from a charged slot, and is specified by a truth code and two signed names in a list of $O(d+H)$ earlier representatives. Thus the number of possible supports is bounded using $O((d+H)\log(d+H+2))$ bits, including a presence mask. The multiplicities take $O((d+H)\log(s+d+2))$ further bits. This is $O(N)$ even at the power scale. Actual keys may use polynomial-length words and transitions can be sorted and combined in the clock. This bound differs from enumerating all reachable histograms without a counter.

**Fallback upper tail.** Let $X$ count the currently available nonconstant IDs including raw columns in the untruncated process. It starts at a value at most $d$. It increases by at most one, with conditional probability $\le 2X/D_0$. For the rising product $X^{\overline j}=X(X+1)\cdots(X+j-1)$ the conditional expectation at the next step is at most $(1+2j/D_0)X^{\overline j}$, using the ratio $(X+j)/X$ and handling zero separately. Hence at the end
\[
 \Pr[X\ge T]\le \big(e^2(d+j)/T\big)^j .
\]
Take $T=\lceil H\log(s/H)\rceil$ and $j=\lfloor T/64\rfloor$. As $d=o(T)$ this is $2^{-\Omega(T)}$. Before reaching $T$, the conditional chance of each charge is at most $(T/D_0)^2$. By multiplying conditional bounds for any specified $H$ times and summing over them, the chance of at least $H$ charges without reaching $T$ is at most
\[
 \binom{s}{H}(T/D_0)^{2H}
       \le \left(eT^2/(sH)\right)^H
       =2^{-\Omega(H\log(s/H))}.
\]
In the exponent $\log\log(s/H)=o(\log(s/H))$. This proves the upper bound.

**Fallback lower tail.** On the full cube require the first $H+1$ records to draw both pointers from nonconstant IDs, starting with at least one raw variable, and use the truth code projecting the first pointer each time. Each step adds one nonconstant ID. Also require the direct zero output name. The resulting probability of a discarded zero word is at least
\[
       D_0^{-1}16^{-(H+1)}\big((H+1)!/D_0^{H+1}\big)^2
                =2^{-O(H\log(s/H))}
\]
since $D_0=\Theta(s)$. This lower bound uses dead slots deliberately. An algorithm that also traces output ancestry need not pay this particular error.

The charged histogram cutoff has a matching time boundary for materializing its states on long prefixes. Suppose a larger allowed count $h'\le s$ has $h'\log N/N\to\infty$ along a subsequence. Pick $r=\lfloor h'/8\rfloor$ and two disjoint sets of $\lceil\log(r+1)\rceil$ rows each. Make their individual row indicators using $O(d\log(r+1))$ gates. On each set make the first $r$ nonempty subset masks in order of binary index by adding the last set bit to the earlier mask, at most $r$ more gates per set. In $r$ slots output the ORs of pairs matching the first bank bijectively to the second bank. Total slots are below $h'$ eventually, so the charge fits. Subtracting the common bank histogram leaves the matching, giving $r!$ states and log count $\omega(N)$. All names can be direct. The argument applies whenever enough queried rows are present and concerns full state materialization only.

### 3.3 Modular folding with essential pins only

For a truth code retain precisely the pin positions essential as a Boolean function of its two **formal** bits. There are two codes with zero, four with one and ten with two such pins. Start with the output pointer and expose just this ancestor cone, memoizing slots, skipping inessential fields, and truncating at more than $H$ distinct gates. Do no other semantic simplification. Each first exposure is an independent uniform record conditional on the previous revealed data. Summing completed histories with the unread fields free is exact. Skipped pointer fields have full multiplicity. The decision to request a slot uses no bit of that slot before its first exposure. Enumeration through $H$ uses at most $2^{a+(2a+4)H}$ full field choices up to polynomial overhead, and the resulting integer weights can all use denominator $2^b$.

**Upper tail.** Put $S_0=s+d+2$ and $h=\lfloor H/2\rfloor$. Allow $h$ extra IDs below $h$ for free. All descendants of such IDs are smaller. Above the threshold unfold repeated visits by independent fresh copies. The original distinct visits embed by expanding each ID only on its first visit in the original search and attaching fresh extra subtrees at repeats. For any $m$ available IDs the modulo law assigns the extra names to the first $D_0\bmod m$ IDs. Thus its cumulative probability through the smallest $r$ IDs is at least $r/m$, so a common uniform quantile couples it below the uniform integer on $[0,m)$. Couple each new code identically at the corresponding node of the dominating tree. By induction the unfolded count above threshold is bounded by the tree from a fictitious root $S_0$ whose essential children at ID $m$ choose uniform earlier IDs. The fictitious root can stand for any selected output gate, since its ID is larger. The coupling uses the same code law there. Ignore all nodes below $h$.

For the generating function of the dominating count at $z=1+\lambda$, set $f_i=1$ for $i<h$. For $m\ge h$ let $y_m=m^{-1}\sum_{i<m}(f_i-1)$. Then
\[
 f_m=z(1+\tfrac32 y_m+\tfrac58 y_m^2),\qquad
 y_{m+1}=y_m+(f_m-1-y_m)/(m+1).
\]
Take $\lambda=\sqrt{h/S_0}/1024$. We verify $y_m\le10\lambda\sqrt{m/h}$ through $S_0$. Starting at zero,
\[
 y_{m+1}\le (1+1/(2(m+1)))y_m+
                      (\lambda+2\lambda y_m+y_m^2)/(m+1).
\]
The product of linear factors from step $i+1$ through $m-1$ is at most $\sqrt{m/(i+1)}$ by summing reciprocal integers and integrating. Under the inductive bound through $m-1$, summing the inhomogeneous terms gives
\[
 y_m\le 2\lambda\sqrt{m/h}+240\lambda^2 m/h
                      \le10\lambda\sqrt{m/h}.
\]
Here $\sum_{j=h+1}^m j^{-3/2}\le2/\sqrt h$ and $\sum_{j\le m}j^{-1/2}\le2\sqrt m$. Consequently $f_{S_0}<2$ and discarded mass is bounded by $2z^{-(H-h)}=2^{-\Omega(E_m)}$.

**Matching lower tail for this very exploration.** We give the details since simply replacing branching factor two by its mean in a uniform-pointer tail formula would not justify an equality of exponents. Write $S=\lfloor S_0/2\rfloor$. Fix a large absolute constant $C_0$ and put $h=\lceil C_0 H\rceil$ for this lower bound only. Thus $d+2<h<S$ eventually. Let $K$ be a power of two between $\delta h\sqrt{h/S}/2$ and $\delta h\sqrt{h/S}$ with a small fixed $\delta>0$. We choose $\delta$ first and then $C_0$. In particular $K=\Theta(E_m)$, $K=o(H)$, $K/\log s\to\infty$.

We first force $K$ independent outstanding draws uniform in $[0,S)$ at probability cost $2^{-O(K)}$, with a semantically zero output. Select the top ID $2S-1$ by direct output name. Set its gate to AND of constant zero and ID $2S-2$ using direct names. The algorithm still explores both pins. From the second ID grow a complete binary tree with $K$ leaves, internal codes AND, using distinct gate IDs in $[S,2S-2]$. To detail the probability, for each level of size $u=2,4,\ldots,K$ reserve a disjoint interval of $\lfloor uS/(4K)\rfloor$ IDs below the preceding level, highest levels first. Their sum is at most $S/2$. Require direct pointer names to distinct IDs of that interval on that level. Even the last of its $u$ draws has $\Omega(uS/K)$ unused choices since $S/K\to\infty$. The total negative log cost of these draws is $O(\sum_u u(1+\log(K/u)))=O(K)$. Each leaf projects its first pin and we require that pointer name in $[0,S)$, at constant probability. All truth-code requirements together cost $O(K)$ bits, and the top fixed fields cost $O(\log s)$. All records below $S$ remain independent. Conditional on this event the $K$ pending pointers from the leaves are uniform and independent on the claimed range.

Thin the exploration below $S$ to a subgraph. On visiting a fresh ID $m\ge h$, for each essential pointer keep it only if its name lies below $m\lfloor D_0/m\rfloor$. This has probability $\alpha_m=m\lfloor D_0/m\rfloor/D_0\ge1-m/D_0$. A kept draw is uniform in $[0,m)$. Count each visited ID only once. Skipping other edges cannot add vertices to the original essential cone. Examine IDs in descending order and defer revealing each pending target until reached. Before processing $m$ let $U_{m+1}$ be the pending count, initialized by $U_S=K$. Conditional on the pending history the unresolved targets are independent uniform on $[0,m+1)$, by conditioning each surviving draw to be below the last examined ID. If $U_{m+1}=u$, let $B$ be the number hitting $m$, binomial with parameters $u,p=1/(m+1)$. Then
\[
 U_m=u-B+[B>0]J_m,\qquad 0\le J_m\le2,\qquad
             \mathbb E J_m=\mu_m=\tfrac32\alpha_m .
\]
Use an independent fresh code and thinning decisions for $J_m$, even sampling a dummy value when $B=0$. Multiple hits give only one offspring group.

Put $a_m=1+(\mu_m-1)p$. The union bound and the first two inclusion-exclusion terms give
\[
 a_mu-\tfrac34u^2p^2\le\mathbb E(U_m\mid u)\le(1+p/2)u,\qquad
 \mathbb E(U_m^2\mid u)\le(1+p+p^2)u^2+pu .
\]
For the square use $|U_m-u|\le B$ and $\mathbb E B^2\le up+u^2p^2$. Iteration yields, with absolute constants,
\[
 \mathbb E U_m\le K\sqrt{S/m},\qquad
 \mathbb E U_m^2\le C_2 K^2 S/m .
\]
Indeed the products of $1+p+p^2$ from $m$ up to $j-1$ are at most a constant times $j/m$ by log and the bounded sum of inverse squares. The propagated additive terms sum to at most $O((K\sqrt S/m)\sum_{j=m}^{S-1}(j+1)^{-1/2})=O(K S/m)$.

Also $\prod_{m=h}^{S-1}a_m\ge c_1\sqrt{S/h}$ for an absolute $c_1>0$. Each $a_m$ is between $1+p/2-3/(2D_0)$ and $1+p/2$. Summing natural logs costs only $O(1)$ from $S/D_0$ and the squared reciprocal terms, since $\ln(1+x)\ge x-2x^2$ for $|x|\le1/2$. Propagating the negative terms in the first-moment inequality costs at most
\[
 O\left(\sum_{m=h}^{S-1}\sqrt{m/h}\ K^2 S/(m+1)^3\right)
                         = O(K^2 S/h^2).
\]
Thus $\mathbb E U_h\ge c_1 K\sqrt{S/h}-C_3 K^2 S/h^2$. Choose $\delta$ small enough to make the second term at most half the first, then $C_0$ large enough that $\mathbb E U_h\ge 4H$ eventually. Since $\mathbb E U_h^2=O(H^2)$ with these fixed choices, Cauchy–Schwarz on $U_h[U_h>2H]$ gives $\Pr(U_h>2H)=\Omega(1)$. Each hit ID increases the count by at most one, so this needs more than $H$ distinct visits from $K=o(H)$ initial draws. Including the top event proves discarded zero mass at least $2^{-O(E_m)}$. This argument would need revision if one tests for a controlling zero before exploring the other AND pin.


### 3.4 Relative coverage and the exact support boundary

For either algorithm subtract retained probability from one to compute discarded mass, including all outputs. With appropriate positive constants the preceding bounds give error $\le2^{-2\lambda E}$, whence the claimed relative estimate for probabilities $\ge2^{-\lambda E}$. Zero prefixes have probability at least $1/D_0$ by the direct name. The lower bounds on absolute zero-table error also lower-bound relative error since $\pi\le1$. For lexicographic prefixes of length $r=\lfloor\lambda' E\rfloor$, pad to a power of two on the low $\lceil\log r\rceil$ bits and repeat. A lookup costs $O(r/\log r)$ gates. For example let the low part have a power-of-two number of positions between $(\log r)/4$ and $(\log r)/2$, make both minterm banks, precompute all low masks by XOR, and use one masked AND per high row followed by XOR. Direct names for those records and the output lose $O(r)+a$ log probability since $\log E=\Theta(\log N)$ at both scales. The eventual implicit constant can be chosen independently of fixed $\lambda'$ by using $\log r\ge(\log N)/2$ eventually. Take $\lambda'$ sufficiently small. Shorter prefixes inherit the lower bound by extending them. Ratios of two positive estimates of relative error $\epsilon$ from below are between $1-\epsilon$ and $1/(1-\epsilon)$ times the true ratio. These conclusions cover long words with comparably cheap witnesses even if the queried length is $M$.

**Theorem 7.** Let $g(p)$ be the minimum ordinary binary-gate size of any extension of the queried rows. For integer $1\le H\le s$ each of the two specified truncations returns a positive number **if and only if** $g(p)\le H$.

Indeed any witness through $H$ gates can be placed legally and padded by constant-zero gates drawing only zero. In the modular case a surviving cone is already a circuit using at most $H$ gates after inessential inputs are replaced by constants. In the fallback case every uncharged gate, on these rows, returns a constant or a signed copy of a prior value. Carry signs on wires, absorbing them in the arbitrary truth codes of charged gates. A final complement can be absorbed in the last used gate, or computed with one gate for a signed raw output. This gives an extension on the full input domain, since only agreement on the queried rows is required. The empty query is trivial. This proof uses existential membership, with no claim that removing gates preserves probability.

For the modular algorithm enumerating all distinct labeled cone histories also requires $2^{\Omega(H\log H)}$ work as $H$ grows. Force a chain of $H$ slots, output last, each with code XOR and first pointer to its predecessor (zero for the first). Each second pointer can choose any earlier slot or zero, giving at least $H!$ different histories. Formal pin essentiality is used even for repeated arguments. For either algorithm, simply raising its cutoff to $\omega(N/\log N)$ thus fails for its stated enumeration on long prefixes by this count or the matching-bank argument in §3.2.

**What happens on the actual walks.** Let successive increments be positive integers $q_i=O(N)$ with a common bound, and at each step take a minimum of estimates between the true child count and $2^{0.49 q_i}$ times that count, or equivalently such estimates of the conditional probabilities at an occupied parent. The two conventions of one-sided and symmetric approximation must be distinguished. With the stated **one-sided** accuracy, summing true child probabilities and taking a minimum gives shrinkage at least $0.51 q_i$ bits. At the first boundary $l\ge M/128$ we have $l\le M/64$ eventually and
\[
 2^{-l-O(s\log d)}\le\pi(p)\le 2^{-0.51 l}.
\]
Full support to this point follows from (7). A witness of size $g(p)$ gives probability at least $2^{-a-(2a+4)g(p)}$ by fixing only its slots and output. Consequently
\[
                  g(p)\ge (0.51l-a)/(2a+4)=\Omega(s).           \tag{9}
\]
Thus both algorithms return **exactly zero** on every such parent at their affordable cutoffs, regardless of tie breaking. Even symmetric accuracy within factor $2^{0.49q_i}$ would give the same conclusion there with $0.02$ in place of $0.51$, by losing the factor twice. Separately, at any fixed length in that interval at most $2^{O(N)}$ of the $2^l$ occupied prefixes can have positive truncated estimates, by counting descriptions through $H$. These failures have no bearing on the accuracy on the all-zero path. They concern lower bounds produced by the specified procedures, not arbitrary estimators returning numbers unsupported by retained histories.

In particular even if a method handles the smaller positive regime with arbitrarily good precision, a complete one-sided walk through length $M$ would give a deterministic unrestricted singleton when estimates are computable in $2^{O(N)}$ time. Enumerate all $2^{q_i}$ children at each step, stop on a certified zero and extend arbitrarily, or finish with integer count $\le2^{b-0.51 M}<1$. The symmetric convention with the same factor need not give this final inequality. We have neither the general algorithm nor a natural variable-prefix hardness reduction.


### 3.5 A common ordinary decision obstruction

Here is a conditional way around the support boundary, tying it to §1.2. It works for arbitrary variable prefixes without changing the fold. It bounds the number of quantified bits as well as the number of alternations.

**Theorem 8.** Consider the padded ordinary SAT problem of Theorem 2 for $s=5N$. For $s=\lceil N^{11/10}\rceil$ use instead the input cap
$\lceil(\lceil\log T\rceil)^{11/10}\rceil\lceil\log\log T\rceil$.
A polynomial-time solver for the corresponding problem suffices for all of the following, with no oracle, in deterministic time $2^{O(N)}$.

* On any $p$ at either fold on that scale, return zero exactly when $C(p)=0$, otherwise an integer between $C(p)$ and $16(b+1)C(p)$.
* Obtain the one-sided $2^{0.49q_i}$ guarantee for all increments $q_i\ge\lceil3\log(16(b+1))\rceil$.
* Print a singleton against the unrestricted price-$s$ class, hence also against the bare class simultaneously for all order families.

In particular failure of even an infinitely-often deterministic bare list for a fixed family forces the ordinary dense-scale separation of Theorem 2 at the corresponding cap. There is no assumption of an efficient procedure for general counting in this statement.

**A small quantified test.** For a predicate with satisfying set $S\subseteq\mathbb F_2^b$ and a polynomial-size verifier, fix $0\le k\le b$. Ask if there exist an affine hash $h$ to $k$ bits and some shifts $s_i$ from families described below such that
\[
       \forall y\in\mathbb F_2^k\ \exists x\in S,\ e\in\mathbb F_2^r:
               \quad h(x)+\sum_{i<r}e_i s_i=y.                  \tag{10}
\]
There are three quantifier blocks counting the initial existential, with $O(b)$ bits **in total**, and polynomial circuit size. The hash ranges only over the Toeplitz family with translation below. A yes answer implies $|S|2^r\ge2^k$ just by counting. At $k=0$ use $r=0$, giving exactly nonemptiness.

For $k>0$ take a uniform binary Toeplitz matrix (one independent bit per diagonal) and uniform translation for $h$. For a nonzero vector its matrix product is uniform. In successive rows the first nonzero input position uses a new extreme diagonal each time, so these linear forms are independent. The translation then makes any two different inputs' images independent uniform points. For fixed $y$ the count of preimages in $S$ has mean $\mu=|S|2^{-k}$ and variance at most $\mu$. When $|S|\ge8\cdot2^k$ the chance of zero is at most $1/\mu\le1/8$ by the second moment about the mean. Thus for some hash the fraction uncovered is at most $1/8$.

Set $a_i=1+2^{i+1}$, $r$ least with $a_r>k$. Then $2^r\le k+1$. At step $i<r$ take a shift distribution on $k$ bits whose nonconstant character expectations have magnitude at most $2^{-a_i}$. For the indicator of the uncovered set of density $\rho\le2^{-a_i}$ the expected fraction still uncovered on adding the shift of the current covered set is at most
\[
                \rho^2+2^{-a_i}\rho\le2^{-a_{i+1}}.
\]
Indeed this is the average intersection with a translate. Expand the indicator in orthonormal sign characters for uniform measure. The constant coefficient is $\rho$ and the sum of squared coefficients is $\rho$ by orthogonality. Translation averaging multiplies each coefficient by its character expectation. Some shift realizes the bound. Starting with $a_0=3$ we end with less than one point uncovered. The accumulated translates are exactly the subset sums in (10).

For completeness take $w$ the least power of two at least $a_i+\lceil\log k\rceil$. Use two $w$-bit field elements $u,v$ and emit $\ell(vu^j)$ for $0\le j<k$, with $\ell$ any nonzero binary coordinate. For any nonzero character this uses a nonzero polynomial of degree at most $k-1$ in $u$. It vanishes at most $k-1$ times by linear-factor division. At every other $u$ the uniform $v$ gives a fair bit, as multiplication by the nonzero value is a bijection. This proves the bias bound. Construct the fields by doubling. In the base binary field $c=1$ is outside the image of $x^2+x$. Adjoin a root $z$ of $z^2+z+c$, irreducible because it has no root. In the extension $cz$ is outside that image since the coefficient of $z$ in $(x+yz)^2+(x+yz)$ is $y^2+y$. Continue with $cz$ as new $c$. Arithmetic takes polynomial size and construction time by a constant number of half-width operations per multiplication, including reduction by the defining equation. Thus shift seeds together need $O(\sum_{i<r}(a_i+\log(k+1)))=O(k+1)$ bits. Unrestricted independent $k$-bit shifts at every stage would not give this bound.

Use the standard folded evaluator itself as verifier on $b$ bits. If no test accepts return zero. Otherwise let $k$ be the largest yes index. Return $16\cdot2^k$. If $k<b$ the next failure implies $|S|<8\cdot 2^{k+1}$ by completeness. If $k=b$ use the trivial bound $|S|\le2^b$. Soundness bounds the ratio from above by $16\cdot2^r\le16(b+1)$. No monotonicity of the answers is needed.

**Clock and separation.** The innermost existential test at fixed outer strings is an ordinary SAT instance. Pad to $T_N=2^{BN}$ for a sufficiently large fixed integer $B$, so the input cap covers every block of $O(b)$ variables. Compile the assumed deterministic solver on that instance, negating for the search for a counterexample $y$. Ask SAT again on this new circuit, now padded to $T_N^j$ for a sufficiently large fixed integer $j$. Negate that answer and unroll once more to ask about the outer choices at $T_N^{j^2}$, increasing $j$ to cover all polynomial overheads. Unrolling uses the explicit configuration construction of §1.2. The inner encoded instances are generated from the outer guess bits inside the circuits. Each SAT call has only the variables of its own block. If the solver is correct on these three lengths, the answers at this $N$ are correct on every prefix. All sizes and times are $2^{O(N)}$. Partition $M$ into steps between the displayed minimum increment and twice it by merging a short last step. Since $0.49\cdot3>1$, the one-sided walk in §3.4 applies, using only polynomially many children per step. This proves the singleton.

For the last assertion, if some polynomial clock had arbitrarily late intervals $[t,t^{j^2+1}]$ of correctness, take the first $T_N\ge t$ in each. All three lengths fit eventually, giving success infinitely often for one printer (use defaults on malformed intermediate results). Contraposition gives the stated dense-scale separation for each proposed algorithm. This use of bounded-input SAT is a conditional sufficient method. It supplies no such solver and gives no reduction from SAT to natural folded counts.


## 4. Reproduction, scope and checks

From the checkout root run

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 6 python3 -W error -B rhofloor/sketches/blueprints/seam_26c_mixed_oracle_past_3n_once_paid_cuts_and_rare_folded_counting/probe_seam26c.py)
~~~

The stdlib probe uses seed 2603, integers and exact fractions. It rejects optimization and checks warnings as errors, disabled bytecode, niceness at least ten, the 1 GiB soft address-space limit and exactly one CPU by affinity cardinality. The run reported niceness ten. The following are finite checks, separate from the asymptotic arguments.

| Test | Results |
|---|---|
| Graph and menu | All 1,715 nonempty multigraphs with at most seven edges on three labeled vertices including loops, plus 60 sampled larger graphs. 4,012 extractions including 2,287 after a contraction. A five-variable conditional expectation test split 62 cells with `0x2026a` (first position in the low bit). |
| Mixed circuits | 341 pruned DAGs, including 256 with actual oracle calls, using one common truth table per arity per trial. 1,259 compiled-cell replays, 760 with nonsingleton chosen fiber, 228 with a multi-vertex final segment and positive transcript surplus even after charging the output. A directed example included a suffix branch feeding a selected private vertex. A separate cycle family gave 38 further replays. The two-level avoidance search worked for all 16 toy oracle slices. |
| Static price | For $N=1$ the widths $d=7,5$ at $s=5,1$ admit parity as a hole since an essential $d$-input cone requires at least $d-1$ binary gates by pin counting. For $N=16$ the pairs $(s,d)$ were $(80,12),(22,10)$ and the discovery upper bound $U$ had 1,007 and 246 bits. The probe also checks $U<2^M$ at a set of other small lengths. |
| Linear synthesis | 1,198 right sides solved on 16-bit toy tables, with 571 actual cross-block affine reuses and zero nonlinear crossings. At $N=1024$ the masked low product used 2,557 gates with 511 affine crossings in the linear case, 637 with 127 in the power case. The counts are numbers of gate IDs retained on multiple blocks. The floors of $1000t/(sd)$ at the cap (4) for $N=2^{512},2^{1024},2^{2048},2^{4096}$ were $(722,742),(844,856),(913,920),(952,956)$, linear first. Formula (5) was below $s$ each time. |
| Rank and noise | The $4\times4$ test counted 210 ordered independent pairs, with total multiplicity 161,280 on three transformed cubes. The walk returned `0x07d8` with ranks $4,3,4$. Fourier probabilities matched direct weighted counts for 1,860 two-equation systems. Among 160 routed circuits, 43 had original nonlinear crossings and none had any after replication. |
| Folds | Two slots and $a=3$, $d=1,2$, all nonempty prefix lengths, both folds and all three cutoffs gave 216 comparisons to direct enumeration with raw multiplicities. At $d=2$ the whole-zero counts were 3,940,784 and 2,732,736. At $H=1$ the new algorithms retained 3,916,096 and 2,677,760, discarding 60,928 and 186,368 codes total, fallback first. The thinned frontier inequalities passed 1,008 exact moment checks. |
| Support and counting | At $d=3$ both supports at cutoffs one and two agreed with ordinary reachable sets of sizes 22 and 32 on five rows, 38 and 152 on eight rows. All 32 restricted two-bit verifier/fold pairs counted the intended witnesses. A pruned three-layer example had 12 distinct placements. The quantified cover estimate passed all 256 subsets of a three-bit cube. The four-bit shift distribution had maximum nontrivial bias $3/256$. |

For the cycle check, on $n=4,\ldots,8$ compute the OR on each pair of cyclic neighbors. Start with the first pair, then at each step OR the previous value with itself and OR that with the next pair. This costs $3n-2$, each raw variable branches twice and the unmarked heads form a cycle in the undirected two-head graph, of excess zero. Mapping its last $r$ vertices to one point gives excess $r-1$ for $2\le r\le n$. This illustrates the accounting only. The function is easy. The folded toys use their own small field widths. No experiment is a search over asymptotic machines or an exhaustive check of all gates at the original growing prices.

**Remaining endpoints.** Exact three is excluded, while every larger leading coefficient including five and the all-clocks existence question remain open here. Static nonuniversality is unconditional, but the rank printer has no guarantee against the full bare class. The new folded estimates improve the tail exponents and prove failure on every indicated rare walk for the prescribed truncations. Unrestricted rare-parent estimation and unconditional hardness of the unmodified counts are unresolved.
