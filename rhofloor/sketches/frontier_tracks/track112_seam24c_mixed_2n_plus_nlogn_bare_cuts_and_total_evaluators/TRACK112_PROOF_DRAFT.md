# Track 112 · Proof draft

This document follows the numbering of the frozen Seam 24C report. All logarithms in the bounds are binary. A circuit is a finite acyclic computation, with each use of an input counted separately. The brief records exact kernel statements. This draft gives the mathematical arguments connecting the statements and identifies the parts carried out on paper.

## 1.1 · Price and restrictions

Represent a pruned computation by a list of pending wire occurrences. Begin with one occurrence of each raw variable and one per constant pin. Reorder the list freely. A fork replaces one occurrence by two, a gate consumes the first pins and produces its result, and a finished computation has only its output left. This is the relation Priced. To turn a pruned DAG into a schedule, visit its vertices topologically, splitting each source with $f$ uses by $f-1$ forks. Each use is now available when its gate fires. An unused input would be inessential, which the triple tests exclude. Origins of equal-valued columns can be forgotten in the schedule. All oracle gates call the same function of a Boolean list, so its length distinguishes slices.

With $b_2$ ordinary gates and $g$ oracle gates of total arity $a$, there are $2b_2+a$ consumed pins. Subtracting the mandatory occurrences of the $n+b_2+g-1$ nonoutput vertices gives
\[
r=b_2+a-g-n+1=s_0-g-n+1.
\]
Here $r$ includes the constant pins. In the schedule, a binary firing decreases list length by one and a $j$-pin oracle firing decreases it by $j-1$. Induction in charge_schedule proves the same identity plus the $2s_0$ bound on total arity. The auxiliary Run relation relaxes prices during compression. The final theorem quantifies over Priced.

### Why a merger leaves no third mark

Say a signal is hit by $i$ if some pair of rows differing only at $i$ gives two different values. For a set $S$ of travelling marks, Thin requires that each mark hit at most one pending occurrence and that each occurrence be hit by at most one such mark. This semantic condition survives loss of dependencies. If a signal differs between rows agreeing off $S$, switch the coordinates one at a time to find a hit. Restricting to a cube supported on $S$ therefore leaves only constants and unary functions of its free bits. Summing the incidence counts bounds the number of varying occurrences by $|S|$.

When a fork is encountered, remove its one possible mark from $S$. A gate receiving at most one mark preserves thinness. If distinct $i,j$ hit consumed pins and $l$ hits none of them, take the ordered triple test $(i,j,l)$. The fired gate is independent of $l$ on this test. Every other pending occurrence is independent of $i,j$. Two settings of $(i,j)$ giving the same fired bit must give identical output pairs as $l$ varies, by congruence of the remaining schedule. A binary bottleneck has at most two such pairs. The mux has four, since its response is exactly $(i,j)$. This also proves the report's at-most-one-merger argument by taking $l$ from a later merger.

### Serialization and diagonalization

Suppose $n$ is large, $m=\lfloor\log n\rfloor$, $A=\lfloor Dn/m\rfloor$, $k=\lceil\log((50+5D)n)\rceil$ with integral $D$. Use $H=\lceil Dn/m\rceil+3k+2$. Write $r'$ for the remaining forks. The invariant
\[
      r'+2k\le H+1+|S|
\]
holds initially under the proposed price and survives each fork. A firing that violates thinness must consume every mark by the triple argument. If it does, free any $k$ remaining variables. The rest of the pending columns are constant on the cube. The output is a unary map of this single firing, even if many gates and forks follow it. This follows by congruence on each of the two fibers. The gate itself is a Run with zero forks and can be recorded as one compressed program. Otherwise continue until $|S|=k$, or the computation has ended. In the latter case a unary map already suffices. At $|S|=k$, the number of varying pending columns plus $r'$ is at most $H+1$.

In the report's structural ledger, at most $k-1$ marks die in a small merger and at most one at the output. This gives $L\ge n-k$ distinct branching stops. Paying for the first $L-k$ gives $R\le r-(L-k)\le A+2k+1$. Each reachable nonoutput vertex contributes one mandatory outgoing edge. Counting by destination gives $\sum(l_v-1)=k-1+E_{\rm reach}$. The summands for $l_v\ge2$ pay for one gate and at least half of its $l_v$ named pins. The lemmas last_branches and reachable_pins use these exact finite ledgers. The stronger first-merger argument above allows skipping the structural reachability pass in the schedule proof.

At a firing with no varying pin the output is constant. One varying occurrence gives a unary map composed with its source map. At $l\ge2$ varying occurrences one register is created. The sum of varying columns and remaining forks decreases by at least $l-1$, so $H$ registers and $2H$ references suffice. A side signal from an earlier branch is handled by the same rule, even at the next selected stop. The encoded tape records every retained pin as zero, one or named, and uses one instruction to fire its binary code or the oracle. There is one last output instruction. Thus $6n+H+1$ five-bit operations suffice, including no-operation padding. For $H\ge2$ their cost is at most $30n+8H$. The reference tape has $2H+1$ entries with two unary bits and a pointer of width $\lceil\log(k+H+2)\rceil$. The proof of compressed_run constructs the tape and proves replay with arbitrary unused suffix references.

For the separate large-merger menu use one unary post-map, one arity through $3n$, one constant bit per padded position and $k+1$ optional named pin triples. Each triple has $3n$ positions, $k$ variables and four unary maps. The cardinality is $4(3n+1)2^{3n}(1+12nk)^{k+1}$. The lemma both_menus proves the joint bound. The schedule diagonal uses the second menu and its four unary post-maps alone. For $m\ge50+5D$, one has $1024m^2\le2^m\le n$, $k\le3m$ and $Hm\le Dn+12m^2$. Hence the second menu uses at most $(40+4D)n$ bits, with at least three spare bits below $2^k$.

For every map from $k$ positions to $n$ inputs allocate two cubes, one for each test. The inequality $2n^k 2^{2k}<2^n$ ensures greedy placement. An old point forbids at most $2^k$ choices of a complete base row because the overwritten bits and the resulting row recover the old base. Repeated indices in a triple placement are allowed, with the first three positions naming the three variables. For a hard restriction use an injection into the requested set. Taking the first missing table in lexicographic order is a deterministic realization of the existence argument. Use zero elsewhere.

For the machine bound, a canonical implementation can restrict allocation to injections and ordered triples or fix the least preimage at duplicated coordinates. Scanning all bases and all earlier points takes $2^{O(n)}$ time. There are $2^{O_D(n)}$ tapes. Each has $O_D(n)$ instructions and evaluating the tape on all $2^k=O_D(n)$ rows costs polynomial time per tape including writing oracle calls. Sorting and finding the first gap, or pairwise comparison over the same list, preserves the exponential clock. This implementation argument supplies the uniform machine. Lean proves the family statement for every oracle with a real $D$ by increasing it to an integer and comparing floor and real logs.

For one local test, copy all $n$ inputs via self-ANDs, XOR them with $n-1$ gates, and multiplex an independent prescribed lookup with that parity. Negation of the selector fits a binary truth code, giving three mux gates. Every nonselector input varies on the parity side. Changing a second outside bit makes the selector essential for some setting. Raw copies force early branching without mergers and permit the chosen order. The lookup costs $O_K(n/\log n)$ by the packet construction at width $k$. Only one restriction is prescribed in this witness.

## 1.2 · Robust extension

Freeze every positive slice through $\lfloor s/2\rfloor$. Two larger calls would exceed the budget. On any row a remaining address can therefore be computed before the answer is supplied. The subsequent computation is a unary map of the answer, with row-dependent parameters. Constant post-maps handle rows and programs without an effective call. The finite result sparse_obstruction accepts any such family of address and postprocessing functions.

With $U=2^n$, bound the program count by $2^J$ using $s$ slots, $2s$ pointers, and $O(\log(n+s))$ bits per pointer or header. Choose $J\ge n$, of order $n\log n$ at linear price. Independently freeze each remaining cell with probability $p=32J/U$. The finite product expansion in bernoulli_transform gives $\mathbb E t^X=(1-p+pt)^{|S|}$. At $t=1/2$ the bound is $\exp(-p|S|/2)$. For $|S|>U-2J$ the mean exceeds $16J$. The expected sum of penalties $2^{2J-X}$ over these programs is at most
\[
2^{3J}\exp(-8J)=(8/\exp(8))^J.
\]
It tends to zero. Add the number of extra frozen cells divided by twice its mean to the penalty. The expectation is below one once the displayed term is below one half, so some assignment pays at most twice the mean and hits every large address set at least $2J$ times. This implements the Markov and union argument in a single averaging step.

Only the remaining $U-2J$ distinct addresses per program can matter. The product of the union size and $2^J$ is at most $2^U$. There are fewer than $2^{s+1}$ cells to sample. Including the short slices gives the bill $2^{\lfloor s/2\rfloor+1}+128J2^s/2^n$. For $1\le C<2+c$ both exponent rates $C/2,C-1$ are strictly below $1+c$. The lemma normalized_small absorbs any fixed polynomial and the square root in the denominator by the exponential gap. Applying it with larger fixed constants absorbs the floor too.

Above the threshold a literal prefix of the length-$s$ slice stores an arbitrary table. Even at equality, $2^{\lfloor Cn\rfloor-n}\ge 2^{(1+c)n}/2$ eventually exceeds $R_n$ by the diverging square-root factor. A committed cell spoils at most one prefix. For $n>4$, normalized_repair uses $(1+c)n\le s-n+1$ and $\sqrt n>2$ to absorb the rounding loss, including odd $n$ at $c=1/2$, $C=5/2$. Then fresh_prefix constructs the extension. The obstruction concerns arbitrary commitments and arbitrary target tables. It gives no efficient missing table for the correlated forcing construction, so it leaves universal mixed $5n$ open.

## 1.3 · One shared child

Assume a common collapse coefficient $C$. At width $m$, if some bounded prefix has no price-$Cm$ circuit, select the first failing slice. Enumerate the prefixes, expand each table and ask the existential circuit agreement question on the expanded instance. The resulting language would violate the collapse at infinitely many widths if failures persisted. On success, recover the first padded description one bit at a time by the same existential test.

For $v=(C+1)m+r$ use one child at width $Cm+\lceil\log((m+2)^5)\rceil+c_C$. Its disjoint tags store all the relevant description bits and the oracle answers. A length-$j$ word with integer value $y$ has sentinel index $2^j+y$, so different lengths cannot alias. The prefix excess $r\le C$, circuit bit index and tag fit the additive padding for fixed $C$. Each request to the child uses the same bottom description. The Lean proof shows the width ratio tends to $C/(C+1)$ uniformly for any choice of bounded remainders, and iterates a factor $\alpha$ between this limit and one. The advice and maximum query bounds are $O_C(\alpha^j v\log(v+2))$ and $C\alpha^j v$. Multiplying the per-level polynomial clocks gives $v^{O_C(j+1)}$.

At fixed depth and fixed finite set of machine indices only finitely many thresholds need to hold. Increasing both parameters slowly with thresholds at least $2^j$ gives the common quasi-polynomial cutoff. To obtain a polynomial cutoff for a fixed tolerance, fix the depth first. Conversely enumerate all indices through $n$ and all advice of at most $Bn$ bits. Encoding those advice strings by sentinels gives fewer than $(n+1)2^{Bn+1}$ possibilities. The joint first gap has an exponential oracle algorithm at every fixed $B$ because the interpreter cutoff is common. Its own index eventually occurs in that list. The theorem advice_diverges assumes that for each $B$ one fixed index eventually produces the first gap using the available advice. If $|h_n|\le Bn$, that code would put the gap in the list. This contradiction gives $|h_n|/n\to\infty$. The closure of the language class under these machine constructions is the paper step.

## 2 · Nonlinear lifetimes

The cone starts at a varying output and follows both pins when they vary on the block. A retained varying wire must occur in every allowed traversal, by induction on the path from the output. Taking the union of the occurrences on each side of a cut proves simultaneous minimality, even for cuts in gaps between occurrences. The example with $g=xy$ and $h=g\oplus z$ forces $g$ on every block with all three bits free. An identity relay changes nothing. A cancellation $g\oplus g$ is already constant, so the traversal may stop there.

### Routing and sharp price

Let $P=M/Q$ and leave $w'$ of the $t$ products shared. Build the high selectors in prefix order. Replace each other nonlinear gate by $P$ copies, $P$ masks and $P-1$ XORs. The masks select the same result at each address. Each unselected mask is constant zero, and its otherwise unshared copy is behind it. Therefore only the shared gates can span a cut. The charge is $S+(3P-2)(t-w')+2P+d$. If XOR is free, split the free bits nearly in half on each block and form high and low minterms. XOR precisely the desired columns for each high row. Only $O(P\sqrt Q+P+d)$ nonlinear gates are needed, which is $o(s)$ at both prices. In the charged model the cost of those XORs matters.

For $A$ high rows and $B$ low columns, $J=\lceil B/L\rceil$ packets and $k$ outputs, the lookup ledger is
\[
G=2(A+B)+v+JL2^L+kA(J+1),\qquad G_\times=2(A+B)+kA .
\]
The double sum in packet_lookup selects just the actual row, packet and column. Precomputing every subset by its own tree is sufficient. At full width use $B=2^{\lceil4\log d\rceil}$ and $L=d-\lceil8\log d\rceil$. Then $A=M/B$, $JL\le B+L$ and $JL2^L=O(M/d^4)$. Begin every high prefix with the selector bits. The prefix gates through the selector are constant per block, and every longer prefix vanishes off that block. The same holds for its final row mask. Replicating just the low minterms costs $O(PB+P+d)$, or $o(M/d)$ since $Q$ dominates every polynomial in $d$. Packet XORs remain shared. The finite theorem sharp_lookup bounds $dG_{\rm routed}/M$ by $1+2/m$ once the displayed loss, row and residual inequalities there hold. Each holds eventually for any fixed positive $m$ by these estimates.

In a pruned depth-first traversal the root is known and each further gate is discovered on exactly one first visit. This leaves $2t-(t-1)=t+1$ named occurrences. Store one flag per occurrence, four truth bits per gate, fixed-width names and a length header. The bit count is
\[
(t+1)\lceil\log(t+d+2)\rceil+6t+O(\log(t+d+2)).
\]
The theorem dfs_counts takes the first-discovery count as a traversal invariant. The replay encodes and decodes actual DAGs including shared predecessors. Direct outputs use a separate header case. For $t\le mM/((m+1)d)$ the pointer width is eventually at most $d$ and the residual header and linear terms fit the slack in sharp_dfs. The image then misses a word by dfs_gap. Taking $m$ arbitrarily large gives the matching leading constant. The asymptotic substitutions and correctness of translating unrestricted DAGs into these traversals are paper arguments.

### Read-once covers

Use $h=2^{48+\lceil2\log d\rceil}$ shifts on $R=M/h$ vertices per side, $k=h/4096$ label bits per vertex and $\delta=2^{-20}$. The output at $(x,i)$ is the inner product of column $H_i$ with the sum of the two incident labels. To see that appropriate shifts and columns exist, a fixed nontrivial character of a uniform shift is a fair sign. The moment bound $\cosh u\le\exp(u^2/2)$ and a union bound give failure at most $2R\exp(-h\delta^2/8)$ for bias $\delta/2$. Independently, the expected number of nonempty local column dependencies of size at most $\delta h$ is bounded by $2^{-k}(e/\delta)^{\delta h}$, which tends to zero. Enumerating these finite choices takes $2^{\mathrm{poly}(d)}$ time. This existence and spectral construction is on paper.

A nonzero dependency of edge fraction $e_0$ touches at most $e_0/\delta$ of either vertex side. Subtract the means from the two indicator functions. On the orthogonal complement of constants, the average shift operator has norm at most $\delta/2$ by diagonalization in the character basis. Cauchy–Schwarz gives $e_0\le(e_0/\delta)^2+e_0/2$, hence $e_0\ge\delta^2/2$. Thus projections through $\theta M$ coordinates have independent rows for $\theta=\delta^2/4$. The dimension bound is $2Rk=M/2048$. Two balanced label lookups at packet width $\lfloor(\log R)/4\rfloor$ plus polynomial overhead give $(8/4096+o(1))M/d$ gates. Only $O(\sqrt M\,\mathrm{poly}(d))$ are nonlinear. The routing overhead is $o(s)$ by $M\le16sd$ and $P=M/Q$, so all words have zero crossings.

For a fixed sequence of boundary vertices, suffix compatibility fixes the assigned sets. Splicing permits the Cartesian product of the assignment sets for all pieces. A graph saving $\Delta$ bits therefore has a pair allowing at most the fraction $2^{-\Delta/T}$ in some piece, $T=1/\theta$. Each uniform projection has equally sized fibers, so the union over $H_0T2^{2W}$ pairs must satisfy $2^{\Delta/T}\le H_0T2^{2W}$. This is (10). The Lean statements narrow_piece, projection_cover and cover_saving work with integer exponents or rounded logs. The real version follows by the same product inequality and taking logarithms. These results require splice compatibility. Repeated reads with consistency checks fall outside this premise.

### Singleton without an affine index

Charge the first occurrence of a nonlinear gate once. Charge any later occurrence at the cut immediately before its block. This proves $\sum t_j\le t+w(P-1)$, including nonconsecutive uses. For rational $0<c<\beta<1$, at most $(c/\beta)P$ blocks can exceed $\lfloor\beta\sqrt Q\rfloor$ products if the total is at most $cP\sqrt Q$. Pad light blocks to $m=\lfloor\beta\sqrt Q\rfloor$ products. Expand the affine wires into masks on constants, raw bits and previous products. Each truth code has the expansion $a+bx+cy+exy$. Counting two operand masks and a final readout gives $B_m=m^2+2m(d+1)+d+1$.

Enumerate all order and exception-set pairs and their local descriptions, allowing a full word on exceptional blocks. The log mass is bounded by
\[
O(N)+P+M-(1-c/\beta)P(Q-B_m)<M .
\]
Indeed $B_m/Q\to\beta^2$, $P=o(M)$ and $N=o(M)$. The finite inequality mask_mass uses the exact count of exceptions. Count masks with multiplicity. Two child prefix counts add up to the parent even with repeated descriptions and interleaved block orders. The deterministic descend chooses the smaller, breaking ties toward zero. After $M$ steps its mass is zero. Recomputing block counts locally costs $2^{O(Q)}$ times polynomial work per block. The number of partitions and exception sets fits $2^{O(N)}$ at these scales, and products of counts have polynomial bit length. This proof does not put the original bare budgets below the aggregate product threshold.

## 3 · Depth and approximation

For each low input make the clause excluding it. In every high row AND the high literals and the clauses for the row's zeros, then OR the rows. The clauses filter every forbidden low input and no permitted one. Empty sets of exclusions and entire zero rows both work. The gate count is $2^{\lfloor d/2\rfloor}+2^{\lceil d/2\rceil}+1$.

With wire charging at $v=d-10$, group high rows by the subset chosen within each low packet. Form minterms, both sets of grouped XORs, paired ANDs and the final XOR in four layers. Each row supplies one high-side occurrence per packet. Thus a sufficient wire bill is
\[
B\log B+J(L+3)2^L+A(J+v).
\]
As above $B$ is within a factor of two of $v^4$, $L=v-\lceil8\log v\rceil$, and $AB=2^v$. The main term is $2^v/L$ with relative error tending to zero. The lemma quarter_wire gives the strict price comparison using the laxer bound $2\cdot2^v/v$ and $M\le16sd$.

For $v>0$, sum $\binom vj(v-2j)^2$ by Pascal induction to get $v2^v$. When $2r\le v$ and $(v-2r)^2\ge16v$, each small index contributes at least $16v$ times its multiplicity. Thus $16\sum_{j\le r}\binom vj\le2^v$. The weighted binomial identity bounds the ball by $D^r\exp(m/D)$. At $m=16e$, $D=16$, this yields $(16\exp(1))^e<2^{8e}$. Union over all coefficient vectors misses a word. Averaging over ignored coordinates or polynomial randomness shows that those cannot give a universal pointwise guarantee either.

On a prescribed part of a block, count pairs of coefficient vector and error mask. Holding the mask fixed gives an affine system with either zero solutions or $2^{R-\mathrm{rank}}$. Holding the polynomial fixed leaves $\sum_{j\le e-u}\binom hj$ choices when $u$ mismatches are forced and $h$ rows remain, and none if $u>e$. The local_counts identity exchanges the sums. The block log cost is at most $Q/16+Q/2$, so allowing half the blocks free costs at most $25M/32$ before the $O(N)+P$ indexing terms. An error total of at most $M/32$ forces at least half the blocks to work. Restricting to affine flats preserves the degree bound by substitution.

For each wide OR use $1+\prod_j(1+L_j)$ over the binary field. At zero all masks vanish. At a fixed nonzero vector, independent fair linear tests all vanish with probability $2^{-t}$. For a fan-in below $t$ use the exact OR. The degree multiplier is $\min(b,t)$, and a union bound on the first wrong gate adds the per-gate errors, even with arbitrary intervening affine layers. At $q\ge256$ the explicit level of $2^{\lfloor q/3\rfloor}$ gates with $t=\lfloor q/3\rfloor+5$ has error budget $1/32$ and fits the degree cutoff. This construction uses the same additive prefix descent. The assembly into a time-bounded printer is the algorithmic argument here.

## 4 · Total evaluators

Let $M=2^d$ be the table length, $a=\lceil\log(s+N+2)\rceil$ and $b=(2s+1)a+4s$. A total evaluator returns a valid table on every code. Its image must equal $B_N$.

### Joint output, fibers and arbitrary orders

Write the output as $b_0+Lx+Gg(x)$ for $t$ products. The span of $L$ and $G$ contains every unit by subtracting a preimage of zero from the unit preimages. Thus every word is $U(x)+Gz$ for some pair. Counting the pairs gives $2^M\le |B_N|2^t$, the quotient bound without choosing a basis for the quotient.

Summing fiber sizes proves that at most $\eta K_l$ occupied prefixes exceed $2^{b'}/(\eta K_l)$. The smallest fiber also meets the average. A nonzero polynomial of degree at most $e$ has density at least $2^{-e}$. The Lean proof uses a nonzero derivative whenever a zero exists. Its support is covered by the original support and a translate. Induction on degree then gives the bound. Combining the two statements with the multiplicative upper factor $F$ gives
\[
e\ge\log K_l+\log\eta-\log F.
\]
The positive density hypothesis is essential. The predicate domain can be a different finite cube. A raw-rank factorization uses only $u_0$ affine coordinates plus an affine summand, so the degree is at most $\max(1,u_0)$ by expansion in the minterms of those coordinates. Reverse substitution in the product circuit bounds it by $t+1$. At $u_0\le2t$, the second branch of (13) is at least $755t/2000$. The full minimum is at least $755(e-1)/2000$ for a degree lower bound $e$. A lower bound of $755t/2000$ on that minimum also requires $2000u_0\ge755t$. A redundant product with constant operands already violates the unrestricted version.

For arbitrary simultaneous equations, translate one common solution of the affine background and product equations to the origin. Write $a_i,b_i$ for the operand values there. In direction coordinates the equations read $Z_i+a_ib_i=(A_i+a_i)(B_i+b_i)$. The kernel of the linear map with coordinates $A_i,Z_i-a_iB_i$ consists of good directions. Its codimension is at most $2t$. The proof cyclic_density picks a representative of each key and subtracts it before projecting. This covers the projected background by at most $2^{2t}$ translates of the projected solutions. No triangular ordering is used. Density is measured relative to the background projection.

### P2-1 · Occupancy repair

Put $l=M/64$. In ordinary integer order the first $l$ addresses have distinct low $d-6$ bits, and the high-zero minterm selects the initial power-of-two interval. In an order beginning with $0,2^{d-6}$ both low-bit addresses are zero. Repetition misses 01. The switched construction below likewise uses integer order for the lookup and high-zero selector. The averaging and projected-density proofs only refer to a fixed coordinate map.

For an arbitrary injection of the prescribed positions into the cube, choose the majority bit $b_0$ and list the at most $M/128$ exceptions. Split the addresses into high rows and $B=2^{\lceil4\log d\rceil}$ low columns. Pad the last packet with unused columns. For every packet of $64d$ columns precompute all subset XORs of size at most $h=\lfloor d/12\rfloor$. The weighted binomial estimate at $D=1024$ bounds the total gates of one library by
\[
d\,2^{10\lfloor d/12\rfloor+2(\lfloor d/16\rfloor+1)}.
\]
This uses $\exp(1)<4$ and the charge $j-1$ per subset of size $j$. Its exponent is at most $23d/24+2$, so polynomially many such libraries cost $o(M/d)$. The selector and minterm costs satisfy the same estimate.

For each high row and packet split the exception positions into disjoint groups of size at most $h$. A row with $a$ groups needs at most $a-1$ XORs, one AND to mask it and one XOR into the result. Empty rows need none. With $A=M/B$ rows the group count is at most
\[
A\lceil B/(64d)\rceil + \lfloor M/128\rfloor/h
   \le (1/64+12/128+o(1))M/d.
\]
Here the slash on the group count can be rounded down. The library, high masks, one extra XOR per row, possible complement, and $O(A)$ rounding are absorbed in the residual. Thus the leading coefficient is $7/64$. Since $M<4b=(8+o(1))sd$, the budget is strictly below $s$. For explicit sufficient conditions, full_occupancy uses $8M\le65sd$, $h\ge256$ and a residual at most $M/(4096d)$, also allowing a packet rounding error of that size. The construction returns the groups and proves pointwise recovery. The card theorem counts $2^l$ prescriptions. Any shorter prefix extends arbitrarily. This is valid for every fixed order.

If the algorithm takes the smallest estimate among $2^q$ children with one-sided factor $2^{0.49q}$, the chosen true mass contracts by $2^{-0.51q}$. At the first boundary $l\ge M/128$, steps of size at most $D_0N$ give $l\le M/64$ eventually. The true mass is positive by occupancy. The acceptance density of an estimate for that child is bounded by $2^{-0.51l+0.49D_0N}$. Raising to the hundredth power removes fractional exponents. The lemma prefix_cost uses the degree-density inequality at this boundary. This is an obstruction to computing the estimate in the specified uniform predicate model. Conditional normalization, separate scalar weights or direct argmin procedures need additional arguments.

### Folding, bank and small lengths

Choose $B=2^u$ of order $s/\log s$ and greater than $d+2$. Reserve $2B$ slots containing a bank of constant outputs at IDs $B$ through $2B-1$, with only the last zero. Every pointer with free low $u$ bits and the selected high part is legal. Starting from one, AND the selected bank entries through the remaining slots. The table is constant across addresses. Its nonempty zero-prefix predicate on these bits is
\[
1+\prod_i(1+\prod_j x_{ij}).
\]
The all-ones low address is the unique exceptional address, so the sum of each inner complement over its cube is one modulo two. The sum of the whole predicate is one on the product cube. Lower degree would force even parity. Product and sum degree rules give equality at $(s-2B)u$. For a prefix with a $g$-gate extension, use the same bank, relabel that extension, reserve the final XOR, and use $s-g-2B-1$ chain slots. The restriction still tests exactly chain-zero. The extension_degree lemma pulls a degree bound along the affine embedding. With $s-g\ge\epsilon s$, the slot estimate gives a constant multiple of $b$.

For fallback-to-zero pointers the pool consists of the source columns followed by one copy of the zero column per surplus address. A histogram therefore gives every pointer multiplicity exactly. The two inputs are drawn with replacement. After a choice of two bins and a truth code, increment the corresponding output bin. The rawFold and histFold recursions agree for every suffix by induction, including the excess choices at the final output. There are at most $(s+d+3)^{2^l}$ histograms per layer. Modular folding generally also needs the ordered initial segment receiving extra preimages. On a single row exactly eight truth codes give one for each input pair. With $w_i$ the output pointer weights, $P_0=2^{b-a}$ and raw values $x_j$, the exact one count is
\[
 P_0\left(w_1+\sum_j w_{1+j}x_j+\tfrac12\sum_i w_{d+2+i}\right).
\]
Here one_row clears the denominator and takes the gate balance established locally by fair_truth_bit. Unused records remain part of the count.

### P3-1 · Totality and the finite fallback

At $N=1$ on the power schedule, $s=1,a=2,b=10,d=5$. The output ID must fit into two bits although there are eight sources. Modulo eight it still lies in $0,1,2,3$. These are the constants and first two inputs. The third input, column 4042322160 in low-row-first order, is absent. Direct functions including complements contribute 12. The ten pairs each contribute the ten functions genuinely using both variables, yielding 112 in total. modular_overflow computes the two image sizes on 32-bit columns. pair_classification verifies the two-input normal forms.

A normalized new binary operation either reduces to a constant or signed old signal, or uses an unordered pair of distinct earlier nonconstant signals. Absorb signs into the truth code. Four conjunction polarities and XOR give representatives up to output complement. Discard dead gates and use the final gate as output, keeping the last sign. Hence a sufficient count is
\[
2(d+1)+2\sum_{t=1}^s\prod_{i=0}^{t-1}5\binom{d+i}{2}.
\]
normalized_capacity accepts that coverage by normalized names, and capacity_formula proves the exact formula for their count. Whenever $2^a\ge s+d+2$, legal strings directly encode every circuit, using the output pointer and padding as necessary. Otherwise enumerate distinct derivable tables in fixed order and use an exhaustive surjection from the codes. The total_decoder proof uses a left inverse of an injection. Finite enumeration implements that convention uniformly.

The replay checks both schedules at every $1\le N\le15$. The insufficient pairs $(N,s)$ are $(1,1),(1,5),(2,3),(2,10),(5,25),(6,8)$. The Lean tally checks the capacity against $2^b$ at all six. For $N\ge16$ both prices satisfy $s\le N^2$, giving $a\le N$ and $2b\le6N^3\le2^N$ by induction. Thus $d\le N$ and the field width suffices. The finite fallback also applies to the small-length clause of the DFS core convention.

### Retagging and variable-prefix hardness

With $L=(s+1)a+6s+O(\log(s+d+2))$ bits the DFS core has $h=b-L=\Theta(b)$ spare bits. Fill malformed traversals by zero. Use $d+1$ bits to name the first one or the all-zero outcome for tags at least $M$. When the core disagrees emit the named unit or zero. These are valid tables at the eventual prices. Matching tags keep every core output attainable. Exactly the tags at least $l$ pass the zero-prefix test. The count is $(2M-l)2^{b-d-1}$ including the empty and full prefixes. A comparator on the tag alone suffices.

In a separate total encoding, a zero switch selects the core. A nonzero switch checks a padded $N$-bit verifier on $m$ witness bits. On success emit a leading one, the exact verifier code and then zeros. The short power-of-two lookup and high-zero mask in lexicographic order cost $O(N/\log N+d)=o(s)$. On failure emit zero. Only the specified verifier contributes to its switched prefix, and every valid witness has the same multiplicity. Thus
\[
 C(p)=ZU_*+R,\qquad U_*=(2^h-1)2^{L-N-m},\qquad 0\le R\le2^L .
\]
Integer division gives $Z$ for large $N$. At $r=N+1$ the threshold $2^{L+\lceil r/2\rceil}$ separates zero from positive counts even after a factor $2^{0.49r}$ in either direction. The sufficient spare-bit hypothesis of switch_gap follows from $h/N\to\infty$. This gives the one-query metric reduction for counting polynomial witnesses by encoding their polynomial verification circuits. Restricting the verifier to at most one accepting witness gives the UP case. The finite lemmas prove the identity, integer recovery and gap. The conversion of clocked predicates to circuits and the complexity-class consequences are on paper.

For a fixed all-zero decision test, only polynomially many input pairs of bounded length occur. Maintain a disjunction of restrictions, branch once and prune groups of $p+2$ when there are at most $p$ possible yes outputs. Reduce each pair consisting of the first formula and one other. If two reductions coincide, either the first works or the corresponding two formulas have identical satisfiability, so one may be discarded. If all reductions differ the first must be false. The sparse_prune theorem explicitly returns injectivity and falsity or a colliding pair with preservation of the disjunction. Repetition keeps the list polynomial. This argument does not allow a separate arbitrary threshold as additional query data. It yields no hardness theorem for ordinary folded pointers.
