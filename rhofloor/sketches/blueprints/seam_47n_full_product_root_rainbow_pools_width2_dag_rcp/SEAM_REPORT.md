# Seam 47N · Separators inside the surviving search

Stage 1 on `eb09d003f27f4c4ce7af54f71755b7420e56284f`. All logs are binary. [Exact finite checks](probe_seam47n.py).

## 1. Result

For the full collision crossing of Seam 46N, a short proof needs a graph of **large treewidth even on a single column, after deleting the easy parts and canceling edges**. The obstruction holds again inside every surviving private pool, even with a new proof chosen for that pool after seeing the column. It is simultaneous with rare inherited sets in one common computation. It does not give a superpolynomial size bound for general graphs.

Here are three consequences for $m=q^a$, fixed integer $a\ge16$, $N=\Theta(q^2m)$.

* For **every polynomial** bound on proof size the surviving graph needs treewidth at least $m/q^{4+o(1)}$. Every participating predicate carries an induced diagonal of order at least $q^{\sqrt q/2}$ of fixed rainbow pools. For any fixed $\epsilon>0$ we can instead require order $q^{\Omega_{a,\epsilon,K}(q)}$ and treewidth $\ge m/q^{4+\epsilon}$ for size $\le N^K$. The two conclusions use different normalizations.
* For every fixed $0<\epsilon<1$, treewidth $\le m/q^{4+\epsilon}$ forces size $q^{\Omega_{a,\epsilon}(\log q)}$ on the original proof graph. The same test works on the subgraph defined below, with the probability qualification in Theorem 1. There is no bound on coefficients, depth, fan-in to a shared descendant or number of uses of a line.
* **Width times treewidth (§§9.1–9.2).** For any fixed $0<\eta<1$, line width $W$ and treewidth $w$ with $W(w+1)\le m/q^{3+\eta}$ force size $q^{\Omega_{a,\eta}(\log q)}$. For DAG Stabbing Planes there is a corresponding bound with the maximum number of stored inequalities plus one in place of $W$.

The argument charges a shared vertex **once**. Arrange the surviving vertices in a rooted forest of bags, with interactions only between comparable bags. Process each vertex once in proof order. It sees all earlier marks on its chain of ancestor bags, even ones made by unrelated inferences. A child lower in the forest may have seen additional marks. They are small enough, in aggregate, to be ignored at this inference. This uses a different pool scale at each level. One chain describes a proposal, regardless of how many other branches the proof used. The full root makes the final proposal impossible. A second use of the argument starts with one fixed rainbow pool instead of the whole product.

The gain over the cone count is topological. A long path, a tree, or many large cones attached along narrow separators no longer suffice. The price is a tradeoff between diagonal order and number of separator levels. The canceled graph here uses compact offers available at the two children. It is **not** claimed to be the graph of the exact unrestricted run of 46N.

## 2. Crossing and conventions

Let $q$ be a sufficiently large power of two, $k=q+1$, $H=1+\log q$, $[u]=\{1,\ldots,u\}$. A row $x\in X=[m]^k$ selects cells $K_x=\{(i,x_i):i\in[k]\}$. A column $y\in Y=[q]^{km}$ colors all cells. Probability uses independent uniform colors, and row and column fractions use the original spaces. An answer names two selected cells of different positions and their common color. A partial map has a fixed row domain and labels each of its rows by a subset of its selected cells of size $\le q$. It is valid when **every** label contains a repeated color. An answer gives a pair label on its row domain when its color claims hold. Bundles use a fixed first available label on overlaps. Write $E_C$ for distinct colors on $C$.

The Boolean formula requires a selection in each position and a color at each cell. Implement each long OR by a prefix chain ending in a forced one, with clauses $\neg v\lor d,\neg w\lor d,v\lor w\lor\neg d$ for $d=v\lor w$. Forbid the four bits of each answer from being one together. Choosing one selection and one color proves unsatisfiability by pigeonhole. This gives the stated $N$, polynomially many clauses and width at most four. Take one-hot assignments from $X,Y$ and evaluate the auxiliary gates on their own sides. Only answer clauses can fail.

A binary search DAG starts at $X\times Y$. Every nonterminal predicate is covered by its one or two children. Each terminal has a fixed valid answer throughout. Arrows go from conclusions to premises. Each predicate is the intersection of two triangles, each a prefix in a fixed row order with length depending on the column. This includes comparisons of arbitrary real labels and equality of arbitrary labels by opposite comparisons. We write $A_v=A_v(y)$ for a slice. It has at most $(|X|+1)^2$ possibilities. Fix representative lengths for each possible slice. One can work on the original graph or replace every predicate by its first representative in children-first order, keeping that representative's children and pruning unreachable vertices. This preserves coverage and acyclicity. The distinct-predicate statements use the latter version. We apply graph bounds separately on the original, since identification need not preserve treewidth.

A Boolean-semantic $R(\mathrm{CP})$ proof here takes clauses as sums of literal values at least one, Boolean boxes and tautologies, and uses disjunctions of at most two affine inequalities, implied on the Boolean cube by at most two earlier lines. End with falsity. Separating the two contributions to each falsified atom gives a triangle. Thus the crossing gives precisely the needed covering implications. The result also applies to width-two contextual integer derivations with complement $-a z\ge1-c$ of $a z\ge c$, complementary axioms and cuts, weakening, contraction, removal of false constants, positive scaling, positive integer combination and division by a common left-side divisor with upward rounding. Retain the union of contexts in binary rules. If all context atoms fail, addition, integrality or the complementary cases give the implication.

The question is [GGKS, Question 10.1, p. 23](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf). [Folwarczný, Theorem 2](https://arxiv.org/pdf/2201.05662) compares protocols for partial monotone functions with a constant number of inequalities to binary equality protocols. Our proof needs no protocol simulation and makes no claim that such a conversion preserves the graph or the records.

## 3. Parameters and statement

Use integers $d\ge1$ and $z\ge\lceil\sqrt q\rceil$ with
\[
 t_i=(2a)^i z\quad(0\le i\le d),\qquad
 j=2a t_d\le q/(8a),\quad L\le q^{z/4},\quad M=\lfloor q^{z/2}\rfloor .
\]
Here $L$ is an integer upper bound on the number of vertices. Put
\[
\begin{split}
 r&=m/q,\quad p=\left\lfloor{\lfloor r/64\rfloor\over 2^{18}q^2H}\right\rfloor,\quad h=\lfloor p/1024\rfloor,\\
 \ell&=\lceil\log(2+L(|X|+1)^2)\rceil,\quad b=\lfloor h/(100\ell)\rfloor,\qquad
 n_i=r m^{-i}|X|,\quad \gamma_i=q^{-i},\\
 g&=\lceil\log(2|X|+1)\rceil^2,\qquad
 \tau=n_{t_d}/16,\quad \rho={n_{t_d}\over128g|X|},\quad
 \kappa={\rho\over 2gM},\quad T=2^k m^j .
\end{split}
\]
For pure equality use $g=1$. In particular $b=\Theta_a(m/(q^4H^2))$. All enumerations and priorities below are fixed before sampling. No computational efficiency is required.

A pool $(B,C)$ has $C\subset K_x$ for $x\in B$, $|C|\le q$, and for uniform $x\in B$ each nonempty set $U$ occurs inside $K_x\setminus C$ with probability $\le r^{-|U|}$ (called $r$-spread). A diagonal has all its on-block pairs inside and **both** cross directions outside the predicate. A forest of bags partitions a graph into bags on a rooted forest. Endpoints of every edge must be in equal or ancestor-related bags. Height counts bags and load is the maximum total number of vertices on a root-to-bag chain. Treewidth refers to the underlying simple undirected graph.

**Theorem 1.** For any fixed solving DAG and the menus of §§5–7, except on column mass at most $L/M+2^{-h}$, all of the following hold.

1. In the graph of surviving local edges of §§5–6 there is a connected component with **no forest of height at most $d$ and load at most $b$**. In particular its treewidth $w$ satisfies
\[
                   w+1>{b\over d\lceil L^{1/d}\rceil}.                 \tag{1}
\]
   Only vertices reachable from the full root before easy stops are used. Every vertex in this component has a diagonal of order $>M$ through the sampled column with block fractions $\ge(\rho,\kappa)$, all columns hard. Each block contains a subblock with a fixed pool of size $\ge n_j$, core size $<j$, rainbow throughout a fixed column side of fraction $\ge\kappa/T$. The restricted diagonal still goes through the sampled column. No valid public map covers $1/64$ of any such pool on that side.
2. On **every** surviving edge, even after any two valid compact offers of the two premises, another valid public map and a predictable erasure, more than $\tau$ routed rows remain. This includes subtracting actual compact offers at the child and sibling. Every such residual $J$ contains a pool as above, fixed given the local data. Conditional on the data and selection in the component, every fixed map missing $\le\tau$ rows of $J$ has validity probability $\le2^{-4h}$. So does every fixed map serving even $1/64$ of the specified pool. The two statements have different proofs. In particular a traversal of the original proof on the residual must still make $\Omega(b)$ ambiguous reports, or $\Omega(h)$ for equality, with the conventions of §8.
3. At the sampled column, below **each** of these edge pools and each through-column vertex pool, the **same** exact inherited-set computation of §7 must escape its prescribed lists. There is a first escape with a connected transmission cone of $>b$ vertices inside that descendant region. One can take the lists to give conditional record probability $<2^{-h}$ at the escape. This is about the location set itself. The cones need not be disjoint.
4. There is a second, independent separator test on **each** of these pools at the sampled column. Even a newly wired single-column search on that pool with slices from the proof, stopped at arbitrary valid entries of the enlarged map library, requires (1) with $d$ replaced by $d'=\Theta_a(\log q/\log\log q)$ for size $\le L$. See §9 for the more general bound. This applies in particular to the original child DAG clipped to the pool, with arbitrary sound pruning on the full clipped slices. It does not presume that a traversal's actual arrival sets are slices.

### 3.1 The graph calculation

A tree decomposition assigns vertex bags to nodes of a tree, covering the vertices and edges, with the bags containing a given vertex connected. Its width is maximum bag size minus one. In a graph of treewidth $w$ on $n$ vertices, for any integer $F\ge1$ one can remove at most $F(w+1)$ vertices leaving components of size $<n/F$. Root a decomposition and assign each vertex's unit weight to one containing bag. Process upwards, selecting a bag and passing zero whenever accumulated unpassed weight reaches $n/F$, otherwise passing the accumulated weight. Each selection consumes disjoint weight. After removing the selected tree nodes, the weight in each remaining tree component is below threshold by the pass at its highest node. Delete the vertices of the selected bags. Every remaining vertex lives in one tree component by connectedness, and adjacent ones live in the same component.

Make the deleted vertices one forest bag and recurse on components. Empty bags may be suppressed. Restricting a decomposition gives the same width bound on each subgraph. With $F=\lceil L^{1/d}\rceil$, after $d$ rounds no vertices remain. The load is at most $dF(w+1)$, proving (1) by contraposition. Components may be handled independently.

For $z=\lceil\sqrt q\rceil$ take the largest allowed $d$, of order $\log q$. For $L\le N^K$, $L^{1/d}=O_{a,K}(1)$. More generally for $L\le q^{c\log q}$ with $c=c(a,\epsilon)>0$ sufficiently small, $L^{1/d}\le q^{\epsilon/2}$, giving the claimed restricted size bound. For fixed $K,\epsilon$ take a constant $d>2(a+2)(K+1)/\epsilon$ and $z=\lfloor q/(8a(2a)^{d+1})\rfloor$ for the linear-exponent diagonal variant. Subgraphs cannot have larger treewidth than their ambient graph. This proves the consequences in §1 once Theorem 1 is established.

## 4. Two estimates

We include the collision estimates to specify their uniformity. A witnessing pool need not contain the row to which its core is assigned.

**Rainbow test.** Fix the colors of a rainbow core $C$. Suppose a finite law on labels $W$ of size at most $q$ has $R$-spread residuals $W\setminus C$. The probability that none of the positive-mass labels is rainbow is at most $2^{-P}$ for $P=\lfloor R/(2^{18}q^2H)\rfloor\ge1$.

An empty residual settles the assertion. Otherwise keep a group $l\le|W\setminus C|<2l$ of mass at least $1/H$ for a power of two $l$, so residuals are $R'=R/H$-spread. Normalize a rainbow indicator by its positive expectation, obtaining $f_W$. On success residual colors form an injection from $q-|W\cap C|\ge l$ colors. Any specified $u$ of them have joint atom bound $(3/l)^u$ since the largest $u$ factors of $v!$ have geometric mean at least $(v!)^{1/v}\ge v/3$ by the exponential series. Thus conditioning on $u$ residual colors bounds the normalized expectation by $(3q/l)^u$.

For each $Z\subseteq W\setminus C$ take the alternating sum over $A\subseteq Z$ of $(-1)^{|Z|-|A|}\mathbf E[f_W\mid y_A]$. These terms sum to $f_W$ by cancellation, have constant term one, norm at most $(4q/l)^{|Z|}$, and average to zero in each of their own coordinates when nonconstant. Expand the $2P$-th moment of $\mathbf E_W f_W-1$ with independent labels. Surviving tuples of nonempty terms have no singleton cell. For fixed term lengths $d_i$ summing to $D$, at least $D/2$ occurrences repeat earlier cells. With $c_i$ repeats at step $i$, old cells can be chosen in at most $(4Pl)^{c_i}$ ways and occur with probability at most $(R')^{-c_i}$. New ones have at most $(2l)^{d_i-c_i}$ choices. Iteration bounds the expected count by $(2l)^D(2P/R')^{D/2}$. There are at most $2^D$ length lists and $\prod_i(d_i+1)\le2^D$ repeat lists. Thus the moment is at most
\[
 \sum_{D\ge2P}(32q\sqrt{2P/R'})^D
 \le\sum_{D\ge2P}8^{-D}<2^{-P}.
\]
Failure gives centered value $-1$. This proves the test, also after averaging over rainbow colorings.

For any fixed pool and fixed map serving at least $1/64$ of it, sampling uniformly on served pool rows gives residual labels $\lfloor r/64\rfloor$-spread by inclusion. Thus
\[
 \Pr[E_C\ \text{and map valid}]\le2^{-p}.                       \tag{2}
\]
There is no conditioning on a column-dependent choice here. We will count all alternatives. Unions of several fixed maps with fixed priority can first be made one map.

**Row operation.** On $A\subseteq X$ assign to each $x\in A$ the first core $C\subseteq K_x$ of size $<i$ with a pool inside $A$ of size at least $n_i$. Fix one witnessing pool by enumeration. Call this partial map $P_i(A)$ and the unassigned rows seeds. For a prefix order test each row on the available prefix through it. There are at most $\gamma_i|X|$ seeds, even over the whole order. Indeed otherwise for the seed set $S$ maximize $r^{|C|}|S_C|$ over patterns, where $S_C$ consists of rows containing $C$. Comparing with the empty pattern and using $|S_C|\le m^{-|C|}|X|$ gives $|C|<i$ and $|S_C|>\gamma_i|X|r^{-|C|}\ge n_i$. Comparison with extensions gives spread. The last such seed qualifies, impossible.

A relative form works on a pool $(B,C_0)$ with $r_0$-spread residuals. For $1<r_1<r_0$ use cores $C_0\cup U$ with $U$ disjoint from $C_0$ and $|U|<i$, requiring $|C_0|+i\le q+1$. Demand $r_1$-spread residuals and pool size at least $r_1r_0^{-i}|B|$. The seed bound is $(r_1/r_0)^i|B|$. The same maximization now uses $r_1^{|U|}|S_{C_0\cup U}|$ and the upper bound $r_0^{-|U|}|B|$. In both versions pools and assigned labels are determined by row data alone.

## 5. Public offers and geometry

First fix the exact record scheme and lists of §7. Include its compact candidates as public maps. Also include the empty map, up to $2^h$ arbitrary maps per vertex per slice, and all padded lists of at most $h_0=\lfloor h/\lceil\log(1+k^2m^2q)\rceil\rfloor$ answers, bundled on their row domains. In using a list as actual answers require all its color claims. The number of maps is at most $2^{2h}$ for large $q$ by §7 and $\ell=o(h)$. A slice is easy if covered by at most $h_0$ valid answers, hard otherwise. Stop at easy slices, using their first list. The root is hard since each answer covers at most $m^{-2}$ of $X$. Terminals are easy.

Here are the static preparations, done even for vertices that will be stopped. For each order compare $2i-1$ for row rank $i$ with $2l$ for prefix length $l$. At the first differing bit, successful rows are in the low half and columns in the high half of a dyadic interval. Group by both depths and both intervals. At each depth pair the resulting rectangles have disjoint row sides and disjoint column sides, since different interval pairs differ in at least one disjoint interval. There are $g$ layers. For equality use just its disjoint blocks.

Ignore rectangles of row fraction below $\rho$. For every other rectangle with row set $A$ compute $P_j(A)$. A column of the rectangle where it is invalid gets the first failing core and its fixed pool. Exclude globally all exceptions to (2) for these pools against public maps. There are at most $Lg|X|^2$ such pool choices, costing at most $2^{-3p/4}$ mass including the public choices. On remaining columns a failure witnesses hardness even on the rectangle. Call the failures the hard mask. Partition it by the failed core, at most $\sum_{i<j}\binom{k}{i}m^i\le T$ parts. Remove parts of column fraction below $\kappa/T$, then the remainder if of fraction below $\kappa$. Discard all columns removed this way from the success event. By row disjointness the cost is at most $2g\kappa/\rho=1/M$ per vertex.

Within each layer partially order the surviving rectangles coordinatewise by interval pair. A reversed strict pair of coordinates excludes both cross directions in the original comparisons. Retain rectangles belonging to **no** antichain of size $>M$. The retained set splits into at most $M$ chains. Sort by first and then second coordinate and group by longest strictly decreasing subsequence length of second coordinates ending there. Each group is nondecreasing, and any such decreasing subsequence is an antichain. For equality use the discrete order and singleton chains. In each chain restore original unmasked column sides. Take row group $i$ against column group $l$ for $i\le l$ in chain order. This is a triangle contained in the predicate by the split halves, also at ties. Its active prefix is determined by the slice. At the root replace this entire construction by just the full triangle.

Process the retained triangles in children-first order with fixed tie breaking. Start a common row set $Z$ empty. For each triangle do the prefix operation at $z$ outside current $Z$, then add all its seeds to $Z$. Write $Z_v$ for the set after vertex $v$. Throughout,
\[
                |Z|\le L(gM+1)\gamma_z |X|=o(|X|).                \tag{3}
\]
This computation is independent of $y$. A prefix offer covers its active part outside $Z_v$. Its pool at assignment time avoided **all previous** common marks, a fact used before clipping any output.

Call a nonroot vertex local if its column belongs to a surviving hard mask in a nonretained rectangle. It is hard and has the stated diagonal by the antichain containing that rectangle. Choose the core class through $y$ there and any surviving class elsewhere, and restrict to the corresponding pools. This gives all geometric assertions. Work only on good columns so far. At a nonlocal vertex bundle the retained prefixes and the $P_j$ maps of all other incident large rectangles. Those other maps are valid since any failure would be in a surviving hard mask. Clip to $A_v\setminus Z_v$. Holes number at most
\[
                   (g\rho+g\gamma_j)|X|\le n_{t_d}/64.           \tag{4}
\]
This uses $j=2a t_d$. Stopped vertices use their answers with no holes outside $Z_v$. Justification of the retained prefix proposals is deferred to the joint induction. All nonlocal outputs are determined by slice and status apart from a stopped list.

## 6. Cancellation and the global proof

In the reachable graph stopped as in §5 use edges between local vertices only for the forest test. At a local vertex route $A_v\setminus Z_v$ by the original three slices. If a child contains $A_v$, use it alone, with priority to the first. Otherwise use the first on overlaps. An absent child has empty slice. Denote routed sets by $R_i$. For a local child $u$ try **all** triples of valid public maps $(U,V,F)$ and any one prescribed erasure $B_0$ of size at most $n_{t_d}/64$. Erasure menus are fixed per edge and endpoint slice pair, of size at most $(|X|+1)^2$, including the empty set. Form
\[
 J=R_i\setminus(\operatorname{dom}U\cup\operatorname{dom}V
                        \cup\operatorname{dom}F\cup B_0).
\]
For example choose $U,V$ to be the largest valid offers from the children's compact candidates, with empty fallback. This choice requires no assumption that the actual unrestricted proposals are valid. The statement holds also for any actual valid compact offers. Here $U$ is clipped to the designated child slice and $V$ to the sibling slice after testing validity. A missing sibling gives no credit.

Cancel the edge if some trial has $|J|\le\tau$, or $P_j(J)$ valid, or a valid completion from the following menu missing at most $\tau$ rows of $J$. The seeds in the second test fit since $\gamma_j|X|\le\tau$. On failure of the first two tests include in the data the first failing core and pool of $P_j(J)$. The data consist of edge, three slices, statuses, triple, erasure, eligibility, $J$ and this witness, with dummy symbols for unused fields. In particular they specify $R_i$. They can include the identities of the two actual compact choices just described. Fix these choices and data **before** deciding either cancellation. On preliminary excluded columns use dummy data. Choices of other trials and subsequent events are absent.

Near-complete means covering all but at most $\tau$ rows of $J$. For every eligible data value in the last test allow $2^h$ prescribed near-complete maps on $J$. Additionally greedily choose up to $2^{12h}$ such maps, each maximizing conditional mass of still uncovered columns where the map is valid, removing its success set. Stop if no positive gain remains. All choices use the finite law in that data fiber before cancellation, with fixed priorities. On a canceled edge the triple and the supplement, bundled in fixed order, cover $R_i$ up to $\tau+n_{t_d}/64$. Use the first success. **No index of this witness is transmitted to an ancestor.** The graph keeps just the uncanceled local-to-local edges, called live. Neither its definition nor its reachability test uses the later separator analysis.

### 6.1 One record per shared vertex

Suppose this graph admits the forest in Theorem 1. Use a single children-first processing order, the one used for $Z$. For a local $v$ at level $i$ take the union $D_v$ of local seeds previously made on its bag chain, including its own bag. Generate
\[
      P_{t_i}\big((A_v\setminus Z_v)\setminus D_v\big).
\]
Store its seeds $S_v$ just in its bag. This offer covers the displayed set outside $S_v$. For a live child, all marks responsible for its holes outside $Z_u$ come from earlier vertices on the child's chain, including itself. Marks from the chain of $v$ have already been excluded. Every remaining one is from a strictly deeper level than $i$ by comparability. When $i=d$ there are none. Otherwise their total is at most
\[
 b\gamma_{t_{i+1}}|X|\le n_{t_i}/64                              \tag{5}
\]
because $t_{i+1}=2a t_i$ and $\log b=O_a(H)$. A nonlocal child uses (4). A canceled edge uses its checked bundle instead. Consequently the combined two routes miss at most $2(\tau+n_{t_d}/64)<n_{t_i}/4$ on the displayed set, including on every proposed pool. A route restriction can be included in the bundle.

At a retained prefix proposal on a nonlocal vertex the pool avoids the then previous common marks, hence all its children's common marks. Even a local child misses at most $b\gamma_{t_1}|X|\le n_z/64$ additional rows and (4) suffices for the others. Use both child offers on their available domains here. The prefix lies inside the parent predicate, so their union has the required coverage. Stopped vertices need no inference. All arguments use one offer per vertex, even when that vertex has several parents. Extra marks from earlier unrelated vertices are harmless. In particular the construction never copies an entire subtree to follow a second use of a line.

### 6.2 Counting before sampling

For one local output, enumerate the at most $b$ vertex identities, slices and bag boundaries on its chain, including earlier members of its own bag. One may include the entire chain, using the proof order within it. Each ancestor's earlier marks are determined from a prefix of this very chain by processing just the listed vertices in proof order and filtering for that ancestor's bag or above. The static $Z_v$ are known. Thus identities, slices and delimiters suffice, without listing other children, forest branches, live bits or cancellation witnesses. Even $10b\ell\le h$ bits suffice, including level delimiters, path length and choice of output. Invalid descriptions are ignored. The total number of local offers and individual pools so specified is $\le2^{2h}$ including row choices. Nonlocal bundles, prefixes and their pools obey the same bound, since $\log(LgM|X|^4)=o(h)$ and stopped lists take at most $h$ bits.

There are $\le2^{10h+o(h)}$ trial data including the optional two actual choices ($6h$ for the triple, $4h$ for those choices). The row operation on $J$ has at most $|X|$ witness choices. Thus $\le2^{23h}$ possibilities cover a single canceled route with all its completion indices and clipping. All maps in these counts, including the individual supplements and public entries, will be called the enlarged library. Include fixed answer maps too. There are at most $2^{24h}$ entries. The possible two-route inference bundles and all pools together still number at most $2^{48h}$, allowing the parent and routing slices. A bound of $2^{48h}$ on each side in (2) costs at most $2^{-3p/4}$ in exceptional mass. Include $(X,\varnothing)$ as well. Enumeration is of descriptions, **not** of possible forests.

Off these exceptions, induction justifies every proposal. If its core were rainbow the valid child bundle would contradict (2) by the coverage proved above. The other checked maps and stops need no induction. The full root would give a valid offer on at least half of $X$ by (3), contradicting (2) again. Thus a component fails the forest test. This is the only step that needs a large initial demand independent of the column. It works as well with a suitable initial rainbow pool and smaller marks, as detailed in §9.

## 7. A common inherited-set obstruction

This is a separate computation on the entire original or quotient DAG, without stops or $Z$. It is fixed before §5. Use one fixed collection of up to $2^h$ public partial maps (including the empty one) here, independent of the record lists. Leaves offer their answer on their slice. Process the remaining vertices children first. Route the **entire** $A_v$ as in §6. From each routed set subtract both child domains, obtaining $H_i$. Cancel this transmission if some valid map of the collection covers $H_i$ to $r/16$ misses. Otherwise transmit the routed set minus the **designated child’s domain only**. This possibly larger set is still made of earlier holes. The exact inherited record $I_v$ is the union of the transmitted sets. Formally offer
\[
                       O_v=P_k(A_v\setminus I_v).
\]
The formal domains are used even if some label is invalid. This defines the law without any future success conditions. The indices witnessing cancellation do not enter $I_v$. Each hole $A_v\setminus\operatorname{dom}O_v$ is a new seed or an earlier hole. Therefore their union has size at most $L\gamma_k|X|$, with no multiplicity on shared paths.

For each slice and vertex prescribe $2^h$ records, for example all those of probability at least $2^{-h}$ given the slice. Add the empty record and all records decoded from a transmission cone of at most $b$ vertices. The cone starts at a vertex and follows uncanceled edges, including each visited vertex once. An entry needs the identity and slice, both child slices, the two transmission bits and blanks as needed. On a canceled edge the whole route is served to $r/16$ misses by the two offers and the supplement. The decoder needs only the cancellation bit. On an uncanceled edge the designated child is in the table. Its domain and the route recover the transmitted set without knowing the sibling’s record. Padded tables take at most $10b\ell\le h$ bits. A record is compact if listed, empty or so decoded. Keep only subsets of the indicated slice and include terminal offers separately. These are the compact offers used in §5. The total count over vertices and slices is at most $2^{h+o(h)}$.

In children-first order a first noncompact record in any descendant-closed region has a cone of size $>b$ and escapes the prescribed list. To prove existence, enumerate every compact proposal and pool, every bundle of two compact child offers and two fixed cancellation supplements, and every trial pool of §§5–6. Fewer than $2^{24h}$ maps and as many pools suffice by the preceding counts. Include (2) for them, costing at most $2^{-3p/4}$. In a region with all records compact the offers are valid by induction. On each proposed pool the children and supplements miss at most $2r/16=n_k/8$, so a rainbow proposed core contradicts (2). Taking the region of all descendants of a given top vertex, including that vertex, its top then gives a valid compact map missing at most
\[
                    L\gamma_k|X|< n_j/64
\]
in its slice, by $aj\le q/8$ and $L\le q^{z/4}$. This is impossible whenever its slice contains one of the stated rainbow pools. Apply at the through-column diagonal members and at the head (child) of every live edge for every trial. The same run works for all of them. No assertion that the **first** escapes are different is needed.

## 8. Conditioning, precision and routing

At every live trial the first two tests fail, so $|J|>\tau$ and the data specify a failed core and its pool inside $J$. Being first fixes the pool for that entire data value, with its core rainbow there. The pool and the diagonal pool may differ. Let $\mathcal G$ include the preliminary success event and the uniform tests of §§6–7 and §9, before any selection or transcript discard. Fix the first failing component under a fixed ordering on $\mathcal G$. For an edge $e$ let $S_e$ mean $\mathcal G$ and membership in that component as a live edge. One may also use all live edges on $\mathcal G$, by doing the two estimates for both events.

For a **fixed trial index** (triple and erasure number) let $D$ be its predecision data including a dummy ineligible value. At a positive-mass eligible value the successive greedy gains are nonincreasing and sum to at most one. After $2^{12h}$ choices the next gain is $\le2^{-12h}$, also true at early termination. No live outcome has been removed by a greedy success. Hence every fixed near-complete $f$ satisfies
\[
          \Pr[f\text{ valid},S_e\mid D]\le 2^{-12h}.
\]
For each fixed trial the mass of $S_e$ on values with $\Pr(S_e\mid D)<2^{-8h}$ is at most $2^{-8h}$ by summation. There are at most $2^{6h+o(h)}$ trials over edges and erasure indices. Thus excluding mass $\le2^{-3h/2}$ gives, on each selected trial, the desired bound $2^{-4h}$ conditional on $D,S_e$. Separately discard selected data atoms $\{D=z',S_e\}$ of probability below $2^{-p/2}$. All together there are at most $2^{10h+o(h)}$ atoms including indices, costing at most $2^{-p/3}$. At a remaining atom a map serving $1/64$ of its fixed pool is valid with probability $\le2^{-p/2}$ by (2) divided by the atom mass. This last bound is uniform over arbitrary fixed maps, even outside the enumerated library. Neither conditioning includes these extra discards. This distinction also explains why large volume $|J|>\tau$ alone would not justify the statement about near-completion. The fixed pool may be much smaller than $\tau$.

For the routing assertion use the empty triple and erasure. Start at the child on $J$, ignoring stops, and use the original priority rule. Collect arrivals in parents-first order and visit each vertex only once. Reveal identities and full slices of children actually used by arriving rows. One used child gets all arrivals, two used children determine routing by priority on overlap. The transcript determines a valid pair map on $J$ at the terminals. A report is ambiguous if more than one is possible given $D,S_e$ and all earlier reports. Singleton reports cost nothing by enumeration. Other reports take at most $2\ell+2$ bits. For equality two bits suffice. Given the nonempty parent block, a containing child is determined by its index, since child blocks are disjoint. Otherwise specify which child contains the first parent row. Its block is determined, and the first parent row outside that block forces the other block. Those four modes determine routing even on restricted arrivals.

Transcripts of at most $2h$ bits describe fewer than $2^{2h+1}$ output maps. Their total conditional probability is at most $2^{1-2h}$. Sum over selected data for this one trial and over at most $2L$ edges and the two selection conventions. Discarding this much more mass yields the asserted ambiguous counts. Together with the preliminary and uniform tests the total excluded mass is at most $L/M+2^{-h}$ for large $q$. The reports may be shared across different starting pools.

## 9. Restarting on each private pool

Here is a second use of the forest argument which makes no assumption on how a pool was reached. Take **all** potential pools in §§5–6 of size $\ge n_j$ with core size $<j$, and also $(X,\varnothing)$. There are at most $2^{12h}$ entries. Fix such a pool $(B,C_0)$ and use the relative operation of §4 with $r_0=r$, $r_1=r/2$. Define
\[
 u_1=\lceil\sqrt q\rceil,\qquad u_{i+1}=\lceil 2aH\rceil u_i,\qquad
 d'=\max\{i:u_i\le q/2\}.
\]
Taking logs gives $d'=\Theta_a(\log q/\log\log q)$. The core room condition holds. Write $n_i'=r_1r^{-u_i}|B|$ and $\gamma_i'=2^{-u_i}$. Then $b\gamma_1'<1/2$ and $b\gamma_{i+1}'|B|\le n_i'/64$ since $\log r=(a-1)\log q$.

Allow a new acyclic binary search **on this column** starting with $B$. Its available row sets are $B$ and $B\cap A$ for any possible slice $A$ of any original vertex, irrespective of whether the original slice occurs on the column. The child sets must cover their entire parent set. A terminal may use any valid map of the enlarged library covering its set. There is no need to use the original edges. The new graph, order, slices and terminal choices may depend on the column. Repetitions are allowed. Even allowing up to $n_{d'}'/64$ missed rows at each inference or terminal, no such search on a rainbow $C_0$ admits a forest of height $\le d'$ and load $\le b$ on the uniform success event.

Indeed process it children first using just the chain marks of §6.1, without common marks, at the relative levels. Terminal offers may have the allowed misses, added directly in a parent's coverage estimate, and make no marks. Two child deficits plus the inference tolerance total less than $n_i'/4$. Each proposal is determined by $B,C_0$, a chain of at most $b$ slice names, bag delimiters, terminal flags and the relative processing order of these entries ($\log b!\le b\ell$). Omit the other terminal information, since only seeds enter later proposals. At most $2^{2h}$ possibilities per pool include row choices, since $10b\ell\le h$. For a fixed pool take all these offers and the enlarged library, clipped to possible terminal sets. The two-child bundles, proposals, and root test together cost at most $2^{80h}$ pairs of maps and pools **including** the choice of starting pool. The relative version of (2) has exponent at least $\lfloor p/2\rfloor-1$ by $r_1=r/2$. Hence a discard $\le2^{-p/3}$ suffices. Induction validates every proposal. At the root the offer covers at least half of $B$ ($b\gamma_1'<1/2$, or the terminal tolerance), contradicting the same test on $C_0$. This proves the restart claim. For a graph of $n$ vertices use $n$ in place of $L$ on the right of (1), with the original $b$ and $d'$.

### 9.1 A separate bound without the diagonal requirement

The same proof on $(X,\varnothing)$ alone gives a stronger exponent on treewidth of the whole proof. For any fixed $0<\eta<1$ use $r_0=m$, $r_1=\lfloor m/q^{\eta/2}\rfloor$, $p_1=\lfloor\lfloor r_1/64\rfloor/(2^{18}q^2H)\rfloor$, $h_1=\lfloor p_1/1024\rfloor$, $b_1=\lfloor h_1/(100\ell)\rfloor$. Use only answer terminals, the same slice dictionary and $u_1$ as above, now $u_{i+1}=\lceil4a/\eta\rceil u_i$ up to $q/2$. The relative seed fraction is at most $q^{-\eta u_i/2}$, so $b_1$ times the next fraction is at most $r_1m^{-u_i}/64$ and the initial mark fraction is $o(1)$. The dictionary count is as above with $h_1$ and only one root. The rainbow exponent is $p_1$, hence a successful column exists. There are $\Theta_{a,\eta}(\log q)$ levels and $b_1=\Theta_a(m/(q^{3+\eta/2}H^2))$ when $\log L=O((\log q)^2)$. By §3.1, **treewidth $\le m/q^{3+\eta}$ forces $L\ge q^{\Omega_{a,\eta}(\log q)}$**. This stronger bound does not claim the local geometry of Theorem 1. It applies on the original graph as well as the quotient and even to single-column rewiring as in §9 on the corresponding good columns.

### 9.2 Storage times treewidth

In fact the calculation uses only the number of slice names. For a binary proof of width $W\ge1$, replace $\ell$ in §9.1 by $\lceil\log(2+L(|X|+1)^W)\rceil$. This encodes the line and all lengths. With the same $\eta$, if
\[
                       W(w+1)\le m/q^{3+\eta}                    \tag{6}
\]
then $L\ge q^{\Omega_{a,\eta}(\log q)}$. Indeed under a proposed upper bound $q^{c\log q}$ the new load allowance is at least a constant times $m/(Wq^{3+\eta/2}H^2)$, tending to infinity by (6). The relative loss inequalities still hold since the allowance is bounded by its value for one comparison, whose logarithm is $O_a(H)$. Take $c$ small enough that $d'\lceil L^{1/d'}\rceil\le q^{\eta/4}$, using here the $\Theta_{a,\eta}(\log q)$ levels of §9.1 in place of $d'$. Then §3.1 contradicts (6).

For DAG Stabbing Planes take states storing sets $S$ of at most $s$ integer inequalities. Start empty. Split on $A,\bar A$, keeping subsets of $S\cup\{A\}$ and $S\cup\{\bar A\}$ respectively. Require real infeasibility at a leaf of the inputs and its stored inequalities alone. If the state graph has treewidth $w_0$, then
\[
              (s+1)(\max(1,w_0)+1)\le m/q^{3+\eta}
\]
forces $q^{\Omega_{a,\eta}(\log q)}$ states. To see this, replace a state by the line $\bigvee_{B\in S}\bar B$. The children imply this line by cases on the split. At a leaf a nonnegative combination gives a false constant. For completeness, eliminate a variable by combining every lower and upper bound with positive multipliers canceling that variable, keeping independent rows. This describes the exact projection because the largest lower bound must not exceed the smallest upper bound, and an absent side presents no obstacle. Induction gives a false constant. Expand and collect the multipliers of the original rows, clearing rational denominators. Carry the boundary disjunction on each working row, using a fresh tautology for a stored assumption or a fresh weakened input. Sum scaled rows successively and delete the false atom. This uses width $s+1$ and a private tree of polynomially many lines per leaf, ignoring bit cost. Attaching each tree at one vertex increases treewidth to at most $\max(1,w_0)$ by adding two-vertex edge bags. The number of distinct stored inequalities is bounded by twice the number of splitting states, so the polynomial simulation preserves this size lower bound up to its constant in the exponent.

## 10. A full-product entrance with an open boundary

Here is a check on what can be deduced just from the new topology. There is a polynomial fragment with a genuine full-product entrance, a grid of distinct equality predicates with fixed spread blocks, and two indispensable hard routes at each interior grid vertex. **It leaves open subproblems.** In particular it gives neither a solving DAG nor the rare-record conclusion about a computation from answer leaves.

Give a row the code of its first $z$ pointers modulo $q$. A column code consists of the colors of any fixed $z$ different cells, reduced modulo $q$. It is uniform. In each row code class split position $z+1$ into four equal bands $0,1,2,*$. Each band has fraction $q^{-z}/4$ of $X$ and is an $r$-spread pool with empty core. Indeed the coordinates are independent inside it and every coordinate has at least $r$ choices. Fix an ordering of the star rows per code.

Use vertices $(i,l)$ for $0\le i,l<m$. At a grid vertex take the matching code and the two ordinary bands other than $(i-l)\bmod 3$, together with the first $1+mi+l$ star rows for that code. This is equality by assigning excluded rows a sentinel. There are enough star rows since $|X|q^{-z}/4>m^2$. The star counts distinguish all predicates. Each interior vertex goes to $(i+1,l)$ and $(i,l+1)$. The children omit different ordinary bands and both include its star prefix. Each has a private **whole** ordinary band in the parent. Stop with open obligations on the final row and column. To enter, order the rows by code and then within each code put the $(0,0)$ set first. For a given column that set is an interval. From the full product split off its strict lower exterior, then split its upper exterior from the remaining suffix. All tests are intervals or rays in one row order, hence use at most two comparisons. Both exteriors are also open obligations. No condition has been placed on the input pair.

The matching bands give a diagonal of order $q^z>M$ with column fraction $q^{-z}$. The fixed pool size exceeds $n_j$ and the block fractions exceed $(\rho,\kappa)$ by the definitions. Even for prescribed public menus of §5 and trials of §6 the following local statement holds. Work with any fixed static marks of size bounded by (3) and no assumed certificates from the open boundary. Outside $o(1)$ column mass, every ordinary band of the matched code loses less than a quarter to the marks. Indeed codes with a band losing that much number at most $16q^z|Z|/|X|$ by disjointness. For each band apply (2) to all possible single-route bundles, including greedy completions, and to individual public maps. The number of bands times the number of choices is at most $2^{24h}$, so a further $o(1)$ discard suffices. On remaining columns no such valid bundle covers $1/64$ of an ordinary band. No routed private band can be canceled, since $\tau+n_{t_d}/64=o(q^{-z}|X|)$. Here the tests are applied to the grid using its equality blocks directly, regardless of how the two entrance comparisons are encoded. The hard masks on matching blocks also qualify on typical columns. In detail, a valid $P_j$ would cover all but $\gamma_j |X|$ rows there, impossible by (2) including these fixed maps. Outside mass $o(1)$ the surviving code classes have size at least $\kappa$ and number $>M$ by the pruning calculation and the uniform code distribution. The graph of the interior tests contains the $(m-1)$-square grid.

Its treewidth is at least $m-2$. For each union of a row and a column of that square, bags meeting the union form a connected subtree. They pairwise intersect because any two such crosses meet. A finite pairwise intersecting family of subtrees has a common node. Root the tree and take a deepest among their highest nodes. It belongs to every other subtree by following a path to a shared node. Thus some bag hits every cross and needs at least $m-1$ vertices, since a smaller bag misses some row and some column. This explains how high treewidth and simultaneous private bands can arise with very extensive reuse. Even the same band can be a demand at many edges. Closing the boundary would have to meet the restart tests of §9. The grid provides no way to do that cheaply.

## 11. Status

This gives a separator obstruction for the explicit full collision crossing and a size lower bound under (6), including unrestricted coefficients at width two in that graph regime. **GGKS Question 10.1 and the unrestricted width-two size lower bound are unresolved here.** The grid cannot serve as a full-product counterexample. The proofs only charge a shared descendant once within a separator computation. They still allow many starting pools to use one and the same region of large treewidth. Neither the conditional probabilities nor the rare records can be multiplied across these starts. A next sufficient step would be to show that a short solving DAG admits the low-load forest of §6 after sound cancellations on more than the exceptional mass, or to force size directly inside a region failing that forest test. Full DAG Stabbing Planes also permits large stored contexts together with large treewidth. The current slice count then gives too little description budget.

## 12. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_47n_full_product_root_rainbow_pools_width2_dag_rcp/probe_seam47n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_47n_full_product_root_rainbow_pools_width2_dag_rcp/probe_seam47n.py)
```

Both exited zero with byte-identical output ending in `PASS seam 47N`. The probe uses integers and exact fractions. It checks 1,024 row-set/scale cases, 52,530 shared-vertex chain trials and 18,048 independently decoded records on 6,016 cancellation diamonds. Of the 36,096 route tests, 6,984 transmit and 953 are canceled only with sibling credit. The decoder sees the live table and slices, with no colors, actual records or witness indices. The row examples test the operations at small scales, without assuming validity of formal internal proposals.

For $h=1$ the greedy example makes 4,096 maximum-gain choices and examines all 278,528 potentially successful maps missing at most one of 15 rows. The fixed-map maximum is $1/8$ below the selection cutoff, $1/64$ at it and $1/4096$ above it in the three tested fibers. The open grid checks 131,072 entrance row/code pairs, 392 private routes and 768 directed cross exclusions. The decomposition test uses 20,160 tree/factor pairs including 15,120 requiring recursion. The integer exponent tests use $q=2^{64},2^{96},2^{128}$ and $a=16,24,32$, two choices of $z$ per pair, and check 82 local, 60 relative and 52 whole-proof transitions. These are checks of the constituent arguments. The asymptotic conclusions rely on the proofs.
