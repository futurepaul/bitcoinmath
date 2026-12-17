# Seam 39A · What survives Boolean reduction?

Stage 1, paper argument and finite checks. All circuit sizes below are nonuniform. All logarithms are base two unless marked otherwise. For a directed loopless graph on $n$ vertices put $M=n(n-1)$. Write $H$ for the directed Hamiltonian-cycle polynomial, $P$ for parity of the number of tours, and $E$ for existence. A tour is counted once, with no choice of starting point.

**Answer.** The target tensor, the large minors, geometric comparison of sums on different cuts, and parsimonious Boolean projections survive. Even the descent to a balanced gate survives. The missing step is the *upper bound on supplies from one circuit*. A context can read the labels of the stopped factor again. Its rank cost can be exponential. In the alternative counting proofs the missing resource is a small bound on the size of a positive-degree parse tree.

| Conclusion | Scope and cost |
|---|---|
| Unrestricted XOR–AND circuits for either $E$ or $P$ | At least $M/2$ binary ANDs, even with free affine operations. An elementary bound, independent of the November results. |
| Every balanced partition of the **individual arcs** | Evaluation rank over $\mathbb F_2$ is $2^{\Theta(M)}$ for $E$ and $2^{\Theta(n)}$ for $P$. Over $\mathbb Q$ it is $2^{\Theta(M)}$ for both. |
| Communication consequences for either function | Even with bounded error, an $\Omega(M)$ treewidth lower bound for fan-in-two circuits with a single input node per bit, and space $\Omega(M 2^{-4t}/t^2)$ for an oblivious program with $tM$ queries, $t\ge1$. In particular constant passes in arbitrary fixed orders need exponential width in $M$. |
| Paid balanced products | One system of equations for all cuts. On an explicit bounded-degree graph tensor with $d$ slots and $q=2^w$ states, $\log s+\log B\ge w\sqrt{d/128}/2$. Here $B$ pays for the stopped contexts. The exponent is $\Omega((\log N)^{3/2}/(\log\log N)^{1/4})$ in table input length $N$. |
| Full directed HC, either function, unrestricted-depth Boolean DAGs | With $Q$ the maximum number of derivative requests per gate defined in round 6, $\log(s+M)+2\log Q\ge\Omega((\log n)^2/(\log\log n)^2)$. There is also a separate output-only bound in round 5. In particular both give superpolynomial lower bounds for concrete bounded-reuse classes. |

The last two lines use the stated external mathematical theorems below. The graph gadgets, transfer arguments and finite checks here are independent of any Lean rebuild. The argument leaves general circuit size and $\mathrm P$ versus $\mathrm{NP}$ open. It does not require deciding which structural alternative holds for characteristic two.

## Ground rules and the three controls

Let $R=\mathbb F_2[X]/(x_i^2-x_i:i\in[M])$. For a formal representative $F$, let $a_F(S)$ sum all coefficients of monomials with support exactly $S$. Then
$$
 \operatorname{ANF}(F)=\sum_S a_F(S)x^S,\qquad
 a_{FG}(S)=\bigoplus_{U\cup V=S} a_F(U)a_G(V).
$$
Indeed a monomial reduces to the product over its support and multiplication takes union. At a Boolean input $1_T$ the value is $(Za_F)(T)=\bigoplus_{S\subseteq T}a_F(S)$. The coefficient of $a_F(U)$ in $Z^2a_F(T)$ for $U\subseteq T$ is $2^{|T\setminus U|}$ mod two. Thus $Z^{-1}=Z$, giving uniqueness, pointwise product after transformation, and, across **every** bit partition $A|B$,
$$
 E_{A|B}(F)=Z_A C_{A|B}(\operatorname{ANF}(F)) Z_B^{\mathsf T}.
$$
Here $C$ lists coefficients by the two parts of a support and $E_{A|B}$ denotes a value matrix. All these transforms are identities on arrays, with no assumption of efficient gate-by-gate storage. See [the rank lemma](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L1519) and [the history entry](../../../../HISTORY.md#L739-L746).

1. **Square.** In characteristic two $F^2$ has only even exponents. Every positive squarefree coefficient vanishes, yet $a_{F^2}=a_F$, also by pairing $U,V$ with $V,U$. One extra gate suffices [in the local model](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L897). The [degree lemma](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L839) assumes $\deg r_i+2\le d$ in each $(x_i^2-x_i)r_i$. Neither term can hit a squarefree degree-$d$ monomial. More generally if the representative itself has degree at most $d$, its degree-$d$ **squarefree coefficients** are correct by support counting. This alone does not identify its entire degree-$d$ component. At $d+1$, $x_1^2x_2\cdots x_d$ already defeats the coefficient conclusion.
2. **Easy grid.** In a loopless graph take one slot at each vertex, variables $x_{v,a}$ for assignments of $w$ bits to each incident edge, $q=2^w$. Write $S_v=\bigoplus_a x_{v,a}$ and $L_{v,e,j}$ for the XOR of the entries with bit $j$ of edge $e$ set. Take
$$
 B_G=\prod_v S_v\prod_{e=uv,j}(1+L_{u,e,j}+L_{v,e,j}).
$$
Here $Z_{G,q}$ sums the products of the selected table variables over all consistent tuples of edge labels. The product $B_G$ uses $d+ew-1$ ANDs for $d$ vertices and $e$ edges. It vanishes with any empty slot. On one-hot slots it tests consistency. By subset inversion the ANF has nothing below degree $d$ and exactly the graph state sum $Z_{G,q}$ in degree $d$. Two distinct entries in a slot remain distinct under union. In the unreduced product the degree-$d$ component is just $\prod S_v$. On $C_4,q=2$, the alternating cut ranks are 1 and 16 respectively. The full Boolean function can differ from the parity state sum. This is [Sketch 24's control](../../24-x2x-phase-transition.md), valid also for the expanding graphs below.
3. **Matching and connectivity.** $\prod_{i=1}^r(1+x_i+y_i)$ has the identity as its value matrix across $x|y$, with rank $2^r$, using $r-1$ ANDs. A cut keeping all pairs intact has rank one. See [the matching lemma](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L1622). For the undirected perfect-matching existence predicate the coefficient on an edge set $D$ counts mod two the nonempty families of perfect matchings whose union is $D$. Expand $1+\prod_M(1+x^M)$ in $R$. On two disjoint squares each component has two alternating matchings, and both components must have a matching. The product of their two ORs has top coefficient one, while there is no tour. Of the four global matchings, two complementary pairs, four triples and the quadruple cover the eight edges.

There is a further correction to [Sketch 25, §1.1](../../25-ghost-anatomy-matching-vs-hc-arf.md). Even the assertion that all the degree-$n$ supports are even-cycle 2-factors fails. Take an isolated edge together with $K_{3,3}$ minus two vertex-disjoint edges. There are eight vertices and eight edges. In the bipartite part with rows and columns $1,2,3$ remove $11,22$. The surviving permutations are $213,231,312$ in one-line notation. Each has a private edge ($33,31,32$ respectively), so only the full triple covers. Its coefficient is one. The degrees are $1,1,2,2,2,2,3,3$. The small $n=4,6$ coincidences are checked separately. None of these undirected tests counts both orientations of an undirected tour as distinct in $\mathbb F_2$.

Throughout, a functional quantity is unchanged by squaring. A **circuit cost** can depend on the implementation. We may bypass any AND of two equal Boolean functions, including a final square, before charging the circuit. This is a nonuniform simplification, justified by idempotence, with no efficient equivalence test presumed. Minimizing a cost over implementations of a given function gives a function invariant. A large cost on one particular representative never lower-bounds that minimum.

## Exact places where the formal proofs spend disjointness

Sources are pinned to Anthropic `6bb031d7` and OpenAI `d8a83e95`. The following is a dependency audit, with the published lower bounds taken as inputs. The [local summary](../../../../HISTORY.md#L389-L402), [Sketch 23](../../23-x2x-bridge-mul5-hc-ips-resxor.md) and [Sketch 57](../../57-vp-vnp-boolean-ips-and-secp-arithmetic.md) supply the starting distinctions. I read the source and did not rerun the external proof assistants.

**Anthropic.** [Statement, lines 44–62](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean#L44-L62) and [Solution](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Solution.lean) give $m^{c(\log m)^{1/3}}$ for HC eventually in each characteristic, including approximation by Laurent series with prescribed coefficients at all nonpositive orders for **every** monomial. The permanent part excludes characteristic two.

* In [Appendix E, Lemma E.4](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/paper.pdf), [`cf_mul`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Nc/CaseI/Multi.lean#L65-L69) splits $S$ as $A,S\setminus A$. In [`dec_gate`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Nc/CaseI/Multi.lean#L250-L269), the complementary-dependence hypotheses of `Dec.single` and `Dec.mul` cease to follow. The first false equality is disjoint convolution. The first lost rank inequality is **one per stopped gate and chosen set**, hence at most $L$ per cut in [`lem_balanced`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Paper/Flat.lean#L229-L241). The lower bound on the larger child's size still holds. Round 3 makes the loss exact.
* In the contracting branch [Lemma K.2 and `lem_lowdeg`](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Paper/LowDeg.lean#L18-L49), scaling $x\mapsto tu$ reads ordinary degree. Already $x^2-x$ at $u=1$ goes to $t^2-t$. Scaling does not descend to the quotient. After scalar chains are absorbed, a positive split of degree $i$ uses $0<j<i$ and $i-j$. For union, two positive children can *both* have size $i$. The bounds of $d-1$ binary splits and $2d-1$ rounds in that parser no longer follow. Even a chain $x\cdot x\cdots x$ has support one. A different fast algorithm remains possible. Appendix N's approximation machinery still starts with these formal extractions.

**OpenAI, November 23.** [Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf) give $\exp(\Omega((\log n)^{5/4}))$ in degree-component border complexity. In [§2.1, lines 248–259](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/VP-and-VNP-are-different-November-23-2026/build/Paper.tex#L248-L259), the first lost cut estimate is $2^{O(d)}\operatorname{poly}(n+s)$ per balanced cut. Keeping components with row degrees zero or one discards repetitions. An earlier homogenization of approximants is valid for formal coefficients only. In [§3, lines 289–299](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/VP-and-VNP-are-different-November-23-2026/build/Paper.tex#L289-L299), positive splits adding to $n$ give $n$ leaves and parameter degree $2n-1$. Replacing addition by union invalidates the tree count.

**OpenAI, November 24.** Distinguish the quantitative manuscripts from [the Lean scope notes](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md).

* For the grid, [Lemma 2.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/models.tex#L33-L51) first isolates formal degree before affine projection. [Lemma 4.2, lines 40–81](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/grid.tex#L40-L81) spends $C(s+1)(d+1)^2$ on ordinary degree convolution, then uses $\deg Q_v=d-\deg P_v$ to obtain outer products. For Boolean support degree $|U\cup V|=|U|+|V|-|U\cap V|$. Even a correctly extracted pair of factors need not give rank at most one. [Lemma 3.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/cuts.tex#L113-L148) survives as a theorem about *any* such decomposition. It uses one common set of terminals.
* For HC, [Lemma 3.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L63-L98) discards row multiplicity at least two and then bounds each grouped rank by $2^{O(d)}(s+1)$. Repeating the same variable survives. The factor outside the first balanced gate can read that variable. Thus the bridge term in [equation (3.3)](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L179-L215) needs $\tau\log R$ for the actual paid rank $R$. Substituting $\tau\log(s+1)+O(\tau d)$ is unjustified. The packed tensor in Theorem 3.1 uses the no-ports hypothesis. In the other branch [Lemma 16.1, lines 31–63](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/parse.tex#L31-L63) again requires strictly smaller positive degrees for its universal parse map. The same $2n-1$ argument fails. Round 4 uses the unconditional Euclidean theorem. Rounds 5 and 6 recover formal inputs to the two-branch HC theorem.
* [Euclidean prices, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L68) and [the grid paper's Theorem 3.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/cuts.tex#L32-L71) are field-independent here. They bound tensors supplied by local linear maps. In the value basis Hadamard multiplication is a local map on two copies at each site. Subadditivity in the two input prices is valid. Charging a reused copy for free or treating its labels as disjoint is the unsupported step.

**Counting versus existence.** [Anthropic's HC grid reduction](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Paper/HcGrid.lean) works in characteristic two. [OpenAI's Lemma 3.4](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/gadgets.tex#L12-L78) explicitly preserves individual accepting assignments for HC. In contrast [`perm_eq_det_f2`](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L155) follows by dropping signs. In [the two-XOR gadget](../../../RhoFloor/VpVnpBooleanAndIpsFenceFloor.lean#L575) the two HC weights are $w_0u_1,w_1u_0$ and each has a disconnected three-cycle-cover twin. Thus the permanent vanishes mod two. Setting all weights to one also gives $P=0,E=1$. A Boolean-preserving substitution gives a parity identity. A bijection of witnesses, with allowed weights zero or one, additionally gives an existence identity.

## Round 1 · Keep the whole function and all flattenings

**An exact obstruction.** Let $J$ accept just the edge sets that are themselves one directed tour, with no extra arcs. Checking indegrees and outdegrees and following the successor from vertex 1 takes polynomial time. Its truth table is exactly the coefficient array of $H$. Consequently
$$
             P=Z^{\otimes M}_{\rm bit} J,\qquad
             Z_{\rm bit}=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
$$
This is one invertible local change of basis **for all partitions simultaneously**. Every bit flattening rank coincides. So does every tensor price invariant under local isomorphisms, even after grouping bits into parties. The same argument applies to a state sum with an easy consistency test on exact supports. This gives an easy whole-cube control in addition to the easy-grid slice. It does not assert $J=P$.

For example, the distinct-image minor in [ArithmeticVPFloor](../../../RhoFloor/ArithmeticVPFloor.lean#L1396) is an actual value minor for both $P$ and $E$. Choose $k$ source rows $A$, $0<k<n$. For any image $D$ of size $k$ except $A$, there is an $n$-cycle mapping $A$ onto $D$. To see this, prescribe each vertex's predecessor color by membership in $D$ and its own color by membership in $A$. These are arcs of a two-color multigraph. It is balanced at each color and has arcs in both crossing directions. An Euler circuit lists the vertices in the needed cyclic order. Use the $A$-arcs and the remaining arcs of each chosen tour as row and column inputs. Distinct images give a missing target and an indegree collision. Equal indices give exactly one tour. This proves the $\binom nk-1$ minor without introducing an extra orientation. The probe additionally computes the balanced coefficient ranks $2,6,12,31,64,160$ for $n=3,\ldots,8$.

At a fixed cut, addition gives rank at most the sum and a product at most the product of ranks, by multiplying rank-one expansions pointwise. This is too expensive on the matching example. Even the list of *all* ranks cannot distinguish $P$ from $J$. The two-disjoint-squares test fails any inference of connectivity from a matching coefficient. All these statements use value tensors or ANFs and survive squaring.

**Independent unrestricted bound.** If a circuit uses $s$ binary ANDs with free affine gates, its two inputs at each AND are affine functions of the original input and earlier ANDs. Any direction killing the at most $2s$ linear parts on the original input leaves every AND unchanged. The output derivative in that direction is constant. For $P$ the degree-$(n-1)$ terms of a difference in direction $h$ are obtained by deleting one arc $a$ from a tour, with coefficient $h_a$. Each such remaining path has just one completion, and every arc belongs to some tour. Thus every nonzero $h$ gives a nonconstant derivative for $n\ge3$. For $E$ a period with nonempty support would make all the variables there irrelevant, by monotonicity between the all-zero and all-one settings of that support. Every arc is relevant. A constant-one derivative would force every variable outside that support to be irrelevant as well, since monotonicity in an outside bit must persist under complementation of the value. Flipping all bits cannot complement $E$, since a tour and its complement both contain tours (use the reverse). Thus $2s\ge M$ for either function. This argument alone stays linear.

## Round 2 · Allow the circuit to choose the cut

Here we use the directed orientation principle of the HC gadgets to build a restriction adapted to **any** coloring of the arcs. It gives substantially larger minors for existence than the one-hot row argument. No external arithmetic lower bound is used in this round.

### A selector on $11k+1$ vertices

For two $k$-by-$k$ Boolean matrices $X,Y$, construct a graph with exactly $\sum_{ij}X_{ij}Y_{ij}$ tours **over the integers**. The following lists all its arcs.

* Use a backbone $c_0\to\cdots\to c_{2k}$. For $i,j=1,\ldots,k$ give the $i$th step an optional forward detour through $A_i$ and step $k+j$ one through $B_j$. A detour adds an arc from the preceding connector to the first vertex and from the last vertex to the next connector. Keep the bypass.
* $A_i$ has two bidirectional three-vertex paths $(l_i,*,p_i)$ and $(q_i,*,r_i)$ with fresh middle vertices. Add $p_i\to q_i$, $q_i\to c_0$ and $c_{2k}\to p_i$. Its forward detour runs from $l_i$ to $r_i$. $B_j$ is a bidirectional three-vertex path $(b_j,*,t_j)$, forward from $b_j$ to $t_j$.
* Allow $l_i\to t_j$ according to $X_{ij}$ and $b_j\to r_i$ according to $Y_{ij}$. Padding subdivides the common tail after $c_{2k}$ before its choice of $p_i$, replacing that fan-out by a forced path followed by the fan-out.

A middle vertex forces traversal of its entire segment in one direction, since returning to its predecessor would form a proper two-cycle. The two halves of $A_i$ are forward together exactly when the link $p_i\to q_i$ is used. Reverse halves require the arcs through the two ends of the backbone. Exactly one $A_i$ must therefore be reversed. Its exit $l_i$ must enter one reversed $B_j$ and only this $B_j$ can be reversed. Its exit $b_j$ has to enter $r_i$. All other detours are forward and the two reversed ones are bypassed. These forced choices indeed form one cycle, via $c_0$, the backbone, $p_i,l_i,t_j,b_j,r_i,q_i$ and back to $c_0$ (interiors suppressed). This proves the exact count. In particular there are no extra cycle covers being used to represent tours.

Let $R,B$ be disjoint sets of arcs, and $D$ the number of ordered pairs in $R\times B$ with four distinct endpoints. Uniformly permute the vertices of this template on $n$ vertices with $k=\lfloor(n-1)/11\rfloor$. For each $(i,j)$ the four marked endpoints form a uniform ordered distinct tuple. Some placement has at least
$$
                            r\ \ge\ k^2 D/(n)_4
$$
usable pairs, with the $X$-arc in $R$ and $Y$-arc in $B$. Here $(n)_4=n(n-1)(n-2)(n-3)$. Keep these variables and pin both arcs of every other pair to zero. Cross pairs cannot mix by the preceding proof. When both colors have at least $M/3$ arcs, $D\ge |R|(|B|-4n)=\Omega(M^2)$, so $r=\Omega(M)$. All constants are ordinary bit restrictions.

### Exact field dependence

On this submatrix $E$ is non-disjointness and $P$ is inner product mod two. The first has rank $2^r-1$ over **every** field. Its polynomial is $1-\prod_i(1-x_iy_i)$, giving a diagonal coefficient matrix on all nonempty subsets with unit entries up to sign. Use invertible subset transforms over that field. For parity the coefficient on a nonempty subset $S$ is $(-2)^{|S|-1}$ over the integers, by expanding $(1-\prod_i(1-2x_iy_i))/2$. Thus the rank is $2^r-1$ in odd or zero characteristic and $r$ in characteristic two.

For completeness the *whole* $P$ matrix has rank at most $2^{n-1}\binom{2n}{n}$ over $\mathbb F_2$ for every arc cut. A permutation with $c$ cycles has $2^{c-1}$ invariant subsets containing vertex 1. Sum over those candidate subsets $S$, the red source set $A$ and the red image set $D'$ of equal size. On red arcs sum the monomials of bijections $A\to D'$ respecting membership in $S$. On blue arcs do the complementary bijections. Each triple gives one separated product. Every allowed permutation is counted with the stated multiplicity, which retains exactly the tours. Counting triples gives the bound.

Conversely, for a balanced coloring greedily take $\lfloor n/40\rfloor$ disjoint five-vertex blocks. In each, pick a red arc $u\to a$ and a vertex-disjoint blue arc $c\to b$, and a fresh vertex $v$. Each used vertex removes at most $2(n-1)$ arcs of either color, so these choices persist for large $n$. Keep just the two paths $u,a,b,c,v$ and $u,c,b,a,v$ in each block, varying the marked red and blue arc. Join exits to the next entrances cyclically, padding on a forced link. A spanning traversal must take exactly one of the two paths. The parity restriction is $\prod_i(x_i+y_i)$ of rank $2^{\lfloor n/40\rfloor}$ over $\mathbb F_2$. Together these give the table's tight orders of log rank. A single fixed order read-once width-$W$ matrix product splits as a sum of $W$ separated products at its middle, so these ranks are also width lower bounds in the corresponding fields.

### Robust communication and unrestricted depth

The same selector gives $\Omega(r)$ communication even on the promise of **zero or one** tour. Here are details for randomized protocols to avoid using exact rank as an approximate rank bound. This is the information argument of [Bar-Yossef, Jayram, Kumar and Sivakumar](https://doi.org/10.1016/j.jcss.2003.11.006), specialized to this restriction.

Include the public coins and the communicated output in transcript $\Pi$. Independently per coordinate choose a fair switch $D_i$ and a fair bit $U_i$, putting $U_i$ on the selected side and zero on the other. Condition on the switches. A protocol communicating at most $C$ bits including output, padded as necessary, satisfies
$$
 C\ge I(U;\Pi\mid D)\ge\sum_i I(U_i;\Pi\mid D)
$$
by coin independence, the entropy bound on messages and conditional independence of the bits before communication. Fix $D_{-i}$, randomize the other bits as above, and denote transcript laws with the $i$th pair fixed by $p_{ab}$. At a transcript each likelihood factors as a public coin weight times a function of $a$ times a function of $b$. Indeed a fixed message history imposes separate tests on the two parties, whose remaining inputs are independent. Hence $p_{00}p_{11}=p_{01}p_{10}$ pointwise.

Use $h^2(p,q)=1-\sum\sqrt{pq}=\|\sqrt p-\sqrt q\|_2^2/2$. Error at most $1/3$ gives total variation at least $1/3$ between $p_{00}$ and $p_{11}$. Cauchy–Schwarz bounds variation by $\sqrt2 h$. Thus $h(p_{01},p_{10})=h(p_{00},p_{11})\ge1/(3\sqrt2)$. By the triangle inequality the sum of the squared distances from $p_{00}$ to $p_{01}$ and $p_{10}$ is at least $1/36$. For two equally likely laws $p,q$, the information about their fair selector is at least $h^2(p,q)/2$. In fact average the relative entropies to their mixture $m$, use $\mathrm{KL}_2(p\|m)\ge 2h^2(p,m)$ from $-\ln x\ge1-x$ applied to $\sqrt{m/p}$, then the triangle inequality. Averaging the switch gives at least $1/144$ bit per coordinate. This proves $C\ge r/144$ for either task, with no promise needed by a total algorithm.

* **Circuit treewidth.** Take the undirected wiring graph of a fan-in-two circuit, one vertex per input bit with arbitrary fan-out. A tree decomposition of width $b$ has a bag of size at most $b+1$ whose removal leaves components each containing at most $M/2$ inputs. Assign each input to one containing bag and take a weighted centroid of the decomposition tree (move into an overweight branch until none exists). Connectedness of the bags of each remaining vertex and edge coverage prove the component assertion. If the bag already has $M/6$ input bits we are done. Otherwise group components to get a side in $[M/3,2M/3]$, taking one such component or accumulating smaller ones. Assign the bag inputs to the other party. Evaluate in topological order, sharing bag input bits and at most two incoming values per bag gate. All remaining computation is local, including unbounded fan-out of known bag values. With public randomness this costs $O(b+1)$, so $b=\Omega(M)$. The same simulation works for any cut with few communicated gate values.
* **Oblivious branching programs.** Let a fixed sequence of $T=tM$ queries be divided into $L=\lceil 16t^2\rceil$ consecutive intervals as evenly as possible. Assume $1\le t\le M/16$ for the nontrivial case. Write $I_a$ for the intervals reading bit $a$. At most $T\lceil T/L\rceil\le M^2/8$ ordered bit pairs share an interval. Only $O(n^3)$ pairs share an endpoint. For large $n$ at least $M^2/2$ ordered pairs are disjoint in both senses. The average $|I_a|+|I_b|$ on these pairs is at most $4t$ since $\sum|I_a|\le T$. Color intervals independently red or blue. A good ordered pair lands exclusively on its prescribed two sides with probability $2^{-|I_a|-|I_b|}$. Convexity gives an expected count at least $M^2 2^{-4t}/2$. Every bit must be read since it is relevant and the error is below $1/2$. Thus the sets of exclusively red and exclusively blue bits are disjoint. Choose a successful coloring, apply the selector to those sets, and fix all remaining bits. Communicate the state at interval boundaries. For width $W$, $L\lceil\log W\rceil+1\ge\Omega(M 2^{-4t})$, hence $\log W=\Omega(M 2^{-4t}/t^2)$ using $W\ge2$ (also trivial for larger $t$). This includes varying fixed orders and public randomness with a fixed schedule. Polynomial width forces $T=\Omega(M\log M)$. The rank argument alone would not justify the bounded-error conclusion.

**Control after escalation.** Both selector conclusions survive squaring and explicitly test single-cycle connectivity. A polynomial-size DNF can also have huge rank on *every* balanced arc split. Use existence of a directed four-cycle. On four disjoint groups keep $a_i\to b_j$ and $c_j\to d_i$ variable, $b_j\to c_j$ and $d_i\to a_i$ forced, all else zero. The same random placement and pinning gives non-disjointness on $\Omega(M)$ pairs. This strengthens the single matching warning. The grid example likewise prevents a conversion of these communication bounds into unconditional superpolynomial circuit size.

## Round 3 · A paid version of the balanced-gate lemma

Fix one binary XOR–AND DAG with $s$ nodes and $d\ge2$ variable slots, with possible labels in $D_i$ at slot $i$. For a gate $g$, subset $S$ and label tuple $z$, let $A_{g,S}(z)$ be the ANF coefficient on exactly $\{x_{i,z_i}:i\in S\}$. This is a function of $z_S$. Set every empty slot to zero when computing these coefficients. Terms containing two distinct labels of the same slot can never contribute to these coefficients. For $g=uv$,
$$
                A_{g,S}=\sum_{U\cup V=S}A_{u,U} A_{v,V}.
$$
Repeated slots require the *same* label in both factors. The arrays are invariant under changing representatives gate by gate. In this round a cut is balanced if both sides contain at least $d/3$ slots. In the previous round balance used the same one-third threshold on arc bits.

Start with the full set at the output, carrying multiplier one. At a sum, send the multiplier down both edges. At a product split as above, send it to the larger set, ties left, multiplied pointwise by the other table. Accumulate by gate and current set in reverse topological order. Stop when $|S|\le2d/3$. Omit states with identically zero table. The larger child has at least half the parent's size even for overlaps, hence every live stop has $d/3<|S|\le2d/3$. Unstopped input states vanish. Expanding the identity at each step proves
$$
 A_{\mathrm{out},[d]}=\sum_S T_S,\qquad
 T_S=\sum_{g\ {\rm stopped\ at}\ S} A_{g,S}(z_S) K_{g,S}(z_S,z_{\bar S}),
$$
where $K$ is the sum of the multipliers received. This uses all paths of the **same DAG**. The choice of the next edge uses the sets and a fixed tie rule, independent of labels and of lower parses.

Row scaling cannot increase matrix rank. Thus the exact paid inequality is
$$
 \operatorname{rank}_{S|\bar S}T_S
 \le\sum_g\operatorname{rank}\!\left(\operatorname{diag}(A_{g,S})K_{g,S}\right)
 \le\sum_g\operatorname{rank}_{S|\bar S} K_{g,S}\le sB,
 \qquad B=\max(1,\max_{g,S}\operatorname{rank}K_{g,S}).
$$
In the formal disjoint case the multipliers are independent of $z_S$, giving $B=1$. For an explicit combinatorial payment keep a further index, the union $C$ of all sibling sets along a descent. Send $C\cup V$ when following $U$, and symmetrically otherwise. At a stop $S\cup C=[d]$. The accumulated multiplier for that $C$ depends only on $z_C$. Its row dimension is at most $\prod_{i\in J}|D_i|$ with $J=C\cap S$. Summing these dimensions over the distinct live $J$ gives an upper bound on the charge of this stop. If each such $J$ has size at most $a$ and $|D_i|\le Q_0$, then
$$
                   B\le\sum_{j\le a}\binom dj Q_0^j\le 2^d Q_0^a .
$$
It suffices that this holds for the multiplier groups with nonzero contribution after multiplying by the stopped table, using the first inequality and defining $B$ with the row-scaled ranks in that case. The formula does not claim efficient computation of the tables.

**Sharpness.** With $d=3a$, let $g=\prod_{i=1}^{2a}\sum_j x_{i,j}$ and successively multiply by $\sum_j x_{i,j}x_{2a+i,j}$ for $i=1,\ldots,a$ on a left spine. Use a common alphabet of size $Q_0$. At the full slot output the larger-child descent stops at $g$ (ties left). There is one touched set of size $a$. The multiplier equates the first $a$ labels to the last $a$ and has rank $Q_0^a$, unchanged by the all-ones stopped table. This realizes the entire payment with a small circuit. It is the matching control inside a stopped context. In particular a bound on the overlap just at the *last* product misses accumulation. The probe also runs the recurrence on the direct and a distributed version of the easy grid and on their squares. No test of matching is used as a connectivity test.

## Round 4 · Charge all partitions in one Euclidean placement

We use just three rules from the Euclidean theorem cited above. For nonzero tensors, prices add under tensor product and cannot increase under sitewise linear maps. A shared $q$-label costs $\delta(S)\log q$ at sites $S$, with $\delta$ the normalized Gaussian mean width, equal to distance for a pair. A sum of $L$ tensors at the same terminals costs at most the largest price plus $\delta(S)\log L$ by sharing the summand index there. This last charge is paid once, even when the rank factorizations use different cuts.

Let $G$ be a loopless multigraph with $d$ vertices and $e$ edges, all balanced cuts crossing at least $b\ge1$ edges. Suppose its consistency tensor is a sum of at most $2^d$ tensors of rank at most $R$ on their own balanced cuts. Put $q=2^w$. Then
$$
 \boxed{\quad\frac{wb}{16e}>4d\sqrt{\log(2e)}
          \quad\Longrightarrow\quad \log R\ge w\sqrt b/2.\quad}       \tag{1}
$$
This is a parameter version of the grid paper's one-cut-per-summand argument.

**Proof.** Place the two endpoint indices of each edge at opposite signed coordinate unit vectors on a fresh axis. The tensor is a product of $e$ equality wires, price $2ew$. The width $\delta$ of the $2e$ terminals is at most $\sqrt{2\pi}\sqrt{2\ln(2e)}\le4\sqrt{\log(2e)}$, by the Gaussian exponential moment bound $\mathbb E\max G_i\le(\ln(2e)+t^2/2)/t$ optimized over $t>0$. For a cut side $S$ the sum $a$ of its endpoint vectors has squared norm $|\partial S|$ by cancellation. Supply its factor at $z=\lambda a/\|a\|$ and the other at zero, with rank label cost $\lambda\log R$. A supplier can form its whole factor by a local linear map from the rank label, then send each endpoint to its terminal on a $q$-wire. For a unit terminal $u$ use $\|u-z\|\le1-\langle u,z\rangle+\|z\|^2/2$. The total price is at most
$$
                 2ew-\lambda(w\sqrt b-\log R)+ew\lambda^2 .
$$
With $\lambda=\sqrt b/(4e)$ and $\log R<w\sqrt b/2$ the saving exceeds $wb/(16e)$. The common-terminal summation penalty is smaller by hypothesis. This contradicts the target price and proves (1). Only exact sums were needed.

**An explicit choice of graphs and parameters.** Take $d$ a positive multiple of 384. Include a cycle on the vertices and, for each of 16 permutations, add an undirected edge from each vertex to its image, skipping loops and retaining parallel edges. Then $e\le17d$ and maximum degree is at most 34. One can choose the permutations so $b=d/128$ works. For a fixed balanced $S$, if at most $b$ images of its members leave $S$, some $|S|-b$ specified members all stay. For a uniform permutation this has probability at most
$$
 \binom{d}{b}(2/3)^{d/3-b}
 \le 2^{9d/128-(d/3-d/128)/2}<2^{-d/16},
$$
by sampling without replacement and $\binom db\le(\mathrm e d/b)^b$ with Euler's number $\mathrm e<3$. Sixteen independent choices and a union bound give expected bad-set count below one. To construct them fix images one at a time minimizing that conditional expectation. For each set and partial permutation with $a$ of its sources unassigned, $h$ inside targets among $m$ remaining targets, the chance of $j$ additional departures is $\binom{m-h}{j}\binom{h}{a-j}/\binom ma$. Sum to the remaining allowance, multiply across permutations and sum over sets. The average over the next target equals the current expectation, so the final integer is zero. This takes $2^d\operatorname{poly}(d)$ bit operations (factorial-sized common denominators suffice).

Set $w=2^{20}d\lceil\sqrt{\lceil\log(34d)\rceil}\rceil$. Then $wb/(16e)\ge w/34816>4d\sqrt{\log(2e)}$. With $N=\sum_v q^{\deg v}$ table bits we have $\log N=\Theta(w)$ and $d=\Theta(\log N/\sqrt{\log\log N})$. The construction is polynomial in $N$. The constants are chosen for an elementary proof.

**Boolean consequence.** A circuit need only be correct on the partial one-hot promise (zero or one entry set in each slot), returning zero if a slot is empty and checking consistency otherwise. Its full-slot ANF tensor is the target by inversion. Round 3 and (1) give
$$
       \log s+\log B\ge w\sqrt{d/128}/2.
$$
This gives the stated superpolynomial size lower bound, for example if each live context touches at most $\sqrt{d/128}/136$ stopped slots. Indeed $\log B\le d+34wa$ and $d=o(w\sqrt d)$. Depth, fan-out, and overlap elsewhere are arbitrary. The easy-grid construction computes this very promise in polynomial size. Thus for that circuit it is the *charge* that must grow. This explicitly disproves a free per-cut rank bound of $2^{O(d)}\operatorname{poly}(s)$ for Boolean circuits on these tensors, including the possibility of a different cheap balanced decomposition. It says nothing adverse about the validity of Euclidean pricing.

**Embedding into actual directed HC.** Guess one edge state per edge. For each slot produce the bits indicating which unique table address was chosen. Give each bit its own table variable as weight. This verifier has size polynomial in $N$ and a unique guess for each consistent tuple. The parsimonious projection of Lemma 3.4 used here can be seen directly. Encode gates by exactly-one clauses on their truth-table row indicators, with clauses on a negated incident bit and the indicators where it is true. A satisfying input has a unique extension. A long exactly-one clause is a chain of running sums $a_j=a_{j-1}+\ell_j$ over integers, encoded by exactly one of $(a_{j-1},\ell_j,\neg a_j)$ with endpoints 0 and 1. Make a private copy of each listed output. Arrange one bidirectional path per bit cyclically with connectors between paths. The direction encodes the bit. For each occurrence replace the arc across its gap in the satisfying direction by a detour through the clause vertex, retaining the reverse arc. Separate gaps and path ends by ordinary segments of at least two edges. Interior vertices force traversal of each segment. At a gap $u,v$, using $v\to u$ fills both gap obligations. Otherwise both $u\to C$ and $C\to v$ are forced, so no switching between occurrences is possible. This enforces exactly-one and consistent direction. A private forward arc on a listed path carries its variable. Distinct table bits are distinct arcs. Every witness yields exactly one tour and conversely. Forced-path padding is harmless.

Consequently after these 0/1 pins the HC parity predicate is the parity state sum and HC existence is the OR over consistent available choices. They coincide on the promise. The cost condition in this round is on the **pinned** circuit grouped by the table slots. There is no inference from parity to existence away from the promise. The proof uses the single-tour condition at the bidirectional segments.

## Round 5 · Pay for repetitions after cancellation at the output

For the XOR–AND basis use ordinary formal addition and multiplication on the given DAG. NOT is addition of one and OR can be expanded as $x+y+xy$. Costs below refer to the resulting DAG. The following two repairs allow arbitrary intermediate degrees and arbitrary internal overlaps. The first uses a partial one-hot promise. The second applies directly on the full graph cube.

**Output test on slots.** In the formal output of the pinned circuit of round 4 only monomials with one distinct variable in each slot and no missing slot can contribute to the full slot tensor. Suppose that in every such monomial with nonzero coefficient at most $a$ slots have exponent greater than one. The ordinary slot-linear projection $L_i$ keeps degree one in slot $i$. Define
$$
       Z_i^*F=\sum_j x_{i,j}\big(F|_{i=e_j}+F|_{i=0}\big).
$$
This keeps any positive power of a single slot variable, reducing it to degree one. Thus $Z_i^*-L_i$ selects exactly the repeated power case. Operators on different slots commute. The target polynomial is exactly
$$
 \sum_{|J|\le a} \left(\prod_{i\in J}(Z_i^*-L_i)\right)
                   \left(\prod_{i\notin J} L_i\right) F .
$$
A monomial with missing or mixed slots contributes zero. An eligible monomial has exactly one possible $J$. This test is on coefficients *after formal cancellation*, independent of the path chosen at any gate.

On a circuit, $L_i$ costs constant-factor overhead by keeping degrees zero and one in that slot. At a product these are $u_0v_0$ and $u_0v_1+u_1v_0$. $Z_i^*$ costs $O(|D_i|+1)$ by substitutions and summation. Composing and summing gives formal size $(s+N)2^{O(d)}Q_0^a$ for the exact graph polynomial. The formal balanced lemma (or round 3 with disjoint convolution) and (1) now force
$$
         \log(s+N)+O(d)+a\log Q_0\ge w\sqrt b/2 .
$$
In particular the same small-$a$ regime works. Total formal degree $\le d+a$ suffices **on these pinned slots**. The degree of the unpinned HC polynomial plays no role in this test. If the list of plausible repeated labeled sets is smaller, one can sum over those sets directly, keeping only the specified term of $Z_i^*$ and of $L_i$ for a specified label (set the other variables of that slot to zero). The $2^{O(d)}$ overhead still covers these operations per listed set.

**Full-cube output test.** This time let the circuit compute $P$ or $E$ on arbitrary directed graphs. Their exact ANFs have the same degree-$n$ component, namely $H$. Every input with fewer than $n$ arcs has value zero, and on exactly $n$ arcs either the graph is one tour or it has no tour. Subset inversion proves the assertion including all zero coefficients. For $P$ there are no higher ANF terms. For $E$ one must allow them. The unrestricted-degree formal lower bound we use is [November 24 HC Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L49). In base-two logarithms put
$$
                   L_n=(\log n)^2/(\log\log n)^2 .
$$
Any formal circuit whose **whole** degree-$n$ component equals $H$ costs $2^{\Omega(L_n)}$ eventually in characteristic two. Zero diagonal pins cause no problem since a tour on $n\ge2$ has no loop.

Take the ordinary formal output $F$ obtained by reading XOR as addition and AND as multiplication. Define $\mathcal D$ as the downward closure of all sets $\{i:\alpha_i\ge2\}$ for monomials $x^\alpha$ of $F$ of total degree at least $n$ with nonzero coefficient, together with $\varnothing$. Put $D=|\mathcal D|$. For a single bit variable write
$$
 R_iF=(1+x_i)F|_{x_i=0}+x_i F|_{x_i=1},\qquad
 F'=\sum_{S\in\mathcal D}\prod_{i\in S}(R_i-I) F .
$$
On each monomial of degree at least $n$ all and only potentially contributing subsets of its repeated variables are available. The full sum acts as $\prod_i R_i$, by expansion of $I+(R_i-I)$. Terms of degree below $n$ cannot increase degree under these operations. Hence $[F']_n=H$ **including the absence of nonsquarefree contaminants**. To implement a product of differences expand with three choices per index (unchanged, evaluation at zero, evaluation at one), each with a scalar or affine factor. Each copy and its weight cost $O(s+M)$. Now
$$
       \sum_{S\in\mathcal D}3^{|S|}\le D^2
$$
because the left side counts ordered pairs of subsets with union in $\mathcal D$, and both members belong to $\mathcal D$. Thus
$$
            (s+M)D^2\ \ge\ 2^{\Omega(L_n)}.                       \tag{2}
$$
This does not require finding $\mathcal D$ efficiently. It exhibits an ordinary nonuniform arithmetic circuit.

Consequences include the following.

* If all repeated variables in the relevant output terms come from a fixed set of $o(L_n)$ bits, or if each term has $o(\log n/(\log\log n)^2)$ distinct repeated variables chosen anywhere, then $D=2^{o(L_n)}$ and size is $2^{\Omega(L_n)}$. For the second claim use $\sum_{i\le a}\binom Mi\le(M+1)^a$. The degree of any one variable may be unbounded.
* In a deterministic branching DAG, propagate path sums from the source, weighting test edges by $x_i$ or $1+x_i$. On each assignment the accepting path sum is the answer. The same holds for parity acceptance, and for unambiguous acceptance. If each **syntactic** source-to-accept path rereads at most $a$ distinct variables, the repeated set of any formal output monomial is contained in the reread set of some path. This includes inconsistent paths, which can contribute formally even though they evaluate to zero. The second regime above gives superpolynomial size with arbitrary test order, DAG sharing and arbitrarily many rereads of the exceptional variables. This reasoning does not model unrestricted existential nondeterminism by parity.
* One may instead use the Anthropic theorem by ordinary degree-$n$ homogenization of $F'$ at polynomial overhead, obtaining the weaker exponent $\Omega((\log n)^{4/3})$ on the log-size side of (2). No numerical exponent from the November 24 manuscript is attributed to its Lean class theorem.

**Controls.** Bypass a final square first. Without that simplification $F^2$ may enlarge $D$, but the corrected component is still $H$. Counting only terms of *support* at least $n$ in the definition of $\mathcal D$ would be wrong. For $n=4$ the Boolean zero $x^2y^2z+xyz$ leaves $xy^2z+x^2yz$ in degree four if corrections are truncated to singleton masks. A degree surplus of one does not justify that truncation. The grid example can have repeated labels in many slots, as it must by (1). Matching with disjoint pairs has $D=1$ but also a small formal polynomial, perfectly consistent with (2). The perfect-matching ghost never enters the proof of $[\,\operatorname{ANF}(E)\,]_n=H$.

## Round 6 · A gatewise repair using Boolean derivatives

The last repair uses only the Boolean function **at each wire**, together with the wiring of one common DAG. It can handle large formal powers and internal cancellation without imposing the output hypothesis of round 5.

For a multilinear polynomial $f$ let $\partial_T f$ be the ordinary mixed first derivative on the distinct variables of $T$. It is the iterated Boolean difference on those bits, lifted to ANF. Put
$$
 \mathcal A_f=\{\varnothing\}\cup\{T:T\subseteq U,\ [x^U]f\ne0\},\qquad
 h_i=x_i+x_i^2,\quad h_S=\prod_{i\in S}h_i.
$$
Outside $\mathcal A_f$ the derivative is zero. The following identity holds in the **formal** polynomial ring, for multilinear $f,g$:
$$
       \operatorname{ANF}(fg)=\sum_S h_S\,\partial_S f\,\partial_S g . \tag{3}
$$
By bilinearity check two monomials. For each shared variable the two choices contribute $x_i^2+h_i=x_i$, independently. Unshared variables occur once. For $f=g$, (3) therefore returns $f$ even if the ordinary product has no positive squarefree coefficients.

For a requested derivative $T$, expand (3) formally by Leibniz. The two child derivative sets $P,Q$ must have $S=P\cap Q$, since every derivative in $T$ is assigned once, and differentiating a child again at an index of $S$ gives zero. Put $D_0=P\triangle Q$. The indices in $D_0$ go to their respective child, the remaining $W=T\setminus D_0$ go to $h_S$, where $\partial_i h_i=1$. Thus
$$
 \partial_T\operatorname{ANF}(fg)
 =\sum_{\substack{P,Q:\ P\triangle Q\subseteq T\subseteq P\cup Q}}
        h_{(P\cap Q)\setminus T}\,(\partial_P f)(\partial_Q g). \tag{4}
$$
The partition for each pair is unique. All sums are in characteristic two. In particular one cannot just add orders of derivatives through a Boolean product.

### One list of requests per gate

Denote the canonical wire polynomial by $f_v$. Initialize $\mathcal Q_v=\{\varnothing\}$ at every gate. Process parents before children, taking unions of incoming requests from **every** use. For an XOR pass $\mathcal Q_v\cap\mathcal A_{f_u}$ to child $u$. For an AND with children $u,w$, add
$$
  \mathcal A_{f_u}\cap\{T\cup B:T\in\mathcal Q_v,\ B\in\mathcal A_{f_w}\}
                         \quad\text{to }\mathcal Q_u
$$
and use the symmetric update at $w$. All these families are downward closed, since an arbitrary subset of a union splits into subsets of its members. An equal-child AND can simply pass requests as an identity. For any nonzero term in (4), $P\subseteq T\cup Q$ and $Q\subseteq T\cup P$. Downward closure proves that both requests are present. This includes shared children reached by many paths. Put $Q_*=\max_v|\mathcal Q_v|$, denoted by $Q$ in the opening table.

**Compilation cost.** Compute the requested derivatives bottom up, hardwiring zero when outside the child's family $\mathcal A$. Inputs and sums cost $O(Q_*)$ per node. At a product group all pairs of requests by $(D_0,S)=(P\triangle Q,P\cap Q)$ and add their derivative products into $B_{D_0}(S)$. For a fixed $D_0$ the possible $S$ are downward closed. Remove any chosen members of $S$ in both $P$ and $Q$ to witness this fact. Compute
$$
              C_{D_0}(W)=\sum_{S\supseteq W}h_{S\setminus W} B_{D_0}(S)
$$
by weighted superset zeta. Start with the $B$ array. In each coordinate $i$ add $h_i$ times the entry at $S$ into $S\setminus\{i\}$ for all $S\ni i$. After a set of coordinates has been processed, the sum allows deletion precisely within that set, with the product of the deleted weights. This proves the transform by induction. Add each result to request $T=D_0\cup W$ if requested, as prescribed by (4). Each pair of child requests contributes to just one initial cell. Each cell drives $|S|\le\log Q_*$ updates, since an entire power set of $S$ must occur in a child. Precompute all $h_i$ once. The total number of formal arithmetic gates is
$$
 O\left(M+sQ_*+(1+\log Q_*)\sum_{v=u\cdot w}|\mathcal Q_u|\,|\mathcal Q_w|\right)
 \ \le\ O((s+M)Q_*^2(1+\log Q_*)).
$$
Array labels and routing are chosen nonuniformly. No assertion about efficiently discovering the live ANF supports is needed. The empty request is the exact ANF at the output. Apply HC Theorem 1.1 to its degree-$n$ component. Taking logs gives the bound in the opening table, absorbing $\log(1+\log Q_*)$ by $O(\log M)$.

**A purely syntactic sufficient condition.** For a path from the output to $v$, intersect the variables below $v$ with the union of variable sets below siblings at AND steps of that path. A request at $v$ lies in the power set of this intersection for some path. Induct downward using the update, retaining a witnessing path for each request separately. Consequently if each such intersection has size at most $a$, $Q_*\le\sum_{j\le a}\binom Mj$. If even their union at each $v$ has size at most $b$, $Q_*\le2^b$. Thus $a=o(\log n/(\log\log n)^2)$ or $b=o(L_n)$ suffices for the full log-size exponent. The actual request families may be much smaller. For example a sibling computing an affine function of all inputs has no nonempty requests above order one in its own $\mathcal A$.

**Why local overlap one is insufficient.** In $B_G$, distribute multiplication by an affine factor $c+\sum x_i$ as $cF+\sum_i Fx_i$ with a shared $F$. At every product one child is a raw variable. The circuit has polynomial size with at most one syntactically shared variable **at each individual gate**, and retains the hard ANF slice. Accumulation on the paths is essential. In the request update, starting with a product of $m$ variables and multiplying successively by the individual variables again makes all $2^m$ subsets available at the middle product despite singleton overlaps. Take $m\ge2$ so the AND children on the second spine are distinct functions. Omitting that entire spine computes the same function with request count one at every gate. This shows how large the difference can be between an implementation and the optimum. Syntactic squarings can be bypassed and (3) itself handles arbitrary squares. A product of independent matching factors is already formal with no overlap. The ghost examples never replace the target with a matching support condition.

## Where this leaves the problem

The formal argument controls sums of low-rank terms, each with its own cut. The Boolean recurrence proves exactly what must be charged before that comparison. The value tensor alone forgets the distinction between $J$ and $P$ up to local isomorphisms. Even quadratic-in-$n$ communication for existence occurs for a simple four-cycle test. And the entire output ANF, while canonical, can be formally expensive for an easy Boolean circuit. The compilation results isolate sufficient restrictions under which these losses are paid. No bound making $B,D$ or $Q_*$ small for general efficient DAGs follows. In particular $J$ has the same degree-$n$ ANF component as $E$, by the very same restriction to sets of at most $n$ arcs. Together $J$ and the easy grid explain why such a general ANF compilation theorem with polynomial overhead would be false. A route to a general separation would need a property using more than a hard slice, or a target-specific cost bound that goes beyond the controls above.

## Reproduce the finite checks

From the worktree root run

```bash
(ulimit -v 1048576 && nice -n 10 taskset -c 4 python3 -W error -B rhofloor/sketches/blueprints/seam_39a_nov2026_vp_vnp_mod_x2_minus_x_boolean/probe_seam39a.py)
```

[The probe](probe_seam39a.py) uses integers, bitsets and exact fractions. It refuses optimized Python. It checks the following finite instances.

* All 65,536 pairs of three-bit functions for the union algebra, rank inequalities and weighted derivative update, plus all downward request families on two bits. A separate compiler propagates requests and computes formal polynomials on shared HC circuits for $n=3,4$.
* All 65,536 inputs of the four-slot binary square, the formal product and its square, all slot cuts, both factorizations with accumulated contexts, and the sharp examples with $a=1,2,3$.
* All subgraphs of $K_4,K_6$ and the two eight-edge matching witnesses. The directed XOR gadget, signed exactly-one detours, distinct-image minors through $n=8$, all bit bipartitions through $n=4$, and the constant-derivative test through $n=4$.
* Enumeration of every tour of the enabled selector through $k=4$, all assignments through $k=3$, padding, the five-vertex blocks, four-cycle control, ranks over both fields, and the schedule counting identity. Enumeration accumulates formal variable masks, so a spurious tour would be visible before parity cancellation.
* Exact price margins, the permutation-completion formula, degree and repeated-power corrections and a failing truncated correction.

The universal statements follow from the proofs and cited inputs. These tests do not establish asymptotics, check the external Lean builds, or estimate an unrestricted circuit minimum.
