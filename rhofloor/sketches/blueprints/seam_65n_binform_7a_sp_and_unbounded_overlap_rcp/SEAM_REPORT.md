# Seam 65N · A weighted obstruction for affine partitions and a width-two bound with shared scores

Stage 1, Lane N, base `d52e75a`. [Exact finite replay](probe_seam65n.py). Logs are binary. The asymptotic arguments below are for review.

**A.** On a new constant-width family of polynomial-size stored Stabbing Planes proofs, the minimum weighted cost of [64N (7a)](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md) is $h^{\Theta(h)}$ with $H=1+\log h$. The lower bound allows **every affine outer comparison**, arbitrary affine local tests and **arbitrary acyclic transfers between versions of the supplied stores**, even across unrelated proof branches. Two diagonal guards and a final aggregation of the private failure are important. This is a separation for compiling a given proof. It does not obstruct constructing different stores or establish a size lower bound on unrestricted SP.

**B.** On pointer–color, let $k=q+1$, $m=q^a$, $a\ge16$ fixed, $s=\lfloor(a+3)/2\rfloor+1$. I obtain $V>q^{k/s}$ for width-two semantic DAGs under a condition on predicting cuts near the span of previously charged scores. There is **no bound on the number of groups using a cell**. One explicit subclass allows every designated score to use every word in the same bank, with arbitrary polynomial-size integer coefficients and arbitrary reuse, even with a small extra set of possible shifts per vertex. The other sign is unrestricted. The hypothesis for general real scores is quantitative. A Hamming partition on the actual conditional pattern law gives one sufficient test. The proof does not show that all width-two lines pass it.

## Loop 1 · What a single affine form buys

Use an integral split $t,-1-t$ with nonnegative slack meaning success. A child may retain any subset of the old occurrences and the chosen answer. At a leaf nonnegative multiples of retained slacks, input slacks and box slacks must sum identically to a negative constant on the ambient real space. Boolean clause slack is the sum of the literal values minus one.

In one outer cell, a version of a store has scalar $p\cdot S$, $p\ge0$, on the actual retained slacks. Its routine must work everywhere in the cell with $p\cdot S\ge0$. It tests affine forms, ending at a fixed failed input or a fixed earlier version whose scalar is nonnegative there. Open any other work inside the routine. The cell needs a full start, for instance the empty store with scalar zero. Use a finite tree of affine outer tests. For outer leaf $\ell$, slot $j$ and local outcome $b$ let the two comparison depths be $d_\ell,d_{\ell jb}$. Put
\[
 c=1+1/(8H),\qquad
 W=\sum_\ell c^{d_\ell+1}\sum_j\sum_b c^{d_{\ell jb}}.                 \tag{1}
\]
The new lower bound concerns this precise functional on a different input. Only the upper compiler below invokes the pointer–color lower bound on (1). All trees count their outcomes. If an impossible branch is omitted, first contract its parent on the domain being compiled.

**Exact stores on a partition.** In a fixed cell, take the vectors of retained slacks on points *failing* a store of width $w$. Its truth set is exactly one permitted scalar region iff the convex hull of those vectors misses the closed nonnegative orthant. For a nonempty hull use strict separation of compact versus closed convex sets, with the separating normal nonnegative by unboundedness of the orthant. The converse is averaging. For no bad points take zero. Equivalently it suffices to split every set of at most $w+1$ bad points whose slack vectors admit a nonnegative convex average, by Carathéodory. A set is split when no cell contains it. This is a sufficient compiler test. General semantic routines need not compute exact stores.

For instance ignore every occurrence known true on the cell. If all remaining occurrences except at most one have nonpositive slacks throughout, sum those nonpositive slacks with a common multiplier larger than the maximum positive value of the exceptional slack, adding that exceptional slack once. Integrality gives exactness. This allows unbounded width and arbitrarily different exceptional directions from store to store.

Suppose an affine bank of integer scores on the crossing, with $K$ joint values, passes the hull test in each fiber for all stores of an $L$-vertex proof. Mixed radix, with each radix one more than the corresponding range and minima subtracted, makes the whole vector one affine integer. Bisection among realized values has depth $\lceil\log K\rceil$ at most. Rational or real banks on a finite domain also admit an injective linear projection of their distinct joint values, by avoiding finitely many hyperplanes. On each cell use one slot per vertex. A split takes one local test. On a true leaf the input part of the identity is negative. Bisect that sum to locate a negative term, combining coefficients on each input or box first. A box cannot be the negative term. With $F\ge2$ available terms this gives
\[
 W\le K c^{1+\lceil\log K\rceil} L(2c)^{\lceil\log F\rceil}.          \tag{2}
\]
The same estimate sums separately over adaptive subbanks using their actual depths. For example, choosing a new bank at a node with $K_i$ outcomes costs at most $\lceil\log K_i\rceil$ additional depth on that branch. On the crossing in Loop 4, [64N (7a)](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md) forces $W\ge(m/r)^k$. Thus for polynomial $F$ and $K=q^{o(k)}$ this class has $L\ge q^{(a-3-o(1))k}$. Low rank alone gives no bound on $K$.

**Referee control.** In [64N, Loop 4](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md) write $g=1-y_{i-1}+y_i$ and $s_i=a_i+b_i-1$. Reading $\sum_{i=1}^n 2^{i-1}a_i$ by thresholds gives rank one and $2^n$ cells. With $a_i=0$ use $-g-1-s_i,-g+s_i$ for the low and middle cases. With $a_i=1$ use $-g-s_i,-g-1+s_i$ for middle and high. Each is nonpositive there and exact. In contrast, on the old cell $s_i\ge0$ the two exact child promises are **$-g-s_i,-g-1+s_i$**. The replacement $-g+s_i$ even accepts $g=1,s_i=1$. These are different partitions.

For low weight use the lexicographic score $\sum_{i<n}2^{n-1-i}y_i$. First-zero positions, with $y_n=0$, are consecutive blocks even on nonmonotone strings. Find the block in depth $\lceil\log n\rceil$, then test just that site's $s_i\ge0$. The middle and high repairs for the nonnegative partition and the negative repair $-g-1-s_i$ suffice, with private bit-answer slacks added and the late guard as in 64N. The root can jump to the known drop. There are $2n$ outer leaves and polynomial cost. Testing the $n-1$ address directions by bracket bisection also gives $2n$ leaves with constant **local** depth. No binary tree with $2n$ leaves has constant maximum outer depth as $n$ grows.

## Loop 2 · Pay for skewed affine comparisons and unused coordinates

The private problem is the lifted pyramid of [64N, Loop 3](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md). We need a weighted version with extra variables that may be correlated *within* a side. Take a large power of two $h$, $N=(h+1)(h+2)/2$, $M=h^{16}$, $r_0=h^8$, $r_1=h^{12}$, $H=1+\log h$ and $\varepsilon=1/h$.

At $(i,j)$, $0\le j\le i\le h$, the predecessors are $(i+1,j),(i+1,j+1)$ if $i<h$. Require true sources at level $h$, both predecessors true imply the vertex true, and false sink $(0,0)$. A path of zeros from the sink to a source, with ones elsewhere, fails just that source. Answer a vertex query one if any surviving path avoids it, retaining the avoiding paths. Otherwise answer zero. After $t$ queries at least $h+1-t$ endpoints remain. A reachable nonempty set of $u$ vertices has at least $u+1$ neighbors before deleting forbidden vertices on the next level. Every surviving path realizes all previous answers.

Each vertex has $M$ selector bits and $M$ independent table bits. Require at least one selector by $p_0=0,\ p_j=p_{j-1}\vee x_j,\ p_M=1$ with all three gate clauses. Lift each base clause over all choices of one index at each involved vertex, appending negated selectors to the table clause. Restrict to one-hot selector rows with evaluated gates and arbitrary tables as columns. The selected table bits give the base assignment. Each side may contain arbitrary dummy coordinates. Spread $r$ on the remaining active positions means that every specified $j\ge1$ distinct free addresses occur together with frequency at most $r^{-j}$.

**Weighted descent lemma.** Start on a product of finitely many nonempty blocks, with one active selector block of spread $r_*$ ($M$ or $r_1$) and one active table block of density at least $h^{-2h}$ in its full independent bit cube, including its dummy tables. Take any affine tree with weighted leaves of terminal price at least one, binary price $c$ times the sum of child prices, and initial price $\le h^{2h}$. Every affine value must separate as a sum of functions on these blocks, which holds for the variables here. There is a path to an outcome with a remaining product and $t$ pins answering the path adversary, such that
\[
 t\log(r_*/r_0)\le 2h\log h.                                      \tag{3}
\]
Free selector positions have spread $r_0$, and the remaining table mass in the full cube is $2^{-o(h^4)}$ or larger. Each other block retains at least $h^{-2h}$ of its initial size. Thus with $r_*=r_1$ no such tree can find a failed private input on that product. A fixed returned lifted clause would have all its indicated addresses pinned by spread. Their table values are prescribed, yet two paths to different sources remain possible. Neither gate nor unit of the selector encoding fails on the product.

Here are the details of the price accounting and hitting step.

1. Let the low child fraction of the sum of child prices be $f$. Clip it to $\alpha\in[\varepsilon,1-\varepsilon]$. In each block sort by its score and take the value at rank $\lceil\alpha n\rceil$ for block size $n$. If their sum goes low, retain the weak lower tails in every block. Otherwise retain the weak upper tails. Monotonicity handles ties with the actual comparison convention. For the chosen child of fraction $f'$ each block keeps at least $\beta=\max(\varepsilon,(1-\varepsilon)f')$. Use of a median independent of prices would lose a constant even on an arbitrarily cheap continuation.

2. In the retained selector rows, repeatedly take a whole fiber maximizing $r_0^{|J|}|F_J|$ among free pin extensions of the current remainder $F$, empty included. Stop when at most $1-\varepsilon$ of the retained rows remain. Every issued fiber is $r_0$-spread on its remaining free positions by comparing with extensions. For $j$ new pins its size relative to the incoming block is at least
\[
 (1-\varepsilon)\beta r_0^{-j}\ \ge\ (f'/c) r_0^{-j},
 \qquad c(1-\varepsilon)^2\ge1.                                   \tag{4}
\]
Prescribe its new table values by the adversary in a fixed order. The product of the $f'/c$ ratios is the current price divided by the initial price. Compare the lower fraction $h^{-2h} r_0^{-t}$ with $r_*^{-t}$ in the original selector block. This proves (3) even for each candidate before choosing it. No full pinning is needed. A uniform issued row gives a prescription distribution with spread at least $\varepsilon^2 r_0=h^6$ on the new cell-value pairs, using the incoming $r_0$ spread and issued fraction at least $\varepsilon^2$.

3. Such prescriptions of length at most $N$ miss at most $2^{-h^4}$ of the full table cube. For completeness, use the fragment argument of [56N, Loop 1](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) with $R=h^6,\rho=256/R,p_0=h^4$. Round $N$ up to a power of two and halve the length bound $l$ through one. Sample each cell-value pair independently at rate $\rho$ into $W_0$. For every supported fragment $F$ choose the first supported $G\subseteq F\cup W_0$, retaining $G\setminus W_0\subseteq F$. With previously accepted samples each surviving fragment still completes some original prescription. Discard replacements longer than $l/2$. Expected discarded mass is at most $2^l(\rho R)^{-l/2}=8^{-l}$. Indeed encode $Z=W_0\cup G$. The first supported member of $Z$ is still $G$. Specify the difference as a subset of $G$, recovering $W_0$. A difference of size $j$ costs at most $\rho^{-j}$ in sample probability and at most $R^{-j}$ in eligible fragment mass. Spread persists under shrinking without renormalization.

   Retry from unchanged fragments when loss exceeds $2^{-l-1}$. Each failure costs at most $2^{-l}$ by Markov. With $\lceil2p_0/l\rceil$ independent trials per level, exhaustion costs at most $2^{-p_0}$ in total. Accepted losses sum to at most half. All preallocated samples together have product density $\le(4p_0+O(\log N))\rho<1/2$. Raise to half, then replace each cell by one fair value. Conditional on all other cells an unsettled hit requiring one of $j$ values only improves, since $j/2\ge1-2^{-j}$. This proves the claim, also with dummy tables.

4. The table tail retains at least $\varepsilon$ of its incoming mass before hitting. There are at most $M^N$ disjoint issued fibers, since each takes every remaining row with its pins, including dummy choices. Keep one with compatible column mass at least $\varepsilon/(2M^N)$ times the incoming mass. This induction is valid because maximum depth is at most $32Hh\log h$ by (1), and
\[
 2h\log h+32Hh\log h\,(1+\log h+N\log M)=o(h^4).
\]
Thus the absolute miss is always below half of the retained mass. Keep the whole corresponding selector fiber. The other blocks require only the quantile restriction. This finishes the lemma.

## Loop 3 · Can an earlier sibling rescue the compilation?

Yes on a naive three-way design. If the two extreme cones are available earlier, a widened middle routine can redirect an alien case to its own extreme solver. Even hiding both alternatives can fail if a late leaf retains the *individual* literals of a private failure. A new version could give weight to just one literal. The following construction prevents both escapes.

**The proof family.** Start with one lifted pyramid as address problem. Keep all its inputs except the lifted source clauses. For every source and every index at that source make a site $i$. Its original source clause has literal sum $g_i$ (negated selector plus positive table bit). Give the site two control bits $a_i,b_i$ and two independent copies of the lifted pyramid, of the same height, numbered 0 and 1. For each pattern $e\in\{00,01,10,11\}$ guard every clause of copy $e_1\oplus e_2$ by adding the original source literals and the two pattern mismatch literals. Thus a guard has value $g_i+|a_i-e_1|+|b_i-e_2|$. Only this copy is required at this pattern and failed source. The resulting clause system is unsatisfiable by the address contradiction and then the private contradiction.

The basic stored proof scans for a selected address by testing the two units, then scanning backwards from the true final gate until a previous zero, testing the selector at this transition. A missing selector witnesses a gate failure. At the sink test the selected bit, stopping if true. Maintain a zero vertex, address and bit. Test the predecessors in order, moving to the first selected zero, or stopping on two ones at the failed implication. A source zero reaches its site. Keep only required answers, sharing each zero state. Constantly many vertex-index pairs and a scan index suffice, giving polynomial size. A retained answer for a bit has slack zero on the answer and $-1$ otherwise. For a failed clause the retained falsifying answers can sum to the negative of its literal sum, giving the real identity $-1$ with its slack. Perform this search also within each copy as modified below.

At the site retain endpoint slacks summing to $-g_i$. Suppress $i$, put $t=a-b,\ u=a+b-1$. Query $u\ge0$ and on success $-u\ge0$. On double success enter copy 1 retaining $u,-u$. On either extreme retain $-1-u$ or $u-1$, check $t\ge0,-t\ge0$ and enter copy 0 retaining only $t,-t$ besides the endpoints. Use one shared search for both extremes. On a failed check the four inconsistent sums, including boxes, are
\[
 \begin{array}{ll}
 (-1-u)+(-1-t)+2a=-1,&(-1-u)+(t-1)+2b=-1,\\
 (u-1)+(-1-t)+2(1-b)=-1,&(u-1)+(t-1)+2(1-a)=-1.
 \end{array}                                                        \tag{5}
\]
In particular no extreme-answer occurrence survives into the private search.

After finding a failed private clause of literal sum $D$, test $-D\ge0$. The wrong answer $D-1$ plus the retained falsifiers sums to $-1$. On success forget **all individual private answers**, keeping only $-D$, the original endpoints and the two opposite diagonal slacks. Now split on $a$. For patterns in the order $00,01,10,11$ the negative mismatch is respectively
\[
             -2a+t,\quad -2a+u,\quad 2(a-1)-u,\quad 2(a-1)-t.       \tag{6}
\]
Use the corresponding expression with $-D,-g_i$ and the guarded clause. All identities hold on the full real space. This modified DAG still has constant storage width, constant clause width and size polynomial in $h$. In particular the test for $-D$ itself and its wrong-answer leaf have no control information besides the diagonal pair. The success child and both final leaves are called late stores.

**Theorem.** On these very stores with (1), for all sufficiently large $h$,
\[
                   h^{2h}<\min W\le h^{O(h)}.                       \tag{7}
\]
The lower bound already holds on the restricted product below. No rank restriction, proof-test requirement, per-routine cap or ancestry condition on transfers is used. Different acyclic versions of the same store are allowed.

Assume $W\le h^{2h}$. Use seven independent blocks on the one-hot restriction.

* Address selectors and address tables occupy two blocks.
* All four-valued controls occupy one block.
* For each of the two copy numbers use one block of all site selectors and one block of all site tables of that number.

Evaluated prefix gates belong to their selectors. Apply Loop 2 to the **outer** tree with the address blocks active, $r_*=M$, and outer terminal prices $c\sum_{j,b}c^{d_{\ell jb}}\ge1$. Every block may have been tested at every step. At the selected leaf the adversary has pinned at most $h/4$ address vertices. Each of the other five blocks has density at least $h^{-2h}$.

**Restore private selectors and controls before choosing the source.** In each private selector block take a fiber maximizing $r_1^{|J|}$ times its size over assignments of whole selector addresses across all sites. Only $|J|\log(M/r_1)\le2h\log h$ positions are fixed, by comparison to empty and the uniform full space. All remaining addresses have spread $r_1$. Mark every site with a fixed position. Leave the private table blocks alone.

While one or two remaining control sites lack full joint projection, fix the most frequent pattern there and mark those sites. On the remaining coordinates density increases by at least $16/15$ per step. Thus in total $O(h\log h)$ sites are marked. For every unmarked site one can prescribe either diagonal and either of its patterns, even while preserving the control value at **any one** other site of a current control string. If the other site was fixed, use just the single-site projection. This does not assert that all other controls can be preserved.

Choose a surviving address path with an unpinned source, possible by the endpoint count. Exclude from the address rows all marked indices at this source. This costs at most $O(h\log h)/r_0<1/2$ by spread. For every remaining row prescribe the zero-path assignment on all free address vertices at their chosen indices. These prescriptions have spread at least $r_0/2$. The hitting step in Loop 2 and the retained address table mass give a compatible row and column. Fix them. On this address there is exactly one failed original clause and its site $i$ is unmarked. The four restricted private blocks and the restored control family still form a product in the outer cell. Only the indicated copy at $i$ can supply a failed input. For either choice of active copy, with the control string and the two blocks of the other number fixed, its two whole blocks satisfy the private depth and weight lemma with $r_*=r_1$. Other sites of its own number can be correlated with it inside a block. This is why the lemma allowed dummy coordinates.

**Earliest unresolved point.** Call a callable pair of version and point resolved if it is a late store of the active copy at site $i$ with strictly positive coefficient on $-D$. At such a point the diagonal is zero, the endpoint and possible $a$ answers are nonpositive, and $D\ge0$. Hence $D=0$. For a fixed control string the version identifies a single actual failed guarded input. No routine of that version has to be inlined to know it.

Choose the earliest version callable at some unresolved point of this product. There is one because the full start cannot be resolved for both copy numbers. We claim that this same version is callable on an entire hard two-block product, for some fixed controls and fixed other number.

* If its store has no private occurrences, or reads only the other copy number, simply vary the active blocks. A late store at the active site with zero coefficient on $-D$ also has no private dependence in its scalar.
* If it reads private occurrences of the active number at a different site, change the active site's pattern to the other number, preserving the other site's two controls by the projection property. Keep the previously active blocks fixed. The version remains callable, independently of the two newly active blocks. This also handles a late store at the wrong site.
* Otherwise it is in the active search before the late stores. Its scalar with the address and old private blocks fixed is $F+\lambda d$, where $d=t$ in copy 0 and $d=u$ in copy 1. At the witness $d=0$. The opposite number has two patterns giving $d=-1,1$. Choose one with $\lambda d\ge0$ and keep the old blocks. Again the two newly active blocks are free. This includes the inconsistent branch of the aggregation test.

On that whole product run only this version's local tree. Each genuine transfer there goes to a strictly earlier version, necessarily resolved at every such arrival. Replace the transfer by the unguarded private clause identified by that version. Direct outputs likewise give failed private clauses. Unreached outcomes may be labeled arbitrarily. This produces an affine tree of local price $\sum_b c^{d_{\ell jb}}\le W$ on the hard product, contradicting Loop 2. The argument uses the entire promised slice, including points outside proof routes. Its order is the compiler's own order.

For the upper bound a single root routine can run the two searches without sharing. Use bisection between a zero and a one in the prefix gates to find a $0,1$ transition even on inconsistent strings. With at most two predecessors per level each search uses $O(h\log M)$ tests. Read the active pattern directly. This works on the full cube and costs at most $c(2c)^{O(h\log M)}$. Alternatively changing the supplied proof to expose the two control bits first permits ordinary bit stores. The asymptotic gap in (7) is specific to the supplied occurrences. It excludes an efficient universal conversion of this kind even when arbitrary affine partitions replace the proof tests in `peb_proof`. It does not give a hard instance for new proof design.

## Loop 4 · Change the skip rule before estimating joint probabilities

Return to the pointer–color inputs and [64N, Loops 1, 2 and 5](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md). Reset parameters. Let $q$ be a sufficiently large power of two, $k=q+1$, $m=q^a$ with fixed integer $a\ge16$, $X=[m]^k$, $Y=[q]^{km}$ under uniform independent colors, $U=m^k$, $H=1+\log q$, $A=akH$. Require a selector per position and a color per cell by prefix OR equivalences and final units. At distinct positions forbid two selections indicating the same color. On the one-hot crossing with evaluated gates only collision clauses fail. Write $K_x$ for the selected position-address pairs. A vertex ambient is the falsity set of a disjunction of at most two affine comparisons. Its two earlier premises cover its entire Boolean ambient. A terminal is an actual input failure. The full root is included in the count $V$ of nonterminals. Each comparison on the crossing is a prefix of a fixed row order, with length determined by the column. Pad with truth when necessary.

Use
\[
 B=A^2,\quad p=8192(A+B),\quad r=2^{30}qH(A+B),\quad
 T=q^{4k},\quad s=\lfloor(a+3)/2\rfloor+1,\quad K=\lfloor q^{k/s}\rfloor. \tag{8}
\]
In particular $\log_q r=3+o(1)$. A pool $P$ is a nonempty set of rows with common pins $Q\subseteq K_x$, $|Q|\le q$, and $r$-spread off those pins. The imported fixed-map estimate is [56N (2)](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) with [58N's parameter criterion](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). If a fixed map labels at least $1/(64H)$ of a pool by subsets of their $K_x$ of size at most $q$, the mass with $Q$ rainbow and **every** issued label colliding is at most $2^{-p}$. Indeed condition on rainbow colors of $Q$, prescribe an injection on the free part of each label compatible with its pinned part, and use the hitting argument of Loop 2 with $R=\lfloor r/(64H)\rfloor$. Here $(4p+H)256/R\le1/q$. The final cell comparison is $j/q\ge 1-(1-1/q)^j$. All map counts below are under the original law.

**Public orders.** For one specified coordinate per vertex, allow $2T+1$ public row orders, chosen simultaneously with an initial column message. A public part is the union of their maximal prefixes inside the ambient. At every stage, including stage zero, nominate any predictable vertices, providing at most $K$ additional orders each whose in-ambient prefixes cover the ambient on the current pool. An exact first cut suffices by sorting its set by the second order and appending the rest. Orders may be arbitrary. Their active lengths need no message since the two actual cuts determine them. Initial orders remain available, and later predictive orders may be discarded after their stage.

Use a joint budget of $B$ bits over all messages in addition to the usual jump records, with fixed lengths or prefix codes. The decoder knows the graph, the policy and the previous records. The orders can depend on the column only through what the decoder knows. Allow abort on column mass $\delta$ altogether. For $V\le q^{k/s}$ outside mass $\delta+2^{-p/2}$ there are $s$ charged arrivals at distinct vertices along a strict chain, on one common row, each outside its initial public part and outside the predictable set at its own stage. The policy is fixed before applying the map bound.

Here is a verification for the modified game. Set
\[
 w_s=1,\quad w_j=16V(K+1)w_{j+1}\ (1\le j<s),\qquad
 w_0=16V(2T+K+2)w_1 .                                             \tag{9}
\]
Then $w_0\le q^{(6+o(1))k}<(m/r)^k$. At stage $j$ the incoming pool has rainbow $Q$, size $>w_jr^{k-|Q|}$ and lies in the start ambient. Initially use the whole product of rows. For each stage do the following.

1. Sweep premises first, with the initial public lists only at stage zero, the predictive lists on strict descendants and a full list at the start. Each list omits earlier marked rows. At each available row propose any pins within it extending $Q$ that have a witnessing pool in the available prefix through that row, of size $>4w_{j+1}r^{k-|\text{proposed pins}|}$. The row need not belong to its witness. Fix choices without using cut lengths. After the list mark failures. More than $4w_{j+1}r^{k-|Q|}$ failures would yield a qualifying pool by maximizing $r^{|J|}$ times the failure fiber size over free pin extensions and taking its last row. Comparison with empty excludes full pinning. Comparison with extensions gives spread. By (9) at most a quarter of the rows are marked.
2. On the start's full list the map estimate ensures a rainbow proposal off its exception. Take the **first** active rainbow proposal in the entire sweep. Its witnessing pool avoids earlier marks. On it every earlier active list covers its prefix with colliding labels. At stage zero save these valid maps for all strict descendants of this first source, using the first available covering prefix. They stay valid on all subsequent subpools. In each later sweep the same argument provides valid exits at the newly predictable children of the source.
3. Route the witness pool into the two premises of that source by fixed priority. Label terminals by their failed pair, initial public exits by saved maps and predictable exits by the current maps. In each remaining child class take whole maximizing fibers as above, extending the witness pins, while its remainder exceeds $w_{j+1}r^{k-|\text{witness pins}|}$. Issue those fibers' pins. The two remainders leave less than half the witness pool unlabeled. The map estimate forces some continuing fiber with rainbow pins. Retain it whole. This charges its child, which cannot be predictable. The next start is this child. Nesting gives the common row, without requiring all charges to be successive edges on one route.

For each stage record the source list and proposing row, four child cuts, child choice and new pins. A terminal needs only its failure comparison. A removed fiber cannot recur with the same pins in a class. Each label map is recovered from the history and actual cuts at the children, using the first valid prefix where needed. Certifying that the recorded proposal was first is unnecessary for counting. The count per stage is at most $(2T+K+2)VU\,(U+1)^4\,2(m+1)^k$ up to a constant number of choices of map type. With all stopping lengths and messages the log count is below $B+32(s+1)A$ for large $q$. Taking the union proves the asserted exception. The initial public lists may depend on the first message because it too was counted. This is the change to [64N (15)–(18)](../seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/SEAM_REPORT.md) needed for post-draw prediction.

## Loop 5 · Use independent score directions even when all cells are shared

Here are sufficient hypotheses on the actual two-cut bank. They do not refer to a bound on overlap. Write a uniform column as $(z,w)$, with $w$ uniform on $\{0,1/L,\ldots,(L-1)/L\}^n$ independent of $z$, $L\ge T$ and $1\le n\le\operatorname{poly}(q)$. One can group disjoint base-$q$ digits into words. Use $\eta=1/T$ and $\gamma=q^{-k}$.

* A header depending only on $z$, counted within $B$, gives for each vertex one designated sign, a real vector $u_v$ with $\|u_v\|_1\le1$ and fixed row thresholds $h_v(x)$. With $C_v(y)$ the actual designated sign's accepting row set, require
\[
 \{x:h_v(x)\le u_v\cdot w-\eta\}
 \subseteq C_v(y)\subseteq
 \{x:h_v(x)\le u_v\cdot w+\eta\}.                                  \tag{10}
\]
  It suffices that this hold for all vertices except an explicitly messaged set whose actual designated cuts are sent immediately. Always nominate those exceptions. Both the set and exact cuts count within $B$.
* After any previous charges $J$, including $J=\varnothing$, nominate at least all vertices with
\[
       \operatorname{dist}_1(u_v,\operatorname{span}\{u_j:j\in J\})
                               \le\gamma.                           \tag{11}
\]
  Supply the orders of Loop 4, with all messages together within $B$. It suffices to do this on actual histories of a fixed policy with total abort probability $\delta\le1/4$, including any failures of (10). Predictability concerns the whole ambient on the pool. In particular the message may encode which vertices need exceptional treatment **after** seeing $w$.

**Theorem.** Under (10)–(11) one has
\[
                              V>q^{k/s}.                             \tag{12}
\]
The theorem also applies when the approximation is exact. It does not assume a typical law on the proof coefficients.

Suppose otherwise. At each nonexceptional vertex take the $2T+1$ row sets $\{h_v\le(j-1)/T\}$ for integers $-T\le j\le T$. Sort each set first by the other actual sign's order and append its complement. If $j=\lfloor T u_v\cdot w\rfloor$, the whole set lies in $C_v$ by (10). All of its rows satisfying the other sign belong to the public prefix. Hence a charged row must satisfy
\[
                -1/T\le u_v\cdot w-h_v(x)<2/T.                      \tag{13}
\]
The public orders are specified by the header. This use of a numerical grid avoids converting probability quantiles back to interval lengths.

Fix $z$, a tuple of $s$ targets and a row. If a charge is possible then the matrix of the $s$ ordered vectors has successive Euclidean distances to earlier spans greater than $\gamma/\sqrt n$. In particular $n\ge s$. Gram–Schmidt and Cauchy–Binet give an $s$-column minor of absolute determinant at least $(\gamma/n)^s$ by dividing the volume by at most $\sqrt{\binom ns}$. Fix all other word coordinates. Thicken every accepted grid point of these $s$ words to its disjoint half-open cube of side $1/L$. The image under the minor lies inside a box of side $3/T+2/L$ since each row has norm at most one in $\ell_1$. The preimage volume is at most
\[
            (5n/(\gamma T))^s\le q^{-2ks}                           \tag{14}
\]
for large $q$. The volume of the accepted cubes is their grid probability. No conditional independence of the charges is used. Sum over $UV^s$ choices, then integrate over $z$. The result is at most $q^{(a+1-2s)k}\le q^{-3k}$, contradicting Loop 4. In particular we did not sum over the possible messages in (14). The event in (13) and the vectors of a fixed tuple are already determined as functions of $w$ once $z$ is fixed. Letting the header chase $w$ without further charges would break this argument.

**A full-overlap class.** For example use $L=T$ and a common pool of $n$ words. For one sign per vertex let the score be $b_v\cdot w$ with arbitrary integer vector of polynomial magnitude and arbitrary row thresholds. Allow also a shift from a prespecified list of at most $K$ real values at that vertex, chosen arbitrarily on the column, each of absolute value at most $1/T$ after normalization. Normalize by a common polynomial integer $P\ge\max_v\|b_v\|_1,1$, scaling thresholds along with scores. Everything other than the realized shifts is fixed. For at most $s$ independent rows the Gram volume of the normalized rows is at least $P^{-s}$ by an integer minor. Previous volume is at most one. Thus any next independent row has $\ell_1$ distance greater than $\gamma$ for large $q$, so (11) needs just exact dependencies. After each charge send the integer $L b_v\cdot w$ at cost $O(A)$, allowing its sign. All dependent base scores are now known. For each possible shift of such a vertex put its predicted designated set first, sorted by the other order. Even incorrect guesses give safe maximal prefixes inside the actual ambient. One guess is exact. Zero rows are handled at the start. This proves (12) with arbitrary repeated rows and dense overlaps. The designated comparisons must still be actual affine signs, for instance shifts can be low-order affine digits. The argument only needs the stated range of those shifts.

For a concrete distinction from a small-description grouping, take $n=q^3$ (so $4kn\le km$), use rows $\mathbf 1+e_i$ on all $n$ words, and encode enough row digits to compare to every integer score in range. The crossing has enough digits since $n$ is polynomial and $L=q^{4k}$. The joint vector of these cut lengths identifies all $n$ words by invertibility. Every cut function depends on every word. A grouping allowing $B/s$ bits per group needs at least $ns\log L/B$ groups, all sharing the words. This compares exact cut descriptions with the new span rule. It makes no assertion that every possible sign orientation or alternative order rule is expensive. For equality ambients implemented by the two opposite signs both exact cut lengths carry the score.

## Loop 6 · Hamming prediction after the draw, and a test that breaks it

Use the output-pattern partition in [64W (2)–(4)](../seam_64w_moonshot_unrestricted_thr_capp_and_nonproduct_d2_rank/SEAM_REPORT.md) on **whole cut symbols**, not the Hamming distance of the underlying column bits. The following variant replaces second-moment clipping by exact corrections of a bounded number of symbols. It is a sufficient way of supplying the orders of (11).

Reserve at least $B/2$ bits for these predictions, counting the header, any other messages and exceptional cuts in the rest. At a live history take the conditional law of the vector $P$ of designated cut lengths of the vertices in (11), in fixed vertex order. An optional preliminary message can be included in the history. These are the actual cuts, including the effects of perturbations. Write $d(P,P')$ for the number of unequal entries. Set
\[
 b=\lfloor B/(32s(A+1))\rfloor,\qquad \tau=2^{-\lceil\sqrt A\rceil}.
\]
Independently retain each symbol with probability $R^{-2}$ at dyadic scales $R=1,2,4,\ldots$ with $R^2\le b/(4\log(1/\tau))$. Use the full masked pattern. Two patterns at distance $d$ collide with probability $(1-R^{-2})^d$, with the identical case taken as one. The separation probability is at most $d/R^2$ and $d$ times the collision probability is at most $R^2$, the two inequalities of 64W. Full independence is used for the stronger tail below. There is no seed-length issue since the decoder can fix a projection table for each history ahead of the sweep.

Call a bucket heavy at conditional mass $\ge\tau$. Assign each vector to its first heavy bucket across scales, handling heavy atoms at $R=1$. The **test** requires the expected conditional mass assigned nowhere to be at most $1/(16s)$. It suffices to pass this test at each live history. The law here is before selecting this stage's masks. No assumption of independent coordinates of $P$ is made.

For a whole heavy bucket choose a realized center minimizing the mass at distance $>b$. Average over a center drawn from that bucket. For one scale the expected total far mass is at most
\[
 \frac1{\tau}\Pr_{P,P',\mathrm{mask}}[d(P,P')>b,\ \text{same bucket}]
 \le \tau^{-1}\exp(-b/R^2)\le\tau^3,                               \tag{15}
\]
where $P,P'$ are independent copies from the history law. The reciprocal bucket mass comes from conditioning the center. This is charged on entire buckets even though assignments are to the first heavy one. Summing over scales and including the unassigned vectors gives expected failure below $1/(8s)$. Fix masks attaining this upper bound. Send the scale and heavy bucket index using $O(\sqrt A+\log A)$ bits and then the at most $b$ differing positions and exact lengths with a count, costing at most $b(2A+2)+O(\log A)$ additional bits. Thus the reserved budget suffices, with one exact order per predicted vertex.

For the conditional construction choose deterministic tie breaking and successful continuations in Loop 4, stopping on failure. At each history of the preceding stages those choices have already fixed who reaches it. One can therefore compute its finite law, choose a fixed table, and proceed to the next level. The decoder uses the records, without being sent the law. This inductive choice is complete before union bounding fixed-map failures. Sum conditional abort costs over actual history probabilities, at most $1/8$ overall. Leave at most another $1/8$ for any other aborts. This is a way to use post-draw cuts in a policy. Applying (14) to a posterior selected by that policy would be invalid.

**A positive scale check.** Suppose at any such history all but $1/(64s)$ of the pattern mass lies within Hamming distance $A^{1/4}$ of one of at most $2^{\sqrt A/2}$ fixed centers. The largest allowed scale has $R^2=\Omega_s(\sqrt A)$. A vector in the stated union differs from a selected center on the mask with probability at most $A^{1/4}/R^2$. For a fixed mask the light buckets containing any masked center have total mass at most $2^{\sqrt A/2}\tau$. Thus at this scale alone the expected unassigned mass is below $1/(16s)$ for large $q$. This allows a different exceptional set on every column and an arbitrary cut at each changed coordinate. It does not require individual scores to stay away from threshold ties.

**Countertest.** A large family can be very close in numerical score and still fail the order test. Fix $F=q^k$, $N'=q^3$. Read a uniform integer $D\in[0,T)$ from $4k$ independent base-$q$ digits and independent uniform integers $J_v\in[0,F)$ from $k$ digits per vertex. Use the actual equalities
\[
                 R(x)=FD+J_v,\qquad 1\le v\le N',                   \tag{16}
\]
as two opposite tests, where $R$ reads $5k$ base-$q$ digits of selected row addresses. All these expressions are affine by one-hot lookups and the required cells exist. With common coarse score $D/T$ and threshold $R/(FT)$ the designated sign $R\le FD+J_v$ meets (10). Once one direction is charged the others have distance zero. Conditional on $D$, on the row set containing the whole coarse block $FD,\ldots,FD+F-1$, each ambient is one of $F$ disjoint nonempty sets. Each fixed order can have a nonempty in-ambient prefix for at most one of them, by its first row. A fixed message providing $K$ orders per vertex can therefore work on at most $(K/F)^{N'}$ of the fine vectors. Even $B$ bits with arbitrary post-draw choice cover at most
\[
                        2^{B+1}(K/F)^{N'}=o(1).                    \tag{17}
\]
The Hamming test itself fails on this law. Even one retained coordinate has atom mass $1/F<\tau$, and at every allowed scale the empty-mask probability is at most $\exp(-N'/R^2)$. A union bound over scales tends to zero. This example attacks inferring prediction solely from small distance to a span, even after the shared score is known. It is a bank on a specified pool. It does not force a first-failure history in a short closed proof. Thinning the pool, changing the choice of words or coding the private digits as additional directions may change its behavior.

**Boundary of the results.** The SP lower bound quantifies over all comparisons and all acyclic uses of the given stores. The earlier proof-test obstruction alone gave neither quantifier. For width two the score grid and the determinant argument give an exponential bound without a support load hypothesis, including the dense class of Loop 5. The outstanding step for unrestricted width two is a way of covering near-dependent cuts on the actual pools, or obtaining new small-probability events when the conditional pattern is too diffuse to describe. The existence of an expensive pattern on an arbitrary pool is insufficient.

### Exact controls and reproducibility

The [standalone Python probe](probe_seam65n.py) uses integer arithmetic, rational arithmetic and explicit exceptions. These are finite controls on ingredients, not a mechanical verification of (7) or (12).

* The six-bit test has function mean $35/32$, split mean $1/8$, empty diagonal $1/64$ and centered variance $7/128$. It checks raw second moment, the subtraction of the empty diagonal, all frozen energies, and the full Walsh reconstruction of conditional projections. On all 455 distinct nonempty support triples over four bits it compares the direct product mean, **the mean of the product of whole shared-bit conditional expectations**, and the zero-XOR spectral sum. There are 376 mixed shared/private triples.
* The 2,720 arbitrary selector and prefix strings have 1,360 start failures, 680 end failures, 340 actual OR failures and 340 selector returns. All gate clauses and real identities are tested separately. The child checks compare the scalar values and the exact nonnegative domains, including the fixed-$a$ repair, the old nonnegative cell and both high and low offsets. They reject the wrong $-g+s$ on the old nonnegative cell. The probe checks 1,022 packed strings and balanced prices through 32 outcomes.
* The new checks include 9,230 path transitions, 1,920 clipped seven-block comparisons, control restoration, 820 maximizing fibers, 512 fragment encodings, 384 active-to-other pattern escapes and 1,152 compressed late tests. The LP calculation with [peak](../../../../tools/peak.py) maximizes $x=\log W/(h\log h)$ under $x\le8t_A,\ x\le4t_P,\ 2t_A,2t_P\le1$, with $t_A,t_P$ the two pin-fraction budgets. Exact primal $(2,1/4,1/2)$ and dual $(0,1,0,2)$ give the sufficient value two. The probe replays the dual and the two exponent margins from `peak.verify_table` on $16\le a\le128$.
* The numerical grid has 113 covered and 71 residual accepted fixtures plus 150 prefix checks. Six dense signed directions yield 28 ordered independent and eight dependent pairs with 3,024 interval boxes. The five-pattern bank exhausts 48 masks across rates $1,1/2,1/4$, checking collision probabilities, the heavy-center charge, and nonzero far and light losses. A small private refinement counts the compatible vectors of two guesses on three symbols at each of three vertices.
* [Peel v3](../../../../tools/peel) `lp` at $n=4$ returned 16 inherited, two proactive and four reexpressed leaves. Packed `ternary_full` scan with the [benchmark generator](../../meta/round51_b_mining_past_rl_crust/benchmark_peel.py), `paths(256)` after the [60N instance](../seam_60n_lp_branch_cost_and_collision_closure_rcp/probe_seam60n.py), kept the ten-name stall on all 201 seeds and failed every one of the 768 projected seven- through nine-name candidates. The scan took 1,778 passes. This is a diagnostic family only. The full minimum remains in $[7,10]$.

From the repository root on Core 7,

~~~sh
P=rhofloor/sketches/blueprints/seam_65n_binform_7a_sp_and_unbounded_overlap_rcp/probe_seam65n.py
taskset -c 7 python3 "$P"
taskset -c 7 python3 -O "$P"
taskset -c 7 ./tools/mutate "$P" --seed 65 --limit 12 --check-opt --data-checks
taskset -c 7 ./tools/mutate "$P" --seed 65 --limit 12 --check-opt
~~~

Plain and optimized stdout are byte-identical, 364 bytes, SHA-256 `57193745fe1c7eaafaa82ef517bfc87b2b9bb90a8fe4a4c634488532cb66ba03`. Early runs exposed a canceling fixture, an unbound dense direction, a weak frozen-energy check, a redundant mean guard and a malformed row permutation. These received direct checks or replacement. The final audit targeted **24/24** corruptions at their named first failure in both modes. The separate source sample killed **12/12** of 1,923 candidates in both modes, eleven by exception and one by changed stdout.
