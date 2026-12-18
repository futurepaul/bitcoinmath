# Seam 56N · Forced entrances, several comparisons and reusable matching vertices

Stage 1 on `533c498`. [Standalone probe](probe_seam56n.py). The starting points are [55N, loops 2, 4–6](../seam_55n_large_width_semantic_reuse_and_coupled_matching_rcp/SEAM_REPORT.md), [54N, loops 1 and 4–6](../seam_54n_amortized_two_literal_trials_and_superpoly_matching_rcp/SEAM_REPORT.md) and [53N, loops 4–6](../seam_53n_congruence_closure_replay_and_matching_charge_dag_rcp/SEAM_REPORT.md). All logs are binary.

## Findings

* **One pool works against every large subfamily of columns.** In a short full-start search, there is a public start and a *single* proposing pool with rainbow pins on a large set of columns. On **every** sufficiently large subset one can demand a new matching or a shattered set. The challenger may change the mode between levels, choose a new space of scores to exclude, or erase solved rows before asking for shattering. Each reply preserves a quantitative lower bound on the mass of **every** child. This strengthens the quantifiers of 55N (6)–(8). See (10)–(12) below.
* **Arbitrary store width.** At a bisection ignore both optional choices and points already solved by a short list of maps. Count just traces which force the two branches. For $h=\lfloor q^\beta\rfloor$, a bound of $h$ on this partial shattering dimension at each split gives
  \[
                     L>q^{(a-4-\beta-\epsilon)k} .                    \tag{A}
  \]
  Here $0\le\beta<a-4$ and $0<\epsilon<a-4-\beta$. This works for stored-context DAG Stabbing Planes (SP) with **arbitrarily many signs in a joint leaf certificate**. For polynomial size the loss 4 becomes 3 in the contradiction argument. Even without this dimension hypothesis, short proofs require complete adaptive trees of forced traces. The simpler total-union test retains 55N's exponent with 3 in place of 4.
* **Conditional matching for width $d$** uses the prices on the $\binom d2$ two-sign projections of demands of the *whole store*. A three-cycle prevents using the old equality between price and induced matching on the whole store. An interval decomposition recovers a polynomial bound for every fixed $d$. In the total-union version with no offsets, $V\le q^{\lambda k}$ and $T=\lfloor q^{\gamma k}\rfloor$, the sufficient inequality for forcing the tree is
  \[
                    2\lambda+2\binom d2\gamma+\beta<a-3.             \tag{B}
  \]
  This includes $d=3$ and larger. Low global pair prices, or failure of the game below, now give size bounds beyond storage two. No hypothesis about formal propagation of the leaf bans is needed.
* **A limit to counting branches.** A binary Boolean-semantic width-two construction has just $O(t)$ vertices for 55N's $t=\lfloor q^{1+\beta}\rfloor$, $(T+1)^t$ leaves in its matching tree, and a single fixed bisecting cut shattering $h+1$ rows on every leaf. The same $t$ private slots work throughout. It has full-slice routing with actual affine tests on the pointer–color crossing. There is one open continuation. Substitution of any full proof closes it at additive cost $O(t)$, and a different, elementary input set gives a small closed control. Thus even full-start closure by itself permits the **presence** of the old tree and high entrance VC. The new theorem forces structure where a particular public sweep fails.
* **Sharp finite boundary.** For the saturated two-literal rule of 55N at width three, the minimum in a closed semantic proof is **six live signs**. The new example keeps 26 residual words and 117 lines. More generally the analogous repeated trials through $d-1$ letters at width $d\ge3$ have minimum $d+3$ with the binary import rule specified in loop 6. Fixing the $d$ payload signs suffices for ordinary propagation in the example.

The unrestricted lower bounds for width-two semantic DAG $R(\mathrm{CP})$ and general DAG SP remain open. Nothing here separates complexity classes or establishes a general lifting theorem.

## Loop 1 · Isolating one failed proposal

### Search, stores and the crossing

Let $q$ be a sufficiently large power of two, $k=q+1$, $a\ge16$ a fixed integer, $m=q^a$, $H=1+\log q$. Each of $k$ positions must select at least one of $m$ cells. Each cell must have at least one color from $[q]$. Encode the ORs with prefix gates $d'=v\vee w$ by $\bar v\vee d',\bar w\vee d',v\vee w\vee\bar d'$ and final units. Prohibit two selected cells at different positions with a common indicated color. Choosing one cell and color per position contradicts pigeonhole. On the one-hot crossing write
\[
 X=[M]^k,\qquad Y=[q]^{kM},\qquad U=m^k,\qquad A=akH.
\]
Initially $M=m$. We may retain $M=q^b$ cells per position, $b\le a$, and fix all omitted colors, with selectors restricted accordingly. Take $M$ integral. Use the uniform column law on this product. A row $x$ selects the cells $K_x$. Evaluate prefix gates on their own sides. Only collision clauses can fail, and each oriented affine sign has the form $f(x)>b'(y)$ by separation and adjustment for ties on the finite product. The column function is additive in cell colors. A cut is the exact number of rows satisfying the sign in its fixed decreasing order, with fixed tie breaking.

Use an ordered schedule with at most $V\le U^2$ slots, including terminal slots if needed. At each column allow activation and at most five earlier active children per active nonterminal. The full root is active. Route **every** row of each active ambient intersection to a containing child. All choices are simultaneous across the columns. A terminal has the actual failed-input slice, or an empty slice. On its rows give the specified two cells as a label. A vertex's demands are all arrivals from these full-slice routes, plus the entire root at the start.

For a binary Boolean-semantic inference use the falsity of its conclusion as ambient. Soundness on the cube gives coverage by the premise falsities. The empty conclusion starts full. For stored SP the initial store is empty. A split is complementary on the cube. Each child retains a subset of the old signs and the selected answer. Use truth of the store for its ambient. At a leaf require infeasibility over the reals from the store, inputs and boxes. Elimination by pairing upper and lower bounds and expanding the final false constant gives a nonnegative combination of slacks $I+S<0$, split between inputs and boxes and the actual store. On a true store $I<0$. Widen to the entire latter comparison. Split its sum into halves recursively and follow a negative half to a failed input. Boxes have empty failure here. Collect coefficients first, allowing $O(\operatorname{poly}(q))$ slots per leaf even at unbounded store width. Keep actual inequalities in this argument even for equal Boolean names. Thus $V\le (L+1)\operatorname{poly}(q)$ for $L$ proof vertices. A certificate depending on the path to a shared leaf with no common store justification is outside this model.

### Parameters and the fixed-map estimate

Take integer $h\ge1$ (usually $\lfloor q^\beta\rfloor$), $1\le D\le3A$ integral and set
\[
 \begin{split}
 J&=h A^2 D,\quad B=h A D,\quad z=hA,\quad c=1+1/(8H),\\
 r&=2^{50}a^3 h q^3 H^5 D,\quad R=\lfloor r/(64H)\rfloor,\quad
 p=\lfloor R/(2048q)\rfloor .
 \end{split}                                                        \tag{1}
\]
Require $r<M$. Then $p>2^{20}J$ for large $q$. For total traces take $D=1$. For partial traces take $D$ at least the maximum bisection depth, e.g. $\max(1,\lceil\log(V+1)\rceil)$, or the uniform bound $3A$. Depth counts splits.

A pool $(P,Q)$ has fixed nonempty rows containing the pins $Q$, $|Q|\le q$, and for every nonempty cell set $I$ a uniform row satisfies $I\subseteq K_x\setminus Q$ with probability at most $r^{-|I|}$. A fixed partial map gives subsets of $K_x$ of size at most $q$. Validity at a column means every issued label contains a collision. At coverage at least $1/(64H)$ on the pool,
\[
       \Pr[Q\text{ rainbow and map valid}]\le 2^{-p}.                 \tag{2}
\]

Here is the retry proof to fix the probability used later. Condition on injective colors of the pins. On each labeled row prescribe one injection on its other label cells avoiding colors used by its pinned label cells. A hit refutes validity. A uniform labeled row gives a distribution on prescriptions with mass at most $R^{-j}$ on those containing any $j$ given cell-color pairs, by projection to cells and the coverage bound. Incompatible patterns have mass zero.

At sizes $\ell=q,q/2,\ldots,1$ maintain fragments of size at most $\ell$ with their subprobability masses. Sample each available pair independently at density $\rho=256/R$ in $W$. For each fragment $F$ choose the first support member $G\subseteq F\cup W$ in fixed order and replace $F$ by $T'=G\setminus W\subseteq F$. Discard its mass if $|T'|>\ell/2$. Spread persists without renormalizing. With the accumulated accepted samples each survivor contains a prescription. To bound discarded mass encode $Z=W\cup T'$. The first support member in $Z$ is still $G$. There are at most $2^\ell$ choices of $T'\subseteq G$, then $W=Z\setminus T'$. Its probability is at most $\rho^{-|T'|}$ times that of $Z$. The mass of possible $F$ is at most $R^{-|T'|}$. Thus expected loss is at most $2^\ell(\rho R)^{-\ell/2}=8^{-\ell}$.

Accept loss at most $2^{-\ell-1}$, otherwise retry with unchanged fragments. Markov bounds failure by $2^{-\ell}$. Preallocate $\lceil2p/\ell\rceil$ fresh samples per size. Exhaustion probability is at most $H2^{-2p}\le2^{-p}$. Accepted losses sum to at most $1/2$ so a surviving empty fragment witnesses a hit. The union of **all** preallocated samples is product at density at most $(4p+H)256/R\le1/q$. Raise it to $1/q$ and replace each cell by one uniform color. Conditional on other cells the hit probability stays constant or increases from $1-(1-1/q)^j$ to $j/q$. This proves (2). We use fresh union bounds on fixed menus of tests. For each menu of log size $\le 65536J$ the exceptional mass is at most $2^{-p/2}$.

### Partition and sweep

In rows with common pins $Q_0$ and at weight $u\ge1$ seek pools with
\[
             Q\supseteq Q_0,\qquad |P|>u r^{k-|Q|}.                   \tag{3}
\]
While a set $S$ has more than $u r^{k-|Q_0|}$ rows maximize $r^{|I|}|S_I|$ over extensions on free positions, taking the whole slice containing $I$. The empty extension beats full pinning. Comparing with further extensions proves spread and (3). Remove that slice and continue. Fix all ties. Each resulting pool can be named by its new pins given the incoming set and weight, since its entire slice was removed.

For a fixed list delete previous marks. At each available row $x$ propose pins $Q\subseteq K_x$ if **any** pool in the available prefix through $x$ satisfies (3) with these pins. Fix choices before seeing the column. Mark unsuccessful rows only after the list. More than $u r^{k-|Q_0|}$ failures would give a maximizing slice of the failures whose last row qualified. The proposing pool need not contain $x$. When a prefix is used and its proposals have colliding pins, these proposals give a valid map covering that prefix outside marks. Process even unused lists when setting marks. Combine maps by taking the first available label. On any active proposing pool earlier marks are absent. For unit-weight lists covered by up to five earlier maps the resulting union covers the pool and (2) forces the new pins to collide, off the counted exceptions.

### The public sweep and a fixed set of columns

Designate public nonterminals including the root. At an active public vertex use at most $C_0$ fixed orders whose maximal prefixes inside the ambient cover all its global demands. They may cover more. Use empty prefixes on inactivity. Suppose each vertex has at most $2^{4A^2}$ possible joint prefix vectors and the root uses one full list. We shall use either only the root or width $\le A$ for public vertices. Give each public list weight
\[
        W=4c^{3A+2}(V+1)C_1,\qquad C_1\ge1.
\]
Write $N_0$ for the actual number of public lists. Assume
\[
                         N_0 W\le (M/r)^k/4.                         \tag{4}
\]
Use common marks on $X$. At most $M^k/4$ rows are marked. The map of the root's full list is fixed and has coverage at least $3/4$. By (2) with empty pins it is invalid except on mass $\le 2^{-p}$. Thus on almost every column some active public proposal has rainbow pins. Take the first such proposal in sweep order. There are at most $U^2$ proposals by (4). Fix **one** proposal, at a public start $v$, and its pool $(P,Q)$ for which the columns $C_*$ selecting it have mass at least $1/(2U^2)$.

On all these columns the same pool satisfies (3) at weight $W$, is inside the active ambient of $v$, and has rainbow pins. All earlier public vertices have valid maps covering their demands on $P$. Indeed all previous marks are absent there and every earlier active proposal was valid. This last statement uses the **first** failed proposal, including list order within a vertex. We use only strictly earlier vertices as exits.

From $v$ follow the chosen edges up to the next public vertices or terminals, retaining the private slots visited and $v$ itself. Pad absent slots by inactive empties in a fixed order. Call this the interval. Demands inside it use the entire ambient routes of its visited parents. A point routed to a public exit is a global demand, including points never reaching that parent along a root path. On $P$ all these exits are safe. We will contradict cheap descriptions on any sufficiently large subset of $C_*$. We never have to enumerate the subsets of $C_*$ in (2).

In particular an entirely public continuation cannot account for this failure. If on a column the chosen start uses only public children or terminals, up to five earlier maps already cover the pool. Their joint choices cost at most $32A^2$ bits, so such columns within $C_*$ have mass at most $2^{-p/2}$ by (2). This applies to every vertex of a public subgraph closed under children. For the public classification in loop 4 it applies to all one-comparison continuations of the clean-block example, even if there are many different entrances to them. It does not assert that a union of exits has one short description.
## Loop 2 · Shattering after removing solved points and optional choices

Bisect the interval in premises-first order into consecutive earlier and later halves down to singletons. For each part $I$ let $E_I$ be the union of active ambients of entrances, meaning its start if present and **all** its vertices with an incoming chosen edge from outside $I$ in the interval. Consider a row of the fixed pool $P$. It is admissible for $I$ if it belongs to $E_I$ and no full-slice route at that row from a vertex of $I$ goes to a vertex of the interval outside $I$. Public and terminal exits are exempt. This is a pointwise property at a column. It holds throughout $P$ at the top.

At $I=J_0\cup K$, $J_0$ earlier, an admissible point can go left if it belongs to $E_{J_0}$. It can go right if it belongs to $E_K$ and there is no route there from $K$ to $J_0$ at that point. At least one choice works. An inherited entrance stays an entrance in its child, and any such crossing route enters $J_0$. No edge goes from $J_0$ to $K$. The chosen child is admissible. At an admissible singleton the corresponding route has to be a public or terminal exit.

Allow an advance menu of at most $U^8$ fixed partial maps on $P$ in addition to the empty map. Independently at each split and column, erase points covered by up to $z$ of these maps **valid there**. This includes arbitrary choices among original collision maps. A larger menu of previously computed public maps can also be allowed at the count indicated below. Erasure terminates those rows with their labels. Define a partial bit on $P$ for that split by
\[
  1\ \text{if only left works},\qquad
  0\ \text{if only right works},\qquad *\ \text{otherwise}.            \tag{5}
\]
Put stars also on erased or inadmissible points. A set of rows is shattered if **every** binary pattern is realized with no stars on it. The erasures may be chosen to make this as hard as possible. The total version simply uses the bit of $E_{J_0}$ on all of $P$, with no erasures. It always gives a valid decision on admissible points. One can also fix any total valid decisions in advance.

### Completing partial columns without revealing the column

Suppose the dimension in (5) on a column family is at most $h$. For a nonempty subfamily $F$ let $\Phi(F)$ be the number of shattered subsets, counting the empty set, with $\Phi(\varnothing)=0$. Initially $\Phi\le (U+1)^h$. At row $x$ form the two subfamilies $F_i$ forcing bit $i$. Then
\[
                         \Phi(F_0)+\Phi(F_1)\le\Phi(F).
\]
A set shattered on either side is shattered in $F$ and misses $x$. A set shattered on both contributes a second set with $x$ adjoined. Predict at each row the larger-potential side with fixed ties. For the target column, if any forced bit differs, record one such row and restrict to the opposite side there. Potential at least halves each time, remaining positive. At termination use the **last entire prediction**. It agrees with every forced bit of the target. Star entries never have to be guessed or carried along a prediction path. This gives at most $2^{4hA^2}$ possible total decisions per split, encoding at most $2hA$ rows plus padding. In the total case the ordinary projection recurrence for shattered sets gives at most $(U+1)^h$ decisions. Indeed projecting away one row counts a union and an intersection of the two projections, the latter of dimension at most $h-1$.

### Why the pool cannot have small dimension everywhere

Fix any $C\subseteq C_*$ of mass at least $2^{-p/4}$, measured on the original product in use. Suppose every split has dimension at most $h$ there. Fix menus and decisions as above on $C$. Give each singleton weight one and each internal part $c$ times the sum of the two child weights. The top weight is at most $c^{3A}(V+1)<W$.

We claim every qualifying pool (3) in the following recursion with admissible rows has colliding pins outside one exception. At a singleton its at most five exit maps cover it. At a split first use the valid erasure maps, then the specified total decision on the remaining rows. Partition each part into pools by whole-slice removal at its child's weight. Give each removed slice its new pins as labels. The pins collide by the claim for the child. Together with the erased rows this covers more than $1-1/c>1/(64H)$ of the entering pool. This map is fixed from the history through **this** split. In particular its choice does not depend on which pins actually collide. Equation (2) proves the claim by induction. At the top the pins are rainbow, impossible on all of $C$.

Here are the menu counts. At most $3A$ steps cost at most $4hA^2$ bits each for partial decisions, with at most $D$ such steps, or $2hA$ per total decision. For partial decisions allow $10zA$ additional bits per step for the chosen erasures. A path, all new pin sets, the node indices and up to five final exit maps cost at most $128A^2$ more. Each pin set has at most $(m+1)^k$ possibilities. Each public exit is specified by its slot and joint prefix vector, since the marks and proposals are fixed. The same estimates fit $65536J$ bits even if erasing up to $h$ further public maps per partial step at $6A^2$ bits each. Count every map tested including intermediate splits. The bound also covers the terminal-only case. All these fixed tests together leave exceptional mass at most $2^{-p/2}$, less than the required mass of $C$. The menus can be constructed using $C$, the routes and the erasures. Once constructed they are fixed maps on the original product for (2).

Thus **some split must shatter $h+1$ rows of this very pool** on each such $C$, even with the indicated erasures. The same result holds with no public protection except the root. In that case (4) with $C_1=1$ holds for $V\le q^{(b-3-\beta-\delta-\epsilon)k}$ at $h=\lfloor q^\beta\rfloor$, $D\le q^{\delta+o(1)}$, with fixed positive slack. Indeed $c^{3A+2}=2^{O_a(k)}$ and $\log_q r\le3+\beta+\delta+o(1)$. For a test given on the entire crossing, restriction to $P$ and $C$ cannot increase its dimension. This proves (A) at $b=a,\delta=1$, absorbing polynomial simulation overhead with half the slack. At polynomial $V$ we can take $\delta=0$ even for partial traces. At arbitrary $V$ use $\delta=0$ for total traces. With just the root public the forced test involves no prior public maps. Store width is unrestricted throughout this loop.

**An attack on the raw union.** A row lying in a nonentrance of the early half need not be available at an entrance. Likewise a point in both entrance unions can still have a mandatory route from the later half to the earlier half. Replacing (5) by membership in every vertex, or declaring every overlap optional, can change the test. Conversely a complicated union used entirely on points with both choices available needs only one constant decision if the remaining points all force the same side. This is one reason a large VC dimension for one specified union does not certify a failure of the partial test.

## Loop 3 · A price bound for stores of more than two signs

Write $2\le d\le A$ for a cap on simultaneous signs per slot in this loop. The following combinatorial lemma needs no upper cap. Pad small stores with constants. For a collection $F$ of demands $(x,y)$ inside a $d$-fold intersection let $\mu_{ij}$ be the largest size of a subset with both crosses of every two points failing the **projection to signs $i,j$**. This projection keeps the same demands. A failure of an additional sign does not count for $\mu_{ij}$. Put $e=\binom d2$ and $K=\lfloor\log U\rfloor+1$.

**Order lemma.** Suppose $s_{ij}\ge1$ orders per projection suffice to cover $F$ by prefixes inside the respective projections. Then the entire intersection admits a cover of the demands by at most
\[
                       K^{d-2}\prod_{i<j}s_{ij}                     \tag{6}
\]
orders with maximal prefixes inside that intersection. We may always use $s_{ij}=\max(1,\mu_{ij})$.

For two signs orient a conflict by $f_i(x)\le b_i(y')$, $f_j(x')\le b_j(y)$ with success $f>b$ at each demand. Mutual failure must use opposite coordinates. This orientation is transitive by strict success at the middle pair. Color by longest chain ending at a point. Each color has no mutual failure. For such a color require that a demanded row precede every failing row at its column. A cycle would lift to a cycle on demands, with arcs from a source to a row failing at the source column. In a shortest cycle there is no two-cycle. Consecutive arcs cannot use the same coordinate, by shortcutting through the middle success. With two coordinates they must alternate. Comparing thresholds at the sources of arcs $0\to1$ and $2\to3$ in the same coordinate gives $0\to3$ or $2\to1$. This contradicts minimality. Topologically sorting rows works. A single order cannot cover two mutual failures. This proves the two-sign identity including partial demands.

For general $d$, color each demand by a tuple of serving orders, one per projection. In any one color there is no mutual failure on the full store. Indeed two failed crosses need different witnessing coordinates and would already conflict in that projection. It remains to handle a family without mutual failures. In coordinate $i$ treat each demand as the interval $(b_i(y),f_i(x)]$. Split at a median $m'$ of the **distinct upper endpoints** in that coordinate. Put in the low class $f_i(x)<m'$, the high class $b_i(y)\ge m'$, and the central class all intervals containing $m'$. High and low each use at most half as many distinct endpoints. Every low row fails at every high column, so no high row can fail at a low column. Concatenate high before low, reusing the same order indices and padding with empty sequences. Recurse on the central class with this coordinate removed and **separate** indices. No arc within the central class uses that coordinate. Stop at two coordinates by the preceding acyclicity proof. Each dimension costs at most $K$ indices since there are at most $U$ upper endpoints and at most $K$ median levels. This orders demand occurrences within each resulting list respecting all arcs there. Keep the first occurrence of each row and append missing rows. A failing row occurring anywhere in that list had to occur entirely after each demand whose column it fails. This proves (6) even with repeated rows and ties.

**Three signs really differ.** On rows and columns modulo three, demand $(i,i)$ and fail precisely row $i+1$ at column $i$. For each row $j$ take a test with row score $[x\ne j]$ and threshold zero when $j=i+1$, otherwise $-1$. These are affine on one-hot wires. Mutual price is one but a single order would require the directed three-cycle. Two orders suffice. In this example the diagonal and cyclic records also have identical one-coordinate marginals with disjoint supports.

For SP the new issue is the number of comparisons in a store. The LP part still uses single comparisons after widening. In particular a three-sign certificate is genuinely possible. Take bans $1\bar2,2\bar3,3\bar1,123,\bar1\bar2\bar3$ on three Boolean signs. For each word with opposite clause $D'$ require $D'\vee v,D'\vee\bar v$ on a private bit. Split the three bits in order until some word holds. With $u$ the opposite literal sum, the two slacks sum to $2u-1$ and twice the corresponding store slacks sum to $-2u$. Every proper subword extends in the LP by setting unfixed bits and private bits to $1/2$, since no word contains another. This small control uses separate inputs.
## Loop 4 · Interleaving games with thick fibers

### Matching even after a new challenge

Take the same public sweep and interval. Let integers $1\le T\le P_*\le T^2$ and set
\[
        C_0=K^{d-2}T^e,\qquad C_1=K^{d-2}P_*^e .                      \tag{7}
\]
Take public the root and, for example, all vertices with every global projection price $\le T$. Use (6) on the public vertices with full demands from all columns. A maximal prefix vector is specified by inactivity or the $d$ ambient cuts, at most $2^{4A^2}$ choices. Keep (4) as hypothesis. In particular $P_*\le U$.

Take **any** $C\subseteq C_*$ of mass at least $2^{-p/4}$. Work modulo constant functions on $C$. Choose any space $S$ of dimension at most $4B$. On each private sign choose a correction $a_i$ to the column score $b_i$, with at most $P_*$ joint values $(a_i,a_j)$ on $C$ for each pair in a store. Write $g_i=b_i-a_i$. This challenge may be made afresh on $C$. A pair in one private slot is eligible if
\[
       g_i,g_j\notin S,\qquad
       g_j-\rho g_i\notin S\quad\text{for all }\rho>0 .                \tag{8}
\]
We claim some eligible pair has projection price $>T$ on $C$ for the interval's **local full-store demands** restricted to $C$.

Suppose otherwise. Every eligible projection has its $T$ orders by the two-sign identity. For ineligible ones write $u$ for evaluations of a basis of $S$, absorbing constants into affine functions. If $g_i$ is in $S$, the truth of sign $i$ on all rows, for each offset, is fixed by affine comparisons in $u$. One order on that subset sorted by the other sign suffices per offset, appending all excluded rows. Treat $g_j$ in $S$ the same way. Otherwise $g_j=\rho g_i+l(u)$ for $\rho>0$ and affine $l$. Sort by decreasing
\[
                \min\{ f_i(x)-a_i,\ (f_j(x)-a_j-l(u))/\rho\}.
\]
A strict cut at $g_i$ works. Cross comparisons between entries at all row pairs determine the order with fixed ties. Use these hyperplanes for every possible joint offset, simultaneously across private vertices. At most $n=2Vd^2P_*U^2$ hyperplanes suffice. In dimension $s$ the number of sign patterns including ties is at most $(1+2n)^s$. A new hyperplane splits each affected relatively open face into at most three, intersections giving distinct faces in one lower dimension. This gives the bound $\sum_{j=0}^s2^j\binom nj$ and hence the stated estimate. Ignore constant comparisons. The log of the number of cells is at most $64BA=64J$ for large $q$.

Within a cell each pair has at most $P_*$ orders. Formula (6) gives at most $C_1$ fixed orders per private slot over that cell. Sweep them locally on $P$ with initial pins $Q$, fresh marks and unit weights, in the fixed order. Finish with one full list on $P$ for $v$. Use maximal prefixes inside each active ambient. Every routed row to a private child survives, because the projection argument covered actual local demands. Every exit uses a safe map on $P$. For an active proposal we therefore have up to five covering maps on its pool, by induction and absence of earlier marks. By (2) its pins collide. The last map covers all but at most
\[
                   (V+1)C_1 r^{k-|Q|}< |P|/4
\]
rows. Equation (2) contradicts rainbow $Q$.

For this application, enumerate the cells, the slot, list and proposal row, and up to five maps. (4) bounds $C_1$ by $U$. Each child map is specified in its cell by slot and exact cuts or inactivity, or as a terminal. The public maps were fixed before the local run. Even charging $4A^2$ bits per cut vector, $32A$ for other indices per object and six separate cell indices gives log count below $65536J$. Thus the exception cannot contain $C$. There is **no** charge for a list of all possible challenges. If a bad one existed on this $C$, that one choice would produce the impossible small menu. This proves the claim.

### Simultaneous extensions

In the matching move a symbol is a private slot, two sign indices, a locally demanded row and the two **exact** cuts on $X$. Its fiber in $C$ comprises all columns carrying that symbol. Two symbols at the chosen projection must have each row fail the other's projected tests. A matching of $T+1$ such symbols has disjoint nonempty fibers. Columns on different branches keep the specified demands for the whole store, even though only two of its cuts are fixed.

In the trace move ask for a split and $h+1$ rows shattered in (5), or in the chosen total version. Use all $2^{h+1}$ patterns as children, with the exact forced pattern fibers. At the node one may choose the erasure menu and its valid uses anew in the partial version. The two versions require their respective $D$ in (1). Movements to a child use **the entire fiber in the current set**. The following lower bounds use absolute product mass $\pi$.

Start at $C_*$. At any node the challenger may request either move consistent with the chosen version, choosing the space and corrections for a matching move. For trace moves alone take $C_1=1$ in loop 1 without any cap on private width. With both moves use (7). Every request can be met with
\[
 \begin{array}{c|c|c}
        \text{move} &\text{cost }j&\pi(\text{each child})/\pi(C)\\ \hline
        \text{matching}&1&\ge 2^{-16A}\\
        \text{trace}&h+1&\ge 2^{-16A(h+1)}
 \end{array}                                                         \tag{9}
\]
through **any** play of total cost at most $B=hAD$. In particular the challenger may choose differently at incomparable nodes.

Indeed there are at most $Vd^2 U(U+1)^2\le2^{10A}$ possible matching symbols. For traces there are at most $(V+1)U^{h+1}2^{h+1}\le 2^{10A(h+1)}$ split, tuple and pattern choices. Remove from the current set the **union** of all fibers below the requested threshold in (9). Less than half the mass is lost, even for intersecting fibers. On a path of the allowed cost the mass before this removal is at least $2^{-1-2A-16J}$, so the remainder has mass above $2^{-p/4}$. Apply the corresponding claim there. For matching use the chosen corrections and restrict $S$ to the remainder. Eligibility on the remainder implies eligibility on the original set. For traces use the same erasures, edges and decisions. Every witness found uses symbols whose **original** fibers met (9). Restore these fibers. This proves the assertion without requiring the pruned cores to be large inside every surviving fiber.

Take first $B-h-1$ matching moves and one last trace move. Carry the span of all previous corrected scores restricted to the current column set, at cost at most two dimensions per step. One may add up to $2B$ arbitrary dimensions each time. With globally fixed corrections, dependence on previous vectors on the whole product would persist on the current set. Thus the tree grows rank by at least one per matching step, even though the current restrictions of older scores might lose rank. A repeated Boolean test or its complement has fixed slice on the fiber, so it cannot take part again in a conflicting projection along that path. Every intermediate column set inherits the final shattering if using the same trace convention and erasures. In particular
\[
            B-h-1>\lfloor q^{1+\beta}\rfloor                         \tag{10}
\]
for large $q$ at the stated $h$. With $D=1$ part of this gain is logarithmic slack in the description budget. The new point is the freedom of challenges on **all** large subfamilies and the lower bound on every fiber. For example, on a fixed such subfamily the pair projections of local price $>T$ cannot all be met on one side by a space of dimension $4B$. Taking one side per projection forces more than $4B$ such projections there. Even an adaptive strategy blocking the sides of previously selected projections in other branches works up to the dimension budget. This argument alone gives no exponential count of distinct vertices.

### Range and sparse changes

For fixed $d$, let $V\le q^{\lambda k}$, $T=\lfloor q^{\gamma k}\rfloor$, $\gamma>0$, and $P_*\le T^\nu$ with $1\le\nu\le2$. At $D\le q^{\delta+o(1)}$ a sufficient condition for (4) is
\[
                  2\lambda+(1+\nu)e\gamma+\beta<b-3-\delta.         \tag{11}
\]
Use $N_0\le V C_0$ and $K^{2(d-2)}=q^{o(k)}$. For just the root public the sufficient inequality is $\lambda+\nu e\gamma+\beta<b-3-\delta$. The $\nu=2$ charge may be necessary in this computation for independently varying offsets with $T$ choices each. Joint range at most $T$ uses $\nu=1$. This proves (B). The actual finite test (4) also permits growing widths. For instance $2\le d=o(\sqrt{k})$ with $T=\lfloor q^{Gk/e}\rfloor$ for fixed $G>0$ gives superpolynomial branching and substitutes $G$ for $e\gamma$ in (11). The log factor is still $q^{o(k)}$. All claims concern the actual slots. Width here counts the stored signs, not the number of inequalities in the original input.

For fixed $d$ and all-column success one may prescribe sparse corrections on the original product before thinning. Suppose the combined support for each pair has size at most $m/q^{b-1+\eta}$, $\eta>0$. Select $M=q^b$ cells per position uniformly without replacement, independently between positions. With $0<\sigma<\gamma$, $j=\lfloor\sigma k\rfloor$, the probability that at least $j$ of a fixed support survive is at most
\[
 \binom{\lfloor m/q^{b-1+\eta}\rfloor}{j}(M/m)^j
              \le (3q^{1-\eta}/j)^j=q^{(-\sigma\eta+o(1))k}.         \tag{12}
\]
Use $j!\ge(j/3)^j$, e.g. by integrating $\log x$. If $\lambda<\sigma\eta$, union bound over all pairs and fix the outside colors. The joint ranges are now at most $q^j\le T$. One can keep the public classification made before thinning because prices decrease on restriction. Use (11) with $\nu=1$. The small-range challenges *after* restriction are adaptive. This thinning argument does not choose the original sparse supports after looking at the retained cells. For example $a=16,b=8,\beta=1,d=2,\gamma=1,\sigma=1/4,\eta=2,\lambda=1/8$ work even for $\delta=1$.

In particular, the large number of leaves does force at least that many columns, and a subpolynomial upper profile on matching depth in the number of private vertices still forces superpolynomially many vertices. The next loop tests a different proposed inference, charging all those leaves to different proof slots without any such profile.
## Loop 5 · A full-start construction with one open continuation

We realize the old matching and shattering requirements with only linearly many private vertices. Here we use $M=m$, $t=\lfloor q^{1+\beta}\rfloor$, $T=\lfloor q^{\gamma k}\rfloor$ and $2\gamma+\beta<a-3$ with $\gamma>0$. Choose an even power of two $n$ in $[t+h+1,2(t+h+1))$. Index tags from 0. The public/private cutoff is $T$ on actual global demands.

### Row and column codes

Fix cells at the first two positions and a common color. Let $F$ count violations of the four requirements that both selectors and both indicated color bits are one. Thus $F=0$ is an actual collision failure. In the other $k-2$ positions use the base-$m$ row rank $R_x$ from zero, affine in selectors, extended to the cube by the same formula.

Put $\ell=\lceil\gamma k\rceil+1$. Divide the cells of the remaining positions as evenly as possible among $(n+1)\ell$ nonempty groups. Make $n+1$ scores $u,v_0,\ldots,v_{n-1}$. Each uses $\ell$ separate groups, summing the zero-based color values in the group at place $j$ with weight $q^j$ for $0\le j<\ell$. Use the corresponding indicator sums on raw inputs. On the crossing every score lies in $[0,G)$ with $G=(km+1)q^\ell$. All choices of values in $[0,T]$ are simultaneously possible by using one cell per digit and setting the others to color value zero. Put
\[
                 W'=nG,\qquad X'=R_x-W'u .
\]
For large $q$, $W'(T+1)<m^{k-2}$, since $2\gamma<a$ with fixed slack. Thus every specified tag and offset in every one of those $T+1$ bands has a row. The scores have disjoint large supports. For instance at $a=16,\beta=\gamma=1$ each digit group has order $q^{14}$ cells.

### Binary inclusions on the cube

Split the full root into $F\ge1$ and $F=0$. The former is the one open continuation. On the latter split at $X'=0$, then at $W'$. All pieces hereafter retain $F=0$. This is affine at no extra sign cost. For a half-open interval $[l,r')$ on $X'$ use
\[
                  X'\ge l+C F,\qquad X'<r'-C F                       \tag{13}
\]
with integer $C$ larger than all absolute differences of $X'$ and endpoints on the finite cube. Use the corresponding single sign for a ray. Hence every such sign by itself requires $F=0$. Send the exterior rays to the specified input failure. The public ray $X'\ge0$ is the start of interest.

Split $[0,W')$ by a balanced tree into the $n$ tags $[iG,(i+1)G)$. Within tag $i$ put $j_i=iG+v_i$. Use the children
\[
    [iG,j_i),\quad [j_i,(i+1)G),\qquad
    [j_i,j_i+1),\quad [j_i+1,(i+1)G)
\]
where the last two cover the second child. Send the three final intervals separately to the collision failure. Every inclusion holds even when the indicators are inconsistent and $j_i$ is out of range. Only cover is needed off the crossing. The complements of the states give lines of width at most two, one unary or binary Boolean-semantic inference per cover. On the crossing route by the actual partition.

There are $2n-1$ tag-tree vertices including its leaves and four further vertices per tag. **All $6n-1$ are private.** Fix every $v_i=1$ and let $u$ range from 0 through $T$. Each interval has an interior integer or included endpoint in the band, with the same relative offset for all $u$. Take the corresponding row with the required two core selectors. Every such point arrives by the unique true route. Both crosses fail for different $u$ since the bands are disjoint. The public ray and other one-sign states have price at most one. Consequently the interval including its public start has exactly $6n$ nonterminal candidates. No internal routing trick uses a public intermediate vertex.

### The matching tree and its left cut

Take $u=0$, the pinned core colors, and let the private digit groups vary. For each $i<t$ use the **same equality vertex** $[j_i,j_i+1)$ at level $i$. For symbol $s=0,\ldots,T$ demand the row of rank $iG+s$ with the stipulated core selectors and use the actual two cuts at $v_i=s$. These depend only on $u,v_i$ and the core color conditions. A row fails at every other symbol. Every column with those choices routes that row to the equality vertex. For unrestricted full symbol fibers one can start on all columns and keep these product subfamilies inside them by induction. No later choice can remove the row or change its earlier cuts. The column vectors for the two sides of an equality, modulo signs and constants on the core restriction, are $W'u+v_i$ and its negative. Modulo earlier such vectors the new direction is nonzero and the pair cannot have a positive ratio. This also proves (8) on the full product for the original global span test. The witnesses remain independent on the product subfamilies before each respective move.

Order all $n$ equality vertices first, then the $n$ lower leaves, then the $n$ upper leaves, and complete the order premises first. Among the $6n$ candidates the first half is precisely those $3n$ leaf vertices. The earlier half of **that** part consists of the equalities and $n/2$ lower leaves. Each is an entrance. At any $h+1$ distinct unused tags fix rows of ranks $iG+1$. On $u=0$ make $v_i$ independently 1 or 0. The selected row goes to the equality in the first case and the upper leaf in the second. It never enters the lower leaf. Therefore this same cut shatters the rows even at every bottom fiber, for **every** intermediate retention between demands and ambients. At this split the two decisions are even forced before erasure. This verifies both halves of the old requirement, not just freedom of the scores. There are at least $(T+1)^t$ distinct column leaves with $t$ distinct chosen vertices.

The support size is substantive. At $a=16,\beta=\gamma=1$ even subtracting additive corrections on $q^7$ cells per side leaves untouched cells at each digit in every group after excluding the union over all $O(t)$ sides. Freeze corrected cells to the zero color value outside the core, and realize all digits on untouched cells. Contrasts at one untouched cell of group $v_i$ witness independence from earlier directions and the negative ratio of the two sides there. Fixed core cells can stay at their stipulated colors. This robustness concerns the full product and this specified sparsity scale. The construction does not claim resistance to the adaptive dimension budget of loop 4, nor the required mass for its failed-proposal pool.

### What closing the continuation costs

In any full semantic proof of the pointer–color formula, use the premises of its final empty line also to cover $F\ge1$. Their falsities cover the entire cube. Keep their earlier proof and use the new root in place of the old conclusion. This gives additive $O(t)$ cost and changes none of the stated private demands, since the inserted graph uses fresh slots and only shares the terminal with the old proof. In particular a small proof, **if one exists**, can be enlarged to a small proof with the displayed obstruction. Existence of a full finite proof alone follows by splitting the Boolean cube into assignments by successive bit tests, storing a conjunction of fixed bit values as a single sum condition and pointing each complete assignment to a failed input.

There is also an unconditional small closed control on **different inputs**. Keep the forbidden conjunction of the four core bits. Require each bit by a unit. Bisect the violated-bit sum on the $F\ge1$ branch to one of these four failed units. The remaining raw wires may be regarded as unused input variables. This gives a closed $O(t)$ example with exactly the same routing in the displayed interval. On either closure the entire core branch can instead go straight to its collision. Erasing that single terminal map removes its traces on the core. Hence the example refutes counting incomparable occurrences as different vertices from the 55N tree data alone, even with Boolean covers and a full start. It does not supply a short refutation of the given formula or an obstruction in a minimal proof.

For comparison the clean-block entries of 55N can themselves be reached from a full start if an open fallback is allowed. Here is the construction. Pin one cell at each of the first $q-1$ positions with respective colors $1,\ldots,q-1$. Partition position $q$ into blocks of $q$ cells. For a block count in $F_i$ violations of all pinned selectors and indicated core colors being one and of every cell of this block having color-$q$ indicator zero and final color OR one. Its entry asks for selector sum in that block minus $qF_i$ at least one. This single sign forces all the stipulated bits. On the pinned crossing it takes exactly the selectors of a clean block. Bisect the selector sum keeping the same penalty until a cell is isolated. With pins and the selected bit retained, descend its true prefix OR. At index $j<q$ a true color bit gives the specified collision with core cell $j$, otherwise add the zero bit. With that bit zero (already so at $j=q$) the previous OR is true or the input for the gate implication fails. At index one take the collision. Conjunctions of prescribed bit values are single signs. This yields fixed binary continuations of total size $O(mq)$.

For entry tests $E_i$ with their original continuations, cover a full start by $E_1,\neg E_1$ and cover each $\neg E_i$ by $E_{i+1},\neg E_{i+1}$. Cover the last negative test by the old final premises. Each such binary cover holds on the entire cube, and rows with any true entry reach one on the first-true route. The entry union on the pinned product still distinguishes arbitrary subsets of the blocks by setting their missing-color indicators independently. This costs the old proof plus the entry continuations and one sign per block. No argument here charges that fallback to the cheap entries.
## Loop 6 · Six live signs are sharp at width three

### Rule and lower bound

Here use separate finite formulas. A word is a conjunction of signed line atoms, a ban excludes that word. Count live sign names before identifying equivalents. From every binary Boolean-semantic inference take the conclusion falsity and one true literal per premise in all possible ways. Use input failures for the axioms. At width $d$ saturate **before propagation** with every impossible or individually input-failing word on the actual names through arity $d+2$. Erase true permanent letters and discard words with a false letter. A formal valuation avoiding all remaining bans would satisfy every proof line inductively, impossible at the empty line.

Use the growing binary theory $B'$ of the bans of size at most two. Include directed substitutions through arity $d+2$ whenever $B'$ with the antecedent is inconsistent or forces all letters of some ban. Close the shorter binary consequences and permanent facts, restarting after changes. Under a trial restrict all words and repeatedly import **all** backbone literals of the remaining binary subfamily until inconsistent or stable. On failure ban the seed, allowing repeated reuse. Try every consistent signed seed through size $d-1$, including singletons. For $d=3$ this is the permanent pair rule of 55N. For larger $d$ a learned longer ban is available as a word. The implication and backbone solvers still use binary theories. A stall means no conflict, new permanent fact or new ban on a seed containing no current ban. Keep all shorter consequences specified above, even when represented implicitly.

At a closed stall some original residual word has length at most $d$. Take the first proof line without a permanently true disjunct or complementary pair. Earlier premises have fixed witnesses or are tautologies needing no witness. Conjoin these at most two actual witnesses with the line falsity before erasure. Soundness or specified input failure gives the ban by saturation. At most $d$ live letters remain.

Suppose at most $d+2$ names are live. Among the current bans including substitutions take one of shortest length $s\le d$. It cannot have length zero or one. Start with its first $s-1$ letters as seed. It contains no ban and the trial forces the opposite last letter. Extend the seed without using that last name, maintaining that it contains no ban, until it has $d-1$ letters or there are no such names left. At each shorter step a failed trial would give a new ban. A satisfiable binary residual permits an extension on any chosen unused name by its value in a binary model. Indeed a ban contained in the enlarged seed would already be empty or unary after the old seed. Thus an extension exists. The last trial still forces the remaining letter's opposite and leaves at most two unassigned names. Repeated import sees every remaining ban and must fail. This proves the lower bound $d+3$. A seed extending a previously excluded seed is never needed in this argument.

### Opposite guards on the same three bits

Use three guard bits and $d$ payload bits. Put $G_0=(1,2,3)$ and $G_1=(-1,-2,-3)$ in signed notation. For a corner $e$ let $Z_e$ be its $d$ true payload letters, $\pi(e)$ its parity and $D_e$ the disjunction of the opposite letters. Use the bans
\[
       \{\bar u:u\in G_i\}\quad (i=0,1),\qquad
       \{u\}\cup Z_e\quad (u\in G_{\pi(e)},\ e\in\{0,1\}^d).          \tag{14}
\]
The triples require a nonconstant guard string. At every payload corner one whole group must be false. The two groups have disjoint **literals** on the same names. This saves three live signs over 55N.

Use switch flags $\bar h_i,\ h_i\vee\bigvee G_i$ with separate switch bits, and a flag $\bar u\vee D_e$ for each guard. Implement each flag $A'\vee B'$ by input clauses $A'\vee v,B'\vee\bar v$ with a private bit. Infer the flag as one literal-sum inequality. At $d=3$ put the first two literals in $A'$ (or the entire shorter clause). For longer clauses split about evenly, recursively splitting any clause of length above four with fresh bits, inferring each internal clause as one inequality. Thus four literals per input suffice. A satisfied flag permits all clauses and intermediate flags of its tree to hold, by choosing each switch toward a satisfied side. Any one bottom input by itself can be met regardless of the base bits by its private literal.

From each switch pair derive its three-sign OR. At each corner combine the first two guard flags, then the third, as single affine signs on the cube. The joint sign on the first $j=2,3$ guards in order is
\[
                 j\sum_{\ell'\in D_e}[\ell']\ \ge\
                            \sum_{i=1}^j[u_i].
\]
It expresses their conjunction exactly. From the full joint and the corresponding OR infer the $d$-sign line $D_e$. Resolve neighboring payload clauses, eliminating one coordinate at a time down to empty. No parity predicate is an atom. The input, internal clause, flag and joint signs are all forced by original extraction alone, by induction from the input units. The OR steps and the steps giving $D_e$ yield (14). The resolving steps give no consistent new words. For $d=3$ there are 28 flags, 56 inputs, 16 joints, two ORs, eight payload lines and seven resolving steps, totaling 117 lines on 36 raw bits and 106 sign names.

### Saturation and the trials

In testing a compatible word we need only its signed live letters and positive paid names. To test failure of a specified input require that input additionally. Strengthen each touched clause tree to its flag, costing at most one condition per named resource. If only the additional input touches a tree, satisfy it separately. Strengthen a guard or partial joint to the full joint of the same corner. This gives an upper bound on new impossibilities using just four switch flags and $2^d$ full joints. An untouched split variable cannot tie two different trees together.

With $g$ guard names pinned and $j$ payload bits free, at most $2+j-g$ resources remain. Unless the pinned guard bits already violate a triple, both ORs together can be met by a nonconstant extension. For $j\ge3$ there are more corners than possible joints. For $j=2$ the only problem could be four joints, which uses the entire budget with no guard pin and no switches. Choose a uniform guard string disabling one group and its corner. For $j=1$ both opposite-parity joints would be needed. They leave at most $1-g$ resources, so at most one guard is pinned and no switch pair is required. A compatible uniform string again permits a corner. For $j=0$ the one relevant joint leaves at most $1-g$ resources. Either the relevant group can be made all false or a pinned guard already violates (14). A lone switch condition can always be met. Thus saturation adds no stronger restriction. The original bans are present, and any redundant supersets cannot strengthen a trial because their subwords shorten at least as far.

Initially the binary theory is empty. Consider a trial through $d-1$ letters not already containing a ban.

* With at least two guard pins there are at least three free payload bits. Only the triples can force a further guard value. Two equal pins force the third opposite. The resulting guard string is consistent, and no payload ban becomes binary.
* With one guard pin there are at least two free payload bits. The other two guard bits have one binary exclusion and no fixed value. At two free payload bits the active guard forbids just one parity, leaving both values of each bit possible. With more bits those bans are invisible to the binary test.
* With no guard pins there is at least one free payload bit. When just one remains, its two values have opposite parity and each permits a uniform string disabling the relevant group. The original triples are still ternary. Both values of every free sign occur among binary models. With two or more free payload bits even the guard bans have length at least three.

Hence no new seed is excluded. Directed substitutions using the empty binary theory add only supersets or inconsistent antecedents. This is a permanent stall. Fixing all $d$ payload letters gives three guard units against the corresponding OR. Thus $d$ static guards suffice for ordinary propagation on (14). They are necessary since even the stronger trials through $d-1$ do not close all branches of any such guard set. In particular at $d=3$ the eight failed payload trials yield all eight payload bans. With those bans, fixing one payload bit leaves all four corners on two bits forbidden, so both singleton trials fail. The general premise-selection shortcut for width two uses the fact that the premise clauses themselves are binary. At larger widths this argument alone cannot justify universal completeness of the $d$-letter binary test. No value of the one-round width-two parameter $n_1$ is inferred here.

## Reproduction and scope of the checks

The five `gauge hunt` lookups were `rcp` (open), `sp` (covered at storage two), `w3_pair`, `local_asm` and `local_adv` (excluded in their old forms). `recall ask "55N entrance union conditional matching tree"` returned the predecessor audit and its line 263. For discovery `tools/peel` gave ordinary static guards 1, 4, 5 for the six-sign system. `tools/margins` gave exact error zero at equal prior on the diagonal versus cyclic records in loop 3. Via `tools/peak.py`, maximizing $\lambda$ under the closed version of (11) at $b=16$, $\gamma,\beta\ge1$ gave 5, 3, $5/2$, 1 respectively at $(d,\nu,\delta)=(2,1,0),(3,1,0),(3,1,1),(3,2,1)$. The dual weights are $(1/2,(1+\nu)e/2,1/2)$ on the main row and the two lower bounds. These are boundary calculations. The forcing theorem uses strict slack.

Run in this directory

~~~sh
taskset -c 7 python3 probe_seam56n.py
taskset -c 7 python3 -O probe_seam56n.py
taskset -c 7 python3 -OO -W error probe_seam56n.py
~~~

All three runs exited zero, with empty stderr and byte-identical stdout of **605 bytes**, SHA-256 `9cc4440c8bb91f3deabff473c116a4f919322ed459794ae54686e79b1337a0d2`.

~~~text
pools 46 sweeps (8, 7, 12, 12) split (0, 1, 4, 4, 4) partial 20853
orders [(0, 512), (1, 6152), (2, 11597), (3, 1332), (4, 90)] affine (572, 50) SP (13, 7, 405)
wedges (13, [((False, False), 20), ((False, True), 9), ((True, False), 5), ((True, True), 22)], [(0, 16), (1, 190), (2, 49)])
graft (2240, 243, 9) digits ((0, 1), (1, 3), (2, 6), (3, 10), (4, 12), (5, 12), (6, 10), (7, 6), (8, 3), (9, 1))
six (117, 106, 126, 45006, 26, [((1, 1), 12), ((2, 1), 54), ((2, 2), 6)]) static (233, 10) chains 8 ledgers 48
trials [(73, 8), (379, 16), (1697, 32)] clean (2048, 16)
distinct rejections 40
PASS seam 56N
~~~

* The pool and sweep regressions use the ternary three-position grid and three weights or orders, respectively. The sweep tuple reports first marks, added marks, private calls and inner labels. The split control checks all admissible choices on five rows in eight vertices, including two rows in nonentrances only in the early half and a separate shortcut. The partial count exhausts the 20,853 families of one to four distinct partial columns on three rows. It checks the potential inequality, the decision codes and their completions.
* The orders histogram counts the lists produced by the rank and interval construction on all $3^9$ three-by-three matrices of failure, optional success and demand. Each coordinate can forbid its own row. A separate three-endpoint instance exercises the direction of concatenation. The cyclic record check includes the wrap-around edge and both marginals. The affine tuple counts strict-cut evaluations and distinct order keys with two offsets and ties. The SP tuple counts nodes, leaves and slack identities on the half-grid, checking all paths, stores, terminal identities and proper subwords of the five bans.
* The asymmetric wedge control has two slots and eight columns. On five rows its first slot uses the inclusive intervals $[0,2]$ three times, then $[1,2],[0,3],[3,4],[4,4],[1,1]$. The first three demands are respectively $\{0,1\},\{1,2\},\{0,1,2\}$. Thus fibers for distinct symbols can overlap properly. The second slot reports parity of the column index. The tuple counts distinct symbols, the four directional cross outcomes and the depth histogram for binary matching on all 255 nonempty column subsets. It checks pruning at three integer thresholds and restores the original fibers.
* The graft tests 2,240 raw core, difference and offset tuples with four tags, including out-of-tag offsets. It separately checks the two sides of the start, the four unit terminals on the control, the three individual interval leaves per tag, and binary covers. On 243 code tuples it checks all arrivals and routes in the 24-slot interval, all 23 private band matchings, two levels of three-way branching and the same two-row trace at each of nine leaves. The digit histogram uses two binary places with three cells each. The probe checks the effect of deleting any two cells on the available values and one-cell contrasts after single deletions in each of three groups. The clean-entry regression checks all 2,048 row/column cases on four two-cell blocks and all sixteen block traces.
* The finite proof reports lines, distinct sign names, extracted words, **actual compressed evaluations**, projected words and signed trial counts by size and pass count. There are $\sum_{i=0}^5 2^i\binom6i\sum_{j=0}^{5-i}\binom{100}j=139268860$ compatible candidates before compression. This number is computed, not enumerated. Replacing 100 by 12 gives 45,006 compressed tests. Every one is evaluated without stopping at the first obstruction. The probe checks both cofactors of each split input, the flag projection, dominance, full base truth tables, distinct names, dependencies, resolution and an empty conclusion. All 72 nonempty singleton and pair seeds are tested with explicit models. Six need a second pass. The static count covers 233 distinct signed seeds through size three including the empty seed, with ten successful sets of guard names. The eight chains vary both signed imports and the seed polarity. The larger-width trials count all seeds through $d-1$ including empty and all payload corners separately at $d=3,4,5$. The general saturation and minimality proofs are analytic.
* The 48 ledgers use three logarithms of $q$, two choices each of $a,b,\beta$ and both depth budgets. They check scale, sample density and mass slack. Separate integer and rational checks cover the four primal and dual boundaries, the two offset exponents and price $T$ versus $T+1$. Each deliberate mutation must raise its own specified exception. Among the 40 are dropping either exact cut, dropping the demand, dropping either failed cross, keeping only the pruned fiber, reversing interval order, omitting the cyclic edge, duplicating signed seeds, shortening the evaluation loop, exchanging two terminal truth sets and changing a strict inequality. These are finite checks of the constructions and proof steps. They are not an exhaustive search of proof DAGs.
