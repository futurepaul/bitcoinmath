# Seam 64N · Private search depth and skipping predictable collision gates

Stage 1, Lane N, base `9c8cef8e2`. [Exact probe](probe_seam64n.py). All logs are binary. These are paper arguments.

* **Stored SP.** One can pay for semantic correctness at the boundary of an entire search routine, including arbitrary off-certificate behavior inside it. The resulting weighted bound (7a) on pointer–color has no pivot-rank or cancellation-depth term. But there is a new obstruction to universal compilation. A constant-width, polynomial-size stored DAG with three private lifted pebbling problems per site forces outer rank at least $n$ and the exact leaf tradeoff (14) under proof-test partitions, even with depth-$n$ affine decision trees between transfers to arbitrary strict descendants. The obstruction comes from the variables missing from the stores throughout an entire branch. It survives the referee's enlargement rule.
* **Width two.** Under a small-proof hypothesis one can force a chain of residual arrivals on the same row even after skipping whole regions picked by adaptive descriptions of the columns. The chain has $s$ charged vertices and costs at most $V^s$ choices regardless of intervening length. One can skip a different region at every step. This gives an exponential bound (21) allowing arbitrary reuse within groups and bounded overlap **between** groups, with a superpolynomial range for growing overlap. Separately, there are closed proofs where even optimal pruning among the available lines must retain the correlated interval chain.
* Neither unrestricted size lower bound follows. The SP obstruction uses other inputs. The forced chain in a fixed vocabulary is distinct from the first-failure chain of (18). No claim about globally shortest proofs follows from that example.

## Loop 1 · Freeze whole groups, then compute the joint moment actually needed

Use [60N, Loops 2–4](../seam_60n_lp_branch_cost_and_collision_closure_rcp/SEAM_REPORT.md). For a large power of two $q$, let $k=q+1$, $m=q^a$ for fixed integer $a\ge16$, $X=[m]^k$, $Y=[q]^{km}$, $K_x$ the selected position-address pairs, $U=m^k$, $H=1+\log q$, $A=akH$. Require at least one selection per position and at least one color per cell, by prefix OR equivalences and final units. Forbid both selectors and both same-color indicators at any two different positions. Evaluate the gates on the one-hot product. Only collision clauses can fail. Each affine test cuts a prefix of a fixed row order by separation of the scores. Write the uniform column as independent fair bits.

A width-two semantic line has a falsity set (ambient) given by two such tests, padding by truth. The two earlier premises must cover **all** its Boolean points. Inputs terminate, and the empty conclusion starts full. $V$ counts nonterminals, including the root. A full-slice arrival may be from any parent point. Fix priorities before routing. For either order of a vertex, mark the cut lengths at sorted sample positions $\lceil j|Y|/T\rceil$, $1\le j\le T$. For each length put the initial segment first, sorted by the other order, then append the rest. Take maximal prefixes in the ambient. Use all $2T$ orders. If row $x$ arrives outside these prefixes then in each order
\[
 I_{vi}(x)=\{y:d_{vi}(x)\le c_{vi}(y),\quad
 [d_{vi}(x),c_{vi}(y)]\text{ contains no mark}\},\qquad
             \Pr(I_{vi}(x))\le T^{-1}.                              \tag{1}
\]
Here ranks are one-based. A mark in that interval would cover the row. The possible sorted sample positions form a segment with no selected position, also in the presence of ties. At every vertex of price $\le T$ augment these prefixes by a full demand cover as in 60N. Price is the maximum set of arrivals with **both** crosses outside the ambient for every pair. The upper bound of $T$ extra orders follows from [56N, Loop 3](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md). Call the union the original public part. All its prefixes are specified by the two cuts.

**The proposed 63X transfer.** Take one necessary event per charged vertex at a fixed row, with indicator $f_i$ and mean $\rho_i$. Write $\widehat f(u)=\mathbb E_z f(z)\chi_u(z)$, $\chi_u(z)=(-1)^{u\cdot z}$. For a set $D$ of whole bit groups let $P_D f=\mathbb E[f\mid Y_D]$. For disjoint groups $G_j$, product weights $\prod_j c_{j,i_j}$ with $|c_{j,i_j}|\le1$, and $L$ the sum of weighted Fourier coefficients choosing one singleton from each group, the [63X, Loop 1](../seam_63x_polyk_split_growing_deg_and_uncapped_formula_ac0p/SEAM_REPORT.md) calculation gives
\[
 \operatorname{Var}(2^l L_{\rm left})=\sum_{\varnothing\ne S\subseteq[l]}D_S,
 \quad D_S\le\mathbb E_{Y_{G_S}}|L_{[l]\setminus S}(f|Y_{G_S})|^2,
 \qquad
 \|P_D f-\mathbb E f\|_2^2=\sum_{0\ne u\subseteq D}|\widehat f(u)|^2 . \tag{2}
\]
Here left independently keeps each index with probability half, $l$ counts groups, $G_S$ is their union, and $D_S$ squares and sums after leaving exactly the tuple on $S$ unsummed. Expand the selectors as one plus independent signs after rescaling. Equal sign monomials give the variance identity. Freeze the **entire** groups on $S$. Orthogonality in the frozen variables gives the inequality since the indicated tuples are distinct characters and their weights contract. Thus if every frozen sum on $j$ groups costs $\le H_j$ and $H_j/H_{j-1}\ge4\sqrt j$, the variance costs at most $H_l^2\sum_{t\ge1}16^{-t}/t!<H_l^2/15$. This verifies the polynomial split, including all coincidences.

For products the relevant diagonal is different. With $J$ all bits used by at least two factors and $D_i$ the support allowed for $f_i$, freezing **all** of $J$ gives
\[
 \mathbb E\prod_i f_i
 =\mathbb E\prod_i P_{J\cap D_i} f_i
 =\sum_{\bigoplus_i u_i=0}\prod_i\widehat f_i(u_i)
 \ \le\ \prod_i\rho_i^{1/d}\quad
       (\max_z|\{i:z\in D_i\}|\le d).                              \tag{3}
\]
The first equality uses independent remaining bits, the second Walsh orthogonality on the full product. For the inequality integrate one independent coordinate at a time. Apply Hölder with exponent $d$ to the factors using it, inserting ones up to $d$. The new factors are their conditional $d$-norms. Repeating gives the product of full $d$-norms. This works on whole independent cells as well. It allows large shared groups and gives a direct joint bound with no interpolation loss. Alternatively for an ordered tuple let $J_i=D_i\cap\bigcup_{j<i}D_j$. If $p_i$ is the first $i$ joint mass, conditioning on the earlier bits and applying Cauchy–Schwarz gives
\[
 p_i\le\rho_i p_{i-1}+
 \sqrt{p_{i-1}(1-p_{i-1})\sum_{0\ne u\subseteq J_i}|\widehat f_i(u)|^2}.       \tag{4}
\]
The centering of the earlier product matters. Both tests apply **before** any conditioning used to select a path.

**Attack.** A shared $b$-bit zero test has $\rho=2^{-b}$ and every subfrequency coefficient $\rho$. It is exactly an average of degree-one binary phases. The product of $l$ copies has $2^{b(l-1)}$ zero-XOR tuples and mass $\rho$, even though the polynomial split applies to each phase. At $b>1$ the indicator itself need not have low binary degree. Even pairwise independence fails to settle the product, as zero tests on $u,v,u\oplus v$ show (a Fourier control only). The split controls selected singleton sums, not these zero-XOR multiplicities. No degree conclusion for general affine cuts is being used. Loop 5 will remove arbitrary stretches of repeated codes *before* applying (3).

## Loop 2 · Pay once for a semantic search boundary

Use the fixed-map lemma of [56N, Loop 1](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) with [58N (1)–(2)](../seam_58n_global_closure_past_branch_count_and_width3_replay_rcp/SEAM_REPORT.md). Take
\[
 B=\lceil A^2\rceil,\quad r=2^{30}qH(A+B),\quad p=8192(A+B),
 \qquad c=1+1/(8H).                                                 \tag{5}
\]
A pool $(P,Q)$ consists of a nonempty set $P$ of rows containing all pins $Q$, $|Q|\le q$, and each nonempty free extension $J$ occurs with frequency at most $r^{-|J|}$. A fixed partial map on at least $1/(64H)$ of this pool labeling rows by subsets of $K_x$ of size at most $q$ has probability $\le2^{-p}$ of all labels colliding and $Q$ rainbow. We always count menus of fixed maps on the original product.

Here are the two operations used with that lemma. At weight $w\ge1$ require $|P|>w r^{k-|Q|}$. In a set with old pins $Q_0$, while its remainder $F$ exceeds $w r^{k-|Q_0|}$, remove the whole fiber maximizing $r^{|J|}|F_J|$ over free extensions including empty, giving it pins $Q_0\cup J$. Comparison to empty excludes full pinning and gives the weight, comparison to extensions gives spread. Use fixed ties. In an ordered list remove earlier marks, then at each available row propose any qualifying pins inside the row extending the old pins with a witnessing pool in the available prefix through the row. Mark failures after finishing the list. There are at most $w r^{k-|Q_0|}$ new marks, by taking a maximizing slice of failures and its last row. On a used prefix all its proposals have witnessing pools inside it. The proposing row need not belong to its witnessing pool. Fix all choices before using any cut lengths.

**Calculus.** A stored SP vertex splits on integral $t,-1-t$, retaining subsets of previous real slacks and the answer. A leaf has a genuine ambient affine identity
\[
 E+I=-\delta,\qquad E=\sum_{\rm store}p_j S_j,\quad
 I=\sum_{\rm input,box}a_j s_j,\qquad p_j,a_j\ge0,\quad\delta>0.      \tag{6}
\]
No restriction equations enter the identity. Store coordinates retain their occurrence identities. At a shared boundary require a single fixed routine, or pay separate slots for its versions. Its scalar is a nonnegative combination of the actual retained occurrences. It promises a failed input on the **entire** nonnegative slice in the current domain. At an empty root the scalar is zero. A routine may make arbitrary affine comparisons and then return an actual failed input or transfer to an earlier boundary on its promised slice. Require this for every starting point of its promise. Internal subcalls outside their promises must be opened and charged inside the routine up to a genuine transfer or output. The proof of this semantic obligation can be exhaustive. There is no efficiency promise.

Certified descent follows nonnegative original leaf scalars. A pointwise comparison $E'\le\alpha E$, $\alpha>0$, suffices for inheritance. Semantic reuse can instead verify the fixed routine directly on $E'\ge0$. At a syntactic zero bypass read the **new** answer coordinate. Normalize only by a strictly positive new coordinate. An arbitrary local routine need not perform any cancellation. In particular negative-summand bisection on (6) always works for $E\ge0$, since $I<0$ there. To use the same comparisons elsewhere check the returned slack itself. Simply labeling the intermediate sign comparisons with enlarged domains would be unsound.

**Boundary theorem.** Let $S$ be the number of scalar boundaries, and let each opened routine have comparison depth at most $D$ before a transfer or output. DAG sharing and the number of successive transfers have no depth restriction. On the full crossing,
\[
                       2 S(2c)^D\ \ge\ (m/r)^k .                    \tag{7}
\]
In particular for $D=o(k\log q)$ the cost is $S\ge q^{(a-3-o(1))k}$. No constraint on the rank of the comparisons, the enclosing stores or the number of cancellations appears. This applies to a semantic compilation, with its actual cost. A short proof by itself does not supply one.

Suppose (7) fails. Then $D<A$ since $2^A>U$. Sweep the $S$ scalar orders earlier first at weight $(2c)^D$. The full root issues a fixed map on over half the rows, so there is a first active rainbow proposal except on mass $2^{-p}$. On its pool all earlier active scalar maps cover their prefixes and give colliding labels. Follow the opened routine for this one proposal. At depth $j$ keep a pool beating weight $(2c)^{D-j}$. Partition by the next comparison and take whole slices on both sides with the next weight. Their labels cover $>1-1/c$ of the pool. The fixed-map lemma gives a rainbow continuation except on its charged exception. At a return the earlier scalar map or the actual failed pair covers this pool, again impossible. Short branches can be padded. For a fixed first slot and proposing row, each step specifies a cut among $U+1$, a side and new pins among $(m+1)^k$, which recover the whole slice. A last transfer needs at most one more cut. Outputs are fixed at tree leaves. Since $S<U$, the maps including all lengths number $<2^{16(D+1)A}$ for large $q$. This uses only one routine at a time. The union of the exceptions is smaller than one. This argument addresses the extra cost of opening the semantic call, which a bound counting the old LP scalar slots alone would miss.

**Uncapped cost, including restarts.** A stronger version prices an arbitrary finite binary tree of external affine decisions. At outer leaf $\ell$ of depth $d_\ell$, unfold just the local comparisons of its $j$th boundary, stopping at genuine transfers and outputs. Write $b$ for a leaf of this local tree and $d_{\ell jb}$ for its depth. Give each outer leaf its own compilation with at least the full root on its domain. Then
\[
       \boxed{\displaystyle
        \sum_{\ell} c^{d_\ell+1}\sum_j\sum_b c^{d_{\ell jb}}
                          \ \ge\ (m/r)^k .}                         \tag{7a}
\]
There is no depth or rank hypothesis. A long chain of transfers incurs only a sum over boundaries. For a local tree of maximum depth $D$ the inner sum is at most $(2c)^D$, and a long, unbalanced decision list with $D+1$ outcomes costs at most $(D+1)c^D$.

Give local outcomes weight one and each binary parent $c$ times the sum of its children's weights. This gives local roots weights $w_{\ell j}=\sum_b c^{d_{\ell jb}}$. Use $c\sum_j w_{\ell j}$ at the outer leaf and the same binary recurrence above it. If (7a) fails, every outer and local depth is $<16HA$ since $\log c\ge1/(16H)$. Descend as in [59N, Loop 4](../seam_59n_superpoly_fresh_slots_and_uncapped_arb_width_sp/SEAM_REPORT.md), retaining a product of a pool beating the current weight and columns with rainbow pins. Round the next comparison cut on the pool of size $u$ down to a multiple of $\max(1,\lfloor u/(16H)\rfloor)$. Keep the most frequent bin of lengths, among at most $32H+1$ possibilities. Omit the uncertain ranks strictly above the bottom of that bin through its largest cut. At most $u/(16H)$ rows are omitted. The two fixed row classes now work throughout the retained columns. Take whole maximizing slices at the respective child weights and issue their pins. Coverage exceeds $1-1/(16H)-1/c>1/(64H)$. The fixed-map lemma loses absolute mass at most $2^{-p}$. Assign each remaining column one witnessing slice. One can keep relative mass at least $2^{-l}$ among the survivors for some slice of code length $l$, by coding the side, a continuation bit and $\lceil\log(km)\rceil$ bits per new pin and an end bit. This follows from the prefix-code inequality and uniqueness within each class. Use this code-based choice, which need not maximize raw frequency.

The log loss, including a factor two for each fixed-map exception, is bounded through every step by
\[
       16HA(\log(32H+1)+3)+k(1+\lceil\log(km)\rceil)=o(B).           \tag{7b}
\]
Pins added on the chosen descent are disjoint. Thus the presumed exception loss of at most half is valid inductively, including after each bin selection. At the reached leaf sweep on this **one fixed product**, extending incoming pins, using weight $w_{\ell j}$ separately at each boundary. The root covers more than $1-1/c$ after marks. Outside one exception of mass $2^{-p}$ pick the first active rainbow proposal. Fix its slot and proposing row by taking a most frequent choice, at cost at most $1+2A$ bits including the exception, since there are fewer than $U$ slots. On the retained columns its fixed witness pool beats the weight of that slot's local tree. All earlier active maps are valid throughout their prefixes on this pool.

Now run exactly the product descent of (7b) **once more**, on this one local tree, paying another $o(B)$. At its reached outcome every pair in the final product gives the same failed input or the same earlier transfer. For a transfer fix the earlier cut at cost $\le\log(U+1)$, so the earlier valid map is fixed on the final pool. In either case the entire pool gets a fixed collision labeling while its pins are rainbow throughout column mass at least $2^{-o(B)-4A}$, contradicting (5). This proves (7a). In particular polynomially many total unfolded local outcomes over the outer leaves and all depths $o(k\log^2 q)$ are impossible together. The inequality gives a tradeoff and supplies no upper bound on the optimal compiler's cost.

**Check on 63N.** Use the Stage 2 referee's repair on [63N (5)](../seam_63n_reexpression_past_lp2n_and_collision_paths_rcp/SEAM_REPORT.md). Put $A_0=1-2t-s+2g$, $A_1=2t-1+s+2g$, $P_j=s+2|u-j|+g$, $Q_j=-s+2|v-j|+g$, using affine literals for the two absolute values. With $d_j=-|u-j|$,
\[
 E_j=6(-1-s)+16d_j-106g,\qquad
 I_j=24A_0+24A_1+8P_j+Q_0+Q_1,\qquad E_j+I_j=-4.                 \tag{8}
\]
Select zero if $E_0\ge0$, else one. Test $24A_0+8P_j<0$, then the first negative in that half, defaulting to its last term. In the other half test $A_1,Q_0$ then default to $Q_1$. At $g=0,s=-1$ the selected $P_j=-1$, and at $s=0,1$ the first test takes the first half exactly for $t=1$. There $A_0<0$. At $t=0$ in the latter two cases $A_1<0$ or a $Q$ fails. Thus $-g$ works with zero failed-sign weight, including $s=0$ where the old parent is $-12/16$. The old address merges give a single outer leaf and rank zero. These internal tests must be counted in the routine in (7).

## Loop 3 · A private search that resists even arbitrary affine comparisons

Here and in Loop 4 use separate clause inputs. We need a depth gap, including off-slice semantic searches with no restriction on the coefficients or tests at all. The following lifting argument is included to state exactly the version used.

Use a triangular pyramid of height $h$, with sink $(0,0)$, vertices $(i,j)$, $0\le j\le i\le h$, and predecessors $(i+1,j),(i+1,j+1)$ below the source level $h$. Require true sources, both predecessors true imply the vertex true, and a false sink. An assignment with zeros on a downward path from sink to source and ones elsewhere fails just that source unit. Against queries to vertices keep all such paths avoiding the positive answers. Answer one whenever some path avoids the query, otherwise zero. Every remaining path includes all the zero answers. With $t$ positive answers and nonempty survival at least $h+1-t$ source endpoints remain. From a reachable set of $u>0$ vertices at a level there are at least $u+1$ distinct next neighbors before deleting positive answers there. Thus fewer than $h$ queries cannot identify a common failed clause.

Write $N=(h+1)(h+2)/2$, $M=h^{16}$ and $r_0=h^8$. Give each vertex $M$ selector bits and $M$ table bits, with at least one selector required. Use prefix gates $p_0=0,p_j=p_{j-1}\vee x_j,p_M=1$ at each vertex. Replace every base clause by all choices of one index per involved vertex, guarding the corresponding table literals by the negated selectors. The formula is unsatisfiable by selecting one indicated cell at every vertex. Restrict to one-hot rows with gates evaluated and arbitrary independent table bits. Only lifted base clauses can fail.

**Depth lemma.** For sufficiently large $h$, any affine comparison tree returning a failed input on these points has depth greater than
\[
                          D_0=\lfloor h\log(M/r_0)/4\rfloor .         \tag{9}
\]
Integer thresholds, real thresholds, both tie conventions and arbitrary constant parameters are permitted.

Start with the full product and empty pins. Keep a row pool $P$ with $r_0$-spread off its pins, one pin per queried base vertex, and columns $C$ giving the adversary's answers at these pins. At a comparison take a rectangle with at least half the rows and half the columns going the same way. Indeed a cut at or above the ceiling half serves the initial segment, smaller cuts serve the remaining suffix of length at least half. Use the more frequent class. Within the retained rows remove whole maximizing fibers as in Loop 2 while more than $|P|/4$ rows remain, using $r_0$ in the maximization. At least $|P|/4$ rows are issued. Each removed fiber has size greater than $|P| r_0^{-|J|}/4$. Prescribe the bits of its new pins $J$ by extending the base strategy in a fixed order. After $i$ choices with $t$ accumulated pins,
\[
        M^{N-t}\ge |P_i|\ge M^N 4^{-i}r_0^{-t},\qquad
                t\le 2i/\log(M/r_0)\le h/2 .                       \tag{10}
\]
This also bounds every candidate for the next permitted step. In particular one never has to prescribe a full row.

**Why a compatible fiber remains.** The uniform issued row gives a distribution of prescriptions with mass at most $4r_0^{-j}\le(r_0/4)^{-j}$ on those containing any fixed $j\ge1$ cell-bit pairs. The empty prescription gives an immediate hit. The fragment argument in [56N, Loop 1](../seam_56n_multibranch_matching_trees_and_closed_entrance_vc_rcp/SEAM_REPORT.md) only needs this spread, independent uniform cell values and bounded prescription lengths. Explicitly, round $N$ up to a power of two and halve the size bound $\ell$ down through one. Put $R=r_0/4$, $\rho=256/R$, $p_0=h^4$. For each size sample independent cell-bit pairs $W$ with density $\rho$. For each surviving fragment $F$ choose the first supported $G\subseteq F\cup W$ and replace it by $G\setminus W\subseteq F$. Surviving fragments together with accepted samples contain an original prescription. Discard masses of replacements of length $>\ell/2$.

The expected discarded mass is at most $2^\ell(\rho R)^{-\ell/2}=8^{-\ell}$. Encode $Z=W\cup(G\setminus W)$. The first supported set in $Z$ is still $G$. Specify the difference as a subset of it and recover $W$. For a difference of size $j$ the sample law costs at most $\rho^{-j}$ relative to $Z$, and the fragment mass at most $R^{-j}$ by inherited spread without renormalizing. Retry from unchanged fragments on loss $>2^{-\ell-1}$. Each trial fails with probability at most $2^{-\ell}$ by Markov. With $\lceil2p_0/\ell\rceil$ preallocated trials per size, exhaustion over all sizes costs at most $2^{-p_0}$ for large $h$. Accepted losses total at most half. The union of **all** samples has independent pair density $\le(4p_0+O(\log N))\rho<1/2$. Increase to half, then replace each cell by one fair bit. Conditional on the other cells, a hit is either settled or needs at least one of $j$ particular values there, and $j/2\ge1-2^{-j}$. Thus uniform columns miss all prescriptions with probability $\le2^{-p_0}$.

At each step some fiber retains absolute column mass at least $|C|/(4M^N|Y_0|)$ where $Y_0$ is the full table cube. Indeed the half retained before hitting loses at most $2^{-p_0}$ and there are at most $M^N$ disjoint fibers. This applies inductively since $D_0(2+N\log M)=o(p_0)$. At a tree output the selected clause would have all its indicated cells in every row of the final pool. Every such cell is pinned by spread. Its bits are prescribed by the strategy, which admits two paths ending at different sources. No such base clause can fail throughout. This proves (9).

**Size control.** There is a small stored DAG using only variable queries. To locate a selector, check the two units and scan the prefixes backwards to the first previous zero. Test the corresponding selector. A zero there violates the defining gate clause. A one supplies a selected address. Start at the sink, stopping on a true selected bit, and otherwise maintain a vertex, its selector and a zero table bit. For an internal vertex find one predecessor's selector and bit, then the other's if the first was one. A zero moves to the corresponding stored zero state, forgetting previous choices. Two ones give the lifted implication failure. A source gives its lifted unit failure. This uses only constantly many retained bit answers and polynomially many states, since at most three vertex-address pairs and a scan position are live. All terminal clauses have the actual falsifying literals retained. A stored bit answer has slack zero when true and $-1$ otherwise. Adding these slacks to the failed clause slack gives $-1$. This is an affine identity, including on inconsistent gate assignments. This control is a DAG, and the depth argument unfolds an individual decision routine, never the whole small DAG.

## Loop 4 · Delay the case test until the last edge

Choose $h=n$ large, $y_0=1,y_n=0$ and independent address bits between them. At site $i$ put $g=1-y_{i-1}+y_i$ and $s=a_i+b_i-1$ with private bits. Suppress $i$ locally. Use **three** disjoint copies of Loop 3 per site, indexed by $-,0,+$. For patterns $e=00,01,10,11$ take respectively copies $-,0,0,+$. In particular the middle two patterns share all their private variables. To every clause in that copy append the literals for $g$ and for pattern mismatch $h_e=|a-e_1|+|b-e_2|$. Omit zero literals. These four guarded lists are the inputs. All are constant-width clauses. On any address string with a unique drop, exactly one list is active on a Boolean assignment. On a restricted one-hot product in the active copy the answer to any failed-input search gives a failed lifted clause by forgetting guards.

The proof follows the address chain of [63N, Loop 2](../seam_63n_reexpression_past_lp2n_and_collision_paths_rcp/SEAM_REPORT.md). Stop on the first zero, retaining just its two endpoint answers where present. They sum to $-g$. Test $s\ge0$ and on success $-s\ge0$. On either failure keep only its answer besides the endpoints and use the corresponding extreme DAG of Loop 3. On double success keep $s,-s$ and use the middle DAG. **Only after locating a failed private clause** branch on $a$ to select its guarded version. Copy the last split per required exit. The identities for the negative mismatch, in pattern order, are
\[
              -1-s,\qquad -2a+s,\qquad 2(a-1)-s,\qquad s-1.          \tag{11}
\]
These use nonnegative weights on retained answers at exactly the relevant leaves. Add (11), $-g$ and the private bit-answer slacks to the guarded input slack to obtain $-1$ on the original real space. The proof has constant width and polynomial size. A split on $a$ *before* the private search would expose a scalar naming the active pattern, an actual escape from the argument below.

**Strength of the negative result.** Partition the **full Boolean cube** adaptively by any split tests of the proof. On each cell allow any number of boundary versions as in Loop 2, using even entirely new nonnegative store combinations. Routines may use **any** affine tests, read all variables and return any failed input. They may jump directly to any strict proof descendant on its new promise, skipping arbitrarily many vertices. Use depth at most $n$ per routine including all opened off-promise work and output selection, with no limit on the number of valid transfers. Require correctness on the entire promised slice in that cell. Even allowing same-vertex versions ordered acyclically is harmless if no same-vertex calls are allowed at the final $a$-answer leaves, or if those terminal calls are charged together as one depth-$n$ routine. We use strict descendants below. The LP identities certify the underlying proof. We impose no obligation to reuse them in the output routine. This covers arbitrary semantic enlargements implemented with bounded-depth negative-summand searches at leaves and ordinary scalar routing at internal vertices.

**Last callable boundary.** Fix a product of private variables of one active problem with everything else fixed. Inside a descendant-closed region whose stores are independent of these variables, no boundary can be callable anywhere on that product if the problem needs depth $>n$. Otherwise take an earliest (premises first) boundary callable there. Its promise covers the entire product, and no transfer out of its routine is possible on it. Its own comparisons would solve the problem. This argument includes a zero scalar, arbitrary coefficient changes and arbitrary tests accessing the foreign variables.

Let $Y_i$ be the staircase $y_j=[j<i]$. A successful outer cell meeting $Y_i$ must query at least one site-$i$ test on its defining path. Suppose none was queried. Fix the other sites in the cell and the address to $Y_i$, leaving the whole site free.

1. No boundary inside either extreme cone or in another site's gadget can be callable at the middle pattern $01$. Apply the last-call argument with the middle private variables free, fixing the others arbitrarily.
2. Before the last $a$ answer in the middle cone, **every** boundary scalar has the form
\[
                            F(z_0)+\lambda s                         \tag{12}
\]
on the staircase, where $z_0$ is the middle private assignment. This includes the last split itself. If callable at $01$, keep $z_0$ and choose $00$ or $11$ making $\lambda s\ge0$. The scalar is callable for the entire corresponding extreme product. This contradicts the last-call argument in the middle cone, whose stores, including its last leaves, read no extreme private variables. This is a statement about whole promises, even on points that never follow the original route.
3. At $01$ the only possible boundaries left are those above the private cones and the last middle leaves. For fixed other variables the former have no dependence on $z_0$. Pick an earliest callable one of them. The empty root guarantees existence. Its routine on the entire middle product can only return or call a last middle leaf. Inlining one such final routine on each branch gives depth $\le2n<D_0$, contradicting (9). If a version is callable only after an earlier off-promise computation, the requirement on its full advertised slice still applies.

Thus one cannot evade the private test by distributing alien comparisons over a long subproof. The last callable interface has to discharge the entire remaining problem.

**Price.** If $b-1$ distinct address bits are queried globally they partition the $n$ staircases into consecutive classes of sizes $d_j$. On the counting distribution independently set each $a_i=b_i$ to a fair bit, and all private problem bits independently fair, including the gate bits. Every local proof test fixes a fair bit there. The preceding demand argument used the full cell, not this distribution. With all local bits fixed, staircases within one class have identical transcripts. For a leaf meeting classes $J$ its compatible local strings have mass at most $2^{-\sum_{j\in J}d_j}$ by necessity of a local test for every site in those classes. Charge the leaf $2^{d_j}$ times that mass for every class $j\in J$. The total is at most one since
\[
            \sum_{j\in J}2^{d_j}\le 2^{\sum_{j\in J}d_j}.
                                                                         \tag{13}
\]
Every class pays $2^{d_j}$ because the compatible local strings across its leaves partition the sample space. Define rank as the dimension modulo constants of all affine split forms used by the outer tree, across every restart. The $b-1$ address directions and one nonconstant local test at each site are independent modulo constants on the original cube. Balancing the lengths minimizes the sum by moving units from longer to shorter parts. Writing $n=bf+u$, $0\le u<b$, the simultaneous optima are
\[
               N_{\min}=(b+u)2^f,\qquad d_{\min}=n+b-1.             \tag{14}
\]

For attainment, binary search among the balanced boundaries for a bracket starting in one and ending in zero, retaining the left part on zero and right on one. This works on nonmonotone strings, gives $b$ outcomes and uses all $b-1$ address tests globally. Query just $s_i\ge0$ throughout the chosen bracket. When the bracket starts after site one, the root may jump to its start, whose left endpoint is true. Otherwise begin there directly. Continue the original address search inside it with the single left-endpoint slack as promise and use $-g$ at drops. On a negative cell $-g$ implies the negative repair promise $-g-1-s\ge0$. On a nonnegative cell use the two child promises $-g-s$ and $-g-1+s$. Their nonnegative slices cover $-g\ge0$ there. The first requires $s=g=0$. The second requires $s=1,g=0$. Inside each private DAG add all retained private bit-answer slacks to its entry scalar. Every summand in this description is nonpositive on the current cell. Hence split and forget steps are sound. At the late $a$ split transfer to the matching leaf with (11). Only constant local depth is needed. This proves the upper bound including rank. No proactive addresses gives $2^n$ leaves and the global minimum is $2n$.

**Attack on scope.** This obstructs even unrestricted *semantic validity* of replacements under the stated interface and depth budget. If arbitrary computations of unbounded depth may be opened for free, ordinary forward execution already works on one cell. Reordering the proof to branch on $a$ before entering the middle search also removes the obstruction. The bound (14) does not extend by this proof to arbitrary new stores, non-descendant calls, arbitrary external partitions or the pointer–color input itself.

## Loop 5 · Force new residual arrivals past whole predictable regions

Return to the original crossing, (1) and (5). Rewiring below always means choosing two strictly earlier premises covering the **whole Boolean ambient**, deleting unreachable vertices, and recomputing all demands and public parts. Fix any such graph before the following game. A minimum-size choice among the available lines is allowed. No particular routing on overlaps is needed beyond a fixed priority.

**Descriptions and jumps.** Let $1\le s\le A$. After each of the first $s-1$ jumps allow an adaptive message from the column, with a joint budget of $B$ bits (fixed-length fields or prefix-free along each history). The decoder knows only the preceding records enumerated below and its earlier messages, besides fixed proof and policy data. At the start of the next stage it may nominate **any set** of predictable vertices below the current start and specify one supporting row order per nominated vertex. At the actual column, on the current pool, the ambient of each such vertex must be a prefix of its order. The order must be determined from the message and preceding history. Its **length need not be sent**. For example one exact cut fixes a subset on which to sort by the other coordinate, appending excluded rows. There is no single-vertex charge for the description if the same message supplies many orders. These rules define a fixed policy before the exceptional maps are enumerated. The decoder may use the current pool and current vertex. A policy need only certify its order property on the columns which actually use that history.

A jump is to a strict descendant outside the original public part at the witnessing pair, via an actual premise edge from the source of a failed proposal. The source is either the stage start or a predictable descendant (at stage zero it can be an originally public proposal anywhere). The jumped-to vertex is **not** predictable at that stage. The pool shrinks by passing to a proposal witness, an actual demand class and a whole maximizing slice. Thus the charged vertices form a directed chain in the graph, with the **same row** witnessing every charged arrival. Between charges there can be arbitrarily many edges. We do not claim a single priority route connects those arrivals. This distinction permits a different, already valid local exit map to shortcut a difficult segment.

**Extraction theorem.** If
\[
                   (3T+1)(16V)^s < (m/r)^k ,                       \tag{15}
\]
then for each allowed policy, outside column mass $2^{-p/2}$ there is such a chain of $s$ jumps, on a common row, obtained by first failures. Each jump is at a vertex of price $>T$ and satisfies both events (1). In particular the first charge cannot be chosen just because a high-price chain exists somewhere in the proof.

Set $w_s=1$ and
\[
   w_t=16V w_{t+1}\ (1\le t<s),\qquad
   w_0=16(3T+1)V w_1 .                                               \tag{16}
\]
At stage zero take the full product row pool with empty pins. Later the incoming pool has rainbow pins $Q$, size $>w_t r^{k-|Q|}$, and lies in the current start at the actual column. On it keep the original public maps of **strict descendants** as available exits. Their validity will follow from the first choice at stage zero.

* At stage zero sweep all original public orders in premises-first order, including a full root order within the allowance. At later stages sweep just the predictable vertices among strict descendants and the start, using the one supplied order at each and a full order at the start. Use only rows of the incoming pool, extend the incoming pins, and use weight $4w_{t+1}$. Discard earlier local marks as in Loop 2. The number of lists is at most $(3T+1)V$ initially and at most $V$ subsequently. At most a quarter of the incoming rows are marked. The start's full list alone therefore proposes on at least three quarters. Its map is fixed given the history. The fixed-map lemma gives an active rainbow proposal off its exception. Take the **first** in list and row order.
* Write $(P',Q')$ for its witness pool. It beats $4w_{t+1}$ and avoids all earlier marks in this sweep. At stage zero every original public part of a strict descendant has a valid map wherever used on $P'$, by taking the first prefix that covers a row. Those vertices have strictly earlier lists. Retain these maps on all later subpools. At every later stage the same reasoning applies to every predictable child of the current first failure, using this stage's marks. A predictive list can be used on its entire active ambient within the pool. The start itself has no earlier valid-map obligation in the local sweep.
* Route the rows of $P'$ from the failed proposal's vertex into its two children. Label terminal arrivals by the actual failed pair, original public arrivals by the inherited maps and predictable arrivals by the just-verified maps. Keep the remaining arrivals separate by child. In each of these at most two classes take whole maximizing slices of weight $w_{t+1}$, extending $Q'$. Issue their pins. The unissued fraction is at most
\[
            \frac{2w_{t+1}r^{k-|Q'|}}{|P'|}<\frac12 .               \tag{17}
\]
  Once the two child cut pairs and history are specified this partial map is fixed. On the crossing a terminal uses just the clause-sum failure cut. All actual exit labels collide. Thus except on another fixed-map exception, some continuing slice has rainbow pins. Keep that **entire** slice, its child and the new pins. This is the charged jump. In particular one cannot spend the next charge inside a nominated region. Every subsequent pool is contained in this slice. Induction proves the assertions on inherited exits and the final common row.

For clarity, at stage zero the very first rainbow list need not be at the root. Its strict descendants include the first jumped-to vertex and everything thereafter. This is why original public exits are available throughout. Later sweeps may reset their own marks. We need no validity from a discarded local sweep. The cost of the $T$ original orders occurs **once** in (16).

For fixed history all lists, proposals and tie breaking are fixed on the original column product. Each stage records a list and row, four cuts, a side and an extension named by its pins. There are at most $(3T+1)VU$ list-row choices, $(U+1)^4$ cut choices and $(m+1)^k$ pin choices. A whole maximizing fiber removed earlier cannot recur with those pins in the same class. The order of the chosen row in a witnessing pool requires no new column data. Active unions of earlier prefixes at a child are determined by that child's cuts. A first-failure choice need not be *certified* by the record, only its tested map reconstructed. Include the current start map and all stopping stages. Since $V,T<U$, the log of the total number of tested maps is less than $32(s+1)A+B$ for large $q$. Apply (5) to every fixed pool and map under the original law, then take the union. This costs less than $2^{-p/2}$. This proof does not multiply probabilities under a selected column law.

**An existential criterion.** Fix a rule for picking successful jumps, for example the first continuing rainbow slice in each step. Let $\mathcal L$ be any family of vertex tuples and rows covering the final witnesses, allowing exceptional mass $\delta$ besides the preceding exceptions. A tuple can ignore all uncharged vertices. For each tuple and row let $b(\pi,x)$ bound the **unconditional** probability of its two-cut intersection, or of any necessary superset. One has
\[
          1-2^{-p/2}-\delta\le\sum_{(\pi,x)\in\mathcal L} b(\pi,x),
          \qquad |\mathcal L|\le U V^s                              \tag{18}
\]
when using distinct tuples and rows. Only the $s$ targets are indexed. A test using one orientation per target should fix the orientation by the tuple and row, or include the choices in the count. The policy, including its choices of predictable regions, can be optimized first. This differs from charging every contiguous path, and also from assuming all residual paths have small joint mass.

**Application with no depth or within-group reuse limit.** Suppose the vertices are partitioned into groups $G$. For each group there is a predetermined choice of one coordinate per vertex for which the joint vector of exact cuts has at most $2^{\lfloor B/s\rfloor}$ possible values. Also assume the necessary events (1) for those coordinates depend on cells in $D_G$, with
\[
             \max_{\text{cell }z}|\{G:z\in D_G\}|\le d .            \tag{19}
\]
One can allow a more general common description for the orders if the events use the indicated cells. Send the vector of a newly charged group and keep all earlier vectors. Nominate all remaining vertices of the revealed groups in every later sweep. Hence the witnesses in (18) use distinct groups, even when they are arbitrarily interleaved. The messages are used to **select** the witnesses. We bound each fixed tuple under the original law by (3), using its predetermined orientations:
\[
               1-2^{-p/2}\le U V^s T^{-s/d}.                        \tag{20}
\]
For example take $T=q^{3k}$, $b=\lceil(a+2)/3\rceil$, $s=db$ for integer $d=o(k)$. If $V\le q^{k/s}$, then (15) holds since $\log_q r=3+o(1)$ and $\log_q ((3T+1)(16V)^s)\le(4+o(1))k$. The right side of (20) is $\le q^{-k}$. Therefore
\[
          \boxed{\quad V>q^{k/(d\lceil(a+2)/3\rceil)} .\quad}       \tag{21}
\]
This is exponential for fixed $d$, superpolynomial for $d=o(k)$. One-score groups may have arbitrarily many different row orders and thresholds. More generally a common column score space of dimension $e$ admits at most $(1+VU)^e$ joint cut vectors by the hyperplane arrangement bound, shifting ties on the finite domain. Groups only have to meet the message budget. The other sign at every vertex may involve all the columns. Terminals are excluded from (19). This is one sufficient condition, not a deduction from width two.

**Attack on the information step.** Revealing a single cut of one vertex does not necessarily fix even the cuts at other vertices of the same affine direction. Use the joint vector or prove a separate prediction rule. Small *individual* entropy of each event conditional on an earlier one also need not pay for the whole next region. For example use $R=D$ with a shared uniform code $D$ and a private independent bit $b_v$ per vertex. Intersect equality with $b_v=1$ by replacing both bounds on $R-D$ by the penalties $-(1-b_v)$ and $1-b_v$ on the appropriate sides. At a fixed matching row the joint with $l$ such requirements has mass $2^{-l}/|\mathrm{range}(D)|$. Conditional on $D$ in the interior, the joint exact first cuts still specify all $l$ bits. In this specific example an order starting with the matching block handles emptiness as well, so the **order** rule actually skips it. Counting exact cut vectors is only sufficient. To make order prediction itself costly, use equality $R=2D+b_v$. On a pool containing representatives of both blocks for that $D$, each vertex must then put a row of its own nonempty block first. Joint orders for all $l$ recover all bits. For a fixed row $R=2u$ the joint needs $D=u$ and every bit zero, giving the same mass as before. A fixed large set of such vertices needs $l$ bits even after $D$ is given. This is a test of an inference about the orders, not a closed short proof or an exclusion of all adaptive policies.

## Loop 6 · Force the decoy even after pruning the supplied vocabulary

Here is a hostile test of minimization as a substitute for (18). Call a proof pruned in its vocabulary if it uses the fewest vertices obtainable by choosing earlier covering pairs from its own list, retaining its final conclusion. Count equivalent ambients as one when discussing forced sets. We will force a correlated chain under **every** such choice, without any auxiliary axioms. This attacks the idea that finding a shortcut-free interval automatically supplies independent moments.

As in [63N, Loop 3](../seam_63n_reexpression_past_lp2n_and_collision_paths_rcp/SEAM_REPORT.md), put $T=q^{3k}$, $M_0=q^{3k+5}$, $l=k\log q$. Read an integer $R$ of $3k+5$ base-$q$ digits from the first $\lceil(3k+5)/a\rceil$ selected addresses, and $D$ of the same range from colors at distinct reserved cells of the last position. These are affine on the one-hot product by digit lookups, and integral on the whole cube. All row values are available avoiding all reserved cells. $D$ is uniform. For $\Delta=R-D$ use
\[
       A_j=[L_j,H_j],\quad
       L_j=-\lfloor l/2\rfloor+\lceil j/2\rceil,\quad
       H_j=\lfloor(l-1)/2\rfloor-\lfloor j/2\rfloor,\quad 0\le j<l.  \tag{22}
\]
First peel the lower ray, then the upper ray, reaching $A_0$. Split each band into the deleted singleton score and the next band. These are exact disjoint partitions on all Boolean points. The exits are the two rays, the deleted scores and the last band.

**Private closure.** For each exit separately refine by an exhaustive Boolean assignment tree *inside that exit*. Every nonterminal in this refinement is the exit intersected with the assignment prefix. This stays width two. For an interval $[L,H]$ with mismatch count $u$ require $L+C u\le\Delta\le H-Cu$ with $2C>H-L$. For a ray use the ray and $u\le0$. Retain only nonempty intersections, skipping equal refinements. At full assignments use a failed original input. These are the only terminal ambients, which can extend beyond their own exit. Put all terminal lines first, then all private refinements, then the interval skeleton in children-first order. Each nonterminal in the private parts lies inside exactly one exit. No reused universal covering pair occurs. This construction can be exponentially large in the number of bits.

At every partition of the skeleton, every earlier nonterminal is disjoint from the parent or contained in just one of its two children. Both children contain a crossing point for some realizable difference with the selected cells avoiding reserved cells. In fact both can avoid **any two** specified terminal failures. Gate and unit clauses hold, and the selected colors can all be set to a color outside two specified collision colors. Thus two terminals never cover. One terminal and one nonterminal leave a point of the opposite child uncovered. Two nonterminals must have ambients equal to the two whole children. Induct downwards from the full root. All the nested bands are compulsory, with unique routes above the exits up to equivalent copies. Extraneous private steps can be pruned freely. This attacks minimization among supplied earlier lines, including deleting unused vertices. The construction gives no comparison to a minimum over new width-two lines.

**Charge the actual chain.** On the crossing use $R=D=0,l,2l,\ldots<M_0$. Both crosses of different witnesses have magnitude at least $l$, giving price $\ge\lceil M_0/l\rceil>T$ even with the pruned root routes. Permit the two sets of landmark orders and $T$ other orders at every band. Each first row can be in the band on at most $l-j$ values of $D$. Hence at least
\[
            M_0-3T\,l(l+1)/2                                      \tag{23}
\]
codes admit no nonempty public prefix at any band. For each such code $u$ choose a fixed row $R=u$ avoiding the reserved cells. On the entire fiber $D=u$ it routes through every band and satisfies both residual events at every band. Conversely both tests at the singleton force $D=u$. Therefore
\[
 \Pr_Y\Big[\bigcap_{j<l}(I_{j1}(x)\cap I_{j2}(x))\Big]
        =1/M_0>T^{-2}.                                              \tag{24}
\]
This covers almost every column in the sense of existence of such a row after fixing the public orders. The event for a **fixed** row has the small mass displayed. Every subchain retains at least that mass. The cost in (23) is $o(M_0)$ because $l^2=o(q^5)$.

The predictable-region rule does remove this repetition. Send $D$ once, or recover it from suitable exact nontruncated cuts. Given $D$ every band is fixed, so no second charge in that region is possible. Another way the construction can fail to feed (18) is that the first failed public proposal may lie below the skeleton. Both effects are consistent with (24).

**What remains.** For SP one would need a cheap way to change the available interfaces on pointer–color, or a direct lower bound without the simulation. The obstruction (14) persists even if dual provenance is dropped altogether at the routine outputs. It does not survive unlimited free opening. For width two the remaining gap is to force small total mass for the *selected* chains after the allowed predictable-region choices, or bound those chains by another argument. Neither the singleton phase estimate nor the existence of a compulsory chain proves it. The unconditional result here is the extraction alternative (15)–(18), with the unconditional size conclusion only in the class (19) with the stated descriptions.

### Finite controls and reproduction

The [probe](probe_seam64n.py) is standalone Python with integer masks, rational arithmetic and explicit exceptions. It checks the following finite statements.

* A degree-two phase on six bits gives all eight frozen diagonal energies, with independent held-variable projections and all 64 sign splits. All 455 triples of distinct nonempty supports on four bits check the labeled loads, joint moments, and conditional Walsh projections. The 64 ordered graphs on four vertices are compared edge by edge, including 1,024 labeled sink sets and all four interpolation bounds per set. All 31 nonempty clique monomials use their own marginals, with total signed joint excess $1023/32768$.
* The referee's search succeeds on 32 active assignments, 24 outside the old parent. Both dual identities are checked also on a rational grid. The delayed-guard identities are checked independently. There are 167,213 adversary transitions through height five, 32 labeled lifted exits each **uniquely** forced on some product point at height two with two addresses, all four guarded antichains, and 2,720 unrestricted prefix/selector configurations. The combinatorial leaf calculation checks 19,171 class-subset charges through nine sites, including nonmonotone address bracketing. For this small pyramid alone, two depth-two routines have at most 16 outputs on composition, fewer than the 32 forced labels. The probe checks (12) on 175 signed offsets and weight pairs. These tests do not enumerate comparison trees or prove the asymptotic depth lemma.
* The two tied band examples $(l,M_0,T)=(5,256,4),(4,257,4)$ compare exact events, both crossed orientations and the final singleton. Without the optional extra orders the numbers of codes passing the **two marginal gap** tests on both tied rows at every band are 238 and 240. These counts are not claims about avoiding arbitrary additional prefixes. The first survivors have joint event sizes $(3,3,3,2,1)$ and $(3,3,2,1)$. A separate finite score-times-color model exhausts all earlier pairs for six and five skeleton parents, including private binary refinements and six spanning terminal collision sets. It tests the set-cover argument on this product, not the enormous full assignment closure above.

From the repository root on Core 7,

~~~sh
P=rhofloor/sketches/blueprints/seam_64n_moonshot_semantic_reuse_sp_and_existential_rcp/probe_seam64n.py
taskset -c 7 python3 "$P"
taskset -c 7 python3 -O "$P"
taskset -c 7 ./tools/mutate "$P" --seed 64 --limit 10 --check-opt --data-checks
taskset -c 7 ./tools/mutate "$P" --seed 64 --limit 10 --check-opt
~~~

The data flag selects a separate mode. All 15 damages hit the named first failure in both modes, including a form-preserving recoding with **both** new answer weight and divisor zero. Initial source survivors changed a private subset, an incidence count and the numerical damage in a negative control. After independently checking those quantities a further mutation of the zero-divisor fixture survived and received its own exact check. The final source sample killed **10/10** by exception in both modes from 1,510 candidates. Plain and optimized stdout are identical with SHA-256 `73833079a9fcc3aedf90b2dc11e3117102f1a9cf3b950bdf496a538cf2c0f587`. These are regression checks, not certification of an unrestricted proof lower bound.
