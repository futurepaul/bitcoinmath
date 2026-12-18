# Seam 48N · Disjoint obligations at a shared line

Stage 1 on `eb09d00`. Predecessors are 46N (`d3d249e`) and 47N (`9d5e95a`). [Exact checks](probe_seam48n.py). Logs are binary.

## 1. Main results

A small closed proof has to reuse **the same lines for superpolynomially many disjoint row demands on one column**. Moreover, a strict ancestor has to separate each pair of demands at a reused line. The statement persists on entire subgraphs of large treewidth. There is a simultaneous obstruction across columns to predicting the slices of the very lines doing this work.

Here is a size consequence. Use the explicit pointer–color 4-CNF of §2 with $m=q^a$, fixed integer $a\ge16$, $N=\Theta(q^2m)$. Fix $0<\eta<1$. Orient a proof from falsity toward inputs. At column $y$, write $A_v$ for the rows falsifying line $v$. On $A_v$ partition rows by their membership bits in **all strict ancestors'** $A_u$. Let $P_v(y)$ be the number of nonempty classes. Only ancestors of $v$ count, and only their traces on $A_v$. At a state of DAG Stabbing Planes (SP), use the rows satisfying the stored inequalities.

**Theorem A.** For binary Boolean-semantic DAG $R(\mathrm{CP})$ of line width $W\le m/q^{3+\eta}$, either of the following hypotheses forces size $q^{\Omega_{a,\eta,K}(\log q)}$.

* Treewidth $w$ satisfies $W(w+1)\le m/q^{3+\eta}$.
* On at least half the columns, the induced graph on vertices with $P_v(y)>N^K$ has treewidth $w_y$ satisfying $W(w_y+1)\le m/q^{3+\eta}$, for fixed $K$. The other vertices can have arbitrary treewidth, in any arrangement.

In particular **no treewidth restriction at all** is needed if the ancestor profiles have polynomial capacity. It suffices to bound their mean over columns and vertices by a fixed polynomial. The second test includes the first. Section 7.1 also gives tests by ordinary matrix rank and, for SP, by the number of distinct inequalities lost along a single path. Both apply to the stored-context DAG SP of §2 with $W=s+1$ for $s$ stored inequalities. All coefficients are unrestricted. The constant $1/2$ is inessential. The proof gives the quantitative version below even for much smaller column fractions, much larger capacities and after sound cancellations. There is no hypothesis on the records of a lifting algorithm.

The new step decomposes **obligations** while leaving the proof graph intact. In a hard subproblem take the first expensive vertex in children-first order. It is still cheap one level higher, since its children are cheap. Cut out its **whole** current slice and do this again on the remainder. A short sequence exhausting the hard subproblem would give a cheap derivation. A long sequence gives many disjoint hard subproblems. Recursion preserves the pivot that separates two siblings, even far below subsequent merges. Crucially, this uses the availability of a proof at the bottom. A chain of open obligations can simply run out of justified children.

For the precise geometry and the column prediction statement see §§3–7. Section 8 isolates the effect of closing 47N's grid. It includes an affine realization, a reduction in both directions and a polynomial closed control on a strengthened CNF. Section 9 gives six adversarial checks and the remaining problem. I do not obtain the unrestricted lower bound or the lifting theorem of [GGKS, Question 10.1, p. 23](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf).

## 2. Model

Let $q$ be a sufficiently large power of two, $k=q+1$, $H=1+\log q$. The proof below works also for $a=15$. A row $x\in X=[m]^k$ selects the cells $K_x=\{(i,x_i):1\le i\le k\}$. A column $y\in Y=[q]^{km}$ gives independent uniform colors. An answer specifies two cells of distinct positions selected by the row and their common color. A fixed partial map assigns each row of its fixed domain a label $W_x\subset K_x$ of size at most $q$. Validity at $y$ requires a color repetition in **every** assigned label. When bundling maps, take the first available label in fixed order. A pool $(B,C)$ consists of rows containing the cells $C$, $|C|\le q$, with
\[
  \Pr_{x\in B}[U\subseteq K_x\setminus C]\le r^{-|U|}
\]
for every nonempty pattern $U$, under the uniform law on $B$. Call this residual law $r$-spread. Write $E_C$ for distinct colors on $C$.

Use one selector bit per cell, one bit per color per cell, and require some selection per position and some color per cell. Implement ORs by prefix chains ending with a unit, with $\neg v\vee d,\neg w\vee d,v\vee w\vee\neg d$ for $d=v\lor w$. Forbid the four selector and color bits of each answer being one together. Choosing one selection and one color at each position proves unsatisfiability. There are polynomially many clauses. On the crossing, set exactly the row selections and column colors, evaluating prefix gates on their own sides. Only answer clauses can fail.

A binary search DAG starts with the full product. At a column each nonterminal slice is covered by the union of its one or two children's slices. Each terminal gives one correct answer. Each vertex has at most $(|X|+1)^W$ possible slices. This is the only geometric bound needed. In particular a disjunction of $W$ affine inequalities has its falsity slice given by $W$ prefix lengths, by separating row and column contributions. Encode input clauses as sums of literal values at least one. Allow tautologies, boxes and any inference implied on the Boolean cube by up to two earlier lines, ending with falsity. Falsification gives this search with arrows toward premises. This includes sound binary contextual integer rules at the indicated width. Empty slices are allowed. Treewidth always ignores orientation and multiplicities.

A DAG SP state stores a set $S$ of integer inequalities, starting empty. A split on $A,\bar A$ keeps subsets of $S\cup\{A\}$ and $S\cup\{\bar A\}$ respectively, with $\bar A$ the integer complement. A leaf requires real infeasibility with the inputs, boxes and **stored** rows only. Represent the state by $\bigvee_{B\in S}\bar B$. The child lines imply it by cases. At a leaf there is a nonnegative linear combination giving a false constant. Indeed, eliminate each variable by pairing every lower and upper bound to cancel that variable, retaining independent rows. This describes the exact projection by comparing the largest lower and smallest upper bounds, with absent sides unrestricted. Expand a final false row and clear denominators. Carry the state disjunction on each summand, starting with weakened inputs or tautologies for stored rows, sum scaled rows successively and delete the false atom. Use fresh occurrences in a private tree at each leaf. This costs polynomial size in $N$ and state count, ignoring coefficient bits, and width $s+1$. An input line before weakening can be a private leaf. Only states can be ancestors of states. Private trees attached at one vertex contribute treewidth at most one beyond the state graph in the sense of taking the maximum with one, also on induced subgraphs. The same observation will let us use profile counts **only at states**.

## 3. Quantitative statement

Retain $1\le W\le m/q^{3+\eta}$ and let $L$ bound the vertex count, including private trees when used. Define
\[
\begin{aligned}
 B&=\lfloor q^{\eta/8}\rfloor,\quad r=\lfloor m/q^{\eta/8}\rfloor,\quad
 F=\lceil16a/\eta\rceil,\quad t_i=F^{i-1}\lceil\sqrt q\rceil,\\
 D&=\max\{i:t_{i+1}\le q/2\},\quad d=\lfloor D/2\rfloor,\quad h=D-d,\quad R=B^d,\\
 L&\le R^{1/4},\qquad
 n_i=r m^{-t_i}|X|,\quad \gamma_i=(r/m)^{t_i},\quad e=n_D/64,\\
 p&=\left\lfloor{\lfloor r/64\rfloor\over 2^{18}q^2H}\right\rfloor,\quad
 g=\left\lfloor{p\over 2^{14}D}\right\rfloor,\quad
 J=q^{\lfloor\eta\sqrt q/64\rfloor}.
\end{aligned}
\]
Here $D=\Theta_{a,\eta}(\log q)$ and $R=q^{\Theta_{a,\eta}(\log q)}$. $B$ without a subscript is the branching factor from here on. The dictionary $\mathcal A$ consists of all possible original slices and $X,\varnothing$. Let $\mathcal C$ consist of $X$ intersected with a sequence of at most $(B+1)D$ members of $\mathcal A$ or their complements. Put $\mathcal S=\{C\cap A:C\in\mathcal C,\ A\in\mathcal A\}$. These are row sets. We call intersection with a row set a clip. In a pool the second component instead denotes a set of cells. Set
\[
 T=L+(2B+1)D+2,\qquad
 \ell=\lceil\log(4T(|\mathcal S|+1))\rceil,\quad
 c=\lfloor g/(4\ell)\rfloor,\qquad w_*=\lfloor c/(4q^{\eta/16})\rfloor .
\]
The hypotheses give
\[
 \ell=O_{a,\eta}(DBWqH),\qquad
 c=\Omega_{a,\eta}\left({m\over Wq^{3+\eta/4}D^2 H^2}\right),\qquad
 c> 2B+2,\qquad w_*\gg m/(Wq^{3+\eta}).
\]
In particular $\ell=o(g)$ and $\log(L|\mathcal C||\mathcal S||X|)=o(g)$. All asymptotics are for large $q$ with fixed $a,\eta$. In the bound on $\ell$, $\log L=O_{a,\eta}((\log q)^2)$.

Fix a public family of at most $2^{\lfloor p/1024\rfloor}$ maps, including the empty map, answer pair maps on their row domains, and the row proposals of §4 at $D+1$ on $\mathcal S$. Extra choices are arbitrary and fixed before sampling. A slice is **soft** if one valid public map misses at most $e$ of its rows. A trim keeps any subset of original edges such that at each retained vertex one valid public map covers its slice outside the union of its kept children up to $e$ misses. Only reachable vertices are needed. This includes the original DAG, using terminal answers. For a clipped problem use the same rule on each slice intersected with the clip. Thus trims may depend on the column. Several fixed offers can be bundled in advance within the family budget.

**Theorem B.** Fix a DAG and a public family as above. Outside column mass at most $2^{-p/2}$, the following hold for **every** trim from the full root.

1. There are $R$ pairwise disjoint sets $C_\lambda\in\mathcal C$, each contained in the slice of a pivot $u_\lambda$. Pivots are reached by paths of kept edges from preceding pivots, starting at the root. Each $C_\lambda$ is hard (not soft). The construction is an ordered $B$-ary tree of depth $d$. At each split the $i$th child takes the rows in the current set belonging to its pivot and **none of the preceding pivots at this split**. The $B$ children need not exhaust their parent.
2. Below each pivot use **any** further trim of its descendant graph on $C_\lambda$, using only kept edges. Stop at soft clipped slices. Write $H_\lambda$ for the reachable hard vertices before these stops, with the traversed hard-to-hard edges. Then $\operatorname{tw}(H_\lambda)>w_*$. Every $v\in H_\lambda$ has a fixed pool of size at least $n_{D+1}$ in $C_\lambda\cap A_v$ with core size $<t_{D+1}$, rainbow at $y$. No valid public map covers $1/64$ of this pool. The pool is fixed by its row data and a choice of failing label.
3. At any $v$, the demands $\lambda$ with $v\in H_\lambda$ occupy **pairwise disjoint sets of ancestor profiles** on $A_v$ in the original trim. In particular
\[
 \sum_v P_v(y)\ \ge\ \sum_\lambda |H_\lambda|\ >\ R(w_*+1).                   \tag{1}
\]
   Here one may use just the trim's ancestors. With $P_v$ measured on the original DAG this holds simultaneously for all trims. For SP one may count just the states, on the right also restricting to states, with the same strict lower bound. In every simultaneous choice of the graphs, at least $R-LP$ of them use **only** vertices each actually occurring in more than $P$ of the graphs, for any cutoff $P$ (for SP, only the states are tested). Each such vertex has profile count $>P$. Section 7.1 gives stronger tests by triangular submatrices and by forgetting along a single path.

4. There is also a many-column statement for these same residuals. A predictor gives at most $J$ candidate slices per vertex, arbitrary sets from that vertex's original slice dictionary. Fix any such predictor independently of a fresh uniform $y$. The probability of **any** of the chosen residuals on the good event admitting **any** permitted further trim for which the induced graph of prediction errors in $H_\lambda$ has treewidth $\le w_*$ is at most $2^{-g/2}$. A prediction is correct if its list contains $A_v(y)$. The result even allows correct prediction of just the clipped slice, as specified in §6. The quantifier on predictors is outside this probability. There is no additional conditioning on the chosen graph. For SP, predicting just at states suffices.

The choice of residuals can be made deterministically for all trims using one rule and one set of menus. Part 4 includes all such choices produced by the rule. Sections 4–6 prove the theorem. Note that no bound on the number of paths to a line enters (1).

## 4. Uniform obstruction to a cheap derivation

### 4.1 Two estimates from 46N–47N

Here are proofs to track the budgets. Fix a pool $(U,Q)$ and a fixed map covering at least $1/64$ of $U$. Then
\[
             \Pr[E_Q\text{ and the map is valid}]\le 2^{-p}.                \tag{2}
\]
Condition on the colors of a rainbow $Q$. Sample the label of a uniform covered row. Its residual outside $Q$ is $\lfloor r/64\rfloor$-spread by inclusion and conditioning. An empty residual in the support gives a rainbow label already. Otherwise retain a dyadic residual size group $l\le |W_x\setminus Q|<2l$ of mass $\ge1/H$. The new spread parameter is $r'=\lfloor r/64\rfloor/H$.

Normalize the rainbow indicator of a label by its positive mean to obtain $f$. Conditional on a rainbow label, the residual colors are an injection from a palette of at least $l$ colors. A prescribed word on $u$ residual cells has probability at most $(3/l)^u$ since the largest $u$ factors of $v!$ have geometric mean at least $(v!)^{1/v}\ge v/3$ for $v\ge l$ (use the exponential series). Hence conditioning on these cells bounds the normalized expectation by $(3q/l)^u$. Decompose $f$ over subsets $Z$ of its residual by the terms
\[
 \sum_{A\subseteq Z}(-1)^{|Z|-|A|}\mathbb E[f\mid y_A].
\]
They sum to $f$, have constant term one, norm $\le(4q/l)^{|Z|}$ and mean zero in each of their own coordinates when nonconstant.

Take the $2p$th moment of the label average of $f$ minus one. In its expansion sample independent labels. A surviving tuple of nonempty terms has no singleton cell, hence at least half the $s$ total cell occurrences repeat earlier cells. At step $i$ of length $d_i$ with $c_i$ repeats, choose old cells in at most $(4pl)^{c_i}$ ways with joint incidence probability $\le(r')^{-c_i}$, then new ones in at most $(2l)^{d_i-c_i}$ ways. Iteration gives at most $(2l)^s(2p/r')^{s/2}$ in expected count for fixed lengths and repeat counts. Each list has at most $2^s$ choices, using $\prod_i(d_i+1)\le2^s$ for repeats. The moment is at most
\[
              \sum_{s\ge2p}(32q\sqrt{2p/r'})^s\le\sum_{s\ge2p}8^{-s}<2^{-p}.
\]
All labels failing gives centered value $-1$. Average over the rainbow colors to get (2).

For a row set $A$, let $P_i(A)$ propose at each $x\in A$ the first $Q\subseteq K_x$, $|Q|<t_i$, having a pool inside $A$ of size at least $n_i$ with that core. Fix a witnessing pool by enumeration, possibly omitting $x$. Rows with no proposal are seeds. If the seeds $S$ numbered more than $\gamma_i|X|$, maximize $r^{|Q|}|S_Q|$ over patterns, with $S_Q$ the seeds containing $Q$. Comparison with the empty pattern and $|S_Q|\le m^{-|Q|}|X|$ gives $|Q|<t_i$ and $|S_Q|>\gamma_i|X|r^{-|Q|}\ge n_i$. Comparison with extensions gives spread. Those seeds qualified, a contradiction.

At $D+1$, $\gamma_{D+1}|X|\le e$. Thus a hard member of $\mathcal S$ has a failing proposal with rainbow core. Include all pools for such proposals against all public maps in (2), uniformly.

### 4.2 The certificate used to price an obligation

At a fixed column call a set in $\mathcal S$ **cheap at height $i$** if it has the following finite derivation. Repetitions, arbitrary rewiring and new intermediate sets from $\mathcal S$ are allowed. A vertex requires its row set covered by at most two child sets and three valid public maps together, up to $3e$ misses. Zero children are allowed. The graph is partitioned into bags on a rooted forest of height at most $i$, counting bags. Edges are inside bags or between comparable bags. Each bag has a word of slots, each slot naming a row set in $\mathcal S$ and an integer time in $[1,L+(2B+1)i]$. Actual vertices use distinct slots within their bag with their exact row sets, with strictly earlier times at children. Other slots are harmless padding. Time ties across nonadjacent vertices are allowed.

Words are from a fixed menu of at most $2^{2g}$ words of length at most $M=(L+2B+2)(J+1)$. Since $J$ eventually exceeds the polynomial $c$, include all words of at most $c$ slots, which cost at most $2^{g/2}$ choices including lengths. More words will be fixed in §6 without reference to cheapness. In particular a soft set is cheap at height one. The allowed height and time bounds are monotone. We never count the number of possible whole derivations.

**Lemma.** Outside column mass $2^{-p/2}$, $X$ is not cheap at height $D$. The same event includes the uniform hard-pool conclusion of §4.1.

Process **all** slots, including unused slots, by increasing time, ties by shallower level then slot index within a bag. Order unrelated ties arbitrarily. For a slot at level $i$ with set $A$, exclude marks from earlier slots on its root-to-bag chain, including its own bag. Propose $P_i$ on what remains and mark its seeds in its own bag. This formal computation ignores validity and the actual choice of slots. The marks for an earlier ancestor slot use just its own prefix of the chain. Thus a chain of words and slot index specify any proposal, including its domain. No interleaving of branches needs to be encoded.

The estimates needed here are
\[
 DM\gamma_1=o(1),\qquad DM\gamma_{i+1}|X|\le n_i/64 \quad(1\le i\le D).
\]
Indeed $\log_q(DM)\le\eta\sqrt q/64+O_{a,\eta}(\log q)$, and $(\eta/8)t_{i+1}\ge2at_i$. For an actual child, all marks on its chain through its own slot either were already excluded at the parent or are at strictly deeper levels than the parent. This uses comparability and strict time on edges, also for a child in an ancestor bag. At the last level there are no deeper marks. Thus on each proposed pool two child maps and the public patches lose together at most
\[
                    2n_i/64+3e\le 5n_i/64<n_i/4 .
\]
This is a fresh loss count. In the different local accounting of 47N §6.1 one must allow $10n_i/64$ for two routes when each can lose $5n_i/64$ at the current scale. Bounding all losses by the final scale there would be unjustified.

For the uniform count, at most $D2^{2gD}M$ descriptions suffice for individual slots with chains. Include at most $|X|$ choices of a witnessing pool per proposal, the pools of §4.1 and $(X,\varnothing)$. Include bundles of two slot proposals and three public maps, along with individual maps and blanks. Each of the pool and map counts is below $2^{p/32}$, since $gD\le p/2^{14}$, $\log M+\log |X|=o(g)$ and the public choices cost at most $3p/1024$ bits. Apply (2) to every pair. Off the stated exception, induction in time validates actual proposals. A rainbow proposed core would have a valid bundle covering more than $1/64$ of its pool. At the root at least half of $X$ would be covered by one valid proposal, impossible by the same test. This proves the lemma. Padding can make marks even when the corresponding proposal is invalid. Only proposals in **actual** slots are used for validity.

## 5. Cutting out disjoint problems

Fix a good column from the lemma and a trim. A task is a vertex $v$ with a clip $C\subseteq A_v$ in $\mathcal C$. Use $(\text{root},X)$ initially. For a task expensive (not cheap) at height $i\ge2$, let $Z=C$ and repeat the following operation $B$ times.

* In the trimmed descendant DAG from $v$, including $v$, take the first vertex $u$ in children-first order with $A_u\cap Z$ expensive at height $i-1$.
* Output the task $(u,A_u\cap Z)$ and replace $Z$ by $Z\setminus A_u$.

The operation is used only down to depth $d$. At each split the clip of a child costs at most $B$ extra signed slices. All intermediate $Z$ and their single intersections are available as required. In particular an empty set is cheap. Every chosen child is nonempty, and the same pivot cannot be taken twice at a split.

**Why the operation never gets stuck.** At the moment of a choice both kept child intersections are cheap at height $i-1$, by earliest choice. The pivot intersection can therefore be solved by one actual slot above two such derivations, using the trim patch. This applies also when a child is absent. If the procedure stops before $B$ choices, even $A_v\cap Z=Z$ is cheap at height $i-1$. Glue the pivot solutions and this last solution using the successive exact binary partitions of the remainders. Put all new pivot and partition vertices in **one** bag, at most $2B$ slots, above private copies of the forests of height $i-1$. Times for these slots fit above $L+(2B+1)(i-1)$ in inference order. The word is among the short words. This would make $C$ cheap at height $i$. This proof uses closure at the earliest expensive pivot. An open leaf with no patch has no such derivation.

Iterating gives $R$ disjoint tasks expensive at height $h$. They are hard. For each take any further trim on its clip. If a hard parent loses soft children when stopping, use its patch and at most two soft maps. Together they miss at most $3e$ rows. Thus the remaining hard graph with clipped slices is a legal derivation as soon as its vertices can be put in allowed bags. The original children-first times $1,\ldots,L$ still work.

Here is the graph bound used twice. In an $n$-vertex graph of treewidth $w$ one can delete at most $f(w+1)$ vertices leaving components of size $<n/f$ for any integer $f\ge1$. Root a tree decomposition, assigning each vertex's unit weight to one containing bag. Select a bag whenever the accumulated unpassed weight from below and itself reaches $n/f$, then pass zero. Otherwise pass that weight upwards. Selections consume disjoint weight. In each remaining tree component the top pass is below threshold. After deleting the vertices of selected bags, each remaining graph vertex lives in just one tree component by connectedness, adjacent ones in the same component. The bound follows. Recursively make the deleted sets bags. With $f=\lceil L^{1/(h-1)}\rceil$ at most $h-1$ levels suffice, since each nonempty remainder shrinks strictly below the threshold. For large $q$,
\[
         f\le 2q^{\eta/16},\qquad f(w_*+1)\le c,
\]
using $L\le B^{d/4}$ and $d/(h-1)\to1$. Hence even with one level reserved a graph of treewidth $\le w_*$ fits the short words. This proves the treewidth assertion for each $H_\lambda$. The pool assertion follows from §4.1.

**Charging the same vertex.** If two leaves using $v$ diverge at children $j<l$ of a split, the $j$th pivot $u$ is an ancestor of $v$ along the $j$th branch. The first clip is contained in $A_u$ and the second avoids it, including after all later refinements. Both meet $A_v$, so $u\ne v$. This proves separation on all their rows at $v$ using a strict ancestor. It needs no assertion that graph paths on either side were actual routes of those rows. Every profile class can therefore pay for at most one of these demands. Summing proves (1). Writing $\nu_v=|\{\lambda:v\in H_\lambda\}|$, the vertices with $\nu_v\le P$ together occur on at most $LP$ leaves. Since $\nu_v\le P_v$, this gives part 3. In SP, a pivot above a state must itself be a state. The private trees cannot account for the width bound, proving the state version.

There is an error-tolerant form. At $v$ discard at most $e$ rows of $A_v$ in total, and in addition any rows served by **one** valid public map, then count the remaining profile classes. Each hard intersection still has a row, so the minimum count over all such choices suffices in the charging proof. More generally any partition of the remaining rows on which each strict ancestor test is constant suffices. Errors charged separately for each test need a bound on their **union**. A uniform polynomial bound on this minimum implies Theorem A too.

## 6. Across columns on the expensive residuals

We now specify the long words. This order of definition avoids making any selection or independence assumption. For every fixed $(u,C)$, $C\in\mathcal C$, consider all trims of the original descendant DAG of $u$ on $C$ with the public patch rule, stopped when soft. Take the reachable hard graph, empty for a soft start. Use treewidth zero for the empty graph throughout. For a fixed predictor $f$ allow a hit at $v$ if **some** prediction $A'$ satisfies $C\cap A'=C\cap A_v(y)$. Say $f$ succeeds if **some** such trim has error-induced treewidth $\le w_*$. This event is defined before the word menu, the cheapness tests and all pivot choices. It allows edge subsets beyond those of the eventual trim. For SP ignore hits in private trees and count errors at states only, using the private-tree observation.

For each pair greedily take up to $2^g$ predictors, always maximizing the uniform mass of success still uncovered for that pair. Fix priorities and stop on zero gain. Include for each chosen predictor one word containing, for each vertex and each listed alternative, the clipped set with the vertex's original time. The word length is at most $LJ$. The menu bound holds because $\log(L|\mathcal C|)=o(g)$.

If any such predictor succeeds, the clipped start $A_u\cap C$ is cheap at height $h$. For a hard start use the successful trim and place every hit in one top bag in its matching slot. The error graph fits the remaining $h-1$ levels by §5, also with attached private trees for SP. Soft children can be patched as in §5. Keys handle edges in either direction between the top and other bags. A soft start is already cheap. Thus a selected expensive residual avoids **all** these successes. The greedy gains are nonincreasing and sum to at most one. Any fixed predictor has success mass on the uncovered columns at most $2^{-g}$, also at early termination. A union bound over $(u,C)$ proves part 4, even for predictors indexed by this pair. No union over the trims or the whole pivot tree is needed.

Three consequences clarify simultaneity.

* For any preassigned at most $2^{g/4}$ predictors, outside additional mass $2^{-g/4}$, **all** their error graphs have treewidth $>w_*$ in **every** selected residual. Take $P=\lfloor R^{1/2}\rfloor$. All but at most $LP$ residuals simultaneously consist entirely of high-profile vertices (or states). The two conclusions hold on the same column and the same subgraphs.
* One can give a predictor a side message of at most $\lfloor g/8\rfloor$ bits chosen after seeing the column, using fixed-length padding. The unconditional failure of the obstruction on the good event is at most $2^{-3g/8}$ by enumerating messages. If conditioning on a fixed event of mass $\beta>0$, divide this upper bound by $\beta$. No claim holds for arbitrary further conditioning, for example revealing all the selected slices.
* There is a sequence of $J+1$ good columns such that at **each** new column, in **every** selected residual, vertices whose slices differ from **all** their own earlier slices induce treewidth $>w_*$. Predict with the lists of previous slices and use part 4. For a two-way pairwise version, sample $J+1$ independent columns and apply the one-prediction estimate to each ordered pair. The union bound $(J+1)2^{-p/2}+J(J+1)2^{-g/2}<1$ suffices. The pairwise version tests each other column separately. It does not assert a common intersection of the active graphs at different columns.

## 7. What is being bounded

For polynomial $P$ we have $LP<R$, and indeed $LP=o(R)$. One of the high-treewidth residual graphs uses only vertices of profile count $>P$. This contradicts the second hypothesis of Theorem A on any good column satisfying it. For the mean version sum (1) over good columns and divide by the number of vertices. For SP first allow the polynomial expansion of §2, decreasing the constant in the forbidden size exponent to ensure $L\le R^{1/4}$. Polynomial factors in $N$ fit because $\log R=\Theta((\log q)^2)$. This proves Theorem A.

There is an exact interpretation of the capacity. Over **any field**, on $A_v$ take the unital algebra generated pointwise by indicators of ancestor slices. Its vector space dimension is $P_v$. Every member is constant on each profile class, and multiplying the literals $f_u$ or $1-f_u$ isolates each nonempty class. This is also the minimum number of messages from a row holder that let a decoder recover the answer to **any one** ancestor membership query chosen after the message, given the column and vertex. Two different profiles cannot use the same message. Conversely send the class. Equivalently this is the exact maximum packing of nonempty subsets of $A_v$ pairwise separated by some ancestor test constant and opposite on the two sets, witnessed by singletons. Restricting to hard pools can only decrease that packing. The **linear** rank of the generator matrix can be much smaller than this dimension. For example $t$ independent bits have linear rank $t$ on the full cube and generate dimension $2^t$.

This identifies a precise obstruction to reuse for the ordered cuts. A pivot above a shared line must let some later demand at the line escape its slice. In particular the following are sufficient for the size conclusion, regardless of treewidth.

* If every descendant slice is contained in every ancestor slice, there is at most one profile per vertex. More generally, if there are at most $b$ nonconstant ancestor traces at each vertex, $P_v\le2^b$. In SP, on the state slice all inequalities still stored hold. Only distinct inequalities in the union of ancestor stores absent from the state can contribute, so $b$ such inequalities give the same bound. A per-path bound needs a different proof, given below.
* If each ancestor trace on $A_v$ is a union of at most $b$ intervals in one common order for that $v,y$, then $P_v\le1+2bL$ by counting endpoints. Polynomial $b$ in $L,N$ suffices in (1), with a smaller constant in the size exponent. More generally a fixed number of such orders with polynomially many endpoints suffices by multiplying the cell counts.
* The high-profile induced graph test permits arbitrary exceptional vertices along trees or narrow separators **inside a graph of unrestricted treewidth**. One may also first delete edges under the patch rule and test the resulting graph and its profiles. The polynomial lower bound on forced treewidth by itself would say nothing on a grid of side $m$.

Thus charging merely the number of uses of a premise would miss even the case of unlimited reuse with one common row order. The exact characterization concerns the resource used by this argument. The argument gives no converse from large dimension to a small proof.

### 7.1 A sharper rank bound and a path of lost inequalities

The following tests apply even when profile counts can be exponential in the number of independent membership bits. At $v$ take the family of strict ancestor traces on $A_v$ and include $A_v$ itself. Let $b_v$ be the longest list of traces each contributing a new row outside the union of its predecessors. This is exactly the maximum number of strict increases starting from empty in the family of finite unions. Indeed at a strict increase at least one generating trace in the new union adds a new row, so choosing one at each increase works. Equivalently it is the largest order of a triangular submatrix with diagonal ones in the membership matrix, up to permutations. Use the new row at each step, or read the columns of the submatrix in the indicated order. In particular $b_v$ is at most the ordinary matrix rank over **every** field.

Retain in the ordered cut tree just the leaves using $v$ and their paths. At each branching node the retained children, in original order, give such a list. For a contributing new row use **any row of the witnessing pool at $v$** below that child. Its own pivot contains the pool and all earlier pivots miss it. A pivot equal to $v$ can occur only last and uses the all-one test. The same argument works if one demands a new whole pool at each increase. Thus
\[
          \nu_v\le\min\{P_v,\ (\min\{b_v,B\})^d\}.                         \tag{3}
\]
In particular Theorem A still holds with the second test applied to vertices of rank **greater than $\sqrt B$** in place of profile count greater than $N^K$. One can take any field or use $b_v$ directly. Indeed take $P=\lfloor\sqrt R\rfloor$ in part 3. The rank is taken on the **ancestor membership matrix at that column** with the all-one test included.

There is also repeated branching at different depths. For $\nu_v>\sqrt R$ put $b_0=\lfloor B^{1/4}\rfloor$ and $t=\lfloor d/8\rfloor$. The retained tree contains a subdivision of a complete $b_0$-ary tree of depth $t$, allowing the top to start lower down. To see this, if such a subdivision is absent, at most $b_0-1$ children at a node can contain subdivisions of depth $t-1$ and none can contain one of depth $t$. Induction on depth gives the leaf upper bound
\[
             \sum_{i=0}^{t-1}\binom di B^i b_0^{d-i}.
\]
Use zero for forbidden depth zero and at most one leaf at remaining depth zero for positive forbidden depth. The recurrence uses at most $b_0$ times the bound for the same forbidden depth plus $B$ times that for forbidden depth one less. The display is at most $2^dB^{3d/8}<B^{d/2}$ for large $q$. The subdivision is in the **tree of tasks**. Its branches can share proof vertices.

At each of the $t$ branchings along the leftmost branch, take the pivot $u_i$ of the first retained direction of the subdivision and a witness row $x_i$ below a later direction at that branching, in the pool at $v$. Then $x_i\in A_v$ satisfies all earlier pivot memberships and fails membership in $A_{u_i}$. Each $u_i$ is a strict ancestor of $v$. The pivots are distinct by these rows, and lie on one directed proof path to $v$ by concatenating the kept descent paths. For SP, $x_i$ violates some inequality stored at $u_i$. This inequality is absent from the store at $v$ and from all the earlier selected stores, since $x_i$ satisfies them. Consequently **one path to this very state** has at least $t=\Omega_{a,\eta}(\log q)$ distinct inequalities stored somewhere on it and absent at the end.

In particular for SP the second test of Theorem A may instead use the induced graph of states admitting such a path. If every path to every state has fewer than $t$ such distinct losses, no treewidth restriction is necessary. All these tests can be imposed together on the exceptional vertices by taking the intersection of the necessary properties, since they were proved for every vertex of multiplicity $>\sqrt R$ on the same column. The path statement does not count occurrences of the same lost inequality multiple times.

## 8. Closing the grid

### 8.1 Affine grid on the whole cube

Take $z=\lceil\sqrt q\rceil$. Use zero-based digits in this construction. Code a row by the $z$ residues of its first pointers modulo $q$ (subtract one from each pointer first). Code a column by the colors at $z$ fixed distinct cells in the star band of position $z+1$. Split the pointers there into four equal bands $0,1,2,*$. For each row code, rank the star rows from zero by the remaining pointer digits. They consist of the first $z$ quotients by $q$, the within-band digit and all later pointers. This is a mixed radix rank. There are $|X|q^{-z}/4>m^2$ star rows per code.

The $m$-square grid at $(i,l)$, indices starting at zero, uses matching codes and ordinary bands except $(i-l)\bmod 3$, plus star ranks $\le mi+l$. Children increase one coordinate by one. Use open exits at the last row and column. Each interior child has a private entire ordinary band at the parent since the children omit the two different allowed bands. All stars present stay present. The full square graph has treewidth at least $m-1$. With the specified stops we use only the interior square, since the last corner is unreachable and can be omitted. In a tree decomposition the bags meeting any union of one row and one column form a connected subtree. These crosses pairwise intersect, so their subtrees have a common node (root the tree and take a deepest highest node of a subtree). Fewer than $m$ vertices miss some row and some column. Even the interior square alone therefore needs width at least $m-2$.

Here the grid can be made literally of falsifications of two-affine-atom lines. Write $a,b$ for row and column code integers in base $q$. Extend each digit affinely as a sum of its possible values times the selector or color bit. Extend the rank the same way, using the within-band digit for every band. Define $t$ to be that extension **plus $m^2$ times the number of ordinary selectors set at position $z+1$**. Thus no excluded ordinary row can pass as a small star rank. For $c=(i-l)\bmod 3$ let $s_c$ count selected bits of position $z+1$ in the ordinary bands other than $c$. Choose an integer $U>\max(m^2,\max_{\rm cube} t)$ and $V>4(m+1)U$. Test
\[
             -mU\ \le\ V(a-b)+t-Us_c\ \le mi+l.                         \tag{4}
\]
Even off the crossing this is equivalent to code equality and either $s_c>0$ or $t\le mi+l$. Hence coverage by the two children holds on the **entire Boolean cube**, since each eligible ordinary band remains eligible at one child. Integer interval membership is falsity of the disjunction of its two strict exteriors expressed with unit shifts. To enter, split the cube at the lower endpoint of (4) for $(0,0)$, then split the remaining ray at the upper endpoint. The two exterior rays are additional exits. These are legal binary semantic inferences. There are $\Theta(m^2)$ distinct grid predicates because of the star ranks.

At a fixed column, all grid membership bits together distinguish at most $m^2+5$ classes on **all** rows. The bits are determined by match status, band and star rank truncated at $m^2$. Adding the two entrance splits costs at most a constant factor. Jointly the slices over columns need just the one code, although their diagonal order is $q^z$. For the profile argument this grid has very little capacity despite its width. For the prediction argument a predictor knowing the code determines all slices. The code fits the side-message budget in §6. The ordinary bands have empty core and spread $m/q$, which is smaller than the $r$ of §3. We do not substitute them into (2) at that larger parameter.

### 8.2 Exact boundary reductions

Let $S(m)$ be minimum search size for the full crossing at fixed $q$ with the given comparison width at least two, and $G(m)$ minimum size including this prescribed entrance and grid with all exits closed by answers. Then
\[
                   S(m)\le G(m)\le S(m)+O(m^2).
\]
For the upper bound send **every** exit to the same fresh copy of the full solver, by containment. Restricting to the whole rooted problem gives the lower bound. The identical statement holds separately for Boolean-semantic width-two proofs of the 4-CNF by (4), using the contradiction line of an existing refutation as the common premise. Repetitions are allowed. This says exactly why the number of exits alone cannot multiply the required size. It gives no polynomial solver for the original formula.

The class extension is strict even for actual refutations of the original formula. Close all exits by a shared exhaustive tree on the Boolean variables. Each node tests a prefix assignment, representable by a single sum of literals. At a full assignment use any input clause it falsifies as the sole premise. On the crossing the ancestors in the tree portion are nested along one path, giving at most $N+2$ patterns even at an input occurrence whose slice may widen. Use fresh input occurrences. Together with the grid and entrance this gives only $O(m^2(N+2))$ profiles at any vertex, with treewidth at least $m-2$. This example has large size, as the lower bound requires.

In fact even a continuation of **one** ordinary band at **one** exit on **one** fixed code contains a full product with pointer alphabet $m'=m/q=q^{a-1}$. Pick $m'$ choices at every position inside the band and the code, leaving all combinations. The code cells are outside the chosen cells. Fix all external colors consistently with the code. All colors of the smaller array are free, and answers restrict to its genuine collisions. Thus a continuation costs at least $S(m')$ for comparison search, and the same search lower test applies to a continuation by proof lines. Conversely the full solver works for this exit. These inequalities do not identify proof complexity with comparison-search complexity.

Apply Theorem B on the smaller array. Its good-column conclusion holds conditionally for **every** fixed assignment of the external colors giving the code, hence after averaging as well. The original line orders restrict to orders, and the smaller profile counts cannot increase under row restriction. Conditional on a fixed code one may take the conclusion simultaneously at all ordinary bands of all exits by a union bound over $O(m)$ choices with the smaller exception exponent, then average over the code. Use the smaller array's parameters and size hypothesis here. The result forces the new reuse **below** the boundary, even if every exit points to one continuation. It also works with separate continuations chosen for the codes if each is correct on the specified conditional product. An exterior or a boundary node itself cannot be declared an answer merely because many such demands agree.

In particular a continuation whose own ancestor profiles stay polynomial, even with a new order at every vertex and unlimited grid width, requires superpolynomial size. Against the original open grid the cut-out proof fails at the precise place identified in §5. Against a proposed closure by more grids sharing one code it succeeds, regardless of the number of paths, whenever the size and capacity bounds hold.

### 8.3 A closed polynomial control and an inflation test

Keep the 4-CNF and **add unit clauses** forcing color 1 at every cell of positions 1 and 2. This strengthened 4-CNF has a polynomial Boolean-semantic width-two refutation containing the exact grid. All exits can use the same two children, testing zero versus positive selector sum in position 1. Here and below tests describe **falsity** sets.

* For zero sum in position $i$, use the final OR unit failure or the predicate that the prefix output is one with all selectors through that prefix zero. At each preceding step use the failed gate clause $v\lor w\lor\neg d$ or the analogous shorter predicate. At prefix length one the latter is empty if the first selector itself is used. These are intersections of at most two halfspaces.
* For positive sum split by halves of the selector range with positive sum, down to a single selected cell. Then use zero sum in position 2 or this first selection together with positive sum in position 2. Repeat the halves, carrying the first selection, reaching a pair.
* At a pair use failure of the first extra unit or the conjunction of both selections and the first required color bit. Then use failure of the second extra unit or the collision input failure. Conjunctions of specified bits here are a single sum test. Every split covers on the entire cube, with $O(m^2)$ vertices sufficient. The zero-sum routine for position 2 may be shared.

On the conditional crossing fixing those two positions to color 1, all original rows remain and the grid code is still uniform. Every terminal actually used there is an **original collision answer**. In an ordinary matched band a single answer covers at most $(m/q)^{-2}$ of its rows by independent pointer coordinates. There are many indispensable local routes and a large answer-cover cost, yet a single map giving each row its first two cells is always valid on this promise. It can cancel them all. The promise is extremely rare under the original law, as required by (2). On unrestricted columns the added unit failures are essential to the construction.

One can even inflate the raw profile count of the closed control. Insert layers of two complementary tests for successive binary digits of the unrestricted later pointers, using an affine digit sum tested for zero versus positive. Give each vertex both tests of the next layer as children. Feed the entrance's first two alternatives from both final tests, replacing the old full root by the new full root. Coverage holds off the crossing too. With one-hot selections, at every grid vertex all digits of the $k-z-1$ later pointers are ancestor tests, realizing at least $m^{k-z-1}$ profiles on an ordinary band. These choices reconverge without affecting the solver. Thus raw dimension can be inflated even on a polynomial closed high-treewidth proof. It is the **necessary** use on many hard residuals under closure, together with the cross-column requirement, that survives this control.

### 8.4 Independent instances

For $t$ disjoint copies joined by conjunction, a falsified clause of **any** copy suffices. One copy's refutation works unchanged. Even on a product of hard column laws, routing every root row to that copy is sound. For the task of returning all $t$ answers, fixed maps on the separate arrays with fixed rainbow pools do obey the product bound $2^{-tp}$ by (2) and independence. This statement requires the output for every array and genuinely separate color coordinates. A single proof of a conjunction has no such obligation. On the grid repeated uses of the same map have joint success exactly its one success event. Neither the number of uses nor distinct pointer subsets supply independent colors. Section 6 instead requires changes at many columns for one proof while keeping all possible cancellations in play.

## 9. Six attack and referee cycles

1. **Multiply private exit costs.** The affine embedding and the common-premise closure of §8.2 disprove this count. Even coverage on the entire Boolean cube does not force disjoint continuations. The smaller full product survives at a single exit.
2. **Multiply conditional probabilities.** Repeated bands can be identical events. Independent copies with an OR of possible answers are equally unhelpful. The greedy estimate of §6 removes a success set before selection and pays for every address. It bounds fixed predictors, with the explicit mass loss on conditioning.
3. **Count paths or row arrivals.** Widening through a child can reintroduce rows thrown away many steps earlier. No claim that arrivals equal slices survives this attack. The signed clips in §5 persist across the entire descendant problem. The earlier sibling pivot supplies the separator. A common ancestor need not distinguish the two sibling roots.
4. **Use the first costly vertex once.** Its entire cost could sit in one common descendant. Iterating on the complementary rows and checking the glue under a *single* extra bag forces $B$ different demands. Leaving even one open, unjustified input invalidates the earliest-choice step. The decoder budgets $(B+1)D$ signed slices for a whole branch of clips.
5. **Hide width in the encoding.** A huge joint prediction word could have a huge arbitrary processing order or subset of active entries. Times are part of every word. All slots generate marks. Neither an active subset nor an ordering of different branches is a decoder input. Both missed routes and the three patches are counted at their actual scales in §4.2. This works even if the hard graph itself is chosen after observing the column.
6. **Infer sufficiency from ranks or closure alone.** The closed control of §8.3 defeats raw path, answer-list and inflated algebra-dimension tests. It is a control for a relaxation, with specified extra axioms. For the original problem the next missing step is to rule out, or compress, the simultaneous ordered separation of hard pools **and** the rapid variation of slices at the same reused high-width vertices. The theorem does not bound this capacity for unrestricted width two. In particular arbitrary real row orders at many ancestors can distinguish exponentially many profiles. Unrestricted stored contexts can also exceed the dictionary budget.

No separation of complexity classes follows here.

## 10. Reproduction

From the repository root run

```sh
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -W error -B rhofloor/sketches/blueprints/seam_48n_high_treewidth_reuse_and_open_grid_dag_rcp/probe_seam48n.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 7 python3 -O -W error -B rhofloor/sketches/blueprints/seam_48n_high_treewidth_reuse_and_open_grid_dag_rcp/probe_seam48n.py)
```

Both runs exited zero with empty stderr and byte-identical 677-byte stdout, SHA-256 `aa870fbade0ba476046a50275eeed867d9eaf60f2a80b8b29db42c9de8505778`.

```text
cuts vertices=2192 tasks=4 shared_grid=36 charges=530 distinct=362 private=200 cross_tests=3969 mutants=3
affine entrance=8192 interior=168750 private=4500 duplicated_child_failures=1800 unshifted=2
closed cube=65536 prefixes=384 pair_routes=262144 collisions=65536 units=196608 missing_second_unit=65536
prediction pairs=262144 trim_sensitive=16 gains=79,77,69,67 residual_max=45/512 inflation=512/45
slots decoded=2560 padding_changes=575 deeper_losses=131
rainbow columns=6561 disjoint=2401/6561 repeated=7/9 fourth=1155/512
rank matrices=4096 strict=204 full_triangular=2316 leaf_sets=65536 maxima=0,1,5,11,15,16
scales cases=54 transitions=4044 min_depth=85
PASS seam 48N
```

The cut test uses exact singleton-answer costs at three thresholds on a closed finite set DAG. Each of four disjoint clips retains the entire $6\times6$ grid. Boundary vertices there also connect along the boundary, with missing rows covered by private continuations. Deleting signed exclusions repeats pivots. The affine test detects a duplicated child and separately detects the two entrance errors if ordinary selectors lack the rank offset in (4). The cube test enumerates the two selector and two designated color-bit vectors, checking the OR gates separately. The missing-unit count concerns a removed proof branch. The prediction test maximizes over all binary predictions on nine vertices with either of two trims and width-zero success. The conditional inflation is real. The mark test reconstructs slots using ancestor bags only. The rainbow test compares fresh and repeated labels. The rank test checks every binary $3\times4$ matrix and all leaf subsets of a complete depth-four binary tree. The scale test uses $\log q=2048,3072,4096$, $a=15,16,32$ and $\eta=1/2,1/4,1/8$, using integer exponent bounds. Small tests check constituent implications and mutations. The asymptotic lower bounds rely on the proofs above.
