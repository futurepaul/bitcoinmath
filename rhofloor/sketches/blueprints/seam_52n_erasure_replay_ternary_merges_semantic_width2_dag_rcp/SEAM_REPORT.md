# Seam 52N · Reversing local deductions on the pointer–color crossing

Stage 1, base `6dd4c0d`. [Exact finite checks](probe_seam52n.py). All logarithms are binary. The starting points are 50N `c79a9cf` loops 1–4 and 51B §2, [brief](../../meta/round51_b_mining_past_rl_crust/SOLUTION_BRIEF.md) and [peeler](../../meta/round51_b_mining_past_rl_crust/peel.py). The estimates below give the details needed from 47N §4, 48N §4.1 and 49N `cb14343` §§2,4,6.

## Results

Take a sufficiently large power of two $q$, $k=q+1$, $H=1+\log q$, $m=q^a$ for fixed integer $a\ge16$, and $L$ proof vertices. Ignore coefficient bits. Fix any $0<\epsilon\le1$.

* **Fixed replay.** On the pointer–color 4-CNF, binary Boolean-semantic width-two DAG $R(\mathrm{CP})$ with a unit-propagating extraction, and stored-context DAG SP of width three with unit-propagating leaf exclusions, both require
  \[
                    L>q^{(a-2-\epsilon)k}.
  \]
  The same bound holds with $2^d L$ on the left for $d\le k\log q$ common guard signs. This includes all contradictory renamable Horn extractions, arbitrary sharing and real coefficients. The ternary and quaternary words can be essential. Loop 2 charges a **single common deletion** for rounding all guard cuts. Exact guard advice at the old precision would lose a power of $q$ in the choice of spread at the top of this range.
* **An unconditional syntactic subclass without a propagation test.** Keep the lines with at most one atom (for SP, stores of size at most one), the root and all terminal vertices, including LP leaves. Suppose each retained nonterminal has at most $b=O(q^\beta)$ distinct first retained successors through the omitted graph, for fixed $0\le\beta<a-2$. Then $L>q^{(a-2-\beta-\epsilon)k}$ for $\epsilon<a-2-\beta$. All intervening semantic rules can be arbitrary, even non-Horn. The size of a region, degrees of sharing and its treewidth are unrestricted. This applies beyond the indicated widths. It also holds with column-specific covers as in loop 3.
* **Changing the deduction order for every column.** Even assigning arbitrarily many column-only signs for free, if propagation refutes on half the columns, $L>q^{(a-2-\epsilon)k/2}$. A more general test permits repeated failed-literal deductions, learned pairs, and semantic rewiring. Pair states pay the induced matching of just their simultaneous demands. For a fixed bounded-fan-in schedule made of $O(L)$ singleton or pair states with demand matchings $\le q^{\gamma k}$, the exponent is $a-2-\gamma-\epsilon$. With no schedule at all the dictionary of **all** singleton and pair states gives exponent $(a-2-\gamma-\epsilon)/4$ under the corresponding matching condition. See loops 3–4 for precise quantifiers.
* **Sharp local obstruction.** After propagation, the smallest contradictory residual with satisfiable binary part has **three live signs and five words**, four pairs plus one triple being possible. There is a closed width-two proof with an impossible triple of actual threshold signs. A second closed proof realizes the same minimum even after adding **every** impossible or individually input-failing word of length at most four before propagation. A third proof attains the same minimum with no forced literal in its binary part, even under that saturation. A chain needs exactly $n$ static propagation guards, even allowing the binary test after propagation, but closes by a sequence of three-child singleton covers. This distinguishes the deductions on the given presentations.

These are lower bounds for specified proof systems and tests. The unrestricted width-two bound on this formula and the unrestricted width-three stored SP bound remain open here. [GGKS Question 10.1, p. 23](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) asks for a lifting theorem for DAGs of intersections of triangles, a broader objective even than the first of these two bounds.

## Loop 1 · What is reversed, and when one sign suffices

At each of $k$ positions require some selector among $m$ cells. At each cell require some color among $q$. Encode positive ORs by prefix gates $d=v\vee w$ with $\bar v\vee d,\bar w\vee d,v\vee w\vee\bar d$ and a final unit. Forbid both selectors and both corresponding bits of any one color at two cells in different positions. Choosing a selector and a color proves inconsistency by pigeonhole. There are $\Theta(q^2m)$ variables and polynomially many input inequalities, each a clause literal sum at least one. On $X=[m]^k,\ Y=[q]^{km}$ set selectors and colors one-hot and evaluate the gates on their respective sides. Only collision clauses can fail. Write $K_x$ for the selected cells and $U=|X|=m^k$. A search state is a set of crossing pairs. Children must cover the state, may overlap and may extend outside it. A terminal gives one input failed on its entire set.

A sign and its opposite are complementary Boolean truth sets, named consistently across the proof. On the crossing either truth set of an affine test is $f(x)>b(y)$ with real scores, by finite tie adjustment. Each takes a prefix of a fixed row order, using a reversed order for the opposite. A word $W$ is a conjunction of signed literals. Discard inconsistent words and repeated literals within words. Require one original certificate per ban of $W$.

1. The realization is empty.
2. One specified input fails throughout.
3. All realizations belong to the root of a fixed search of at most $M$ vertices with one comparison per internal state and binary fan-in toward the premises.

The first two can also be treated as searches of constant size. A formal contradiction covers all abstract sign valuations by banned words. Actual realizations need not realize every formal valuation.

For $R(\mathrm{CP})$ use at most two premises, each line a disjunction of at most two inequalities. Start with input inequalities, boxes or Boolean tautologies, end with the empty disjunction. At each inference take all falsity signs of the conclusion and one true literal from each premise, in all ways. These words of length at most four are impossible by Boolean soundness. For a tautology use the falsity word. For an input use its failure sign with that input. A valuation avoiding the words makes every line true by induction, impossible. There are at most $2L$ sign names. Justified subwords or a contradictory subcollection also work.

For stored SP, start empty, split by complementary tests on the cube, and keep any subset of the old signs plus the chosen sign. Tests are closed affine inequalities in the LP, e.g. the two integer sides $az\ge c,\ az\le c-1$. Each leaf closes using the input inequalities, boxes and its own store alone. Forbid the signs of an infeasible substore at each leaf. Any valuation follows a path keeping only true literals, so this too is a formal contradiction. To use larger path-dependent families one would have to price all the signs, certificates and slots actually needed. Width three suffices for arity three. A larger store with such certificates works equally well. Retain the original inequalities for each LP witness even if the names agree only on the cube.

Indeed a nonnegative combination of the slacks equals a negative constant by linear elimination (pair lower and upper bounds, keep independent inequalities and expand the final false constant backwards). Write it as $I+S$, with $I$ the inputs and boxes and $S$ the substore. Its word implies $I<0$. Widen to that entire comparison and recursively split the sum in two. A negative sum needs a negative summand, and box terms cannot fail on the crossing. If there are no input or box terms the word is empty in realization. Collecting multipliers gives $M=\operatorname{poly}(q)$ per leaf. This is the only use of the real relaxation.

### Exact formal criterion

Fix guards, a valuation $\Gamma$ on them and the original words. A force $\ell_i$ uses $W_i=A_i\cup\{\bar\ell_i\}$ with $A_i$ among guards true on the branch and earlier true literals. Require a fresh variable. End with a word all of whose literals are true. This is ordinary unit propagation (UP) on the negated words. A consistent partial valuation is **stable** if each word either has a false literal or has at least two unknowns. A total stable valuation is a model.

There is a refuting trace exactly when no stable extension of the start exists. A stable extension must agree with each force by induction, and exhaustion without conflict supplies such an extension. Consequently for a contradictory presentation the minimum static guard count is the transversal number of the sets of unknowns of **all** stable valuations. Missing such a set lets the adversary choose its fixed guard values. Conversely a stalled guarded branch supplies a missed set. This is a signed condition. Counting occurrences in the unsigned hypergraph alone loses the false-literal alternative.

Reverse a trace on the crossing. Write $G$ for the branch region. Store $G\cap[\bar\ell_i]$ and at the final conflict store $G$. For a reason with antecedents $A$, cover that state by its original certificate and
\[
                    \bigcup_{\ell_j\in A\setminus\Gamma}
                           \bigl(G\cap[\bar\ell_j]\bigr).               \tag{1}
\]
Either some earlier true literal fails, or all antecedents hold and the original word holds. In the latter case drop the branch context only on entry to the certificate. The conflict uses the same rule. If a binary graph is desired, first separate the certificate and the union, then split the union by a binary tree of subunions. The empty set needs no continuation. With $s$ names and arity $w\le4$, including the initial guard tree, the size is $O(2^d(s+1)(M+w+1))$. Every subunion on a fixed branch uses at most $w$ single-sign lists once its guard region is fixed. One can keep the bounded fan-in rule directly in the sweep.

This criterion is exact for the one-original-reason, earlier-singleton trace just defined. More generally, for such a single reason to cover a fresh failure sign modulo earlier failures on **formal** valuations, every completion keeping the earlier literals and the failure sign must contain the word. Its letters can only be those fixed literals, giving a force or an earlier conflict. A cover by several simultaneous reasons or on actual crossing points alone has more power.

**Attack.** Never use a certificate on the shortened word without the erased requirements. Changing the guard value can destroy the certificate. The probe checks every abstract valuation, including valuations off the selected branch. Nor does a semantic proof automatically yield UP. Even a contradictory 2-CNF with no units stalls. The two opposite implication paths of 50N solve that case separately.

## Loop 2 · Paying for columns, pools and guards

We give a sweep that allows different edges at each column. It is useful to separate the cost of **which rows are stored** from the choice of children.

### Column estimate

Use $1<r<m$, $R=\lfloor r/64\rfloor$, $p=\lfloor R/(256qH)\rfloor$ large. A pool is a fixed uniform row set $P$ containing a common core $Q\subseteq K_x$ of at most $q$ cells with
$\Pr_{x\in P}(T\subseteq K_x\setminus Q)\le r^{-|T|}$ for each nonempty pattern $T$. A fixed partial map labels rows by subsets of $K_x$ of size at most $q$. Validity means a collision in **every** assigned label. If the map covers at least $1/64$ of the pool, then for uniform independent cell colors
\[
     \Pr[Q\text{ rainbow and map valid}]\le 2^{-p}.                  \tag{2}
\]

For completeness, condition on specified distinct core colors. For each covered pool row prescribe an injection of its residual label into colors avoiding the colors of the label's core part. It fits since the label has size at most $q$. The distribution of these sets of (cell, color) pairs for a uniform covered pool row is $R$-spread, in the reciprocal convention above. This follows by projection to cells and $64r^{-t}\le R^{-t}$ for $t\ge1$. Inconsistent pairs have zero mass. Hitting one whole prescription refutes validity.

Here is the fragment argument of 49N §6, following the idea of [Park–Pham §2](https://arxiv.org/pdf/2203.17207). Use independent Bernoulli rounds on the pairs of density $\rho=256/R$. In one trial use $H$ rounds with successive size bounds $l=q,q/2,\ldots,1$. For each current fragment $A$ take the first support member $B\subseteq A\cup W$ for the new sample $W$, in fixed order. Replace $A$ by $T=B\setminus W\subseteq A$, discarding its mass if $|T|>l/2$. Merge without renormalizing, so the spread bounds persist. Each retained fragment together with the samples to date contains an original prescription by induction on $B$.

For lost mass encode $Z=W\cup T$. The first support member in $Z$ is still $B$ since $B\subseteq Z\subseteq A\cup W$. There are at most $2^l$ possibilities for $T\subseteq B$, then $W=Z\setminus T$. The probability of this $W$ is at most $\Pr[W=Z]\rho^{-|T|}$, and the charged mass of fragments containing $T$ is at most $R^{-|T|}$. Conditional expected discard is at most $2^l(\rho R)^{-l/2}=8^{-l}$. Summing gives less than $1/2$. Failure loses all the mass since the final retained fragments are empty. Take the union of $p$ independent trials. It has density at most $pH\rho\le1/q$ and failure probability at most $2^{-p}$. Raise density to $1/q$ and replace the bits at each cell in turn by one uniform color. Conditional on all other bits the hit event is constant or an OR on $j$ colors, since a prescription uses each cell once. The probability changes from $1-(1-1/q)^j$ to $j/q$, never decreasing. This proves (2), also after averaging. No independence across proposed maps or repeat visits to a pool was used.

### Ordered slots, with arbitrary local choices

Use at most $2^{p/16}$ advice values. For each, prearrange a sequence of slots. A nonterminal slot has fixed lists (ordered subsets of rows) and a menu of unions of their prefixes, including the representations. A terminal can use the fixed pair of cells from an input collision on all rows selecting them when the colors are as claimed, and the empty map otherwise. Other inputs have empty failure sets on the crossing. Count empty choices too. Put $b\ge2$. Per advice let each of $U$, slot count, list count $J$ and **total** menu count including terminal variants be at most $K$ with
\[
     16(b+1)\log K\le p,\qquad J r^k\le U/4.                       \tag{3}
\]
On a successful column choose advice, active slots with one target each and at most $b$ earlier active children per nonterminal covering its target. One active root must cover at least $U/2$ rows. Targets here are exact unions. Terminals are correct on the selected targets. Neither the edges nor activations need be guessed by the advice. Then success has mass at most $2^{-p/2}$.

Process slots in order, with one common marked set per advice. Sweep each list after deleting all earlier marks. At a row look for any core $Q\subseteq K_x$ of size $\le q$ and a witnessing pool of at least $r$ available rows in the prefix through this row. The pool need not include the row. Fix choices by enumeration. Mark failures **after completing the list**. If the failures $S$ numbered more than $r^k$, maximize $r^{|T|}|S_T|$ over cell patterns, with $S_T$ the failures containing $T$. The empty pattern beats $r^k$ so $|T|\le k-1=q$ and $|S_T|>r^{k-|T|}\ge r$. Comparison with extensions gives the required spread. The last failure in $S_T$ would qualify, impossible.

For each represented union take the first proposal available on an active prefix in fixed priority. The resulting fixed map covers the union outside all marks through this slot. Include every pool, the full pool $(X,\varnothing)$ and all priority bundles of up to $b$ menu maps in (2). The full pool qualifies since $r<m$. There are at most $1+JU$ pools and $(K+1)^b$ bundles per advice (pad by empties). For $K\ge2$, the total log count is at most $p/16+1+2\log K+2b\log K<p/2$. Test only pairs meeting the coverage condition.

Outside that exception each selected proposal is valid by induction. Its pool lies in the active target and avoids marks made before its sweep, in particular all marks through each child. Thus the selected valid child maps together cover that pool. A rainbow proposal would contradict (2). At the root the valid map covers at least $U/4$, again impossible by (2). This proof permits changing all local choices with the column. Reordering the sweeps themselves for free would change the earlier marks and invalidate the count.

### Coarse guards and exact exponents

For $d>0$ use a common order for each of the $d$ guard variables and reverse its membership for the other polarity. Round the actual prefix length down to a multiple of $h=\max(1,\lfloor U/(8d)\rfloor)$. If $h>1$ discard the next block of at most $h$ rows, if $h=1$ keep everything. The union of discarded bands has size at most $U/8$. Each retained guard truth is determined by the advice. This uses at most $(16d+1)^d$ advice choices. At every branch restrict (1) to the retained fixed row set with that valuation. Internal guard-tree states are fixed subsets too. Certificates can still widen to their entire roots. The root covers all retained rows. Bands are charged once here, never as an error at each small pool.

A convenient integer choice throughout, when $r<m$, is
\[
 r=2^{26}a(b+\lambda)q^2H^2,\qquad
 \lambda=\begin{cases}1&d=0,\\ H&d>0,\end{cases}\qquad
 p=4096a(b+\lambda)qH.                                             \tag{4}
\]
For $0\le d\le k\log q$ the advice log is at most $d\log(16d+1)=O(qH^2)$ and fits $p/16$ (zero at $d=0$). For the applications below $\log K\le16akH$ suffices and $16(b+1)16akH<p$. More explicitly $U=q^{ak}$, each comparison has at most $U+1$ cut lengths, the fixed replay uses $O(2^d(L+1)(M+1))$ lists and slots and at most this count times $(U+1)^4$ choices up to constants. We may assume $2^dL\le q^{ak}$, and $M$ polynomial for SP and constant for semantic lines. A single global order costs $(r/m)^k$. If $2^d L\le q^{(a-2-\epsilon)k}$ and $b$ is constant then
\[
       J(r/m)^k\le \operatorname{poly}(q)
                   \big(2^{26}a(b+\lambda)H^2/q^\epsilon\big)^k=o(1).
\]
This proves the first bound using (1) with $b\le5$ (or the binary subdivision). The rule is unconditional for the calculus requiring the indicated traces as annotations, without charging for them. It also applies whenever their existence follows from the following syntactic test.

**Horn test.** Complement any fixed subset of names. If every forbidden word has at most one negative literal afterwards, then the corresponding clauses are Horn. At a consistent stall set all unknowns false. A remaining word with at least two unknowns has a positive unknown and cannot be violated. Thus a contradictory family propagates to conflict. This also works with a different renaming per guarded branch. Arbitrary unate threshold semantics by itself gives no such global renaming.

**Attack and positive controls.** Use leaf inputs true and the negated root as one input clause on the original leaves of an AND tree. The tree control allows a long final input clause. Each gate sign is the threshold that all leaves below it are true. A binary gate gives the genuine word $x,y,\bar t$. A ternary gate gives $x,y,z,\bar t$ by inferring $\bar z\vee t$ from $x,y$, then cutting with $z$. The cut contributes no consistent new word. Every proper projection of each gate word is realizable. The same reasoning works with shared AND subcircuits when the relevant products are thresholds, with primeness requiring the respective independent witnesses. For three independent bits and $t=[x+y+z\ge2]$, any two true inputs force $t$ by a genuine triple. More generally a threshold on bits gives forward implications for sufficient input subsets. A length cap still applies, and reverse implications need their own test.

With a complete binary tree of $N=2^h\ge2$ leaves, deleting any one gate word leaves a model (set its output and its ancestors false). Making every presented word binary under **every** assignment to a fixed guard set requires hitting each triple. The exact cost is
$N/2+N/8+\cdots=\lfloor2N/3\rfloor$,
stopping with the last nonempty alternate gate level. Those levels have pairwise disjoint triples. Taking their outputs hits each omitted level as well. UP takes zero guards. There is no claim about other presentations of the same contradiction.

For a real width-three stored SP example take $x_i\vee h_i,x_i\vee\bar h_i$ for $1\le i\le3$ and both $D\vee v,D\vee\bar v$, $D=\bar x_1\vee\bar x_2\vee\bar x_3$. Query the $x_i$ in sequence, closing each zero branch on that sign alone and otherwise keeping the ones. The first pairs force $x_i\ge1/2$ in the LP. The last pair forces $\sum(1-x_i)\ge1/2$, so the last leaf closes on three ones. Any two ones extend with the third $1/2$ and all auxiliary bits $1/2$. Without the split on $v$ even two ones would close. The leaf words are three negative units and a positive triple. They propagate with zero guards and their binary subfamily has a model.

## Loop 3 · More than one reason, and free specialization by column

The following uses the same sweep without requiring a forward trace. Treat a target set as an obligation to solve all pairs in it. An already solved set can be used anywhere later. Allow a new target covered by up to $b$ earlier targets, including roots of private certificates. The cover can hold just at the current column. In particular the target can be one failed sign even when no single original reason would force it. A group of reasons may jointly cover the failure. Do not grant correctness to an open exit.

### Contracting regions

In the search orientation retain the root, the inputs and all single-comparison states (including empty or full constants). Keep all sinks, including empty tautology states. For SP replace each LP leaf by its private search root as necessary. For each retained nonterminal look along all paths until the next retained node. The set of distinct first retained endpoints covers the current state. Indeed for a given point one may follow a covering child at each step, and the finite DAG terminates. The same holds if one can pick at most $b$ such endpoints covering the state **separately at each column**, even using other strictly earlier retained sets when the inclusion is checked. Endpoints can be shared. Use one order per retained nonterminal and per private-tree comparison. Topological order suffices, giving $J=O((L+1)(M+1))$ and at most $O((L+1)(M+1)(U+1))$ representations. With $2\le b=O(q^\beta)$, (4) gives $r=O_a(q^{2+\beta}H^2)$. The same substitution into (3) proves the second bound. The implicit constants can depend on the fixed factor in the fan-in bound.

This system permits extended stretches of width two, arbitrary alternating polarities, and arbitrary triple storage between the retained states. It does not require a global bound on the number of stretches. Counting all connected components or all paths can badly overestimate the required parameter. The danger in the opposite direction is to count only endpoints reached by some favorable history. A cover must work for the entire retained state that one uses.

### Different traces at different columns

Allow all column-only signs to be set to their actual values, of either polarity. Their failure states are empty at this column. For example one can set all purely color-side tests, even exponentially many. Also allow use of any additional empty failure state detected at this column. Require UP conflict on at least half the columns after this specialization. Prearrange all input and private searches once, then $s+1$ rounds with a slot per signed literal per round and a full root after the rounds. A trace uses its $i$th force in round $i$. Each active failure state is one prefix and (1) is an inclusion with at most five children. The original reason is used at the actual column. No advice for column-only assignments, trace selection or edge choices enters (3). There are $O(L(M+1)+(s+1)^2)$ lists with $s=O(L)$, proving the stated half exponent. In particular it suffices that the specialization be renamable Horn there, since the original formula is formally contradictory.

**Attack.** An existential order per column need not be a common order. The probe gives three cyclic orders of forces with no single one-pass schedule on the three names. The replicated slots pay for the order. Choosing literal values that vary across *rows* at one column as if they were column-only would give nonempty failure sets and break (1). Column-specific choices always use the same prearranged slots.

## Loop 4 · Learned pairs and simultaneous routing on the reversed deductions

A single trial assumption $g$ may be introduced locally. In a trace under it store
\[
                       [g]\cap[\bar\ell_i].
\]
At the terminal conflict this proves the ban $[g]$. Stopping instead at the derivation of $t$ proves the ban $[g]\cap[\bar t]$. Previously solved singleton and pair bans may be used as original reasons, pointing to their earlier slots. The cover is again (1), now with $G=[g]$, and entering an older certificate discards the trial assumption. Iterate, with an arbitrary fresh choice of assumption each time. One can also make direct covers by several reasons, or use any semantic inclusion at that column. There is no bound on how many of the signs may occur as trial assumptions. Keeping two simultaneous trial assumptions and a fresh failure would require a different price.

Here are exact quantifiers for this use of 50N equation (1). Fix an ordered menu of slots, with one ambient state $A_v$ per slot, a single comparison, a conjunction of two comparisons, a constant or a terminal as above. For each successful column choose active slots including the full root, earlier children and a routing of **each row in each active ambient state** to one such child containing it. Each slot has at most $b$ chosen children at that column. At a nonterminal define $D_v$ as all pairs sent to it from any active slot, over **all successful columns together**. Demand the whole root there. Put
\[
 \mu_{A}(D)=\max\{|F|: F\subseteq D,\quad
     (x,y'),(x',y)\notin A\text{ for distinct }(x,y),(x',y')\in F\}.
\]
Even if the route, deductions and used states change at every successful column, subject to the count bounds in (3) and success mass $>2^{-p/2}$ one has
\[
                 \sum_{v\ {\rm nonterminal}}\mu_{A_v}(D_v)
                               >\tfrac14(m/r)^k .                   \tag{5}
\]
Private-search comparisons are counted here too. A priori the list and representation caps need only hold **under the negation of (5)**.

For clarity, the minimum number of row orders with prefixes covering $D$ inside a wedge $A$ is precisely $\mu_A(D)$. One order can take at most one matched pair by nesting. Write the two strict success inequalities $f_i(x)>b_i(y)$. On demanded pairs put
\[
 (x,y)\prec(x',y')\quad\Longleftrightarrow\quad
       f_1(x)\le b_1(y'),\qquad f_2(x')\le b_2(y).
\]
This is transitive by strict success at the middle pair, and comparability is mutual cross failure because the two failures cannot use the same coordinate. Color by longest chain ending at the pair. In a color each demanded row must precede every failure at its column. If there were a cycle it would lift to demanded pairs with arcs $(x,y)\to(x',y')$ when $x'$ fails at $y$. There is no two-cycle. In a shortest cycle consecutive arcs cannot fail in the same coordinate by transitivity of such failures through a successful middle pair. So a longer cycle alternates. For arcs $0\to1$ and $2\to3$ of coordinate $i$, either $b_i(y_0)\ge b_i(y_2)$ and $0\to3$, or $2\to1$. Both shorten the cycle. Topologically sort the rows and take maximal prefixes inside $A$. This handles ties and arbitrary optional pairs.

Take the union of these prefixes at a slot. Each retained pair was originally covered and the child it was assigned to retains it. This holds all at once, including on pairs added beyond actual arrivals. For each slot the maximal prefixes are a deterministic function of the two original cuts, hence at most $(U+1)^2$ representations even with many lists. Use the empty set for unused slots. The lists are fixed from the entire witness of success before testing (2). We never select a new set of orders independently for a single sampled column. This proves (5) by (3).

For fixed $b$, $d=0$, take (4). A fixed schedule with $O(L)$ ordinary slots and $O(LM)$ private ones and $\mu\le q^{\gamma k}$ has total cost $O(L(q^{\gamma k}+M))$. This gives the exponent in the results for $0\le\gamma<a-2-\epsilon$. The condition concerns demand in the **reversed** proof, which can skip expensive original lines completely.

For the unscheduled version take a dictionary of the empty conjunction, all signed singleton sets and all signed pair intersections on the $s$ names. At each column start with the actual input and private-search roots. Iteratively add any dictionary member covered by at most $b$ previously available sets. This increasing closure is independent of the order of adding eligible sets. It succeeds if the full root is added. It contains the trial deductions just described for $b\ge5$, using the empty set as needed. For a force under $g$, the earlier states $g\land\bar\ell_j$ and the original or previously learned reason cover $g\land\bar\ell_i$. A conflict covers $g$ itself. This uses at most four earlier failures and one reason. It also includes the original width-two proof by its falsification sets, with no assurance on the prices. For a dictionary of $n\le1+2s+4s^2$ members, record one first addition per step and allocate $n$ rounds of $n$ slots, plus a common root and private searches. Thus $O((L+1)^4+LM)$ slots suffice. Require a choice of derivations and routes on at least half the columns giving the stated matching bound per occurrence (a bound per dictionary member aggregating occurrences suffices). Substitution in (5) proves the quarter exponent. For both versions under the respective short-size assumptions the slots are $O(q^{ak}\operatorname{poly}(q))$, the lists under the contrary bound are at most $U$, and the slot count times $1+(U+1)^2$ fits the $16akH$ log allowance.

**Attack.** A large matching may remain even on required pairs only. Equality of two codes realized by opposite comparisons is a full diagonal. Testing each column separately would always give matching at most one, which loses the obstruction. Nor is the two-coordinate lemma valid with a third moving test. On three rows the relation $x\ne y$ is the intersection of the three tests $1_{x\ne i}>-1_{y\ne i}$. The cyclic demands $(x,x+1\bmod3)$ have no mutual conflict but create a cycle of row precedences. Replacing (5) by a minimum over abstract implication paths without checking coverage would also lose the root obligation.

## Loop 5 · Sharp stopping sets on closed semantic proofs

Here “defeat both” means that **zero-guard UP stalls and the residual binary subfamily is satisfiable**. The latter includes all residual units. This is stronger than testing the binary subfamily only before UP. No arbitrary guards or arbitrary private solvers are included in this definition. Below we also test learning the backbone of a satisfiable binary subfamily. Size is measured first in live signs at a stall, then in distinct residual words. Auxiliary variables and number of lines of an embedding are reported separately. The finite examples use separate formulas and measure the power of the two methods on those presentations.

At a stall remove the satisfied words and delete fixed letters. Every remaining word has length at least two. With at most two live signs the full residual would be binary. With three, a pair covers two of the eight valuations and a triple one. At least one triple is needed, so four words cover at most seven. Even on more live signs the volume argument rules out four words, since a binary word covers a quarter of the cube and at least one word must be longer. The following five forbidden conjunctions attain the minimum.
\[
 \bar x\bar y,\quad \bar x y,\quad x\bar y,\quad yz,\quad xy\bar z .
                                                                    \tag{6}
\]
The pairs have the unique model $110$. The triple kills it. All five are essential (the pairs have private witnesses $000,010,100,111$ in order). With $x$ fixed either the first two reasons conflict or $y$ is forced and the last two conflict. Thus one guard is optimal. The probe enumerates all subcollections of size through five from the 12 pairs and eight triples. At size five exactly 96 work with one triple and 44 with two. A different extreme, all eight triples, needs two guards for UP (one leaves all four pairs and no unit), or one for UP followed by the binary test. That last control alone would give no semantic embedding.

### A prime threshold triple

Use raw bits $x,y,c,h$ and the new name $z=[2x+y+c\ge3]=x\land(y\vee c)$. Take the input $\bar h$ and the four clauses $h\vee A$ for $A=x\vee y,x\vee\bar y,\bar x\vee y,\bar x\vee\bar y$. Each input is one inequality. From the flag $\bar h$ and the respective inputs infer
\[
       x\vee y,\quad x\vee\bar y,\quad \bar x\vee y,\quad
       \bar y\vee\bar z .
\]
The last inference uses $z\Rightarrow x$. Cut the first two to get $x$, then the third to get $y$. Infer $z$ semantically from $x,y$, and $\bar z$ by the last line and $y$. Cut to falsity. All cuts here with complementary pivot and no added content give only inconsistent words. The input units and other inferences leave exactly (6) after peeling. The last positive inference has a truly impossible triple. The three pairs of $110$ occur, using for example $111,100,010$ in sign coordinates.

Even adding every impossible or single-input-failing **pair or unit** on this proof dictionary leaves the stall and a binary model. Set all input signs true and use $110$ for $x,y,z$. For two live letters of this model the pair occurs with either value of $h$, so no one input always fails. With $\bar h$ fixed each live literal permits at least two different underlying $(x,y)$ pairs. With one positive $h\vee A$ fixed and a live literal one may use $h=1$ or use $h=0$ and satisfy $A$. Thus neither polarity gets forced by the new pairs. With only input flags, any two and any third input can hold together. The probe checks all these statements by truth masks. Full arity-four saturation would be a stronger demand, for example $\bar h,x,y$ already forces a particular failure.

### The same minimum under full short-word saturation

Use independent raw $x,y,z$. For each of the four binary clauses $A$ in the preceding display (including $\bar y\vee\bar z$), take a fresh switch $h_A$ and two named inequalities $H_A=\bar h_A,\ C_A=h_A\vee A$. Add one more name $G=\bar x\vee\bar y\vee z$. For each of these nine flags $F$ take **two input inequalities** encoding the clauses $F\vee v_F,F\vee\bar v_F$, with a private raw bit $v_F$. Here $F$ expands into its literals, so input width is at most four. The bare switches and split bits need no separate names unless they occur as atoms.

Derive each flag from its two inputs, each binary disjunction from $H_A,C_A$, then $x,y$ by the same cuts. From $x,G$ derive $\bar y\vee z$ and cut with $y$ to obtain $z$. Finish as before. The word $x,G,y,\bar z$ is genuinely quaternary on the cube, with every proper projection realized. Its ternary residual after peeling $G$ is essential. The 37 lines on 16 raw bits have exactly 30 sign variables, counting 18 input signs, nine flag signs and three live signs. The extraction first forces all input signs, then all flags, leaving (6).

Saturate the original dictionary before propagation by every word through arity four that is impossible or on which **some one specified original input** always fails. This includes certificates that use a failed input other than the inputs mentioned by the word. Consider a surviving candidate fixing $d'$ live signs and at most $4-d'$ positive input or flag signs. To test impossibility or forced failure, also ask to satisfy at most one additional input. Project away the private split bits. A flag is now required only if explicitly present or if **both** split clauses are required. Even with that one extra input, each required flag costs at least one of the originally fixed signs. Project away each switch. It imposes its binary clause exactly when both flags are required. Hence at most $j$ binary clauses and $g$ copies of the last ternary condition are required, where $g\in\{0,1\}$ and
\[
                         2j+g\le4-d'.
\]
For $d'=0$ these cannot cover the eight assignments by their failures. For $d'=1$ even a pair and the triple exclude at most $2+1$ of the four completions. For $d'=2$ one binary clause can exclude both completions only on its own banned pair, and the ternary condition alone excludes at most one completion. For $d'=3$ only the ternary condition can obstruct the assignment. Thus there are no additional residual words. This proves robustness under the stated saturation, with the probe independently testing 45,450 compatible words including the empty word. If one granted an arbitrary private solver on every word, even the empty word of this tiny unsatisfiable instance could be solved. Minimality has to specify the allowed certificates.

### Strengthening the adversary to all forced literals of the binary part

There is a second optimum with **no binary backbone**. Even adjoining every binary consequence of the binary subfamily and repeatedly extracting all its forced literals between UP runs leaves this example stalled. Use
\[
          x\bar y,\qquad y\bar z,\qquad z\bar x,\qquad
                      \bar x\bar y\bar z,\qquad xyz .                \tag{8}
\]
The implication cycle leaves precisely $000,111$ and the two triples remove those endpoints. No letter is forced, though each pair of variables must agree. Guessing one sign propagates to conflict. Substituting equivalent variables *inside the triples* would solve it. That uses an additional inference beyond extracting forced literals.

There are exactly **eight** such five-word systems on three named signs. To avoid any forced literal the binary subfamily must leave at least two valuations, requiring at least two triples. Counting covered valuations then requires exactly three disjoint two-point edges of the cube and two singletons. The singletons must be opposite corners since no coordinate is forced. For each of four opposite pairs the remaining vertices induce a six-cycle with two perfect matchings. This also proves uniqueness up to signed permutation (interchanging two coordinates exchanges the two alternating matchings for the standard opposite pair).

For a closed realization use the same switch and split construction on
$A=\bar x\vee y,\ B=\bar y\vee z,\ C=\bar z\vee x$
and the two extra flags $G_+=x\vee y\vee z,\ G_-=\bar x\vee\bar y\vee\bar z$. From $C,G_+$ infer $x\vee y$, and from $B,G_-$ infer $\bar x\vee\bar y$. These two inferences give the two genuine four-letter words with the corresponding flags. Cut $B,C$ to $x\vee\bar y$ and use $x\vee y$ to obtain $x$. Cut $A$ with $\bar x\vee\bar y$ to $\bar x$ and close. Again the complementary cuts add no consistent words. There are 33 lines, 14 raw bits and 27 signs. The preceding saturation argument now permits $g=2$. At $d'=0$ or $1$ the two extra ternary conditions together cover at most two assignments, and at $d'=2$ they can exclude at most **one** completion since the fixed pair cannot be both all-zero and all-one. At $d'=3$ only a single flag fits. The probe checks all 30,713 compatible candidates and recovers exactly (8).

### A linear guard cost, even with residual binary refutation

On $n$ blocks take raw bits $u_0,\ldots,u_n$ with inputs $u_0,\bar u_n$. On fresh $(x,y,z)$ in block $i$, put $a=u_{i-1}, b'=u_i$. Use one input clause per negation of the five words
\[
   a\bar x\bar y,\quad a\bar x y,\quad ax\bar y,\quad xy\bar z,
                              \quad yz\bar b'.                      \tag{7}
\]
Use the following closed width-two proof. Given $a$, use the first three inputs to derive the first three binary clauses of the earlier display, then $x,y$. From $x$ and the fourth input get $\bar y\vee z$, then $z$. From $y$ and the fifth get $\bar z\vee b'$, then $b'$. Cut the last output with $\bar u_n$. The extraction, after substituting the five input signs per block, gives (7) and the two endpoint units. These are the presented words for this guard calculation.

For any block left untouched by the guards on its three local bits, set the $u$'s true through its incoming bit and false from its outgoing bit onward. Set all local bits in preceding blocks true and all in following blocks false. Leave just that triple unknown. The residual is (6). Restrict this stable partial assignment to any guards outside the triple. UP stays inside the partial assignment. At that earlier stall a binary model is obtained by extending the partial assignment with $110$ on the untouched block. Indeed any still relevant binary word restricts to length at most two, and cannot become the triple of (6). This proves a lower bound of $n$, even if an unsatisfiable binary subfamily after UP counts as success. Guarding the $n$ variables $x$ suffices by forward induction through (7). If $x$ is false the first two words clash given $a$, otherwise the remaining three propagate $y,z,b'$.

In contrast the trial $\bar x$ immediately refutes once $a$ is known, so learned units suffice one block at a time. Even the trial wedges can be removed. Cover the state $\bar x$ by $\bar a$ and the certificates for the first **two** words of (7), since exactly one of $y,\bar y$ holds. Cover $\bar y,\bar z,\bar b'$ in order by the two respective earlier failures and the corresponding original certificate. This is a linear fixed three-child schedule with one list per state, independent of the geometry of these signs. The separation concerns static guards for the displayed UP and binary tests. Adding all semantic shortcuts or splitting the chain adaptively changes the problem.

## Loop 6 · A partial Beneš test, failure checks and the remaining bridge

Here is a Boolean example where the matching cost varies from one to the full diagonal even after simultaneous routing. It keeps a **compulsory** part of the expensive stripe on these edges. It is intentionally a small closed control.

Use four raw switches $s_0,\dots,s_3$, $S=\sum s_j$ and two binary codes $x,y$ of range $0,\dots,W-1$ for a power of two $W$. Treat $(s,x)$ as the row and $y$ as the column, and write $e=x-y$. The CNF consists of $S\ge1$ and four negative units. The code bits may be unused variables. Use search arrows toward premises. The mask of index $c$ is
\[
                   |e|\le W(1+S-2s_c).
\]
This is a two-comparison falsification set. Its only nonautomatic case is the switch vector with a single one in position $c$, where it needs equality. Any two distinct masks cover the whole cube. Use four layers on four wires with successive optional bit flips $0,1,0$. At layers $0,1,2,3$ use mask base $0,2,0,2$ plus the wire bit in position $0,0,1,0$ respectively, counting from bit zero. Each parent has children of distinct indices. The last states can point to the $S=0$ input failure and the state $S>0$, the latter covered by the negative-unit failures via successive suffix ORs. These covers give Boolean-semantic lines by taking complements, including the initial full root.

For $1\le t\le W$, first split into $y\ge t$ and $y<t$. From the latter go to $e<0$ or $y<t,\ e\ge0$. From this two-test state go to $e>0$ or directly to wire zero of layer two. All three exit rays $y\ge t,e<0,e>0$ go to the first pair of input wires. The diagnostic state **must** send the equalities with $y<t$ to the designated mask. At all ordinary transitions, including ray exits, send every success to a child where it passes automatically, preferring the first such wire in the indicated pair. These choices cover full ambient states, not just actual arrivals. For the designated mask the mandatory diagonal on its private switch vector has length $t$. Every other demanded row there passes at all columns, so the price is exactly $t$. Each other nonempty mask demand has price one. Every full mask has price $W$. A private row at $y=t$ when $t<W$ is optional on the designated entrance and is never needed by ordinary routing.

The probe uses five code values (a finite table restriction of a larger binary range) and checks the original ambient masks and the routing for every switch vector. For an unrestricted three-bit realization use $W=8$ and restrict the two codes to the first five values. The coefficient change from 8 to 5 leaves all restricted memberships identical. The exit rays and the two-test diagnostic also cost at most one list each, since $y<t$ is column-only. A global shortcut can discard the entire display and go straight to the final covers. Thus a local mandatory matching need not survive other legal proof graphs. This is the same distinction as the two downstream masks in 50N, now with a tunable forced part and a closed continuation.

### Attempts to remove the hypotheses

1. Propagating a semantic clause as if it were a unit is unsound. In (6) the satisfiable binary subproblem entails $x$ but has no UP force. Using the two opposite paths for an inconsistent 2-CNF does not extract that fact without a new proof. The cover by two reasons in (7) is such a proof in this example.
2. A parity gate on independent raw bits is not generally one affine comparison. The eight-triple table is a test of the formal decoder only. No XOR axiom or free coding of an arbitrary Boolean predicate as one sign enters the exponent.
3. A new trial sign per local deduction cannot be booked as a single global guard. Repeated trials here use actual two-test states, or a direct cover of the discharge set. Rounding exponentially many unrelated guards by the rule of loop 2 would overspend advice. A branch-dependent ordering of the lists has the same problem.
4. A common single-sign exit reached after many different histories does not by itself solve a region. There must be a cover on its entire claimed domain and a closed continuation. Width-three SP storing all previous query answers in the history for leaf LP tests would violate the leaf definition.
5. The unrestricted target would follow, for example, from a transformation taking every sufficiently short proof to a schedule from loop 4 with small **total** matching cost on more than the exceptional fraction of columns. Conversely any short solution has to fail this inequality for every such choice of closed routing, including shortcuts and the extra learned states. The missing result is a uniform upper bound on the least attainable cost, or a different argument charging unavoidable high-price pairs to distinct proof vertices. Neither the tiny stopping set nor the forced stripes prove that such a transformation is impossible. No assertion of an unrestricted lifting theorem follows.

## Reproduction and finite audit

During discovery `tools/gauge hunt rcp` left the unrestricted target open, `tools/gauge hunt sp` identified the width-two result and `tools/join match 50N` highlighted the reset issue. Direct `tools/peel` runs returned zero on the AND controls, one each on (6) and (8), two on the eight triples and $1,2,3,4,5$ on (7) through five blocks. For instance, from the repository root one can run

~~~sh
printf '%s\n' '{"words":[[-1,-2],[-1,2],[1,-2],[2,3],[1,2,-3]]}' | taskset -c 7 tools/peel
cd rhofloor/sketches/blueprints/seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp
taskset -c 7 python3 probe_seam52n.py
taskset -c 7 python3 -O probe_seam52n.py
~~~

The standalone script uses standard-library integer and rational arithmetic, explicit exceptions and no external data. Both runs exited zero with empty stderr. Stdout was byte-identical at 429 bytes with SHA-256 `8cfc0df289be5b74a7e085f0be41ca6e7dcab4a7adfd651c5be3fc06f744aa3c`.

~~~text
trees [(2, 1), (4, 2), (8, 5)]
minimum ([((5, 1), 96), ((5, 2), 44)], 8)
semantic (14, 10) (37, 30, 45450, 5) (33, 27, 30713, 5)
chains [(1, 17, 7), (2, 31, 12), (3, 45, 17), (4, 59, 22)]
SP 2187
wedge [(0, 6), (1, 27962), (2, 9792), (3, 128)]
network [(5, 1, 14), (5, 2, 15), (5, 4, 17), (5, 5, 18)]
seeds 1 1
columns 3 [Fraction(37, 64), Fraction(5, 8), Fraction(11, 16), Fraction(3, 4)]
budgets 36
mutants 27 22
PASS seam 52N
~~~

The trees line gives leaf count and syntactic guard optimum. The probe also reverses binary and ternary gates and a majority example, checks actual semantic inferences by truth tables, and exhausts the minimum search on formal words. The first semantic tuple counts lines and distinct extracted words. The next two count lines, names, saturation candidates and residual words for (6) and (8). The extra minimum count is for systems with no forced binary literal. Chain tuples count blocks, lines and projected words. Static guard minima are independently searched through three blocks and the cut witnesses checked through four. The SP count is the number of half-grid points for the slack identities, with explicit proper-substore witnesses. The wedge histogram compares conflict height with an independent set cover over row orders for every subdemand of each three-row table with coordinate cuts in $\{0,1,2\}$. Network tuples count code range, diagnostic threshold and sum of mask prices. The seed check sweeps two orders with common marks. The column line includes a cyclic scheduling control and exact hit probabilities through successive one-color replacements. The budget audit uses (4), three values each of $\log q$ and $a$, four fan-in and guard regimes and integer bounds on all logarithms. The last counts are deliberate rejections and distinct expected error labels. These finite computations check the constructions and accounting. The asymptotic results rest on the proofs above.
