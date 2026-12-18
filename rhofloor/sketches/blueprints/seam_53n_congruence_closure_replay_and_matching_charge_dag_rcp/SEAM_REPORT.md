# Seam 53N · Replaying equivalences inside fixed pools

Stage 1 on `a280bac`. [Exact probe](probe_seam53n.py) · [52N, especially loops 1, 2 and 4](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md) · [50N, loops 1 and 3](../seam_50n_crushing_benes_second_comparison_dag_rcp_sp/SEAM_REPORT.md). Logarithms are binary.

## Results

Use the pointer–color 4-CNF below, sufficiently large powers of two $q$, fixed integer $a\ge16$, $m=q^a$, $k=q+1$, $0<\epsilon\le1$. Count proof vertices $L$, ignoring coefficients. The bounds apply to **binary Boolean-semantic width-two DAG $R(\mathrm{CP})$ and width-three stored-context DAG Stabbing Planes**, under tests on their respective forbidden words. Allow $d\le k\log q$ common guard signs. Every setting must pass, with its own proof of passing. Put $s=O(L)$ for the number of sign names.

* **Unbounded cycles, no matching charge.** If the reductions are by ordinary units and units after one SCC computation on the current binary bans, with a fresh computation after each fully assigned component, then $2^d L>q^{(a-2-\epsilon)k}$. A final contradictory binary part also works. There is no bound on path length. Even repeated failed-literal tests by UP followed by a binary contradiction on the trial residual give $2^d L^2>q^{(a-2-\epsilon)k}$ without folding new pairs back into the SCC computation.
* **Repeated SCC substitution, including new binary clauses from triples and quadruples.** For units after any number of such merges, and a possible final binary contradiction,
  \[
                      2^d L^2>q^{(a-3-\epsilon)k}.
  \]
  With repeatedly learned backbone units and failed literals as above on the quotient, $2^d L^3>q^{(a-3-\epsilon)k}$. For $h$ additional **batches of one-way implication substitutions** between permanent assignments, including batches that introduce new reusable pairs, the last power of $L$ becomes $2h+3$ for fixed $h$. The exact weight test in loop 2 also applies with no bound on $h$. The extra power of $q$ in the spread parameter pays for nested pool descriptions. A flat long path has constant nesting.
* **Two exact minima.** For full iterated binary implication substitution with a failed-literal trial consisting of UP and then a 2-SAT decision, the formal minimum is **four signs, eight words**. There are 40 labeled optima. Under full short-word saturation of a closed semantic proof the minimum is **five signs, nine words**. The probe constructs a 43-line proof with 4-CNF inputs and checks all 132,398 compatible saturation candidates. The distinction comes from the first live line. Loop 4 specifies the trial boundary, including a stronger trial that beats the example.
* **Charging several high matchings.** Loop 5 charges an entire intervening subgraph by its number of vertices if a small set of signs touches its expensive pairs. In particular, for $L\le q^{\lambda k}$ and $2\lambda+\gamma+\tau<a-2$ with nonnegative parameters, some such region in every simultaneous routing needs more than $q^\tau$ distinct vertices with demand price above $q^{\gamma k}$, even with column-dependent choices as specified there. Loop 6 gives a closed 2-CNF control on the full independent product with $O(m+k\log m)$ proof vertices. **All** shortcuts in the original signed singleton and pair dictionary, including repeated learned pairs, still pay total demand price at least $m^{k-1}$ on all columns. Here the inputs differ from the pointer–color contradiction. Adding fresh tests bypasses the control.

The unrestricted bounds remain open here. In particular the fixed-batch result does not give a uniform exponent as the number of one-way batches grows. [GGKS Question 10.1](https://theoryofcomputing.org/articles/v016a013/v016a013.pdf) asks for a lifting theorem for DAGs of intersections of triangles, beyond the individual search studied here.

## Loop 1 · Which conjunctions have been paid for?

Require some selector in each of $k$ positions of $m$ cells and some color in $[q]$ at each cell. Write long ORs with prefix gates $d'=v\vee w$, using $\bar v\vee d',\bar w\vee d',v\vee w\vee\bar d'$ and final units. Forbid both selectors and the same two color indicators at any two cells in different positions. Choosing one selector and color at each position contradicts pigeonhole. On the one-hot product
\[
 X=[m]^k,\qquad Y=[q]^{km},\qquad U=|X|=m^k
\]
evaluate the gates on their own sides. Only collision clauses can fail. Write $K_x$ for the selected cells. Either polarity of an affine comparison takes a prefix of one fixed row order at each column by separating row and column scores and adjusting ties. A sign variable names complementary Boolean truth sets. A word is a conjunction of literals, deduplicated, with inconsistent words discarded. A ban has an original search certificate covering the whole realization of the word. Empty realizations and specified input failures are immediate. Other certificates here are binary searches with a single comparison per internal state. A parent state must be covered by its children, which may extend beyond it.

For semantic lines, negate all conclusion literals and take one true literal per premise in all ways. These words have length at most four and are impossible by Boolean soundness. Use the falsity word at a tautology or box, and the failed sign at each input. Any formal valuation avoiding these bans makes each line true inductively, contradicting the empty last line. We may add all impossible or individually input-failing words of length through four. All such extra reasons point to a common empty state or the original terminals. For this counting statement use all the polynomially many inputs of the formula if necessary.

Stored SP starts empty, splits on complementary affine tests on the Boolean cube, and keeps on each branch a subset of its old store and the chosen sign. A leaf must close in the real relaxation with its own store, input inequalities and boxes. Forbid its infeasible store, or any infeasible substore. Any formal valuation follows a path of true signs, proving contradiction. Use actual LP inequalities in the certificate even if names agree just on the cube. As in 52N loop 1 a nonnegative sum of slacks is a negative constant $I+S$, separating inputs and boxes from store terms. This follows by eliminating variables by pairing bounds and expanding the final false constant. The word implies $I<0$. Split this sum recursively into two partial sums, following a negative one. Boxes cannot fail. Collecting coefficients gives polynomial size per leaf. An empty realization needs no comparisons. In both applications there are $O(L)$ names and $O((L+1)\operatorname{poly}(q))$ shared certificate slots, placed before their users.

For bans $u_i\bar u_{i+1}$ along a path, the proposed containment is correct:
\[
 [u_0]\cap[\bar u_j]\ \subseteq\ \bigcup_{i<j}[u_i\bar u_{i+1}].
\]
Thus substituting $u_0$ for $u_j$ in a banned conjunction needs the old ban and just this direction of the path. With several replacements use a union of such errors. Every arc here needs its actual reason, including erased fixed letters. For 52N (8), $[x]$ is covered by $[x\bar y],[y\bar z],[xyz]$, and $[\bar x]$ by $[z\bar x],[y\bar z],[\bar x\bar y\bar z]$. This already solves that cycle.

There is also a direct width-three **stored SP** realization of those five bans on separate inputs. For each word $W$ let $D_W$ be the disjunction of its opposite letters. Use $D_W\vee h_W,D_W\vee\bar h_W$ with a private bit. Query $x,y,z$ in order, storing the answers and stopping when a word holds. If $u$ is the literal sum for $D_W$, the input slacks sum to $2u-1$ and the selected store slacks to $-u$, yielding constant $-1$ with multiplier two on the store. Any proper subword has an LP extension by filling all other bits with $1/2$, since the five words are inclusion-incomparable. The leaf exclusions are exactly the old cycle and endpoints, giving a genuine non-UP example solved by a flat merge.

**Fan-in attack.** In the chain alone, each edge can be the sole descent, by setting an initial segment true. Thus the direct union may require every reason. No nonempty single literal on the chain implies some descent, by the constant assignments. Even a union of singletons contained in the union of descent events has to be empty. An exact search simulation can keep $[u_0]\cap[u_i]$ as in 50N. Its two moving comparisons can have arbitrarily high price. We instead prove the estimate with **local sweeps on fixed rows**. The binary subdivisions below are of bounded unions of maps. We do not claim a global triangle DAG for the intermediate conjunctions.

## Loop 2 · A private trial at every prefix

We use one probabilistic input, [52N loop 2, equation (2)](../seam_52n_erasure_replay_ternary_merges_semantic_width2_dag_rcp/SEAM_REPORT.md). Set $H=1+\log q$ and $p=\lfloor\lfloor r/64\rfloor/(256qH)\rfloor$ for an integer $1<r<m$ with $p$ large. A pool $(P,Q)$ has fixed rows containing $Q$, $|Q|\le q$, with
\[
 \Pr_{x\in P}[T\subseteq K_x\setminus Q]\le r^{-|T|}
\]
for all nonempty patterns of cells $T$, under the uniform distribution on $P$. A fixed partial map assigns each row in its domain a subset of $K_x$ of size at most $q$. Validity requires a collision in **every** assigned label. If its domain covers at least $1/64$ of $P$ then
\[
 \Pr_{y\in Y}[\text{$Q$ rainbow and map valid}]\le 2^{-p}.                 \tag{1}
\]
The cited proof prescribes injective colors for the remainder of each label conditional on a rainbow core. Projecting patterns to cells leaves spread $\lfloor r/64\rfloor$. It uses the fragment argument with $H$ rounds per trial and finishes by replacing bits by one uniform color per cell. This is a fixed-pool, fixed-map bound. No independence of ancestor and descendant tests is assumed.

### Formal script and geometric audit

Inside a scope keep earlier true facts. To add $t$ solve its failure $[\bar t]$ in that scope. To finish, solve the whole scope. A direct reason consists of one original word, all of whose letters are earlier facts or the current failure assumption. Outside the original certificate at least one of those earlier facts fails. The cover thus uses at most five children, each an earlier failure or the certificate. Clash of two known opposite facts also suffices. Inherited trial assumptions cannot fail inside the scope. Repeated known facts may be skipped. A private proof of $t$ instead runs a fresh script to conflict under $\bar t$, with access to prior facts and no new facts exported except $t$. A script can also use a direct cover by earlier states of the same bounded arity. Direct instructions have weight one. A private instruction has weight **twice the sum** of the weights of its inner script. Each inner script has a final instruction. Weights of successive instructions add. Depth $D$ counts simultaneously nested private calls.

Use a fixed topological schedule for each script. At the top keep one common marked set. A scope starts on a fixed row domain with pins $Q_0$ common to those rows, initially $X,\varnothing$ before guard restrictions. Each direct or private instruction sweeps one list of those rows in the order for its failure sign, or an arbitrary order for a full target. Delete all previous marks of this scope before sweeping. Let $t=k-|Q_0|$. For weight $w$ look at each available row $x$ for a pool in the available prefix through $x$ with
\[
         Q_0\subseteq Q\subseteq K_x,\qquad |Q|\le q,\qquad
                    |P|>w r^{k-|Q|}.                                  \tag{2}
\]
Choices are fixed before seeing the column. The pool need not include $x$. On success propose $Q$ at $x$. Mark failures only **after** completing the list. There are at most $w r^t$ failures. Otherwise maximize $r^{|T|}|S_T|$ over patterns on the free positions of the failures $S$, with $S_T$ the failures containing $T$. The empty pattern beats $w r^t$, so $|T|<t$ by uniqueness of a fully pinned row. The maximizing slice has spread by comparison with its extensions and size $>w r^{t-|T|}$. The last failure there qualified. It even suffices to try every core on the slice of previous failures plus the current candidate. Dropping $w$ from (2) or trying only whole prefix slices is unjustified.

At a private instruction **instantiate a separate copy of the inner script on each proposing pool**, with pins $Q$ and fresh empty local marks. Outer marks made strictly before the instruction are already absent. Sibling copies never exchange marks. The actual failure prefix need only reach $x$ for this particular copy to run. Its entire domain $P$ then obeys the trial assumption. The copy can use earlier outer maps since each such map covers its target outside marks already excluded, recursively through all enclosing scopes. A failure later in this list or a mark in a later instruction cannot invalidate that coverage.

Here is the simultaneous induction off the exceptions in (1). At a direct proposal in an active prefix, combine the at most five valid child maps by first available label. They cover the pool by the direct inclusion and exclusion of earlier marks. At a private proposal the local final map is valid by running the inner induction on $P$. It covers all but at most
\[
                  (w/2) r^{k-|Q|}<|P|/2
\]
rows, by the sum of local charges. Either way, (1) forces a collision on $Q$, validating the proposed label. Each instruction's resulting map on its chosen prefix thus covers that prefix outside marks through the instruction. This argument does not assign a label to a row merely because the row satisfies the trial assumption. The witness of validity is the fixed pool and the already valid map there. The bounded bundles may be formed by binary first-available unions, never requiring an order for a conjunction of moving tests. A long implication path is now a sequence of direct steps inside the trial, with a fresh **single** sign list at each step on that fixed pool.

### Ledger

Round common guards as in 52N loop 2. For $d>0$ round each guard cut down to a multiple of $\max(1,\lfloor U/(8d)\rfloor)$, discarding the following block when the step exceeds one. The common loss is at most $U/8$ and there are at most $(16d+1)^d$ choices. Use the same outer marks across the scripts on the resulting disjoint fixed branch domains, with fixed binary unions up a guard tree. Original certificates can widen to their whole targets. No rounded advice is used in a private trial.

Let $N$ be the total weight including branch assembly and shared searches. If $N r^k\le U/4$, the top map covers at least $7U/8-U/4$ rows, contradicting (1) on $(X,\varnothing)$ off the common exceptional set. For explicit counts use
\[
 \begin{split}
 r&=2^{26}a(D+H+1)q^2H^2,\qquad p=4096a(D+H+1)qH,\\
 \log K&=4(D+5)akH.                                                     \tag{3}
 \end{split}
\]
Under the contrary weight bound $N\le U$. Each script occurrence has at most $U^D$ copies per advice by naming one parent proposal row per level. There are at most $N$ occurrences since every private weight pays for itself and its contents. Each copy uses at most $U$ pools and $U+1$ prefix choices. Terminal maps are a fixed collision answer on its selector rows when its color matches, or empty. Guard-tree unions are fixed targets with maps constructed from the full branch outputs, independent of the chosen cuts within a script. Hence $K$ bounds each of the pool and basic map counts. The advice log is $\le8qH^2$ for large $q$. Counting also ordered bundles of up to five maps, the total exceptional log count is at most $8qH^2+1+12\log K<p/2$. The success probability would be at most $2^{-p/2}$, whereas formal refutation works on every column. In particular
\[
                        N>\tfrac14(m/r)^k.                             \tag{4}
\]
This is a test for arbitrary depths when $r<m$. A private call costs its script weight, without multiplying by the number of possible pools in the seed budget. There **is** a multiplication in the description count. At $D=O(1)$ or $\operatorname{polylog}(q)$ the right side beats $q^{(a-2-\epsilon)k}$ up to any fixed polynomial. At $D=O_a(kH)$ replace 2 by 3. Constants in these asymptotic statements can depend on fixed batch limits.

## Loop 3 · Nested equivalences and directed replacements

Work with original residual bans after permanent assignments. Retain their reasons with the erased true letters. An available reason of cost $C\ge1$ means a script of weight at most $C$ to reach conflict given **all** its letters, uniformly under additional facts. Original reasons have cost one. A direct force using a virtual reason can always be implemented by trying the opposite and calling that script. We account for such trials below.

### A merge forest

A binary ban $u\bar v$ contributes both $u\to v$ and $\bar v\to\bar u$. Allow units by doubling. Opposite literals in one strongly connected component give a contradiction by the two paths. Otherwise each component and its reversed complement give one signed class. For the converse in the 2-SAT consistency criterion, order the components topologically and set a literal true when it is later than its opposite. The reverse complementary arc makes this assignment implication-closed. Fixed assumptions can be included as units. An impossible empty word works directly.

Substitute equivalent literals throughout the bans, simplifying duplicates and discarding inconsistent conjunctions. Recompute the graph on the resulting words as often as desired. Every nontrivial merge groups disjoint child classes. At that instant choose the representative from a largest child, with consistent polarity. Keep, in each orientation, a directed spanning tree out of that child inside the component. Each tree arc uses an available word consisting after simplification of its source and the opposite of its target. In the original word the source, the opposite target or both may occur with multiplicity through several equivalent literals. Permanent letters are still available. Discarded inconsistent words are never needed. One can compute the forest anew after a permanent assignment. A contradictory component is handled by paths before performing that merge.

**Expansion claim.** Given the representative in either polarity, derive all the corresponding actual signs of a size-$n$ class. At cost $C$ per available reason the weight is at most $C(n^2-1)$, with at most $\lfloor\log n\rfloor$ private levels in addition to the depths of the reasons.

First expand the largest child of size $n_0$. Follow its outward tree. At an arc entering a fresh child of size $n_i$, try its representative in the **wrong** polarity, expand that child in this polarity and invoke the arc reason. All original source letters and all required opposite-target letters now hold. Discharge to the right representative, then expand that child in the right polarity. Each nonlargest child is at most half the size. Thus for either orientation
\[
 G(n)\le G(n_0)+\sum_{i>0}(3G(n_i)+2C),\qquad G(1)=0 .
\]
The wrong-polarity expansion is charged twice by loop 2. Since $n_0^2+3\sum_{i>0} n_i^2\le n^2$ by $n_i^2\le n_0 n_i$, induction proves the claim. In particular growing a class by one sign over and over does not add one private level per merge. For one flat merge $G(n)\le 2C(n-1)$ at depth one. The argument needs neither a unique positive orientation nor small graph diameter.

### Paying for trials and closure

A quotient unit whose banned orientation has several copies is processed by trying its representative in that orientation, expanding, and invoking its reason. Expand the resulting true class too. Cost is at most $3G(n)+2C$ using the uniform bounds above. This works as well for a quotient UP step with already expanded antecedents. The same entry works given a particular raw literal, since the wrong expansion clashes with it. Clashing inherited facts end a proof immediately. This convention also permits running a script under extra hypotheses by skipping already known conclusions.

To certify a binary contradiction on the quotient, follow two simple opposite paths. First try one orientation of the pivot, expand and follow the path to conflict. Then expand the opposite and follow the second path. Along either path each class is charged at most a constant number of times, stopping at the first clash. The total charge is $O(C(s+1)^2)$ with at most $\log(s+1)+O(1)$ new levels. If given extra raw assumptions first enter their classes. Binary backbone facts can be obtained by the same procedure under the opposite assumption.

* With just quotient units and the possible last contradiction, recomputing the forest costs no script instructions. The permanently assigned classes are disjoint across steps. Summing their squared sizes and adding the last binary test gives $O((s+1)^2)$ total at $C=1$, or $O(s+1)$ with only flat merges. The flat option uses the SCCs of the current original residual binary subfamily, and can test the binary part of its once-substituted quotient. After committing a class, restart from the restricted original bans. If one keeps using new arcs to **merge** the remaining classes, use the general forest estimate.
* In a failed-literal trial assume a sign, perform UP on the quotient, and test the remaining binary subfamily for contradiction. This costs $O(C(s+1)^2)$ by the disjoint classes of the trial and the final path bound. Run it inside one private call to learn the opposite unit, then expand its class. At most $s$ permanent steps give $O(C(s+1)^3)$. For flat merges the trial costs $O(C(s+1))$ and the total is $O(C(s+1)^2)$. UP handles all renamable Horn contradictions. After renaming, each ban has at most one negative literal, so setting remaining unknowns false at a stall would give a model. This applies also inside a trial. A satisfying binary assignment is never accepted as a model of the larger words.

For **one-way substitution**, let $B$ be the current binary theory, including identifications and binary bans after the folds. A batch may introduce any consistent words $T$ of length through four where
\[
        B\land T\text{ is inconsistent},\quad\text{or}\quad
        B\land T\models W\text{ for one available banned word }W.       \tag{5}
\]
Here $T,W$ on the right denote conjunctions of their letters. This permits replacing a literal by one implying it, binary subsumption and shortening, and all binary consequences. To build a reason for $T$ given its letters, run the binary contradiction procedure directly in the first case. Otherwise learn each missing letter $u$ of $W$ by a private contradiction from $B,T,\bar u$, then invoke $W$. Identifications can be used in that binary procedure because the expansion actually derives all signs. Thus a batch changes the maximum cost from $C$ to at most $c(s+1)^2 C$ for an absolute $c$, adding at most $\log(s+1)+O(1)$ levels. No dependence on the number of unused consequences occurs. Within a batch all justifications use the **previous** theory. New folds can be computed after each batch by building the forest on the available words, with earlier reasons already priced. Rebuild from the current residual at each permanent step. Previously established permanent facts remain available.

This proves total weight
\[
       O\big((L+1)\operatorname{poly}(q)+
                2^d c^{h+1}(s+1)^{2h+3}\big),\qquad
       D=O((h+1)\log(2s+2)).                                         \tag{6}
\]
Under the contrary size bound $\log(2s+2)=O_a(kH)$ for fixed $h$. Substituting in (3)–(4), using $s=O(L)$ and absorbing fixed polynomial factors into $q^{\epsilon k}$, proves the results, including the improvements for the simpler scripts. For flat merges with no directed batches the depth is constant. If a trial itself repeatedly imports all binary backbone units before its final decision, use at most $s+1$ binary passes in that trial. Each has the same path bound with the already established trial facts, or use a separate pass for each new unit learned. The calls are sequential. The resulting power in (6) is $2h+4$ at the same order of nesting depth. One can also specialize the test to any actual smaller weight and depth.

**Attack.** With $x\bar y$ and $xyz$ banned we can ban $xz$. Propagation under $z$ alone need not force $\bar x$. Reversing the new arc as if $xz$ were an original input failure would drop precisely this obligation. The nested trial supplies it. Unboundedly many successive applications of (5) that feed each other need an additional amortization to preserve a uniform exponent. In contrast **arbitrarily many SCC recomputations within a batch are covered**, including arcs generated by contracting both sides of a four-letter word.

## Loop 4 · Exact stalls, formal and closed

Fix the following decoder so that minimality is falsifiable. At each permanent stall let $F$ be the original distinct residual words, after deleting false conjunctions and erasing true letters. Count live names before identifying equivalents, and count words in $F$ before adding learned consequences. Close the binary theory by (5) to a fixed point, starting with the binary part, including shorter bans. Use all binary consequences and all substitutions (5) through arity four for trial UP. It suffices to take $W$ in $F$ since intermediate substitutions compose under a growing theory. One may discard larger $T$ inconsistent with the binary theory. In a satisfiable implication graph the literals reached from the assumptions either clash, witnessed by at most two sources, or extend to a model by topologically assigning the untouched components. Indeed no edge leaves the reached set and by contraposition none enters its opposite from an untouched component. Hence an inconsistent $T$ already contains a binary or shorter ban. Equivalence folding is included. Learn any forced units and restart. Also try either sign of each name by UP and then a full satisfiability decision on the residual binary bans, learning the opposite on failure and restarting. The 2-SAT decision **ends that trial**. We distinguish below the stronger option of repeatedly feeding a satisfiable binary backbone back into UP inside a trial. Loop 3 prices the actual number of batches needed, including any final batch used for trial reasons.

### Counting

No contradictory stall has at most three signs. Fixing one leaves at most two and the trial sees everything. With four signs a binary ban would let a trial fix two signs, again impossible. Eight words are necessary by volume. Equality requires eight disjoint triples, hence a perfect matching of the four-cube by the free coordinate of each word. With no initial binary constraints the directed substitutions add only supersets of existing words. After one sign is fixed there are no units. The binary bans cover the half-cube precisely when no matching edge crosses in that direction. Consequently **all four directions** must occur. The probe exhausts all 272 matchings, finding 40 such examples. One in signed index notation is
\[
 (-1,-2,-3),(-1,-2,3),(-1,2,-4),(2,4,-3),
 (2,3,4),(1,-4,-3),(1,4,-2),(1,3,-4).
\]

For a **closed semantic proof saturated before any propagation** there is always a word of length at most two in the saturated residual at a consistent stall. Take the first line which has neither a permanently true literal nor a complementary pair. Such a line exists at latest at the end. Every earlier premise has a fixed true witness or is an actual Boolean tautology. Conjoin one such witness for each premise needing one, together with the falsity signs of the line. This conjunction of at most four letters is impossible by soundness, or is a specified input failure for an input. It is consistent with the permanent values, with at most two live letters. Tautological premises need no witness, which is why full saturation makes this argument work even if the syntactic extraction chose live letters there. Thus four signs cannot suffice. Here and below saturation uses only actual atoms on lines and their opposites, with inputs encoded as single inequalities. Arbitrary auxiliary solvers for words are excluded.

With five signs and the closed hypothesis, write $B$ for the final binary theory. No literal can imply values of two **other** names, since a trial would fix three names by explicit binary consequences. No name is forced. Thus the constrained pairs of names in $B$ are disjoint. Indeed two edges sharing a name either force two neighbors from the same polarity, or give a two-edge directed path on three names by contraposition. On each constrained pair there is one forbidden corner or two opposite forbidden corners. Restrict each such block to two opposite **allowed** corners, using the two neighbors of the forbidden corner in the one-ban case. Together with the unpaired bits this gives a product subcube of $B$-models.

A word meeting this product must specify at least three of these independent coordinates. Otherwise on each of at most two touched blocks choose a single literal forcing its whole selected corner under $B$ (on a one-ban block choose the coordinate agreeing with the forbidden corner). Use the indicated literal on a free bit. These at most two literals would satisfy (5) and ban a realized $B$-pattern, impossible at closure. Hence at least eight words must meet the product. At least one pair of the saturated residual misses it, by the first-line argument. The lower bound is **nine**.

### A closed optimum

Take independent raw $a',b',x,y,z$ (write $A,B'$ for the first two signs). Use
\[
 \bar A\bar B',\qquad
 t x\bar y,\ t y\bar z,\ t z\bar x\quad(t=A,B'),\qquad
 xyz,\ \bar x\bar y\bar z.                                          \tag{7}
\]
The selector pair requires $A\vee B'$. Either active selector enforces the cycle, then the two endpoints are forbidden. Under the sole binary clause two consistent assumptions cannot force a higher word, since the conditioned cycle violations need the selector condition and two independent payload bits. Thus (5) creates no further binary ban. A selector trial activates at least one copy of the cycle, with no payload units and both endpoints available to the binary test. In a payload trial, say $x$, no UP force occurs. Choose both selectors true, $y$ true and $z$ false for a binary model. For $\bar x$ choose $z$ false and $y$ true. Rotations cover the rest. These witnesses also obey the substituted residual pairs. Any substituted word of residual length at most two has its antecedent contained in the fixed letters and at most two further letters. For a payload trial the only new effective selector conditions replace one selector by the negation of the other, false on our chosen model. For a selector trial there are still at most two specified payload bits, and the cycle suffices. The probe checks all substitutions. If the trial repeatedly imports binary backbone facts, $x$ first forces $y$ via $A\vee B'$, then $z$ by the same argument, conflicting with the positive triple (or sooner). The opposite trial is symmetric. Minimality is for the declared test.

For comparison, exactly eight of the 272 formal matchings still stall with the repeated trial-backbone rule, so its formal minimum is unchanged. Also, reversing just the $B'$ copy of the directed cycle in (7) gives a five-sign formal stall for this stronger trial, checked by enumeration. This modification destroys the common oriented implications used in the closed proof below. We leave the stronger trial’s exact closed minimum unresolved, with a lower bound below.

To realize (7), use a switch $h'$ and the ten clause flags
\[
 \bar h',\quad h'\vee A\vee B',\quad
 \bar t\vee C_i\ (t=A,B',\ i=1,2,3),\quad
 G_+=x\vee y\vee z,\quad G_-=\bar x\vee\bar y\vee\bar z
\]
where $C_1=\bar x\vee y,C_2=\bar y\vee z,C_3=\bar z\vee x$. For every clause flag $F$ use two input clauses $F\vee v_F,F\vee\bar v_F$ with a fresh bit, and infer $F$ as one inequality. From the switch flags derive the disjunction $A\vee B'$. Combine the two flags of each $C_i$ into one additional affine sign
\[
        J_i=[2(\text{literal sum of }C_i)\ge A+B'].
\]
This exactly expresses their conjunction on the cube. From $J_i$ and the selector disjunction derive $C_i$ as a two-atom line. These are the six guarded triples after peeling. From $G_+, C_3$ derive $x\vee y$, and from $G_-, C_2$ derive $\bar x\vee\bar y$. Cut $C_2,C_3$ to $x\vee\bar y$, yielding $x$ with the positive pair. Cut $C_1$ with the negative pair to $\bar x$ and close. All 43 lines are used, with 16 raw bits and 38 sign names. The probe checks every inference on the full Boolean cube.

For saturation count **before projection**, the probe tries all
\[
       \sum_{i=0}^4 2^i {5\choose i}\sum_{j=0}^{4-i}{33\choose j}
       =132398
\]
words compatible with the 33 fixed positive names, including the empty word. Incompatible words are already false after the original forced inputs and flags. There are 15 impossible and 20 further individually input-failing candidates, involving each of the 20 inputs exactly once. Projection gives precisely (7). Independently, on the six base bits a clause flag is required if named or if both its split inputs are named. An additional specified input can only complete its own half-present pair. The probe checks feasibility and the identities of **all** failed inputs against this elimination on each compatible candidate, separately from the full truth masks. All fixed names are forced by original words alone, so processing saturation earlier cannot avoid the displayed stable UP extension. This is a finite closed example on separate inputs, with no lower bound on proof size inferred from its stall.

**An extra lower bound for that stronger trial.** In fact at least six live names are necessary in a saturated closed stall when trial UP repeatedly imports all forced literals of its binary residual. Here is a check on the five-name boundary. At a stall no trial can fix three names, since only two would remain. We still have the disjoint binary blocks described above, with at least one block by the first-line argument.

A stalled trial fixing two names cannot leave a binary block among the other three. Choose on that block a literal forcing the whole corner, for example the value agreeing with one coordinate of a forbidden corner. There is a model of the trial's final binary residual with this literal, since no more trial backbone facts exist. It has to violate some remaining word on all three free names. Combine the two trial-fixed literals with the chosen block literal and the third bit of the model. Under the outer binary theory these at most four letters imply the entire violated word, including any letter erased during the trial. By (5) this combination is banned before the trial, also for a substituted word by composition. It becomes binary in the trial, contradicting our choice of model. In particular there is just one constrained block, since fixing one block by a suitable trial cannot leave a second. Call the other three names free.

Now take the first proof line not entailed by the permanent facts and outer binary theory. Its falsity conjunction $T$ after erasure is feasible there. Each premise is satisfied by a permanent fact, tautological on the cube, or a binary clause on the one block. If the block has just one forbidden corner, every such nontrivial clause is the same. If it has two, fixing one block name fixes both. Consequently in **any** binary model falsifying this line, one can witness all nontrivial block premises by literals following from a single true block literal $u$. For the first case choose the same satisfying disjunct in each. By saturation the selected witnesses together with $T$ form a residual ban, omitting tautological premises and using the permanent witnesses before projection. Thus the trial rules include $T$ with at most this one extra letter $u$, by (5). This reasoning can choose different witnesses for different binary models.

If $T$ is empty or mentions only the block, fix the block to a feasible corner witnessing $T$ by including its letters in the antecedent, using both block coordinates if needed. This gives an outer ban of size at most two on a feasible pattern, impossible. Otherwise try a letter of $T$. No final binary model in that trial can satisfy all of $T$, since the displayed ban with at most one extra letter becomes binary or shorter. This excludes a singleton $T$. For a pair, trying either letter forces the opposite of the other by the trial backbone rule. Two free names would leave the whole block. For a mixed pair, either the block letter or its opposite determines its block mate. In the former case try that letter, in the latter try the free letter. Three names would be fixed. All possibilities contradict the stall. This proves the extra lower bound without an attainment claim.

**Where a stronger binary learner would suffice.** Allow two simultaneous trial literals, and learn their exclusion whenever the resulting binary subfamily is inconsistent. This closes every extracted semantic proof if the learned pairs may be reused. Induct in proof order, learning the falsity ban of each line. Given its at most two falsity literals, all bans from selecting one true disjunct per premise shorten to at most two letters. Together with the already learned premise clauses they rule out every valuation. An inconsistent selection needs no ban, and inputs and tautologies are covered from the start. The same induction for stored SP can learn whole stores of up to three signs in reverse DAG order. Fixing a store leaves its two child exclusions at most unit and together contradictory, because every valuation goes to a child. These strengthenings locate a reuse problem. The private unit proof exports only one fact, and (5) requires forcing one earlier word or a contradiction of the old binary theory. Neither operation automatically exports those multi-letter trial exclusions at low cost.

## Loop 5 · How many high-price vertices must interact?

Return to the pointer–color search. Use a fixed schedule of $V$ slots including the full root, comparisons, two-comparison intersections, and original terminals. This includes the semantic falsification DAG. For stored SP the statement here applies to a **pair** replay when one is provided. The previous script estimates apply directly to its width-three leaf words. At each successful column allow arbitrary activation, rewiring to at most five earlier active children per nonterminal and routing of **every row of each active ambient slice**. Let $D_v$ be all demands sent to $v$ over the successful columns, demanding the full root. Define $\mu_v$ by maximizing $|F|$ for $F\subseteq D_v$ whose two cross entries for every distinct pair both fail in the original ambient $A_v$.

Here is a strengthening of the sum test of 52N loop 4. Declare a fixed subset of nonterminals public, including the root. Other nonterminals are private. For each public $v$ follow active child edges from it until the next public vertex or terminal, separately for each successful column. Allow a fixed set of $l_v$ candidate private slots in this interval, e.g. take all private slots. Suppose on every such visit the active private wedges in the interval are touched by at most $t$ sign names, meaning every wedge uses one of them. The choices of those names, signs of the cuts, and of which side to fix may vary by column and public start. Single comparisons require no name. Assume $V\le U^2$, and set
\[
 r=2^{26}a(t+H+1)q^2H^2<m,\qquad p=4096a(t+H+1)qH .
\]
If success mass exceeds $2^{-p/2}$, then
\[
             \boxed{\displaystyle
        \sum_{v\ {\rm public}} 2(l_v+1)\mu_v>\tfrac14(m/r)^k .}       \tag{8}
\]

**Proof.** By the two-order lemma of [50N loop 3](../seam_50n_crushing_benes_second_comparison_dag_rcp_sp/SEAM_REPORT.md), $\mu_v$ fixed row orders suffice to cover $D_v$ by prefixes lying inside $A_v$. Briefly, for successful $(x,y),(x',y')$ orient mutual conflict by $f_1(x)\le b_1(y')$, $f_2(x')\le b_2(y)$ in the strict comparison convention $f_i>b_i$. This is transitive, and conflict uses opposite coordinates. Color by longest chain ending there. Within a color, requiring each demanded row to precede every failing row at its column has no cycle. A shortest cycle on demanding pairs cannot use the same failure coordinate twice consecutively by transitivity, so it alternates. Comparing the thresholds of arcs $0\to1$ and $2\to3$ of the same coordinate gives $0\to3$ or $2\to1$, a shortcut or a two-cycle. A row cycle would lift to such a cycle. Topological orders work. Use maximal prefixes, specified together by the two ambient cuts, with the empty choice for an inactive slot.

Sweep the public lists in order with common marks and weight $2(l_v+1)$ per list. Combine their proposals by first available label for each represented union. For each proposing pool at $v$ fix locally the names and cuts of the at most $t$ touching signs. A private intersection is now a single moving prefix on a fixed subset of this pool. Prearrange the $l_v$ private slots in schedule order, using their restricted lists and fresh marks on this pool. If both signs are fixed the slice is fixed, and an uncovered slot is inactive and can be empty. Use a final full-pool instruction for the start $v$. All private states use their **whole ambient slice restricted to the pool**. When an edge exits to a public slot, its routed pairs survive the simultaneous prefix replacement. The same applies at the starting slot since this pool is inside its ambient slice whenever its proposing prefix is active. Earlier public marks have been excluded. Thus the $l_v+1$ local lists suffice for the induction of loop 2, even with arbitrary sharing or many different exit slots. This does not require putting the whole interval's exits in one bundle. Each actual instruction still uses at most five.

Under the negation of (8) the public lists number at most $U$. There are at most $U^2$ public proposing pools. At each, pad the sign choices and cut lengths in at most $(1+4V(U+1))^t$ ways, fixing a deterministic side when both are available. Each such copy has $\le V+1$ slots with at most $U+1$ prefix choices and at most $U$ pools apiece. Public unions have at most $1+(U+1)^2$ choices per slot. Thus each count of basic maps and pools is at most $K$ with $\log K=16(t+5)akH$ for large $q$. Again $1+12\log K<p/2$. The maps, lists and local choices are enumerated from the entire routing witness before applying (1). Its exception cannot contain all successful columns. Common public marks cost at most $U/4$, giving the contradiction at the root.

For $V\le q^{\lambda k}$, declare public all slots with $\mu_v\le q^{\gamma k}$, including the full root. If $2\lambda+\gamma+\tau<a-2$, taking $t=\lfloor q^\tau\rfloor$ makes the left side at most $2V(V+1)q^{\gamma k}$, too small. Thus on some successful column **within one interval** there must be more than $q^\tau$ distinct high-price slots, even more than $q^\tau$ signs needed to touch their pairs. In fact a maximal collection of disjoint name-pairs there has size $>q^\tau/2$ since its endpoints touch every pair. Here “high” refers to simultaneous demands. One column alone can never witness a large matching. For a proof's own fixed schedule these are distinct proof vertices. When working with an expanded dictionary they are slots, and the disjoint pairs still require distinct dictionary members. If there are $O(L^j\operatorname{poly}(q))$ slots, substitute $j\lambda$ for $\lambda$ with strict slack, for instance $j=4$ for the replicated unscheduled pair dictionary in 52N. A family of high matches all sharing one test can therefore be very cheap. The count forced in the general case is polynomial in $q$, with no superpolynomial conclusion from (8) alone.

## Loop 6 · A closed product control that survives dictionary shortcuts

This time the row and column spaces and their laws are exactly $X,Y$ above, with no conditioning or switch-code promise. The inputs are a different 2-CNF. Fix a constant fan-in cap $b\ge2$ (in particular five). Use zero-based coordinates. Set $n=m$ and $W=m^{k-1}$. On the crossing, the first $k-1$ pointers encode the binary integer $u\in[0,W)$, the last gives a payload $j\in[0,n)$. The first $a(k-1)$ independent cell colors in base $q$ encode $v\in[0,W)$, uniform even after the remaining cells are fixed. Take raw Boolean wires for the bits of $u,v$, and payload wires $p_1,\ldots,p_{n-1}$ with constants $p_0=1,p_n=0$. Set $p_i=[i\le j]$ on the crossing. These are separate row and column functions. The proof below works for **all** raw wire assignments, including nonmonotone payloads.

Require equality of each pair of corresponding code bits by two binary clauses. Also require $p_i\Rightarrow p_{i+1}$ for every $0\le i<n$. Input lines are clause-sum inequalities. The code part gives $e=u-v\ge0$ and $-e\ge0$ by binary sums of weighted bit differences, using only code tests. On $u=v$ exactly one input fails, at the payload index $j$.

### Masks with binary closure

Use the balanced binary tree of dyadic intervals $S$ of payload indices. Put $d_i=p_i-p_{i+1}$, $s_S=\sum_{i\in S}d_i$, and choose fixed signs $\sigma_{S,i}\in\{-1,1\}$. Let $z_S=\sum_i\sigma_{S,i}d_i$, $M=2n+2$, $T=Mn+2n+2$. Use the following two tests per interval:
\[
       Te+Ms_S\ge (1+z_S)/2,\qquad
      -Te+Ms_S\ge (1-z_S)/2 .                                        \tag{9}
\]
These are affine and the thresholds are integral on the cube because $\sum d_i=1$ and $z_S$ is odd. For $e\ne0$ only the side favored by $e$ passes, since $|s_S|,|z_S|\le n$. At equality both pass precisely for $s_S\ge1$, by adding and by the choice of $M$. Their intersection is therefore covered by the two child intersections since the integer subtotals add. A leaf is covered by its payload input failure. Take the disjunction of the two negated tests for each line. The root interval has $s_S=1$. From its line and $e\ge0$ infer $e>0$, then close with $-e\ge0$. This is a binary Boolean-semantic width-two proof of size $O(n+\log W)$.

The dictionary consists of the proof's actual atoms with either polarity. Each new nonterminal may be any singleton or intersection of two such literals or a constant. Allow arbitrary earlier children, repeated slots, activation by column, and all original failed inputs as terminals. Use the full-slice routing rule of loop 5. In particular even the pair-learning closure may be run to exhaustion. There is no prescribed order or graph from the original proof that must be kept.

### Why all those shortcuts still pay

Call an oriented test from (9) increasing if it passes for $e>0$ and fails for $e<0$, decreasing in the opposite case. Complementing reverses orientation. Call any intersection of opposite orientations **thin**. It is supported entirely on $u=v$, even for two different intervals. On the equality fiber a positive side at $S$ selects $S$ and a half of the exterior according to $\sigma_{S,j}$. Its opposite selects the complementary exterior rows. For a fixed orientation the two possible literals at this interval select $S\cup H$ and $H$, respectively, for the **same** exterior part $H$. The word “half” here means a fair inclusion probability in the construction below, without an exact cardinality constraint.

Choose the signs so that every non-thin dictionary set on each equality fiber has at most one payload or more than $b$. To see existence, take independent fair signs. For any two distinct proper intervals whose union is not full, at least $n/4$ indices lie outside both by dyadic nesting or disjointness. On them any two oriented choices on different intervals agree in accepting with probability $1/4$ independently per index. If the union is full and neither is the root they are the two halves. Two exterior-only choices have empty intersection. In all other cases at least $n/2$ indices have acceptance probability at least $1/2$. At the same interval with the same orientation the intersection contains the common exterior selection. The root gives full or empty. For a proper interval a single exterior selection has at least $n/2$ possible indices. Thus, except for deterministic empty intersections, the probability of size at most $b+1$ is bounded by
\[
            \sum_{i=0}^{b+1}{n/4\choose i}(3/4)^{n/4-i},
\]
for large $n$, by comparison with $n/4$ independent trials of probability $1/4$. A union bound over $O(n^2)$ choices works. A code-only sign is constant on the fiber, a payload-input sign selects one index or omits one, and intersections of two such plain signs also have the required gap. This proves the claim including mixtures. Every terminal has at most one payload on this fiber.

At any successful column start at its full root. Among the slots receiving some demand on $u=v$ whose **ambient** fiber has size at least two, take the earliest in premises-first order. There is one since the root is demanded. All its fiber rows must be routed. Every child getting any of them has ambient fiber size at most one by minimality. Hence the chosen slot has size between two and $b$ and **must be thin**. This argument survives enlarging the schedule and discarding every optional arrival. Using only actual root-path arrivals without the full-slice obligation would invalidate the step.

For each distinct successful code $v$ charge one incoming pair at this thin slot. Different codes charged to the same slot fail both crosses by thinness. Consequently
\[
                 \sum_{\rm thin}\mu_{A_v}(D_v)
                 \ \ge\ \#\{\text{successful column codes}\}.           \tag{10}
\]
On all columns this is $W$, on half at least $W/2$. On the original graph some slot pays $\Omega(W/(m+\log W))$. Aggregating demands by dictionary member even with repetitions gives some member of price $\Omega(W/(m+\log W)^2)$ on half the columns. This latter assertion is about the union of its demands, since one can repeat slots to divide a price. Thinness gives the cross failures against the actual atoms, regardless of what happens at other payloads.

**Attack and remaining bridge.** The raw payload chain has a cheap fresh proof by summing its successive inequalities to $p_n\ge p_0$. Its intermediate tests subdivide payloads without the gap in this dictionary. Thus a theorem about arbitrary new signs, or the original collision inputs, cannot be refuted by (10). It rules out a general small-price transformation based only on independent column colors, affine masks, closed continuation and arbitrary re-use of the given signs. Unlike the forced entrance in 52N loop 6 it survives all such simultaneous dictionary shortcuts. A route to the unrestricted bound would be a uniform way of obtaining the small touching sets of (8) on the actual collision problem, or charging the remaining independent pairs at superpolynomial scale. Another would be bounding the weight and depth of an adequate stronger decoder on every short proof. None follows from the two minima.

## Reproduction and finite audit

From the repository root, `taskset -c 7 ./tools/gauge hunt rcp` returned open, and `taskset -c 7 ./tools/gauge hunt up_bin` pointed to the cycle in 52N (8). `tools/peel` measures ordinary UP guards. It gave one for that cycle and two for both the displayed four-cube matching and (7). The first command below checks (7).

~~~sh
printf '%s\n' '{"words":[[-1,-2],[1,3,-4],[2,3,-4],[1,4,-5],[2,4,-5],[1,5,-3],[2,5,-3],[3,4,5],[-3,-4,-5]]}' | taskset -c 7 tools/peel
cd rhofloor/sketches/blueprints/seam_53n_congruence_closure_replay_and_matching_charge_dag_rcp
taskset -c 7 python3 probe_seam53n.py
taskset -c 7 python3 -O probe_seam53n.py
~~~

The standalone probe uses only the Python standard library, exact integers and fractions, and explicit exceptions. It checks the following finite instances.

* Cycle tuples count signs, script weight and private depth. The two flat cases and two nested shapes are replayed over every valuation, checking both polarities and the inclusion of every reached failure in the binary unions. The four-cube histogram indexes by number of directions. The slice pairs give volume and maximum contribution per surviving higher word for one ordinary block, two ordinary blocks and an equality block. The extra eight count the stronger trial's formal optima. There are six successful two-guard sets for (7).
* The SP tuple counts vertices, leaves and half-grid evaluations of the five slack identities, with separate proper-subword witnesses.
* The proof tuple counts lines, distinct extracted words, compatible candidates, impossible candidates, further individual failures, distinct input identities and failure incidences. Impossible words are classified first. Both trial variants and the opposite-cycle modification are checked separately.
* The regression uses the 52N referee's prefix `021 102 111 120 201 210 222 121 221 000 012` followed by remaining rows in lexicographic order. In the unweighted 52N test, whole slices alone give nine failures. Checking the slice of previous failures plus the candidate gives seven. The first seven with either of the last two have maximum pattern counts $3,1,1$. A reversed list with common marks adds three. The weighted test uses (2) for 75 private calls, comparing projected pattern counts with a separate cell-subset check. The budget checks use integer bounds at three logarithms of $q$, two $a$ values and five depth parameters, also testing the interval ledger. An integer partition recurrence checks the largest-child inequality.
* For (9) there are 30,720 interval checks on the entire raw cube at $n=8$ and four code values, including nonmonotone strings. At $n=256$ fixed hash bits give the sign table. All 915,712 interval, payload and code-difference combinations are checked on both sides including failures, then their actual membership vectors are used for the gap and diagonal. The minimum non-thin size above one is seven. These are finite mask tests with a small code range. The general independent product and asymptotic gap use the proof in loop 6.
* All 17 deliberately rejected cases have distinct checked error labels, including premature marking, whole-slice-only search, constant-true masks, widening each inequality by one, and losing individual-input candidates before projection.

Normal, `-O` and a separate `-OO -W error` run exited zero with empty stderr. The three stdout files agree byte for byte at 308 bytes, SHA-256 `ae800b6a968e6e5a941c28997c00813bea4eaa6c69754704270416660fd5ea00`.

~~~text
cycles [(3, 15, 2), (10, 57, 2), (10, 141, 4), (10, 57, 2)]
SP (13, 7, 405)
minimum ([(1, 4), (2, 84), (3, 144), (4, 40)], [(16, 2), (8, 1), (16, 2)], 8) two-guard choices 6
proof (43, 42, 132398, 15, 20, 20, 20)
sweeps (9, 7, 3, 75) budgets 30
product 30720 (915712, 7)
distinct rejections 17
PASS seam 53N
~~~
