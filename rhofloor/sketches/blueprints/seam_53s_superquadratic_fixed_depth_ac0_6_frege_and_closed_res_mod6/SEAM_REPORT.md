# Seam 53S · Shared Frege wires and the ancestry of short affine clauses

Stage 1 manuscript for audit, base `a280bac`. [Exact finite probe](probe_seam53s.py).

## Results and limits

On the 47S width-five mod-five flow contradiction, put \(B=\lfloor cn/L\rfloor\), \(L=\lceil\ln(2n)\rceil\), and \(m=h-2\ge1\) at fixed depth \(h\). Take the full Frege syntax of 47S §2. Let \(W\) count **distinct syntactic gates plus their distinct incoming wires** across the entire proof. A child with multiplicity a million needs only one wire. Even its multiplicity and every residue label can be recorded free. Formula DAG sharing within and across lines and arbitrary proof DAG reuse are allowed. Then

\[
 \boxed{\displaystyle W=\Omega_h\left(B^{\,1+2/(3\cdot 2^m-2)}\right).}       \tag{1}
\]

At depth three this is **\(B^{3/2}\) with sharing**. At depth four it is \(B^{6/5}\). This is a lower bound on a different resource from the 52S written bound. No cap on any fan-in or fan-out is imposed. Wires here refer to the child relation of the actual syntax. Arbitrary circuit identities for replacing a proof line by an equivalent function are outside this measure.

There is a second trade-off. Let \(P\) count proof lines including axioms. At each **distinct modular multiset endpoint of a used append**, count its distinct nonliteral children once, ignoring multiplicities, signs of the outer test and target residues. One can count only children that occur as edits at their modulus. Let \(E\) be the total of these counts. Then

\[
 \boxed{\displaystyle P+E=\Omega_h\left((B/L^3)^{\,1+1/(2^{m+1}-1)}\right).} \tag{2}
\]

This frees **every OR wire, every literal wire, and unedited modular data**. Even the number of passive subformulas is free. For example at depth three, a linear-line refutation would need \(\Omega((B/L^3)^{4/3})\) such incidences. Neither (1) nor (2) lower-bounds the number of unbounded-fan-in gates alone by a superlinear function.

The attempt to beat \(5/3\) in written size gives a barrier with actual flow assignments. Complete systems of signed recurrence axioms of linear **line and gate count** force large simultaneous affine summaries. A hierarchy of such systems matches the growth of both the written and the shared-wire preprocessing recurrences at the level of powers. This includes a test against repeated prism deletion. I do not improve the written exponent or prove a superlinear unrestricted line bound.

For affine DAGs, all the old four-reading sides can have **derivations sharing the same hard ancestry**. In the construction below, for *every* blocking list of length at most \(B/4\) at any original vertex, the deadline-filtered ancestry contains \(\Omega(B)\) entire wide hard copies of price \(>B/4\). All other vertices pass the price test through \(3+\lfloor\log_2 B\rfloor\) readings. The first open obstruction is at exactly **\(4+\lfloor\log_2 B\rfloor\)**. Total order is \(O(B^2\log B)\). The DAG uses legal internal steps, with separate open assumptions upstream. The open sources prevent this from being a closed refutation. I do not obtain a superquadratic affine line lower bound. No logarithmic shaving of such a bound is pursued here.

## Inputs and conventions

I used [47S](../seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/SEAM_REPORT.md) §§2–4, [48S](../seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/SEAM_REPORT.md) §2, [49S](../seam_49s_cutout_tree_unrestricted_res_mod6_and_pebbling_volume/SEAM_REPORT.md) §4, [50S](../seam_50s_all_blocked_targets_unrestricted_res_mod6_and_frege/SEAM_REPORT.md) §§3–5 and [52S](../seam_52s_unrestricted_depth3_ac0_6_frege_and_super_b2logb_res_mod6/SEAM_REPORT.md) §§1–6. The `frege`, `lines` and `window` gauge checks distinguish the written result, the open line question and the failed synchronized-tree count. The `keys` check matters even with legal internal cuts.

Use the explicit simple cubic expanders \(H\) of 47S and \(G=H\square K_3\). On each oriented edge represent \(z_e\in\mathbb F_5\) by five bits, \(n=5|E(G)|\). Require at least one and at most one. Forbid each erroneous incident tuple by the clause negating its selected bits. Out-minus-in boundary must equal \(\beta\), unit charge at one vertex. The total boundary is zero. A near-solution has boundary \(\beta-1_v\) for a defect site \(v\). This gives the same linear-size contradictory input throughout.

Recall the precise game inputs. A reading is the **full** value of an affine score modulo six including its shift. A single prime can use the zero other projection. Up to \(B\) readings, admissible answers restrict to sublists and extend to requested lists. They have actual realizations at every defect in a list-specific giant. A read input holds, since the defect can avoid its vertex. In the 47S version initially keep any union of live base-edge prisms (the two triangles and three links), fixing other edges at a single near-solution with defect in the giant. With few enough edges lost, the giants still have more than three quarters of the sites. For affine DAGs use the unrestricted 48S version with a connected free union \(K_F\) on more than nine tenths of the sites. Its quantitative properties are used in §4. Constants in \(c\) can be decreased a fixed number of times.

## 1. First loop · Pay for a forest, including its missing edges

Frege has variables, NOT, set OR and multiset sum tests at \(2,3,6\). AND is by De Morgan. Depth counts OR and modular nodes after expansion. Use input, excluded middle, weakening, cut, the two whole-line OR merges, correct signed empty tests and the expanded equivalence or four signed clauses for
\[
 Y\leftrightarrow ((X\land\neg D)\lor(Z\land D)),\qquad
 X=[U=j],\quad Z=[U=j-1],\quad Y=[U+D=j].
\]
There is no internal reassociation. Set fresh variables to zero while retaining syntactic keys. Follow 52S §§1–2 on singletons and double negatives. Flatten only positive ORs at the line root for replay. The flat names are literals, signed tests and negative ORs. Count just one copy of each name, including one literal per sign and bit. A cut on a positive OR can lose its full expansion. Merges preserve the union even with overlaps.

As in 52S §1 the flat names have depth at most \(h-1\), except possibly the whole expanded equivalence. Indeed a deeper nonpositive-OR name cannot first be supplied in a nonsingleton OR, or created by a structural step without already being supplied. Each signed axiom has at least two distinct disjuncts (the new test and the edit have different depths), and the whole equivalence expands as a negative OR with two children of depth at most \(h-1\). It and its opposite can use these two summaries. We stop at the first false line.

A summary has a fixed query list and a Boolean function of its answers. Cost counts elementary queries, allowing separate charges for duplicate requests. Constants cost zero. Given permanent answers \(F\), a hit has the required readings in \(F\) and value true. Live means some admissible extension reading the list gives true. Hits and deaths persist by restriction. Whenever a choice is made, actually extend the list to the selected answers. A query function is stored also on argument tuples outside the admissible domain.

For (1) assume \(W<n^3\), and use 52S's first restriction. Delete base prisms independently with small constant probability and fix uncovered edges by a uniform near-solution, choosing the defect in the live giant by the pattern alone. The initial loss is small enough with probability at least \(7/8\). A literal costs at most one, a modular test of literals at most one affine reading, including arbitrarily many literal copies. For an OR on \(u\) distinct original bits, the chance of no fixed true literal is \(\le e^{-\gamma u}\). Indeed take a constant fraction on distinct edges with disjoint covering neighborhoods and disjoint cycles. Each loses all its at most three prisms with constant probability independently. Conditional on the pattern the corresponding labels are independent uniform by cycle additions in the original graph. This gives bounded second moments for the cost of either sign and for the flat literal mass of an unhit such OR (at most \(2u\)). A fixed true literal supplies a permanent hit. All one-layer costs and surviving expansions are \(O(L)\) simultaneously except with probability \(o(1)\). No independence between gate costs is needed.

At stage \(j=1,\ldots,m\) summarize ORs of depth \(j+1\), and the part of **every** modular sum consisting of children of exact depth \(j\). All lower summaries are already available. Use a single query for the literal subtotal when needed. For \(j>1\) let \(K_{j-1}=O_h(T_{j-1})\) bound the previous individual costs and surviving positive expansions. Thresholds \(T_j\) will increase by powers. Below use \(K_0=1\) **in expectations only**.

### ORs with shared subtrees

Process each distinct OR of this depth once. If it has a flat hit, store true. Otherwise if the live flat cost exceeds \(T_j\), read a cheapest live name true and store true with that explicit witness. In the remaining case store the OR of the live flat names, with their query lists. Store its complement for the other sign. At omission a dead name cannot later be exhibited on compatible readings, by restriction to the omission list. In particular a forced OR always has a permanently read true **flat** name, even when the witness was obtained through another OR.

Forcing costs at most \(\sum_i c_i^2/T_j\) on live flat costs \(c_i\). For each **immediate** wire, a nonpositive-OR child contributes at most its squared cost. A positive OR child without a hit contributes at most the square of its surviving flat mass. Overlap only overcharges. At stage one these bounds have constant expectation even when frequently reused. At later stages they are \(O_h(K_{j-1}^2)\) by induction, including lower ORs summarized much earlier. Thus the upper bill is \(O_h(W K_{j-1}^2/T_j)\) in expectation. This avoids counting grandchildren as separate wires to the grandparent.

### Projected recurrences

For each modulus project the multiset endpoints of all used append axioms onto children of depth \(j\). Identify identical projections across residues, formulas and axioms. Include empty projections. Edits at other depths give loops with no change here. In the remaining graph put
\[
 w(U)=\sum_{D\in\operatorname{supp} U} a_D,
\]
where \(a_D\) is the stored child cost. Count a distinct child once even at large multiplicity. Use the actual multiplicity in evaluating the sum. On appending \(D\) the increase lies in \([0,a_D]\). Fix an undirected spanning forest **before** costs and restrictions are chosen. Isolated projections are allowed.

Take a uniform integer \(t\in[T_j,2T_j)\). A light vertex \(w\le t\) evaluates all its children. A heavy one uses a constant subtotal. On each **forest** edge \(U\to V=U+D\) with heavy \(V\), permanently read the edit, including repeated edits. If \(U\) is light also read its entire support. Conditional on the costs, the mean edge bill is bounded by
\[
 3a_D\,{\bf1}_{w(V)>T_j}\ \le\ 3a_D w(V)/T_j.
\]
Indeed the crossing probability is at most \(a_D/T_j\) and the old side then costs less than \(2T_j\). Without the second payment a crossing can leave the old subtotal variable. Without the first, two frozen endpoints can have a variable increment.

Root each tree arbitrarily and assign an edge to its endpoint farther from the root. The support size of \(V\) is at most one plus that of the assigned endpoint, regardless of orientation. The sum of these bounds is \(O_h(W)\), by choosing one written gate representative per distinct projection at the stage. At stage one \(\mathbb E[a_Dw(V)]\le O(|\operatorname{supp}V|)\) by Cauchy–Schwarz on the one-layer bounds. Later use \(O_h(K_{j-1}^2|\operatorname{supp}V|)\). In particular there is no charge for the degree of a multiset vertex. Averaging the upper bills and requiring the good initial restriction gives a simultaneous preprocessing bound
\[
                  O_h\left(W\sum_{j=1}^m K_{j-1}^2/T_j\right).           \tag{3}
\]
For precision, use the random upper estimates only for stage one and choose a good outcome there by Markov. Later take a threshold no worse than its conditional mean. The estimates can be applied before making the readings they pay for.

After the stage's readings take one realizing assignment. For every heavy vertex compute its constant from the stored child functions on that assignment. **Preserve all omissions** in those functions, so dead disjuncts stay omitted. Never restore the original subtree in a higher snapshot. One need not read all these children in the game at once.

Here is why a spanning forest suffices. On **any full bit assignment agreeing with the permanent readings**, evaluate the stored functions, even off the admissible domain. Each forest edge has endpoint difference exactly the stored edit bit modulo the modulus. This is direct for light endpoints. A crossing has the old side and edit fixed, and a heavy pair has the edit fixed. Subtract from each interpreted subtotal the formal sum of stored child bits with the original multiplicities, evaluated on that same assignment. The discrepancy is constant on a tree. Therefore every omitted edge has the correct difference too. All empty subtotals are zero. Earlier identities still hold on later assignments extending the payments. Joint admissible readings used in replay have such a realization. Telescoping only identities on separately admissible lists, without the full-assignment argument, would leave a gap.

The literal score, earlier subtotals and later ones agree unchanged on an edit outside their stage. Sums through depth \(j+1\) cost at most \(1+2\sum_{i\le j}T_i=O_h(T_j)\). This finishes the induction for (3).

## 2. Second loop · Replay on distinct roots, then free the OR wires

Put \(K=C_h T_m=o(B)\). Take the preprocessing cost at most \(B/8\) and extend the permanent list up to at most \(B/2\). Remove hit lines and dead names and retain the remaining ancestry of false. Each name costs at most \(K\). Each parent loses at most \(K\) live cost in an inference. Indeed only a positive OR pivot can lose many names, and on an unhit line its surviving flat expansion fits the bound. This includes the literal layer and the two-child exception. Reading a pivot or checking an axiom needs \(O(K)\) additional readings. For an OR the stored truth either has a permanent witness or supplies a true flat name on the joint readings. A stored false excludes every compatible such witness. For a signed recurrence the interpreted endpoint differences of §1 give the four clauses by ordinary residue arithmetic. The bounded outer connectives of an expanded equivalence agree with their children on joint readings by the OR property. Excluded middle uses opposite values of the same represented pivot. Inputs are read in full.

Some retained line has live cost \(>w=\lfloor B/8\rfloor\). Otherwise start from false, keeping readings falsifying the current live names. Before forgetting them read the surviving names of both retained premises and the necessary pivot or axiom queries. The budget is \(B/2+3w+O(K)<B\). An omitted immediate parent is hit. A true context would survive in the child, and any newly exhibited true name had to be live over the permanent list. Opposite pivots cannot both be true, including a flat positive expansion against its negative. Merges give the same flat union. Thus one can choose a false retained parent and forget everything beyond its needed readings and the permanent list. No source can end this walk.

From an expensive line follow a retained path toward false for \(\lfloor w/(2K)\rfloor\) steps. At least \(w/2\) of its original live cost survives **in common**. The path cannot end earlier. Read one common name true. This costs at least one new reading and at most \(K\), permanently removing the segment. Repeat until the list reaches \(B/3\), with overshoot at most \(K\). This proves
\[
                   P=\Omega_h(B^2/K^2).                              \tag{4}
\]
On each segment each line of mass at least \(w/2\) must use a positive root OR of fan-in \(\Omega_h(B/K)\). A single immediate child supplies at most \(K\) mass by the preceding layer bounds, even for an OR of ORs. Count identical syntactic roots only once. One can prune duplicate proof lines to their earliest occurrence. Equivalently on a retained path skip repeated identical flat roots by jumping to the last copy, before counting the steps. The next step still loses at most \(K\) from that same set. A root removed by a hit cannot recur on any later retained segment. This gives
\[
                   W=\Omega_h(B^3/K^3).                              \tag{5}
\]
The extra \(K\) compared with the written charge is real in this count. An incoming wire can reach a shared child costing \(K\).

### Charging only modular incidences and proof lines

Write \(R=P+E+n\). Assume \(R<n^3\). The following pruning is in the **interpretation**, with the original proof kept intact.

* Activate both signs of cut pivots and excluded-middle arguments. For each logical axiom activate the bounded template, including all intermediate connectives in an expanded equivalence, its modular endpoints and the appended child, with both signs. Include empty tests. Do not recursively activate the insides of arbitrary arguments. There are \(O(P)\) activated keys. Use the same singleton, sign and double-negative convention at every use, retaining the original keys for comparisons. All original literals have their usual meaning and fresh literals have their fixed values.
* Always flatten through positive ORs, active or passive. A **flat** negative OR or signed modular test whose unsigned key is inactive can be interpreted as false. These are passive names. No inference compares one to its opposite, or inspects its interior. In particular a passive negative OR need not complement its expanded positive occurrence. This assignment is only a mapping of flat names. Active negative ORs do complement the summaries of their expansions.
* For each modulus keep only nonliteral child coordinates ever appended at that modulus. Other nonliteral coordinates are sent to zero everywhere in that sum. All retained children are active. One can also set an active modular test outside all append endpoints to the corresponding constant test of zero, consistently for its key. Literal edits at endpoints still use the literal score. The projection onto kept coordinates respects every used append and every empty test.

To check the pruning directly, in weakening and both merges every carried flat name has the same interpretation on both sides. In cut the only complement query is on the activated pivot. In excluded middle it is on its activated argument. For append axioms the activated template uses the very same child bit as the projected increment. A positive OR argument agrees with its flat expansion by the OR construction, including passive false names. A bounded template OR can also be compared to its immediate activated arguments by this property. Inputs use literals alone. These are all steps. There is no requirement to evaluate passive names as Boolean functions of their original descendants.

There are now \(O(R)\) potentially nonconstant flat names at all depths, regardless of the number of unused subtrees hidden in a line. In particular we need the layer-one random bound only for activated ORs on literals, including positive pivots. A passive positive OR on many literals, if flattened inside an active OR, contributes just the distinct original literals or a fixed hit. It is never by itself a lost pivot. The modular forest estimate uses \(O_h(P+E)\) instead of \(O_h(W)\), since only incident endpoints require actual processing.

For the activated ORs at a stage let \(M\) bound the individual lower costs, \(O(L)\) at stage one and \(O_h(T_{j-1})\) later. While some unhit expansions have live mass \(>T_j\), take a live flat name occurring in the most such expansions and read it true. Each of those expansions had \(>T_j/M\) distinct live names. With \(O(R)\) candidates a fraction at least \(T_j/(C R M)\) of the remaining large expansions is hit. Death and hits are monotone, so no new large expansion enters. This costs \(O_h(R L M^2/T_j)\) in total by geometric decay, including the last step whenever the family was nonempty. Store the residual ORs as in §1. Thus a common upper bound replacing (3) is
\[
                    O_h\left(R L^3\sum_j T_{j-1}^2/T_j\right),\qquad T_0=1.
\]
The layer-one maximum is absorbed in \(L^3\). The same replay gives (4). This argument allows arbitrary large conjunctions and ORs to come in by weakening.

### Exact optimization and the attempted crossing

The rows checked with `peak` use \(s+c_0 t_{j-1}-t_j\le1\), \(t_0=0\), and \(s+a t_m\le b\). Write \(g_0=0,\ g_j=1+c_0g_{j-1}\), and \(\delta=(b-1)/(1+a g_m)\). The solution is \(s=1+\delta,\ t_j=g_j\delta\), certified by weights \(a c_0^{m-j}/(1+a g_m)\) and \(1/(1+a g_m)\) on the last row.

| Accounting | \(c_0,a,b\) | \(h=3\) | \(h=4\) |
|---|---|---|---|
| 52S written | \(1,2,3\) | \(5/3\) | \(7/5\) |
| Shared wires (3),(5) | \(2,3,3\) | \(3/2\) | \(6/5\) |
| Lines plus edited inputs (4) | \(2,2,2\) | \(4/3\) | \(8/7\) |
| Hypothetical written replay \(s+t_m\le3\) | \(1,1,3\) | \(2\) | \(5/3\) |
| Hypothetical written replay \(s+2t_m\le4\) | \(1,2,4\) | \(2\) | \(8/5\) |

For (1) take \(T_j=\lceil B^{t_j}\rceil\), and suppose \(W\) less than a sufficiently small constant times \(B^s\). Equation (3) is at most \(B/8\), contradicting (5) for a small enough constant. For (2) use the same construction with base \(B/L^3\) and its own exponents. Equation (4) suffices even with the smaller base. The \(n\) term in \(R\) is negligible for each fixed depth. All actual choices have \(t_m<1\).

The hypothetical rows optimize the displayed inequalities alone. At depth four their last threshold exponent even exceeds one, so those entries are not usable replay parameters. The two hypothetical depth-three optima are exactly quadratic **in \(B\)** and have \(t_1=1\). Even those would require checking constants at linear query cost, and would not cross \(n^2\). Doubling the per-stage threshold difference in the written rows alone also gives 2. Combining that change with \(s+t_m\le3\) gives \(7/3\) at depth three. The next loop attacks the threshold premise. Merely storing one \(K\)-cost witness per black pebble rescales the price and path length alike to order \(B/K\). The 49S–50S price/ball approach at that scale has hard graphs of order \(O((B/K)^2\log(B/K))\) for the designated-sink tests. It supplies no missing power from those graph tests alone.

## 3. Third loop · A hierarchy forcing the summary cost

Here is a limitation on **any fixed-list local interpretation** with the above reading rules. It does not assume a particular threshold, forest, split between primes or order of deletion. Require literal fidelity, a permanent admissible \(F\) of length at most \(B/2\), a fixed list per test, and validity of each used signed clause on every joint admissible reading over \(F\). A query may be any full affine score on the original bits. Signed occurrences use the bit or its Boolean complement. The same target test has the same summary at every use. Allow any legal initial prism fixing losing a sufficiently small constant fraction of edges. This includes repeated deletions whose final fixing has this property.

Choose integer branching numbers \(r_1,\ldots,r_m\ge2\) and \(u_0=1,\ u_j=\prod_{i\le j}r_i\). Take \(M=u_m\le B/16\). Use disjoint pairs of base-vertex triangles, one distinguished triangle edge per triangle, and the two label-one bits \(x_i,y_i\) on a pair. Generate \(x_i y_i\) by the ternary residue-two test on \(x_i,y_i\). In groups of \(r_1\) sum these bits by binary parity. Repeat on groups of \(r_j\) previous outputs up to level \(m\). Each final output is the binary inner product of \(M\) pairs. Use the empty tests and **all four signed axioms at every residue of every prefix** of these computations, including the bottom ternary tests. The depth is at most \(m+2=h\). Use \(\Theta(n/M)\) disjoint full groups covering all but fewer than \(2M\) triangles. These are systems of legal axioms, with no claim they refute anything.

**Claim.** Some test must cost \(\Omega(M)\). Suppose all tests cost at most \(K\), with \(K<M/2000\). At least a constant fraction of groups have at least half their pairs intact, meaning all six triangle edges are live. This follows by counting lost edges. Take \(t=\lceil 200B/M\rceil\) such groups, possible asymptotically since \(B=o(n)\). Form one query list \(J\) from \(F\) and just their final parity-one summaries, of length \(r\le B/2+tK<B\). Extend \(F\) to these queries.

For each selected group \(i\) separately take the list \(J_i\) of \(F\), its own output queries and its \(2M\) input bits. Each is within budget. Choose a defect in the giant for \(J\) lying also in at least half of the \(J_i\) giants. Indeed each misses less than a quarter of the sites. Take a realization of the answers to \(J\) there. On **every** near-solution at this site preserving those answers and the initial fixing, the outputs of those overlapping groups equal their actual inner products and are constant.

To justify this last assertion, the local \(J_i\) readings of that assignment are admissible. Over just \(F\) and the group bits, induct that each prefix test, whenever jointly read, has its intended value. For a given queried test extend temporarily to the other tests and edit of the relevant signed axioms, costing \(O(1)\) extra summaries (at most four suffice here). Restrict to each earlier test to invoke induction. The four signed clauses force the next truth value from the selected old residue, starting with the signed empty tests. Forget temporary queries. This induction never retains all intermediate summaries. Finally use the given endpoint readings. No giant for the union of the \(J_i\) is assumed.

### Why even a specially chosen answer fiber cannot evade the claim

On the overlapping groups take all intact pairs, at least \(tM/4\ge50 B\) of them, say \(N\) pairs. From the realization just chosen, choose for each triangle a circulation toggling its distinguished bit. All these choices are independent additions on disjoint edges. For each of the \(N\) left choices its change in \(J\) is an element of \((\mathbb Z/6)^r\). Let \(U\) be the binary span of indicators of subsets whose changes sum to zero. Define \(V\) for the right choices in the same way.

Use the classical [Davenport constant bound, equation (8)](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/product-of-polynomial-values-being-large-power/B9C0A76138A688E3842DC6DA9564BB9B). A sequence of \(12r\) elements of this group for \(r\ge1\) has a nonempty zero-sum subsequence, since \(6(1+\ln(6^r/6))\le12r\). Consequently \(\dim U,\dim V\ge N-12r\). Indeed take pivot coordinates for a basis of the span. A nonzero zero-sum indicator supported off them is impossible since restriction to pivot coordinates is injective on the span. For \(r=0\) the spans are full.

Each left zero-sum subset and right zero-sum subset gives a rectangle of four realizations with the same answers and the same initially fixed edges. Their defects stay at the chosen site. The mixed binary difference of the sum of the overlapping outputs is the dot product of the two indicators. That sum is constant, so \(U\perp V\). Thus \(N\le24r\), contradicting \(N\ge50 B\). This uses a nonempty fiber through a realization and never assumes a large fiber by averaging over answers.

### Accounting obstruction

The hierarchy has \(O_h(n)\) lines and distinct gates. A level-\(j\) block with \(u_j\) pairs uses \(O(r_j^2)\) incoming modular wires over its prefixes and \(O_h(r_j^2 u_{j-1})\) written size. There are \(O(n/u_j)\) blocks. Including the lower and logical axioms,
\[
 S_{\rm written}=O_h(n(1+\textstyle\sum_j r_j)),\qquad
 W=O_h(n(1+\textstyle\sum_j u_j/u_{j-1}^2)).
\]
In particular \(M=\lfloor B/16\rfloor\) at depth three already rules out forcing \(K=o(B)\) from near-linear line or distinct-gate count alone by this interpretation. At other scales set \(r_j\) of order \(n^\epsilon\) throughout for written size. Then size \(O_h(n^{1+\epsilon})\) can require cost \(\Omega_h(n^{m\epsilon})\) when \(m\epsilon<1\). For wires instead take \(r_j\) of order \(n^{2^{j-1}\epsilon}\). The cost can be \(\Omega_h(n^{(2^m-1)\epsilon})\) at the same size exponent when \((2^m-1)\epsilon<1\). One can truncate at any stage. These are exactly the two preprocessing growth rates at the level of powers. Improving them by a fixed power uniformly, for example by replacing every stage ratio by its \(1+\delta\) power, would contradict the hierarchy. This obstruction concerns local summaries valid for arbitrary used-axiom systems. It leaves proof-specific pruning, adaptive evaluations and a better **replay** open.

## 4. Fourth loop · Give whole blocks freedom against arbitrary affine lists

Use 47S affine lines, ORs of affine residue tests with arbitrary tables. In a step with at most two premises and 256 marked occurrences, the marked premise disjunctions together must imply the marked output disjunction on the Boolean cube. Contexts survive up to union, contraction and weakening. Inputs are separate. Use search direction from a conclusion back to its premises. All constructed steps below are weakenings, cuts with optional weakening, or specified marked implications. Sources declared open have no such justification.

In the robust game a hit is a true read atom, and a line is blocked when no atom is live. At fixed \(F\), a line is available when **some** extension of total length at most \(R_*=\lfloor3B/4\rfloor\) blocks it. From a blocked target \(u\) traverse the available ancestry, then induce \(W^*(F,u)\) on vertices with \(>b=\lfloor B/8\rfloor\) distinct live names, without shortcuts. Price means the maximum single-target black pebbling price, arbitrary recomputation, placement before erasure. By 52S §4 a closed proof requires price \(>B/4\) when \(|F|\le B/4\), and at least quadratic wide volume when \(|F|\le B/8\).

The issue for the new model is availability, even after readings **chosen to interfere with whole copies**. Individual liveness does not imply a joint blocker. For instance two complementary atoms can be individually falsifiable and jointly tautological. We use the following additional distance property.

### Choosing rows

Let \(e=|E(G)|\), \(q=\lfloor B/4\rfloor\), \(k=\lfloor\log_2 B\rfloor\). Use parity keys on label-one bits, independently uniform binary rows on these \(e\) coordinates, lifted to pure binary scores by CRT. Use \(O(B^2\log B)\) keys. Require every nonzero sum of at most \(B\) distinct keys to have Hamming weight at least \(e/4\). As in 49S §4 the union bound works since each failure costs \(2^{-\Omega(e)}\) and the number of tests is \(2^{O(B\log B)}\). Decrease \(c\) as needed.

At each of eight guards there will be \(C B\) lower copies, for a sufficiently large fixed integer \(C\). Their private alphabets are disjoint. In one copy specify polynomially many lists of at most \(q+2\) private keys each. They will include the private parts of every lower line, stripping out common routing variables and the impossible markers described below. A subset of an included list automatically works. Require the following simultaneously for **every** binary subspace \(V\le\mathbb F_2^e\) of dimension at most \(B/2\). In at least half the copies at each guard, every nonempty sum on each specified list has distance \(>e/8\) from \(V\).

For fixed \(V\), by the Hamming ball bound a bad copy has probability at most
\[
  \operatorname{poly}(B) 2^{q+2+B/2-(1-H_2(1/8))e}\le 2^{-\lambda e}
\]
for a fixed \(\lambda>0\), with \(H_2\) binary entropy. Copy failures are independent for this \(V\). The union bound over at most \(2^{e\lfloor B/2\rfloor}\) ordered generator lists, eight guards and at most \(2^{CB}\) bad subfamilies works for \(C\lambda>2\). The two requirements therefore hold together. The choices can be made by exhaustive search. The graph and all index lists are specified independently of the row choices.

### From distance to admissible readings

Normalize unary edge functions by subtracting their value at label zero. Project each binary row of a held list \(F\) to the \(e\)-vector of its normalized values at label one. Let \(V\) be their span. The 48S free graph omits \(O(|F|L)\) edges and has spread \(32H_0\), \(H_0=\lceil C_0 L\rceil\). This means each pair of projected subspaces touches at least \(32H_0\) prisms per summed dimension. At spread \(H_0\) all tuples respecting the separate affine relations and held contributions are attained for each feasible boundary, including on a disconnected remainder. A prism is touched when some edge has a nonzero unary function.

Suppose on a list of \(s\le q+2\) added keys each nonempty binary sum has distance \(>e/8\) from \(V\). On \(K_F\) the new rows are independent modulo the held rows. Moreover the enlarged spaces already have spread \(H_0\). Indeed a violating pair of summed dimension \(d'\) has old intersection of summed dimension at least \(d'-s\). Thus \(32(d'-s)<d'\), so \(d'<2s\). A vector involving new keys would be supported on at most \(9H_0d'\) free edges plus the original losses, fewer than \(e/8\), impossible. Old spaces alone cannot violate spread. This proof also works with any smaller fixed positive distance fraction after decreasing \(c\).

Hence arbitrary prescriptions on that list extend \(F\), within budget. Take a baseline at a defect in the intersection of the old and enlarged giants, hold the old nonfree edges, and saturate with the same feasible boundary. Ternary readings of \(F\) are preserved too. We use this for \(|F|\le B/2\). For each good copy it holds separately for **every specified list**, without a common extension blocking all the lines.

We need two further consequences for short lists.

1. If a binary key is forced to one bit over \(F\), its vector is within \(O(H_0)\) of \(V\) **outside the common initial losses**. Indeed if no dependence holds on \(K_F\), failure of spread after one addition implies a violating dimension \(<2\) by the same argument, with a combination supported on \(\le9H_0\) edges. Otherwise saturation allows both choices. Thus at most \(|F|\) distinct keys can be forced when \(|F|\le B/2\). For \(|F|+1\) of them, combine the nearby vectors to cancel their \(V\) parts. Outside the initial losses and the union of these small supports the resulting nonempty sum vanishes, contradicting distance.
2. If exactly \(|F|\) distinct keys are forced, the approximating vectors are a basis for \(V\) by that same cancellation argument. Any nonempty sum of up to \(q+2\) other keys, with total count including the forced ones \(\le B\), is then at distance \(>e/8\) from \(V\). Subtract any combination of that basis and use the initial distance \(e/4\), losing at most the common losses and \(|F|\) small supports. Thus every such additional list is jointly free. This works for arbitrary shifted, mixed queries in \(F\), even if none is named syntactically like the keys it forces.

## 5. Fifth loop · One shared ancestry for the old private sides

Use the 52S window with \(d=\lfloor B/32\rfloor\) and \(3d+3\) fresh parity keys. A state at level \(j\) records the last \(\min(3,j)\) indexed bits of a word. Its clause is the OR of their inequalities to the recorded values. The root is empty. Append 0 and 1 in the two premises, dropping the oldest bit when full. Resolve the new marks and weaken to the old state. Order deeper levels earlier, lexicographic within a level. Use pure parity throughout, as allowed in 52S. Each of the last eight states is a three-key guard clause \(D\). Attach the following construction separately to each \(D\). Every attached line contains \(D\).

### Hard copies and joins

Use the single-sink indegree-two graphs of 49S §4 with \(O(B\log B)\) vertices and black price \(>B/4\) (the Paul–Tarjan–Celoni graphs as quoted there). One can instead enumerate finite graphs in increasing order and test configurations for the first hard one. Keep just the ancestors of its sink.

A copy has \(q\) private positive literals \(X_i\), one fresh \(Z_v\) per graph vertex and common context \(C'=D\lor\bigvee_i X_i\). Its main vertices are \(C'\lor Z_v\). Let \(A\) be a subclause of the private disjunction, possibly empty. For two parents \(u,w\) use the side
\[
             D\lor A\lor\neg Z_u\lor\neg Z_w\lor Z_v .
\]
Cut first with \(C'\lor Z_u\) to get \(C'\lor\neg Z_w\lor Z_v\), then with \(C'\lor Z_w\) to get \(C'\lor Z_v\). Use the corresponding implication for unary parents. The main vertices at graph sources are open. Removing the sink \(Z\) and each \(X_i\) outside \(A\) in turn by cutting with \(D\lor A\lor\neg Z_{\rm sink}\) or \(D\lor A\lor\neg X_i\) gives \(D\lor A\).

When the main and intermediate vertices are available and wide, price survives. Project a main pebble to its vertex and an intermediate pebble to its first parent. That parent is already present at the intermediate placement. At the final placement both required parents are represented. Use reference counts and drop all other pebbles. This simulates a schedule including the placement peak. Extra edges or vertices cannot lower this price. The wide part of one such copy has \(\Omega(B\log B)\) vertices also, by the bounded-indegree upper bound of Hopcroft–Paul–Valiant quoted in 49S §2.

To combine many derivations of a common clause \(J\), one may use the binary joins of 52S. Here is a version with distinct sibling labels and genuine marked inferences. For each sibling pair choose a fresh score whose binary projection is the parity of all five bits on one fixed edge, with a separate ternary row for the pair. Use residue-zero and residue-four tests as sibling markers. They are mutually exclusive on the full cube and both impossible on a one-hot assignment. Weaken the last step of each child to include its own marker. From \(J\lor M_0,J\lor M_1\) infer \(J\), adding the next marker by weakening as needed. This is a legal marked step. Markers are dead on admissible lists and need no readings for blockage. Fresh ternary rows can be distinct by enumeration. Use balanced joins, marking their leaves on the final cuts. No use of an inconsistent marker as an axiom is made.

### Lower copies, one per private alphabet, shared across words

Take the \(C B\) lower copies at \(D\). In each let \(A_a\) be the disjunction of the first \(k+1\) private literals, with \(k=\lfloor\log_2 B\rfloor\). All the sides of this copy just described are **open** and contain \(D\lor A_a\). Its output is \(D\lor A_a\). Importantly the hard computation and the long sequence removing the other private literals occur only once per copy.

Take \(k\) fresh routing bits \(y\) common to the guard module. For each \(w\in\{0,1\}^k\) put \(J_w=D\lor\bigvee_i(y_i\ne w_i)\). Weaken the output of copy \(a\) to \(J_w\lor A_a\). Remove the \(k+1\) tag literals one at a time with the **open** sides
\[
                         J_w\lor\neg X_{ai},\qquad i\le k+1.            \tag{6}
\]
Join these outputs across all lower copies for the same word. This gives \(J_w\). Resolve the complete binary tree on word prefixes up to, and including, the two clauses \(D\lor y_1\) and \(D\lor\neg y_1\). Stop there. No earlier \(D\) is needed. The private lists of §4 include the main and intermediate clauses, all sides, exits and word-specific strips of each lower copy, with \(D,y\) and markers omitted. They have at most \(q+2\) distinct private keys.

### Upper copies, including the original sides

Take \(B\) upper copies with new private alphabets and \(A\) empty. **Derive every one of their sides**, including \(D\lor\neg X_{ai}\), the sink complements and the Horn sides, from the two common prefix clauses by resolving \(y_1\) and weakening in the same step. The wide main sources are still open. Join the outputs at \(D\) as above. The order lower copies, strips, word joins, prefix resolutions, upper sides, upper copies, upper joins, window is acyclic. Even when many upper clauses are considered together, they use one common pair of premises and the same lower bank. The construction targets ancestry requirements, and has no irredundancy hypothesis. Resolving the common pair directly to \(D\) would also be legal.

Per guard the copies use \(O(B^2\log B)\) vertices, the strips and their sides \(O(B\,2^k(k+1))\), and the word joins and prefixes \(O(B\,2^k)\). This gives \(O(B^2\log B)\) total. In the wide induced graph, separate copies cannot be joined through the narrow strips, word nodes and upper sides for large \(B\). The unrestricted forward sets can now be large through narrow joins. I make no small-forward-set claim for the full graph.

## 6. Sixth loop · Uniform blockage, simultaneous deviations and the new failure

Call the window, all upper vertices, and the prefix tree including each **root of a word join** the protected vertices. Distinguish these roots from internal join nodes and individual leaves of a word join.

**Uniform claim.** For every protected target blocked by any \(|F|\le B/4\), \(W^*(F,u)\) contains at least \(CB/2\) complete lower wide copies at one guard, counting all main vertices and their intermediates. In particular it has price \(>B/4\) and volume \(\Omega(B^2\log B)\). The proof uses the absolute deadline, not just syntactic non-hit.

* A blocked prefix clause has its guard and recorded bits forced. Extend to read the rest of the word and follow that completion to the corresponding word-join root. All visited nodes are then blocked. For an upper side blocked at \(F\), \(D\) is forced false, and either value obtained on reading \(y_1\) takes the search to a blocked prefix clause.
* In an upper copy no main or intermediate clause can be blocked by \(F\), since \(q+3>B/4\) distinct keys would be forced. From a blocked upper join go to a leaf, as the markers are dead. From a blocked exit search backward along the removals, passing through blocked preceding contexts as long as the next restored \(X\) is forced false. Some restored \(X\) must be live before all \(q\) have been restored, by §4. Read it true. The corresponding upper complement side is now blocked. No use of a different, incompatible blocker for the earlier path is necessary.
* For a blocked window vertex read the remaining window bits and take the matching suffix path to its \(D\). At this point the held list may exceed \(B/4\). Choose an upper copy with at least one live private \(X\). Such a copy exists since at most \(B/2\) distinct keys are forced and there are \(Bq\) private keys among the upper copies. All join nodes to that leaf are blocked. Apply the exit argument in that copy, stopping at the first live private literal. The combined temporary list \(F'\) up to a full word has length at most \(B/4+3d+3+k+O(1)<B/2\), in fact less than \(3B/8\) for large \(B\). Earlier blocked clauses stay blocked. All of these are therefore available over \(F\).
* At the selected word all join paths are blocked over \(F'\). Apply §4 with the projection of \(F'\). In **each** good lower copy, every strip, exit and main or intermediate line on the way to the hard graph is separately blockable over \(F'\) by prescribing its private literals false. Even two vertex tests in an intermediate have compatible signs, on different keys. At most \(q+2\) readings are added, within \(R_*\). The common \(D\) and word bits, where present, are already false as disjuncts. Every private \(X_i\) is individually live over \(F'\) and hence over \(F\). Thus all the stated wide subgraphs are present. This proof does not combine blockers of incompatible clauses.

For example prescribing the three guard values and **one** upper \(X_{ai}\) true blocks its complement side. All such sides at this guard can use the same word and the very same lower copies on their respective four-reading lists. This follows directly from the sparse distance condition on the union of one line's keys with the prescribed keys. Even simultaneous prescriptions on many upper private bits work within the budgets. This is the particular four-reading failure of 52S repaired at the original targets.

**Every remaining target through \(k+3\) readings.** The lower copies before the strips all contain the \(k+1\) private tags in addition to \(D\), and a strip with any remaining tag contains \(D\), the word and a tag. The open sides (6) have this same minimum count. No such vertex can be blocked that cheaply by §4. The only remaining possibilities are the final strip outputs and internal word joins with clause \(J_w\) up to a dead marker. Blockage forces exactly \(k+3\) distinct keys with just \(k+3\) readings. By the saturated-count consequence in §4, **every** individual private list outside these keys is jointly free over \(F\). Take any contributing leaf of that join, or the output itself, and follow its strip back to its own lower copy. The individual blockers fit the deadline and the copy retains all its live width. Thus even these targets have price \(>B/4\). They need not have the full multi-copy volume. The uniform volume assertion applies to protected vertices, and in particular to *all* targets blockable in at most \(k+2\) readings. A test demanding full volume at unprotected single-copy outputs can already distinguish the example at \(k+3\).

**First price failure.** Read the three guard bits, all \(k\) bits of \(w\), and the specified tag true in (6). The prescribed answers are admissible by distance and saturation at the empty list. The side is blocked, is narrow and has no parents. Thus the threshold \(k+4\) for a price failure is exact. It would be incorrect to call this construction closed. Even its wholesale use of dense keys can be tested. Set all impossible markers formally false and give the ordinary parity keys arbitrary independent formal bits. Internal steps remain sound on this formal domain. Since the sink is false, some open source must be false for every such word. With \(N_0\) open sources of width at least \(r_0\) on distinct independent binary keys this requires \(N_0 2^{-r_0}\ge1\). Those short formal blockers transfer to admissible lists by distance when within budget. Thus a polynomial model of this kind cannot push **all** source blockers beyond logarithmic cost. This explains the need for additional dependencies in a further closure attempt.

### Both 52S trees still operate

On an ordered path with \(j=2a\) leading window answers held, two new readings can first block level \(j+2\). A deeper state contains three fresh independent keys, and every attachment beyond the window contains the last three guards. The forced-key bound includes arbitrary extra affine scores. The first and second choices in the prescribed order append \(00\) and \(01\), respectively, the second hitting the first. Each strict search descendant still requires a fresh key. This gives the actual earliest tree for \(d\) rounds and the triangular trace including the constant. Next the \(d\) single-bit forks at levels \(2d+1,\ldots,3d\) have exactly the opposite new marks live in the two premises. They use independent binary rows modulo the earlier ones. Either branch blocks one premise and hits the other.

After the three final guard steps every deviating word can use the same guard. The tree lists fix only window coordinates. Every lower or upper hard vertex is available along an available path from the last fork for these lists, by prescribing the desired guard, route and individual private lists. In going through the upper exits to the common premises one may for example use the last complement side. For reaching an upper main vertex itself, set its context and the applicable signed vertex tests false separately at each step. The combined counts with the window coordinates are \(<R_*\). All these prescriptions work directly by the first distance property. For the false set of any one hard line keep its private and guard literals false and vary all dropped bits jointly. This gives full binary rank on the whole false set with the same deviations available for every hard line. The lists for different lines need not coincide. The last three window positions can affect the last pivot itself, as in 52S.

There is no gain of a power by charging one incidence per old side to each vertex of its common ancestry. Already \(B\) such sides give congestion \(B\) on the same volume. The accounting LP \(s+\rho\le3,\ -\rho\le-1\) has optimum 2 with multipliers \(1,1\). For the routing cost let \(2^k=B^\kappa\) and the number of copies be \(B^\nu\). Ignoring logarithms, \( \kappa+\nu\le2,\ -\nu\le-1\) has optimum \(\kappa=1\), again with multipliers \(1,1\). These certify the proposed counts only. Neither is an upper bound on closed proofs.

## Finite verification

The [standalone probe](probe_seam53s.py) uses only Python standard-library integer and rational arithmetic. Discovery used `peak.py` on all 82 LPs. The probe independently checks feasible points and nonnegative dual certificates, including the rescaled stage rows at ten depths.

* On a projected append graph with a square, a repeated edit and a disconnected component, the probe checks the forest, elementary query lists and prices, every answer fiber for each tested threshold, the signed clauses and all residue cells at moduli 2, 3 and 6. The 5,504 disagreements with direct evaluation count endpoint comparisons including repetitions. They exercise the allowed offsets. The signed Boolean truth table is also checked independently on all 16 inputs.
* The OR test uses all \(3^6\) partial assignments. It checks each indicated query support, nonempty selected fibers, truth of the chosen witness on **every** extension in its fiber, and the entire surviving truth table for a residual OR. A separate off-domain test distinguishes a stored omission from rereading the original child. The path test uses all ternary cost vectors of length six, including zero costs, with 651 above its cutoff.
* For the hierarchy the probe checks every bit pattern of eight triangle choices and all levels of a two-stage inner product, and every one-row modulo-six coefficient vector on four bits with every nonempty answer fiber. The rectangle check tests the mixed differences and orthogonality implication. The length-six zero-sum test enumerates all multisets on the cyclic group of order six. The asymptotic zero-sum input is the cited theorem in §3. The block test checks the projected freedom criterion over all 715 binary subspaces of dimension at most two in six coordinates, including every held answer and every private two-bit image.
* The window check uses \(d=3\) and all 87 states, with earliest descendants, both choices, forks, rank and guard suffixes. The separate tail check uses one fixed false guard, \(B=16,q=4,b=2\), eight lower copies, four upper copies and **two** routing bits to keep the enumeration small. The three tags are part of the four private bits. This is a finite parameter test of the construction with \(k=2\), independent of the asymptotic choice of \(k,C,d\). A height-three pyramid gives 10 main and six intermediate vertices. Exact configuration BFS excludes four pebbles and permits five on this induced graph. The other copies are checked to have the identical ordered predecessor graph.
* The 593-vertex tail has 208 open sources. The probe checks topological order, all carried contexts and pivot signs, all marker table entries (including non-one-hot words), label distinctness and reachability from the root. The finite game uses independent private bits, with the three guard readings already spent and markers dead. Every line has at most seven further keys. For lists of at most two additional keys, avoiding a hit is equivalent to individual availability here, since the remaining deadline is nine. Bit-parallel search propagates actual available paths from **each** wide vertex of **each** lower copy. For every blocked target it checks inclusion of at least one complete untouched copy and for protected targets every untouched copy. This covers all 57,801 signed lists and 413,485 target-list pairs. A specific open strip side needs three additional readings, giving the six-reading break in this instance. The finite search does not model all arbitrary affine shifts and dependencies on the expander. Section 4 handles them in the proof.
* Each of 23 corruptions must raise its designated error. They include an incorrect dual, lost forest structure, undercharged or jointly truncated query lists, missing crossing or edit payments, a changed residue cell, a lost OR witness or empty fiber, restoration of an omitted child, a changed hierarchy truth table, a failed circulation, loss of private independence, a short window, rank loss, overlapping markers, exposed sources and broken ancestry.

Both runs from this directory exited zero with empty standard error. Standard output was identical, 184 bytes, SHA-256 `7377335d37f9723126ae2a5ea3f6da316a8d4f8c87acf3bfd0c5230ee2ce003b`.

~~~sh
taskset -c 5 python3 probe_seam53s.py
taskset -c 5 python3 -O probe_seam53s.py
~~~

~~~text
LP 82 forest 253440 5504 OR 729 248 955
paths 651 rectangles 6863 spaces 715 window 87 64
DAG vertices keys lists obligations sources 593 170 57801 413485 208
PASS seam 53S mutants 23
~~~

## Round 54 target

For Frege, charge the **use** of expensive tests in a closed replay. The hierarchy can force large summaries with a linear number of axioms. A stronger count needs to exploit where those summaries are simultaneously needed or how often their dependence on different triangle pairs survives an actual cut. For affine DAGs, require volume again at the first narrow single-copy outputs and carry that requirement recursively through their derivations. A useful obstruction must also handle a proof with genuine input dependencies, where assigning independent formal keys to all sources is impossible. The two open problems remain distinct.
