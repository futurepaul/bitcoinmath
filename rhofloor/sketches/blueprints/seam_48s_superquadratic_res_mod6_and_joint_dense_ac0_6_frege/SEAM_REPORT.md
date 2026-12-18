# Seam 48S · Witnesses for shared clauses and switching the operator characteristic

Stage 1, 17 December 2026. Proposed proofs for audit. No priority or formal verification claim.

## 1. Results and scope

On the explicit mod-five Tseitin family of 47S, and on a width-40 inner-product lift below, I obtain two results.

* **Arbitrary rows, arbitrary sharing.** Every affine refutation with \(S\) lines has, even after each of the restrictions in §3, a subgraph consisting exclusively of lines with \(\Omega(n/\log n)\) still possible disjuncts, of black pebbling price \(\Omega(n/\log n)\). In particular its undirected treewidth \(w\) satisfies
  \[
                    (w+1)\log(2+S)=\Omega(n/\log n).                 \tag{1}
  \]
  Treewidth at most \(n^{1-\epsilon}\) therefore costs \(\exp(\Omega(n^\epsilon/\log n))\) lines. The treewidth restriction need only hold on the indicated wide part. There is a simultaneous bound on forward neighborhoods in §3. This applies to the full marked calculus of 47S, including arbitrary simultaneous binary and ternary rows in a **single** atom.
* **Changing prime at checkpoints.** Each region of a fixed-depth \(\mathrm{AC}^0[6]\)-Frege proof may independently use characteristic two or three. Its native gates are unrestricted, including complete computations of dense sums. Across even one interface, there can be linear rank at **both** primes, with the same dense mod-six gates read on opposite sides. The price depends on the interaction of entries through recurrence axioms and on simultaneous storage of the remaining checkpoints. There is a version with **no restriction on the checkpoint DAG**. In another version there is **no restriction on the rank or width of an individual checkpoint**. The precise hypotheses are in §4. Section 8 allows unbounded aggregate native rank even inside one connected entry group. The proof also gives a switching result for affine regions.

In the second result, the information passed from one region to another is a statement about actual joint answers on near-solutions. An operator vector is private to a single use of a region. Different replays may even choose different substitutions. No equality of vectors over different fields is asserted.

**Limit.** Neither (1) nor the switching theorem proves a superquadratic line bound for unrestricted, arbitrary-topology affine DAGs. The unconditional size baseline remains 47S §4. The Frege theorem leaves open large connected groups of mutually constrained foreign sums combined with many simultaneously needed wide checkpoints. No separation of complexity classes follows here.

### Dependencies and conventions

The local predecessors are Seam 47S at `a1bbd8c` (§§2–3, 5–7), 47N at `9d5e95a` (§3.1) and 47I at `74e6cb8` (§§2, 6.2). I use the explicit expander construction and the stable operator and OR lemmas of 47S as inputs. The latter are specified again in §7. Thus the Frege and regional affine results depend on that manuscript, in particular its mod-five operator radius. The graph theorem uses no operator lemma. For related single-prime methods see [Gryaznov, Ovcharov and Riazanov](https://arxiv.org/abs/2404.08370), [Pang](https://arxiv.org/abs/2610.00837) and [Xiao](https://arxiv.org/abs/2612.22450). None of those single-prime theorems is applied to modulus six.

Use \(G=H\square K_3\) with the explicit simple cubic expanders \(H\) of 47S §2, arbitrary fixed orientation, boundary out minus in, and \(\beta\) one at a fixed vertex and zero elsewhere. We use only constant edge expansion, bounded degree, polynomial construction and bounded successive size ratios. Write \(n=5|E(G)|,\ L=\lceil\ln(2n)\rceil\). Give each edge five one-hot bits, their positive clause and all binary exclusions. Forbid each incident tuple with wrong signed sum by a clause of negated selected bits. This is linear size, width five, inconsistent by summation over \(\mathbb F_5\). A near-solution at \(v\) satisfies \(\partial z=\beta-1_v\). It exists by elimination on a spanning tree.

Use the exact systems of 47S §2. In particular an affine atom tests an affine score over six against any residue table. Lines are disjunctions. Inputs are special axioms. A step has at most two parents, retains the union of unmarked contexts, and the conjunction of the premise marked disjunctions implies the output marked disjunction on the Boolean cube, with at most 256 marks in total. Allow weakenings, Boolean alternatives, constants, contractions and the affine table operations there. Count used lines including axioms. For Frege use NOT, set OR and multiset residue tests at moduli \(2,3,6\), with excluded middle, weakening, cut, the two whole-line OR merges, signed empty tests and the expanded multiplexer or its four signed recurrence clauses. Depth counts OR and modular gates after expansion. Size counts all written tree nodes. Keep syntactic keys when setting extra variables to zero. Edges point from premises to conclusions. All graphs below are finite. Treewidth ignores directions.

## 2. Joint readings with a robust free graph

A query gives the **entire** score modulo six, including any constant. A single-prime reading can be lifted with zero in the other coordinate. A normalized unary function is itself a linear combination of the five one-hot bits. On one-hot assignments a row at prime \(p\) is a sum of unary edge functions normalized to vanish at label zero, plus a separate scalar. Rank always omits the scalar. A prism above a base edge comprises both endpoint triangles and the three horizontal edges. For any remaining set of base edges use the union of its prisms as free edges. A subspace touches a prism if some row is nonzero on an edge there.

Here are details of the support argument since the later switching proof needs local control after a second deletion. Put \(H_0=\lceil C L\rceil\) with \(C\) a sufficiently large absolute constant. A pair of projected row spaces has spread \(a\) if every pair of subspaces touches at least \(a\) times the sum of its dimensions in distinct prisms. Projection here just deletes edge coordinates.

**Saturation.** On a connected free graph, fix the other edges and a feasible boundary on it. If spread is at least \(H_0\), the attainable query tuples are exactly those satisfying all affine relations at each prime separately on the free edges, with the fixed contributions added. The description is independent of the feasible boundary.

Indeed, randomize a solution by uniform circulations. A character touching \(j\) prisms has expectation in modulus at most \(\gamma^j\), \(\gamma=(1-5^{-8})^{1/10}<1\). Greedily take at least \(j/5\) disjoint touched prisms and condition on a coset of their circulation spaces. On any touched prism the phase cannot be constant. Coprimality would make both components constant. Two cycles meeting just at a chosen nonconstant edge would then give zero mixed differences of its unary function, forcing an additive map from five to two or three after translation. Use two rectangles on a horizontal edge, a triangle and a rectangle on a vertical one. Each circulation space has 625 elements and distinct sixth roots have distance at least one. Squared pair distances give the stated contraction.

To sum the errors, ring independent rate-one clocks on the prisms and keep the rows vanishing on the rung prisms. The sum \(d\) of surviving dimensions drops by at least one at rate at least \(H_0d\). Thus \(F(t,x)=\mathbb E x^d\), \(x\ge1\), satisfies \(\partial_t F\le-H_0(x-1)\partial_x F\). Integration to \(x=3\) gives \(F(t,3)\le(1+2e^{-H_0t})^{d_{\rm initial}}\). At \(t=-\ln\gamma\) the expected number of surviving nonzero pairs equals the sum of \(\gamma^j\) over nonzero pairs. Subtracting the zero pair gives a bound below \(1/2\) since ranks are \(O(n)\). For a proposed tuple satisfying the relations, the kernel characters in Fourier inversion all contribute one after subtracting the target. Other fibers all have the same cardinality as the kernel. The probability is positive. Necessity is immediate.

**Robust closure.** For any list \(F\) of at most \(B=\lfloor c n/L\rfloor\) queries make the following deterministic choice, breaking ties by enumeration. While spread \(32H_0\) fails, remove the touched base edges of a violating pair of subspaces. Also repeatedly trim vertex sets of size at most half the current base, with boundary less than \(h_H/4\) times their size, where \(h_H>0\) is the original expansion. Remove their incident edges. Alternate until both tests pass. Every support deletion drops the projected rank sum by at least the offending dimension sum. Total direct deletions are at most \(64 H_0 |F|\). Trimming preserves a base of more than \(9/10\) the original size for small \(c\). In detail, with \(j\) direct deletions, the discarded vertex union \(A\) has original boundary at most \(j+h_H|A|/4\). Until half, \(|A|\le4j/(3h_H)\). A first crossing could reach at most half the original order plus \(2j/(3h_H)\), contradicting expansion of the complement for small \(c\). The surviving base has expansion at least \(h_H/4\), and its prisms cover all three layers of its vertices. Call this free graph \(K_F\). Its expansion is bounded below by a constant by rounding split triangles as in 47S §2.

An answer to \(F\) is admissible if realized with a defect anywhere in \(K_F\). It can then be realized at **each** vertex there with the same nonfree edges. Move the defect by a free path, then apply saturation. Consequently admissible answers extend and restrict along any inclusion within budget. Use a defect in the intersection of the two free graphs, and read or forget on that witness. All read input clauses hold, since the defect can avoid a specified vertex. All Boolean implications on read tests hold by actual realization. This construction does not require nested choices of free graphs.

**Local refinement.** On the free graph for \(F\), add rows of total new rank at most \(s\) at the two primes. For \(a=H_0\) or \(16H_0\), remove a set \(D\) of remaining prisms maximizing
\[
 a\cdot(\text{sum of ranks lost on deleting }D)-|D|.
\]
Here edges remain free if still covered by a remaining prism. The old rank loss is at most \(|D|/(32H_0)\), so
\[
                 |D|\le 2as.                                         \tag{2}
\]
Maximality gives spread \(a\) on the remainder by adjoining the support of any violating pair and lifting independent rows. The remainder need not be connected. **Do not discard its small components when applying saturation.** When \(as=o(n)\), the vertices of \(K_F\) outside its remaining giant number \(O(as)\), by expansion and at most \(9|D|\) lost free edges. Include isolated vertices in this count.

Suppose a labeling \(z\) has the fixed nonfree values of a near-solution for \(F\), realizes \(F\), and satisfies the vertex equations on those \(O(as)\) vertices. Hold also the lost free edges at \(z\). A solution on the remainder with any single defect in its giant exists. On each small component the required boundary balances by \(z\), outside \(K_F\) it balances by the baseline, and on the giant it balances by the global sum. Use tree elimination component by component. The character proof above works on their product, including isolated vertices. Thus **any** proposed tuple for the added rows satisfying the remaining linear relations together with \(F\), using the held values, occurs with that defect. Choose it also in the free graph of the desired query list within budget. In particular a list of large cardinality can be read by a per-prime basis when only its rank matters. This proves a local extension statement requiring checks at \(O(as)\) vertices, independent of \(|F|\).

## 3. Loop 1 — separators after erasing satisfied and narrow lines

Fix **any** admissible \(F\) with at most \(B/4\) answers. Remove lines with an already read true atom. In the remaining ancestry of false call an atom live if an admissible extension to its one query makes it true. Erase all other atoms. An erased atom stays impossible under every further extension within budget. A missing parent of a retained line has a known true witness. Set \(b=\lfloor B/8\rfloor\). Keep just the induced graph \(W_F\) of retained lines having more than \(b\) distinct live atoms. No edges are inserted across narrow lines.

Black pebbling starts empty. One may erase at will and may place a pebble with all immediate predecessors pebbled, counting the new pebble before erasure. Use the maximum, over single targets, of the minimum peak. We claim this price on \(W_F\) exceeds \(B/4\) for large \(n\).

Otherwise take the first narrow line for which all its live queries can be answered falsely with \(F\) admissibly. Such a line exists at false. Freeze these answers too. Pebble its at most two wide parents successively, retaining the earlier result. Use only ancestors of each target, by dropping unnecessary moves. At every placement store **one** read true atom for that pebble. For each earlier narrow parent temporarily read all its live queries, keep one true witness and forget the rest. Such a witness exists by minimality and restriction back to \(F\) plus those queries. Already removed parents have their witnesses in \(F\). If a witness persists in the child, use it. Otherwise read all marked queries of the step. The true witnesses in the parents and the local implication give a true output atom. Zero-premise marked axioms work the same way. For inputs read their constantly many bits and use §2. Any such true atom was live relative to \(F\). Forget every temporary answer except retained witnesses. Use the same procedure for the target narrow step, contradicting its frozen answers. Throughout, at most
\[
           B/4+b+B/4+b+O(256)< B
\]
answers are needed. With repeated queries keep their answers until their last current use. Replaying an erased vertex need not reproduce the earlier choice.

For clarity, a forest of bags partitions vertices with every edge within or between comparable bags. Load is the maximum number of vertices on one root-to-bag chain and height counts bags. For indegree two, load \(l\) and height \(u\) suffice for black price at most \(l+2u+1\). In a subtree compute the separator bag in topological order up to the target, retaining its results. A missing predecessor below it is computed recursively in its component, holding any already prepared parent. If the target lies below the bag, recurse into its component after computing the earlier separator vertices. Upon return keep only the requested result in addition to the caller's pebbles. Every required external predecessor lies in an ancestor bag and precedes the caller's target. This proves the invariant and the bound. Empty bags may be suppressed.

In an undirected tree decomposition of width \(w\), weight one bag per vertex. A centroid bag leaves components of at most half the order by connectedness of the bags of a vertex. Recursing gives height at most \(1+\lfloor\log_2 S\rfloor\) and load at most \((w+1)\) times that height. This proves (1) on \(W_F\) itself. The same replay applies to any induced subgraph. In particular large width or treewidth in an irrelevant attached computation cannot replace the requirement on \(W_F\).

### Loop 2 — many cuts and the attempted power amplification

The obstruction holds **at the same stages** as small forward balls. Starting with \(F=\varnothing\), for \(m=\lfloor B/4\rfloor\) rounds take a vertex in \(W_F\) maximizing its retained forward ball size \(V_i\) at radius \(\lfloor b/512\rfloor\). Paths here may go through narrow vertices. Each ball vertex retains at least half the starting live names because an edge can drop at most 256. A single name therefore hits at least half the ball. Set it true by one new admissible query. These lines disappear permanently, so
\[
     \sum_{i=1}^m V_i\le2S.
\]
At least half the stages have **all** these balls of size at most \(4S/m\), yet still require the wide-graph pebbling price above. One can equally charge the entire occurrence set of a most frequent live name. This separates a global storage requirement from a local expansion requirement.

An adversarial graph test rules out an inference from treewidth alone. Take a bounded-degree bipartite expander (for instance the double cover of 47S §2 before replacing ports) on \(\Theta(B)\) vertices, orient from left to right and subdivide every edge into \(B\) steps. For indegree at most two, merge the incoming ends at each right vertex by a binary tree of constant size. Attach a balanced binary join of all outputs if a unique sink is desired. Treewidth is \(\Omega(B)\) by contraction and the centroid separator argument, since deleting \(o(B)\) vertices cannot balance an expander. The graph has \(O(B^2)\) vertices and radius-\(B\) forward balls of size \(O(B)\). Even assigning each left vertex its own \(B\) names, disappearing one per step, respects forward persistence. This example has **low** pebbling price by replaying the chains. It refutes the treewidth-to-volume shortcut only. Serial diamonds independently refute counting paths with multiplicity. A proof that forces larger volume using the full admissible witness game would go beyond this argument.

## 4. Switching theorem and parameters

Choose checkpoints including final false, each a disjunction of literals and signed modular tests of literals (affine atoms for the affine version). A single disjunct and the empty disjunction are allowed. As in 47S, a region traces the deriving step of a checkpoint back to other checkpoints, called entries, and to any directly used axioms. Regions can overlap. Draw one edge from each distinct entry to its exit. Directly used inputs cost no such edge. A checkpoint designated **small** has total row rank at most \(d\), summing the ranks at the two primes after normalization. Count a bare literal at both primes. A single-prime gate contributes only its own reading. The final false is small. Call the others **stored**. These labels are choices. Take \(d\ge1\).

In each region choose \(q=2\) or 3 independently and put \(p=6/q\). Choose an arbitrary region-specific space \(E\) of normalized \(p\)-rows of dimension at most \(e\). Distance counts edges with differing unary functions and ignores scalars. All bounds below are uniform over regions.

### Frege hypotheses

1. Use the 47S §7 recurrence graph of sums at modulus \(p\) or six, with separate graphs for the two moduli. Include subformulas of entries and exit. All targets of a sum use one vertex. Edges are the used recurrence axioms adjoining one child. Isolated sums are allowed. In each component require that the difference of the literal \(p\)-rows of **any two** vertices has distance at most \(L\) from \(E\). One can use any fixed multiple of \(L\) by increasing the spread constants. There is no bound on a component's absolute starting row. A component of diameter at most \(L\) qualifies with zero dictionary. The \(q\)-parts of all gates are unrestricted.
2. At depth \(h\ge3\), in each component choose a minimum-depth vertex, choosing a literal-only vertex if there is one. The formal vectors of multiplicities of nonliteral children modulo \(p\) differ from this reference on at most \(b_0+m_0\) coordinates per vertex. One can instead impose the cap on the actual nonliteral counts and use zero reference for those coordinates. For example, \(b_0\) exceptional coordinates plus \(m_0\) unit edits suffice. At depth two use only the literal sums as in 47S §4. The expanded equivalence exceeds that depth, and a depth-two non-OR cannot first be supplied as a pivot or a child of a nonsingleton OR. Signed recurrence clauses there use only literal sums.
3. Group **small entries** in this region by connecting two whenever they meet a common foreign recurrence component, taking transitive closure. An entry meets a component if it uses a gate of that component. Isolated entries form singleton groups. Require that in each group the sum of the two ranks of **all reading rows of these entries together** is at most \(d\). The bound includes the native rows in these entries. No grouping is imposed by shared native-only gates. Stored entries and exits do not join groups. In particular many independent groups, of arbitrarily large aggregate rank, can enter a single region.

For the **regional affine version** take \(h=2\), omit the graph and grouping conditions, and require each \(p\)-row in the region, including boundaries, to be within \(L\) of \(E\). Each small entry is its own group. The unrestricted-row graph result in §3 is independent of this option.

### Storage and conclusion

Let \(P\) suffice, for each small exit, to end with all its direct stored entries simultaneously black-pebbled. Use only the ancestor graph on stored vertices, stopping at small checkpoints, with ordinary placement requiring all **stored** predecessors. Count all pebbles during the computation. This allows arbitrary replays. A small exit with no stored parents costs zero. For example if there are at most \(f\) stored predecessors per checkpoint and the induced stored graph has treewidth \(w\), one can use
\[
             P=O((w+1+f)\log(2+S))
\]
by the separator replay of §3, holding at most \(f\) prepared parents per level and at most \(f\) final targets. Neither the number of small predecessors nor any internal region topology enters this estimate.

Put
\[
 M=1+P+d+e,\quad R=n/M,\qquad
 X=L^{-7}\min\left\{R^{1/(3h)},\ (R^{1/3}/(d+1))^{1/(h-1)}\right\}.
\]
For fixed depth \(h\ge2\), if \(M(d+1)^3\le n^{1-\epsilon}\) for fixed \(\epsilon>0\), and **at \(h\ge3\), \(b_0+m_0\le\lceil X\rceil\)**, then
\[
                      \boxed{\ln(S+2)=\Omega_h(X).}                  \tag{3}
\]
Here \(S\) is written size for Frege and lines for affine proofs. For \(M=O(n^\mu),\ d=O(n^\delta)\), \(\mu+3\delta<1\), this gives all positive powers below
\[
       \min\left\{\frac{1-\mu}{3h},\frac{1-\mu-3\delta}{3(h-1)}\right\}
\]
in the logarithm of size, with the same higher-depth cap. A separate polynomial-size exclusion, **requiring \(b_0+m_0=O(L)\) at \(h\ge3\)**, is
\[
        M(d+1)^3 L^{3h+14}=o(n)\quad\Longrightarrow\quad S=n^{\omega(1)}.       \tag{4}
\]

For instance take every checkpoint small, with arbitrary DAG, arbitrarily many entry clauses, and \(e=O(n^{1/2}),\ d=O(n^{1/8})\). At depth two this gives every positive exponent below \(1/24\). Alternatively designate only false small. At depth two one then has arbitrary checkpoint widths and ranks even simultaneously, with \(P+e=O(n^{1-\epsilon})\) sufficient for every positive exponent below \(\epsilon/6\). At fixed higher depth the analogous exponent is \(\epsilon/(3h)\) with the cap of (3). Regions themselves may have unlimited fan-out, rank in the native characteristic and proof depth. Examples and qualifications follow in §8.

## 5. Loop 3 — freezing joint answers on a hidden expander

Here and below assume the size regime contradicted in (3) or (4). We will only freeze \(O(M)\) answers, well inside \(B\). Fix such an admissible \(F\), including readings of a basis of this region's \(E\) if needed. Use its robust closure from §2. There is a substitution from edge labels of a hidden cubic expander on
\[
                     t=\Theta(R/L^3)
\]
vertices with unit charge \(\beta'\). It fixes all nonfree edges and all of \(F\) on its **entire** image. Every original edge depends on \(O(L)\) hidden labels. The only possible imbalances are
\[
                  \partial z-\beta=\pi_*(\partial' y-\beta'),       \tag{5}
\]
where \(\pi\) places the hidden vertices, at most \(O(L)\) at any site, and the pushforward adds their values. In particular each local vertex check costs \(O(L)\) hidden labels. A separate substitution may be built whenever \(F\) or the region changes.

### A batch valid at every baseline

Color the surviving base edges by at most five matchings. On one current matching take the two vector-valued query maps of \(F\). For prism \(i\) let \(W_{ip}\) span all changes coming from a single edge and label there at prime \(p\), defined by differences from label zero. Constants play no role. In the two dual spaces choose subspaces \(U_p\) maximizing
\[
 H_0(\dim U_2+\dim U_3)-|\{i:\text{some } U_p\text{ sees }W_{ip}\}|.
\]
Permanently discard the support in braces from the routing graph and available pool, at cost at most \(2|F|H_0\) base edges. On the remaining matching all changes lie in \(W_p=U_p^\perp\), and any pair of dual subspaces on \(W_p\) touches at least \(H_0\) times its summed dimension, by adjoining lifts. This also shows that the remaining changes span each \(W_p\).

Select distinct remaining prisms supplying \(H_0\) bases for each \(W_p\), with **no prism repeated across slots or primes**. Here are the selection details for different fields. Form \(H_0\) slots for each prime. Give each prism a list of tagged nonzero possible single-edge changes in any one appropriate slot. Independence means linear independence separately in each slot. Put \(r=H_0\sum_p\dim W_p\). For any subfamily \(I\), the sum of ranks of its lists plus the number of prisms outside \(I\) is at least \(r\), by applying the support bound to the annihilators of the two spans on \(I\). For \(m\) remaining prisms append the same \(m-r\) independent dummy vectors in a separate slot to every list. Every subfamily now has rank at least its size. Independent representatives exist by induction. Solve any proper nonempty tight subfamily first and quotient its spans slot by slot. The residual inequalities follow by adjoining that subfamily. If no such subfamily exists, pick any nonzero item from one list and quotient its line, using the strict slack for all remaining nonempty subfamilies. Empty and singleton families are immediate. Removing dummy items leaves the required bases. Only ranks are added across fields.

Store the selected prisms as one batch. Switch on **uniform circulations** independently there around any given baseline. A character has expectation of modulus at most \(\gamma\) per selected prism whose designated basis vector it sees, by the prism calculation of §2. The sum of moduli over nonzero characters on \(W_2\times W_3\) is at most
\[
            \prod_{p=2,3}(1+(p-1)\gamma^{H_0})^{\dim W_p}-1<1.
\]
For each prime apply Hölder over its bases, using that coordinates in each basis biject the dual with the coordinate vectors. Positions are disjoint across primes, and coprimality prevents the other phase from canceling a nonconstant one. Every target in the product is therefore possible by Fourier inversion. This holds also when one space is zero. In particular a batch can undo **both** score changes caused by modifying any one horizontal edge of its color still available at the end.

### Allocation

Prepare \(\lfloor c' n/(ML)\rfloor\) batches per color. Remove every selected prism and its base-edge neighbors from future selection and routing. Within one matching they were already vertex-disjoint. Discarded supports and all these deletions together cost \(O(c'n)\) base edges, so the trimming argument of §2 leaves a constant-expansion base on a constant fraction of the original vertices. Empty batches are allowed when all remaining changes vanish. Later deletions only reduce the possible demands on an earlier batch.

Place the \(t\) hidden vertices independently uniformly in one layer of that base. Route each hidden edge by an independent \(O(L)\)-step lazy walk bridge given its endpoints, erasing loops. For precision, the symmetric walk \(I-\mathcal L/(2\Delta)\) on the base with degree bound \(\Delta\) has transition probabilities at least \(1/(2v)\) after \(O(\log v)\) steps on \(v\) vertices by the expansion estimate of 47S §5. Thus the unconditioned bridge law is bounded by twice the stationary walk law, and any fixed edge has hit probability \(O(L/n)\). Within each of five hidden matchings hits are independent. The exponential moment at one is at most \(\exp((\exp(1)-1)\sum_i p_i)\) for independent indicators of means \(p_i\). A union bound yields \(O(L)\) congestion and \(O(L)\) placements per site, the latter by the same estimate for independent placements. Fix such routes, including the site \(v_*\) of the hidden unit charge.

Now choose a near-solution for \(F\) with defect at \(v_*\). This order avoids requiring a routing through an arbitrary preselected defect. Add the signed hidden path flows. For each distinct used horizontal edge allocate a different prepared batch of its color, possible since \(O(tL)=o(n/(ML))\). Cancel the net change of the two score vectors on this edge with that batch. Use a fixed choice per resulting edge label. Baselines on selected prisms are untouched by the paths and by other batches. The corrections have zero boundary. This proves (5), the fixed values and the local cost, even for nonlinear unary label functions and path collisions.

## 6. Loop 4 — making a switch sound at a large interface

Call a small checkpoint valid if every admissible reading of its per-prime row bases makes the line true. Take bases from the rows, reading each at its own prime. All scores on the line are then determined. This definition is independent of basis by extension and restriction within budget. For stored checkpoints keep one actual true disjunct with its full score in the current list of answers.

Suppose there is a first invalid small exit. Freeze its falsifying basis answers. Replay the specified pebbling of the stored ancestors, with those answers always retained. At any step, including the final small exit, all small entries are valid, and all stored entries have true read witnesses. Include the answers for any other currently held pebbles. Extend temporarily by the \(e\) dictionary readings. Call the result \(F\). The list length is at most \(P+d+e\) up to a constant. We prove the following assertion.

> If all output disjuncts are impossible to make true by a one-score admissible extension of \(F\), this region contradicts the degree bound of §7.

Consequently a stored placement costs one new answer. Forget temporary answers including dictionary readings and discard unwanted pebbles. At the final small exit every disjunct really is impossible by the frozen basis. This contradiction proves validity inductively, including false. Notice that a small entry can be used in arbitrarily many regions without storing any witness for it.

### Adjusted gates

Build (5). All statements on its image use every hidden assignment, without assuming a solution of the hidden contradiction. Work in one Frege region. Retain all \(q\)-parts exactly on computed children. For a foreign sum \(U\), write \(r_U\) for its normalized literal \(p\)-row. Keep the actual constant shift. Subtract the reference vector of nonliteral children throughout its component as allowed in §4. This uses only children of smaller depth than every gate in the component. If the component meets a boundary gate or an empty test the reference has no nonliteral children. Borrowed children come from the same finite set of subformulas. In addition we subtract one common **literal row** \(b_C\) per component \(C\).

For a group of small entries apply (2) with \(a=16H_0\) and all its reading rows, so \(s\le d\). Denote the remaining free edges by \(J_*\). Take one linear projection \(\Pi\) onto the span of the \(p\)-rows of \(F\) restricted to \(J_*\), fixing that span. It can be defined on the whole space of normalized rows there by extending a basis. For any foreign sum in these entries we want to subtract
\[
       (I-\Pi)(r_U|_{J_*})\quad\text{extended by zero elsewhere}.    \tag{6}
\]
Two such sums of the same component prescribe the same offset. Their difference modulo \(E\) is supported on at most \(L\) edges, touching at most \(3L\) remaining prisms. On the remainder this difference after subtracting the dictionary row belongs to the enlarged projected space. Spread \(16H_0\) forces it to vanish. The dictionary is in \(F\). Thus (6) agrees, and all entries meeting that component are in the same group. Use the prescribed offset throughout the component. For a component meeting no small entry, take any one representative literal row, perform the same refinement with just this one added \(p\)-row, and use (6) for it. This includes isolated components. Components at the two different moduli may be treated separately.

The adjusted representative is constant plus a function of \(O((d+1)L)\) original edges. Indeed on \(J_*\) its projected part is a combination of \(F\), whose entire readings are fixed, so subtracting the held and lost contributions suffices. Nonfree edges are fixed and the newly lost free edges number \(O((d+1)L)\). All other adjusted literal rows in that component differ by dictionary terms and at most \(L\) more edges. Their indicators therefore have degree \(O((d+1)L^2)\) after (5).

The following two checks concern gates **outside** the group used to choose the offset.

* If any component vertex has literal row in the span of \(F\) on the original free graph, the offset is zero. The representative differs from that row modulo the dictionary on at most \(L\) edges, so its restriction modulo \(F\) vanishes by spread as above. In particular all empty tests and all stored entry witnesses are exact. Bare literals are always exact.
* More generally suppose a boundary row \(r\) of that component lies in the span of \(F\) after a **different** refinement of threshold \(H_0\) adding the two parts of one output score. By (2) at most \(4H_0\) prisms were removed there. On the original free graph \(r\) thus differs from some combination of \(F\) on edges touching at most those \(4H_0\) prisms. The representative on its own remainder differs from the same combination plus dictionary on at most \(4H_0+3L<16H_0\) prisms. This sparse difference belongs to the representative's enlarged row space even if \(r\) itself was never added to it. Spread again forces zero, hence \(b_C=0\).

Every recurrence still adds exactly the appended computed bit at each prime because both offsets cancel. This includes repeated children, wraparound, and negative literals with scalar shifts. With a common key per syntactic formula in this region, the changes therefore preserve all the modular axioms. No implication about literal correctness of an unanchored dense sum on arbitrary original inputs is needed.

### Input and output tests

For one group of small entries suppose the equations hold at the \(O(dL)\) vertices in the local refinement test of §2. The adjusted readings of **all** its entries are jointly attainable with \(F\). Indeed they have their actual held contributions and constants. On the remaining edges, every relation at \(p\) among the group and \(F\) is preserved by the same linear projection fixing \(F\). The \(q\)-relations hold by exact computation. Use local refinement to realize these readings with the defect also in the free graph for \(F\) together with a basis of the group. This is within budget. Restricting answers proves the truth of every small entry by validity. Different groups require no common extension other than \(F\).

For an output disjunct, use its own refinement of threshold \(H_0\) adding just its two rows. At \(q\) the value is exact. At \(p\) the row is either dependent on \(F\) on that remainder, in which case the second check made the offset zero, or independent, in which case every value is permitted there. With the local vertex checks passed, the adjusted joint reading is admissible with \(F\) by §2. Thus the assumed impossible disjunct is false. This is done **one disjunct at a time**, with no width factor. It is essential to allow different sets of local checks for different disjuncts.

In the affine option no offsets are used. All \(p\)-scores are exact on (5) with degree \(O(L^2)\) by the dictionary hypothesis. Use the same entry and output tests with the identity projection. The constant-size marked implication is then exact on the substituted Boolean cube.

## 7. Operator transfer and both power branches

Use the following precise inputs from 47S §§6–7 on the hidden cubic expander. Over \(\mathbb F_q[\omega]\) with \(\omega\) a primitive fifth root there are hidden edge indicator operators through radius
\[
              D_{\rm op}=\lfloor c_0 t^{1/3}/(\ln t)^{5/2}\rfloor .
\]
On a subspace of at least half dimension their short products commute, obey the Boolean and one-hot identities, and kill every wrong hidden star assignment, including multiplication by other factors within budget. Decode five hidden bits to a label with a common default on invalid words. A function on \(u\) labels has Boolean degree at most \(5u\). Pointwise polynomial identities on the decoded cube hold within budget by multilinearization. In particular an original wrong star projector kills the good subspace. Expand it on the \(O(L)\) hidden labels of the incident edges and placed hidden stars. By (5) each failing term contains a wrong hidden star or an invalid encoding.

For clarity, write \(J=\lceil\ln(100(S+2)(n+2))\rceil\). Use the common-vector OR lemma of 47S §7 in **this region only**. For an OR with Boolean child polynomials \(u_i\) of degree at most \(a_0\), its Boolean truth polynomial \(B_C\) has degree at most \(2\lceil32J\rceil a_0\), with the singleton and empty conventions. With \(\simeq\) denoting agreement on one nonzero vector the properties are
\[
 (1-B_C)u_i\simeq0,\qquad B_C=\sum_i V_i u_i,\qquad
                   \deg V_i\le2\lceil32J\rceil a_0 .                 \tag{7}
\]
One may multiply on the left and use commutations and identities within the reduced budget. The second identity is polynomial by telescoping. If a selector or cell is described by a pointwise polynomial identity, take all its products with the indicated degree slack before reducing on the cube. In the lemma one minimizes growth under words of length at most the degree allowance \(a\), obtaining ratio at most two. Each factor \(1-Q^{q-1}\) with \(Q\) a suitably chosen linear combination of the children reduces the rank of the outstanding stack of errors by a factor at most \(3/4\). The intersection of the resulting kernels has positive dimension for at most \((S+n+2)^3\) stacks. Here there are at most \(S\) Frege keys or \(S\) affine lines per replay. No union over replays, extensions or truth patterns occurs. We use \(D_{\rm op}\ge 2000a\), increasing the constant in \(a\) to cover the local selectors below.

**Why many small premises act as one.** For a small entry group branch on the hidden labels computing its lost free edges and the original stars to be checked, including the hidden stars placed there. This costs \(O((d+1)L^2)\) degree. Also fix the values of a basis of its native rows by multiplying by their cell indicators, at cost \(O(dL)\) since \(1-(P-j)^{q-1}\) tests a native sum and each original bit costs \(O(L)\). These branch projectors sum to one on the decoded cube. On a branch all adjusted literal readings of the group are determined. For \(p\), (6) reduces the remaining contribution to \(F\) minus held and lost contributions. For \(q\), use the chosen basis. Inconsistent branches vanish. Branches failing a local check kill the vector by the wrong-star calculation. On every other nonempty branch, each entry has a true disjunct by §6. If \(T\) denotes its branch projector and \(u_i\) that disjunct, \(Tu_i=T\) pointwise. Thus \(T(1-B_C)\simeq0\) by (7). Sum over branches. Stored premises act as one by their single exact witness. Direct inputs use their constant-width wrong-assignment calculation. For the affine version, include the at most \(d\) foreign basis indicators as well, at cost \(O(dL^2)\) in total.

For an impossible output disjunct, branch just on its own local vertex checks. On passing branches the disjunct is false pointwise by §6. Failing branches kill the vector. Thus every child acts as zero and the exit acts as zero by (7), including an empty exit.

**Local proof induction.** With NOT evaluated by complement, (7) makes a bounded OR agree with one minus the product of failures. Indeed the product kills \(B_C\) and fixes \(1-B_C\) on the vector. The empty and multiplexer axioms thus act as one by the offset calculation. For weakening and merging, a multiplier killing every child kills the OR by (7), and one killing the OR kills each child by the first relation. This gives both directions of the whole-line grouping rule with overlaps. For cut multiply the conclusion complement by each of the two complementary pivot values in turn. Each product kills the corresponding premise by its disjuncts. Since that premise acts as one, the product acts as zero. Adding the two equalities makes the conclusion complement act as zero. Excluded middle is immediate. For an affine step, its output complement kills carried atoms and output marks. Multiply by one chosen marked atom per parent. The product of those chosen atoms times all output marked failures vanishes pointwise by the marked rule, hence the chosen product times the complement kills the vector. Reassemble one premise at a time by (7) and use its truth, also for empty marked groups and zero or one parent. These are local calculations with at most 256 marked factors. Induction uses previous truth only on the common vector. The exit would act as one and zero, as required for the assertion in §6.

**Degree accounting.** Put \(B_*=\max\{J,1+b_0+m_0\}\), using \(B_*=J\) at depth two. A first layer costs \(O(LJ+(d+1)L^2)\), including ORs on literals. A higher modular test costs \(O((d+1)L^2)\) plus \(O(1+b_0+m_0)\) times the previous maximum degree. Interpolate the foreign residue on its residual computed bits and each literal cell, and use the native field polynomial for the other part. Constants and repetitions are handled before this interpolation. All computed bits are Boolean pointwise on the decoded cube. OR costs \(O(J)\) times the child bound. Borrowed nonliteral children have smaller depth. Thus take
\[
             a=C_h L\big(B_*^h+(d+1)L B_*^{h-1}\big).                \tag{8}
\]
This covers branch projectors, the local calculations and the affine atom-plus-OR case at \(h=2\). All additional products have a bounded number of factors at this scale. The rank lemma uses only a further constant margin as in 47S §7.

Here \(D_{\rm op}=\Omega(R^{1/3}/L^{7/2})\) since \(\ln t=O(L)\). Under (3)'s power hypothesis, \(X\gg L\). If \(\ln(S+2)\le X\), the stated higher-depth cap gives \(B_*=O(X)\). Check both terms independently.
\[
 \begin{split}
  L X^h&\le R^{1/3}L^{1-7h},\\
  (d+1)L^2 X^{h-1}&\le R^{1/3}L^{2-7(h-1)} .
 \end{split}
\]
Both exponents on \(L\) are strictly less than \(-7/2\) even at \(h=2\). The first branch is smaller exactly when \(d+1\le R^{1/(3h)}\), with equality giving a tie. Substituting the upper powers of \(M,d\) in both terms gives the two exponents in §4. This proves (3). For (4), suppose \(S\le n^C\) on a subsequence and **\(b_0+m_0=O(L)\) at \(h\ge3\)**. Then \(a=O_{C,h}((d+1)L^{h+1})\). Cubing its ratio to the radius costs \(O(M(d+1)^3 L^{3h+27/2}/n)=o(1)\). In both cases \(M L=o(n)\), \(t\to\infty\) and all local deletion counts are \(o(n)\). This proves (4).

## 8. Tests of the switching hypotheses

### A variant bounding only the foreign rank across an entry group

There is a useful alternative to §4 condition 3. Keep the rank sum bound \(d\) on **each individual small checkpoint**. In a group require only that the \(p\)-rows of its foreign gates together have rank at most \(r\). Count bare literals via the native prime for this condition. There is **no aggregate bound on the native rank of that group**. For example all entries can contain a common dense six-test and each have a different native test, of full rank together. The group is connected and \(r=1\) suffices, with constant \(d\). This includes many uses of a single offset across disparate native computations.

Keep \(M,R\) as defined and put \(\Lambda=(r+1)(d+1)\). Replace \(d+1\) by \(\Lambda\) in \(X\), calling the new scale \(X'\). Then (3) holds with \(X'\) if \(M\Lambda^3\le n^{1-\epsilon}\) and **\(b_0+m_0\le\lceil X'\rceil\) at \(h\ge3\)**. In the polynomial-size exclusion (4) use \(M\Lambda^3L^{3h+14}=o(n)\) and **\(b_0+m_0=O(L)\) at \(h\ge3\)**. For powers \(\mu,\delta,\rho\) bounding \(M,d,r\), respectively, the two powers in the minimum become \((1-\mu)/(3h)\) and \((1-\mu-3\delta-3\rho)/(3(h-1))\) when \(\mu+3\delta+3\rho<1\), with the cap for \(X'\).

To prove this, change the spread in the initial robust closure for this version of admissibility from \(32H_0\) to \(32(d+1)H_0\) and the query budget to \(\lfloor c n/((d+1)L)\rfloor\). This suffices since \(M(d+1)L=o(n)\). Keep the output refinement at \(H_0\). Construct (6) by adding only the group's foreign gate rows to \(F\), with first refinement threshold \(a_1=16(d+1)H_0\). The proof of (2) uses half the initial spread or less and deletes at most \(2a_1r\) prisms. For a component without small entries use a single representative instead. The offset checks still work. Their slack has only increased.

For **each entry separately**, refine the first remainder a second time by adding just the native readings of that entry, including any bare literals. Their rank is at most \(d\). Use threshold \(H_0\), with the projected spaces of the first refinement now playing the role of the old spaces in (2). This deletes at most \(2H_0d<a_1\) further prisms. No new foreign dependence can appear, since a nonzero old projected row would have touched at least \(a_1\) prisms. In detail, any relation among the foreign rows and \(F\) on the second remainder already vanished on the entire first remainder, so the contributions of the newly held edges cancel in that relation as well. Hence the readings adjusted using the first remainder still meet all foreign constraints on the second. Native readings are exact. Use the giant and local checks after **both** deletion sets, always measuring expansion from the original \(K_F\). A bare literal read at the native prime has a unique Boolean value, so its other reading is automatically correct too. The total lost edges and local checks are \(O(\Lambda L)\). In the branch argument of §7 read these edges and fix just that entry's native basis. This proves truth for every entry on the same vector, without requiring a joint realization of all native readings. The leading literal cost and the selector cost are \(O(\Lambda L^2)\), giving (8) with \(\Lambda\) in place of \(d+1\). Both estimates following (8) then apply with the stated replacements.

### Large interfaces and actual use of recurrences

Consider many small entries on separate dense mod-six sums of literals. If no two are connected through a foreign recurrence component or through a shared entry with several foreign tests, the rank check is per entry. A receiver can use the actual recurrence for every one of these sums and its one-child extension. These pairs have distance one. All sums can use the same bits, with unrelated coefficients. There is no bound on the number of such pairs or the rank of their union. One can also take one stored entry containing all these sums and let it feed many regions. With the prescribed storage bound only one true witness for that entry is charged.

Here is an explicit way to realize the interaction syntactically. From a literal premise \(x\) and a test \(X=[U=j]\), make the checkpoint \(x\vee X\) by weakening. For \(Y=[U+B=j]\), use \(B\vee\neg X\vee Y\) to cut to \(x\vee B\vee Y\). Another entry \(\neg B\vee X'\) or a derived side clause can continue the calculation. In particular from \(x\) one can supply \(x\vee\neg B\) and \(x\vee\neg Y\) and cut back to \(x\). To combine many channels in **one** region, form \(x\vee\bigvee_i Y_i\) by weakening, derive \(x\vee\neg Y_i\) from entries \(x\vee\neg X_i\) using \(B_i\vee X_i\vee\neg Y_i\) and \(x\vee\neg B_i\), then cut them all out. All these distinct entries are used. Pick distinct base sums of equal length, with distinct extensions, so the foreign graph consists of disjoint edges. This derivation has arbitrarily many entries and its recurrence clauses are used as premises of cuts. It illustrates syntax and reuse only.

Separately, a region native at two can use complete binary sums grown from empty, and the next region native at three can use complete ternary sums grown from empty, with the mixed channels above passing between them. One may iterate the signed recurrence cuts on any sequence of children using the corresponding signed child premises. There is no bound on native recurrence diameter. For a more demanding test, a sender can build an arbitrary dense binary family from empty and the receiver can continue each by a bounded number of appends in a ternary-native region. The analogous ternary family can cross back. The receiver pays only for the interaction groups and the differences in its own foreign graph. A single choice of prime for the entire calculation need not satisfy those conditions.

For a concrete rank test take \(m\) distinct edges, and the sums of the bits for label one on all but the \(i\)-th edge, \(i=1,\ldots,m\). Their common row matrix \(J_m-I_m\), with \(J_m\) all ones, has rank \(m\) at two and three when \(6\mid m\), since the kernel would consist of constant vectors killed by \(m-1\). These rows do admit a simple common center. To avoid that shortcut, take \(m\) independent uniform mod-six rows on the same distinguished bits. At either prime the probability all weights are at least \(m/4\) tends to one by a binomial tail. Full rank at both has probability bounded below by the product of \(\prod_{i=1}^m(1-p^{-i})\) for \(p=2,3\), by CRT independence. At either prime the number of dictionaries of dimension at most \(m/8\) is at most \(p^{m\lfloor m/8\rfloor}\). A fixed one covers at most
\[
       p^{m/8}64^{m/100}(1+(p-1)/64)^m < p^{m/3}
\]
rows within distance \(m/100\). A union bound over dictionaries for all \(m\) independent rows rules out both covers with probability tending to one. Restricting any unary dictionary by taking the difference at labels one and zero cannot increase rank or distance. Represent coefficients by multiplicities and pad with six copies of literals if needed, choosing equal lengths within each congruence class, or using separate batches of lengths spaced more than two apart. Thus both prime lists can resist a common small dictionary **on the checkpoints themselves**. This separates row and interaction hypotheses for prescribed interfaces. It says nothing about the existence of a short refutation using these patterns, or about every possible alternative checkpointing.

### Two unsound shortcuts

The disjunction \((2=0)\vee(3=0)\) is false over six and true on either separate reduction. In our calculation the scalar shifts are retained, zero rows project to zero, and the *same* atom has to pass its full table. Neither disjunct has a witness. The false disjunction cannot be a valid small entry. Individually zeroing foreign rows is also unsafe. Two readings sharing a free summand may differ by a nonzero held contribution. Projecting the two separately to unrelated constants can violate that relation. Equations (2) and (6) ensure one projection on each input group.

For the original CNF, the OR over all clauses \(C\) of the equations \(\sum_{\ell\in C}\ell=0\bmod 6\) is a Boolean tautology by width five and inconsistency. A semantic whole-line axiom could introduce it, then each disjunct could be deleted against its input clause in a linear number of steps. At empty \(F\) every individual disjunct is impossible in our admissible sense, since one can read its constant-size clause as well and avoid the incident vertex. The marked rule cannot introduce that whole tautology with unboundedly many output marks. Nor is it a Frege recurrence, an excluded middle or a permitted freely assumed entry. Adding it as a semantic axiom would invalidate the local induction in §7. This test also explains why the impossibility check is performed per disjunct while input validity is checked on an entire group.

## 9. Loop 5 — constant-width lift and the communication test

Replace each five-valued edge by eight bits with label
\[
                   g(x,y)=\sum_{j=1}^4 j x_j y_j\bmod 5 .
\]
At each vertex forbid every full assignment of its forty bits inducing a wrong signed sum. This explicit family is linear size with a large constant. It is inconsistent by the same global sum. On the slice \(y_j=1,\ x_j=[z=j]\) every label is represented. Pull arbitrary queries back to this slice, giving exactly the unary row model of §2. Input checks now read at most forty bits. Equation (5) still implies that a failed input requires a wrong placed hidden star. Keep syntactic keys and evaluate the new bits by these local functions. Thus (1), (3) and (4) hold on this lift, measuring row conditions on the slice, with \(n\) changed by only a constant factor. At higher depth retain \(b_0+m_0\le\lceil X\rceil\) for (3) and \(b_0+m_0=O(L)\) for (4). No general lifting theorem is assumed. For comparison, the depth-sensitive parity lift of [Bhattacharya and Chattopadhyay](https://eccc.weizmann.ac.il/report/2025/106/) uses a growing gadget.

**A possible interpolation output has an exponential obstruction.** On independent fair bit strings of length \(m\), set \(W=x\cdot y\) as an integer. Suppose a decoder of \(s\) affine line-failure bits computes \([W=0\bmod5]\) within error \(1/10\), and at most \(D\) of those bits are one on any input. Even for unrestricted mixed tables it must satisfy
\[
                \sum_{i=0}^{D} 2^i {s\choose i}\ \ge\ 2^{\Omega(m)}. \tag{9}
\]
Here each bit is a conjunction of affine table tests directly on \(x,y\), with no joint auxiliary functions. The decoder is arbitrary.

Indeed the decision lemma of 47I §6.2 for a conjunction of affine tables on fair bits gives a tree of depth \(O(\log(1/\eta))\) with error at most \(\eta\) and individual queries of bits or residues. This input is distributional. Its minor-and-guard proof is independent of the partition of the bits. Each residue answer is a disjoint union of at most six rectangles, by guessing the left partial sum. Thus the approximant has a disjoint accepting cover of size \((1/\eta)^{O(1)}\). For a primitive complex fifth root \(\zeta\), each rectangle has correlation with \(\zeta^{aW}\), \(5\nmid a\), at most
\[
                  ((1+\cos(\pi/5))/2)^{m/2}.
\]
Apply Cauchy–Schwarz to drop the \(y\)-side, introduce two copies of \(x\) and take absolute values of the independent \(y\) averages. A differing bit costs at most \(\cos(\pi/5)\). Taking \(\eta=2^{-c m}\) for sufficiently small fixed \(c>0\) proves exponentially small correlation for any one conjunction, including any product of failure bits. The target correlates by \(1/5+o(1)\) by summing the five phases. Expand the decoder on the Boolean cube into its multilinear polynomial. Terms of degree \(>D\) vanish on the attained patterns and each coefficient of degree \(i\) has absolute value at most \(2^i\) by inclusion-exclusion. This proves (9). In particular constant \(D\) forces exponential size.

**Where the reduction fails.** Affine refutation soundness provides a false-premise search, with no such decoder or overlap bound. Even on the lift there is a linear-state deterministic search DAG that scans the input clauses, reads their at most forty bits one at a time, reports the first violation and merges all successful scans at the next clause. It uses only individual bit queries. It need not carry valid affine line contexts. On the other hand a conjunction of a long list of equality tests can have full two-party matrix rank, as \(\bigwedge_i[x_i-y_i=0\bmod6]\) gives the identity. Replacing approximate decision by exact low-rank evaluation would therefore lose an essential hypothesis. The exact two-share XOR result of 47I §2 needs an exact sharing of the **target**. Neither that sharing nor (9)'s activity hypothesis follows from this search. The scan leaves the proof-size question open.

## 10. Loop 6 — joint characters and their degree obstruction

In characteristic zero or a field containing a primitive sixth root \(\lambda\) with six invertible, every table has the exact coupled formula
\[
 [P\in A]=6^{-1}\sum_{j\in A}\sum_{k=0}^5\lambda^{k(P-j)}.
\]
All characters are multiplicative across coordinates and both prime parts use the same scalar field. This works over \(\mathbb F_7\) with \(\lambda=3\), or over \(\mathbb F_{25}\) for characteristic five. There is no split-disjunction error. By contrast, a unital module over six splits under the orthogonal idempotents 3 and 4. A tensor product over the integers of a characteristic-two and a characteristic-three module is zero, since both 2 and 3 annihilate it. Neither direct construction gives the required transfer.

The issue with the exact coupled formula is degree. Fix a primitive root \(\lambda_p\) of order \(p\mid 6\). On \(m\) independent bits, a product phase of primitive order \(p=2\) or 3 with nonzero coefficients on all bits has top multilinear coefficient \(\prod_i(\lambda_p^{a_i}-1)\ne0\). Even arbitrary simultaneous substitutions face a dimension bound. Fix any collection of at most \(2^P\) substitutions from \(t\) five-valued coordinates to \(N\) Boolean bits, each image having at least \(2^{ct}\) points for some fixed \(c>0\). For each prime there is a list of \(O(P+1)\) dense rows such that **every** substitution in the collection has a row of exact character degree \(\Omega_c(t)\) at that prime. Count substitutions as maps here, even if two maps have the same image.

Indeed if more than half of all coefficient vectors have degree at most \(d\) for one substitution, each vector is the sum of two of them by intersection with a translate of their negatives. Thus all characters have degree at most \(2d\). They span all functions on the image by orthogonality on \(\mathbb F_p^N\), since \(p\) is invertible in the evaluation field. But degree at most \(2d\) on the hidden one-hot labels has dimension at most
\[
             \sum_{i\le2d}{t\choose i}4^i
               \le z^{-2d}(1+4z)^t <2^{ct}
\]
for sufficiently small fixed \(0<z<1\) and then small enough \(d/t\). Hence at least half the rows are hard. Conditioning on weight at least \(N/4\) leaves a fixed positive failure probability for large \(N\). Sample independent lists and union bound over maps and both primes. Each hard character forces a hard cell indicator by the linear combination of its \(p\) cells. The argument equally excludes a constant-degree decoder on features of uniformly sublinear exact degree, since degrees multiply under composition. It concerns scalar polynomial evaluation or tensor coordinates with that degree accounting. It does not exclude a new noncommuting local representation or the proof-dependent offsets in §6.

## 11. Verification and open boundary

The [exact probe](probe_seam48s.py) checks finite mechanisms. The asymptotic arguments require the proofs above. Its tests include the following.

* A syntactic refutation from \(x,\neg x\) has 131 used lines and 32 genuinely shared premises. It resolves mixed dense sums along different arms and checks truth on all \(2^{12}\) assignments. A recursive separator replay uses 866 placements with peak 35. There are 152,587,890,626 paths. The two contradictory units make the input easy. This example tests replay.
* All 625 prism circulations are checked. Two dense mod-six scores have 33 joint changes around a nonzero baseline, with every one of 36 changes attainable using two prisms. Exactly 25 of 125 triples satisfy the lost vertex. In 21,600 signed recurrence checks, both choices of operator field are exercised. Of the underlying tuple trials 1,050 change under the joint projection, while independently erasing to zero gives 1,050 impossible tuples.
* Eight weighted column closures exercise both primes, the 2 versus 32 refinement thresholds and initial 64 slack. There are 275 offset checks. The two thresholds give distinct deleted sets and the weaker threshold on the representative alone would miss the sparse dependence. Twenty further deletions test preservation of foreign rank and a counterexample without slack.
* The split example, all 64 tables for all 36 input pairs over seven, all 125 labelings of an inconsistent triangle, and both \(64\)-dimensional character bases are checked. All five labels occur on the gadget slice. Of 36 residue rectangles for the sample affine reading, 35 have nonconstant inner product.
* Exact rational arithmetic checks 242 strict first branches, 337 strict second branches and nine ties over depths two through eight. The polynomial-size check covers all 588 cases with the explicit higher-depth hypothesis \(b_0+m_0=O(L)\) at \(h\ge3\). There are another 350 cases for the foreign-rank variant. The probe also checks 23 separator exponents and the \(1/24\) example.

The open step for unrestricted affine proofs is to force more distinct lines in spite of simultaneous high pebbling price and small forward balls, or replace that charge entirely. For Frege the group restriction is substantive. A large foreign recurrence computation from the empty sum can constrain many independent offsets, and the same may happen in both characteristics in one region. Allowing such computations at arbitrary simultaneous storage remains unresolved here.

### Reproduction

Both commands below exited zero with empty standard error. A byte comparison gave identical 439-byte standard output, SHA-256 `a9f5cfe810ba31a5667959708aaf3e0eadd2c19b0079b7a64b7344c76d157a6a`.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/probe_seam48s.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B rhofloor/sketches/blueprints/seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/probe_seam48s.py)
~~~
