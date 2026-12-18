# Seam 47S · Local replacements for dense modular gates and weighted path charges

Stage 1, 17 December 2026. Proposed proofs. No priority or formal verification claim.

## 1. Results

Use the explicit cubic expanders \(H\) below and \(G=H\square K_3\). Orient by enumeration. Write \(b=|V(G)|,\ m=|E(G)|,\ n=5m\). Use out-minus-in incidence \(\partial\) over \(\mathbb F_5\) and charge \(\beta\) one at the first vertex and zero elsewhere. On each edge use five bits \(x_{ej}\) for the labels \(j\in\mathbb F_5\), their positive OR, and all pairwise negative clauses. At each vertex forbid every tuple of incident labels of incorrect signed sum by the OR of the negated selected bits. This gives linear size and width five. Summing the flow equations gives the contradiction \(0=1\).

**A. Unrestricted syntax.** Every depth-two \(\mathrm{AC}^0[6]\)-Frege DAG in §2 requires
\[
                             \Omega(n^3/\ln^3 n)
\]
written nodes. This gains two log factors over 46S. The fifth moment in §4 pays for both the number of long predicates lost on a path and the cost of answering one. For unrestricted affine DAGs, including \(\mathrm{Res}(\mathrm{LIN}_{\mathbb Z/6})\), the argument still gives \(\Omega(n^2/\ln^2 n)\) lines and \(\Omega(n^3/\ln^3 n)\) atom occurrences. **No superquadratic affine line bound or unrestricted superpolynomial bound is claimed.**

**B. No global rank or distance bound on the exceptional rows.** Here are precise sufficient conditions, with constants independent of the number of proof regions. Fix a prime \(p=2\) or 3 to condition, and use \(q=6/p\) as the operator characteristic. Work on the original \(n\) bits after specializing fresh variables to zero. Choose a common space \(E\) of linear rows over \(\mathbb F_p\) of dimension at most \(r\le n\), after seeing the proof. Distance ignores constants and counts differing coordinates. Define
\[
 L=\ln n,\qquad g=\begin{cases}1&p=2\text{ or }r=0,\\
                    \lceil L\rceil&p=3,\ r>0,\end{cases}
 \qquad A=(r+1)g,\quad R=\frac n{A k}.
\]
Take \(k\ge1\). All logarithms are natural unless the base is indicated. All rows of the **other** prime are unrestricted. In particular one option allows fully unrestricted binary parity everywhere with a condition on ternary rows. A second option allows fully unrestricted ternary rows with arbitrary dense binary exceptions as follows.

Choose any set of **checkpoints** (proof lines), including the final false line. From each checkpoint take its deriving step and trace all parents backwards, stopping at other checkpoints, which serve as already proved premises. Call this a region. Regions may overlap. A bound on their sizes counts distinct nodes inside each, excluding stopped premises. One can put checkpoints at every ordinary line, allowing arbitrary stretches of ordinary reasoning between exceptional regions.

* For affine DAGs, \(S\) counts lines. Declare rows at distance at most \(k_0\ge1\) from \(E\) ordinary. Require ordinary checkpoint atoms and, in each region, rank at most \(d\) of the exceptional \(p\)-rows used in **marked** atoms there. Take
\[
             k=(d+1)(256 k_0+5\cdot6^{256}).                         \tag{1}
\]
One can take \(k=k_0\) if there are no exceptions. In fact §7 only needs a bound on the span of certain forced combinations. Rank of all exceptional rows together across the proof can reach \(n\).
* For depth-two Frege, \(S\) counts written nodes. Require ordinary \(p\)-parts of the literal sums at checkpoint gates of modulus \(p\) or six (distance at most \(k_0\)). Take \(k=k_0+m_0\) if each region contains at most \(m_0\) modular recurrence axioms. It suffices that each component of the recurrence graph of §7 has diameter at most \(m_0\). Arbitrarily many other inferences, including cuts and excluded middles on dense tests, cost nothing in this count.
* In either case if on each path there are at most \(a_0\) consecutive noncheckpoint lines, a region has at most \(2^{a_0+1}-1\) internal lines. Thus one may take \(d=256(2^{a_0+1}-1)\) or \(m_0=2^{a_0+1}-1\). This allows completely arbitrary exceptional lines in any bounded number of layers, even with unlimited width, fan-out and total number of different dense rows. The layers can recur with no limit on their number if separated by checkpoints. For example with \(r=0,k_0=1\), even \(a_0\le(1-\epsilon)\log_2 n\) suffices for a stretched exponential. There is no assumption of bounded overall proof depth in the DAG.

If \(R\ge n^\epsilon\), for fixed \(\epsilon>0\), the affine line bound is
\[
 \boxed{\displaystyle
 \ln(S+2)=\Omega\left(\frac{\max\{R^{1/5},(R/k^2)^{1/3}\}}{L^8}\right).}       \tag{2}
\]
The two terms come from separate parameter choices for small and large residuals. In particular \(A k\le n^{1-\epsilon}\) gives every positive exponent below \(\epsilon/5\) in \(\ln(S+2)\ge n^\delta\). With \(A\le n^\rho,\ k\le n^\sigma,\ \rho+\sigma<1\), take any positive \(\delta<\max\{(1-\rho-\sigma)/5,(1-\rho-3\sigma)/3\}\). With \(r=0\) and constant \(k\) this reaches all \(\delta<1/3\).

**Frege at fixed formula depth \(h\ge 2\).** Use
\[
 T=\min\{Rk/L^2,(R/L^{10})^{3h/(3h-1)}\},\qquad Y=T^{1/(3h)}/L^5 .
\]
At checkpoint \(p\)-parts require literal distance at most \(k_0\) and at most \(b_0\) distinct nonliteral children with nonzero multiplicity modulo \(p\), apart from an optional group of children with joint syntactic input support at most \(k_0\) per gate. Test every modular subformula to which the condition applies. Allow arbitrary gates off checkpoints subject only to the same recurrence count or diameter bound, with \(k=k_0+m_0\). At depths \(h\ge3\) require \(b_0+m_0\le\lceil Y\rceil\). At depth two there is no nonliteral condition by §4. Then for \(R\ge n^\epsilon\),
\[
                         \ln(S+2)=\Omega_h(Y).                          \tag{3}
\]
In particular \(A\le n^\rho,\ A k\le n^{1-\epsilon}\) gives positive \(\delta<\min\{(1-\rho)/(3h),\epsilon/(3h-1)\}\). The product hypothesis alone gives any positive \(\delta<\epsilon/(3h)\) here. At higher depth, bounded exceptional height and constant checkpoint parameters permit unrestricted parity of computed children on exceptional lines.

**Near-linear version.** In all three cases it suffices for \(S=n^{\omega(1)}\) that
\[
   A\max\{k,L\}=o\!\left(n/[L^{3h}(\ln L)^{15/2}]\right),              \tag{4}
\]
with \(h=2\) for clauses and depth two, and \(b_0+m_0=O(L)\) at higher depths. This version has no power hypothesis. Section 8 also separates dictionary dimension from residual size when the residuals meet few correction batches. For example, both can be \(\lfloor n^{2/3}\rfloor\) on lists that evade every dictionary with product at most \(n/100\), giving every positive exponent below \(1/18\) for clauses and depth two. It gives an additional way to admit regions of unlimited internal rank, including full dense derivations with small interfaces.

**Scope.** The local replacements are proof dependent. They preserve the needed implications and need not evaluate a dense gate correctly on the original cube. Every agreement needed at a shared checkpoint is enforced. The counterexample in §8 explains why one cannot require literal correctness for this argument.

## 2. Calculi and construction

The affine system is denoted \(\mathrm{Res}(\mathrm{MOD}_6)\) here. An atom is \(P\in A\) with \(P\) affine over \(\mathbb Z/6\) on Boolean bits, \(A\subseteq\mathbb Z/6\). Literals are the equations to one or zero. Lines are disjunctions, empty for false, duplicates dispensable. Count used nodes including axioms. Permit inputs, Boolean alternatives, true constants, weakening, permutation, contraction, deletion of false constants, and the following local steps, with all nonpivot disjuncts retained in the union of the contexts.

* Two tests \(P\in A,Q\in B\), one per premise, can give \(aP+bQ+c\in C\) if \(aA+bB+c\subseteq C\). Allow unary images, table enlargement, splitting and collecting on one polynomial by union, and cut deleting disjoint tables on the same polynomial.
* Allow any step with zero to two premises having a total of at most 256 marked pivot atoms including the output, provided the conjunction of the premise pivot disjunctions implies the output pivot disjunction on the entire Boolean cube. An absent premise has no condition. An empty pivot disjunction in a present premise is false. Arbitrary extra weakenings are harmless. This includes the affine rules above, with at most 64 distinct tables per polynomial.

For Frege use variables, NOT, OR of sets and residue tests \(M_{p,j}\) of multisets, \(p=2,3,6\). AND is by De Morgan, singleton OR may be identified with its child, empty OR is false. Use inputs, excluded middle, weakening by adding a disjunct to a whole line or enlarging its top disjunction, cut on \(A,\neg A\) between two disjunctions yielding the union of their contexts, and both whole-line rules
\[
 \bigvee(\{\bigvee\Gamma\}\cup\Delta)
                  \ \longleftrightarrow\ \bigvee(\Gamma\cup\Delta).
\]
There is no internal reassociation. Empty tests have the correct signed axioms. For \(X=M_{p,j}(U),Z=M_{p,j-1}(U),Y=M_{p,j}(U,B)\), use
\[
 Y\leftrightarrow((X\land\neg B)\lor(Z\land B)),\quad
 B\vee X\vee\neg Y,\quad B\vee\neg X\vee Y,\quad
 \neg B\vee\neg Y\vee Z,\quad \neg B\vee Y\vee\neg Z .
\]
Expand equivalence as the AND of the two implications. Depth counts OR and modular gates after expansion, size sums all written tree nodes. Fresh variables are allowed. All systems must end at false.

Specialization of fresh bits retains syntactic keys, including the distinct formulas of a written OR. Equal signed linear functions may be combined when computing a row. In particular fresh constants in a child list contribute known shifts. The local affine rule always refers to implication on the Boolean cube, including zero-premise tautologies. An input is a separate axiom. A mark coinciding with a carried context may be copied for that purpose. Prune unused nodes. Directions of DAG edges run from premises to conclusion.

The starting point is the audited 46S manuscript (revision `d723ecb`), including its use of 45S. The proofs of the expander construction, admissibility, mixing, stable phases and common-vector lemma below reproduce or adapt those arguments here for completeness. Background for the calculus and rank method is [Xiao](https://arxiv.org/abs/2612.22450) and [Pang](https://arxiv.org/abs/2610.00837). The comparison of branching with path counts is also motivated by the distinct parity setting of [ECCC TR26-018](https://eccc.weizmann.ac.il/report/2026/018/). No theorem about parity decision DAGs is assumed. No degree-to-size theorem for one prime is applied to a composite system. The only specialized external theorem needed for the proofs is the precisely stated random matrix input in §6.

### Explicit expanders

Here and below expansion means at least \(h_0 |A|\) edges out of sets \(A\) of at most half the vertices, for fixed \(h_0>0\). Put \(u=2^{16},a=u^2\). On \(\mathbb F_2^{64}\) of size \(a^2\) take the first list of \(u\) generators, repetitions permitted, for which every nonconstant sign character averages in absolute value at most \(1/16\). The union bound for random choices is \(2a^2e^{-u/512}<1\) by the exponential moment \(\cosh t\le e^{t^2/2}\). The search is constant in output size. Orthogonality by cancellation bounds the mean-zero norm of this symmetric walk \(B\) by \(1/16\).

Start with the uniform degree-\(a\) looped walk on \(a\) vertices with reverse ports. From \(P\) make the walk \((I\otimes B)R_2(I\otimes B)\) on vertices times the \(a^2\) ports for two-step walks, with \(R_2\) reversing a two-step walk. The two small steps give degree \(a\), with choices reversed for the return. On cloud constants the compression of \(R_2\) is \(P^2\). A mean-zero unit vector after the first small step has cloud-constant part of norm at most one and orthogonal part of norm at most \(1/16\). If the old mean-zero norm is at most \(1/2\), the new absolute quadratic form is at most \(1/4+2/16+1/256<1/2\). This proves the invariant by symmetry.

Take the bipartite double cover, whose eigenvalues are \(\pm\lambda_i(P)\) by adding and subtracting layers. Its second largest eigenvalue is at most \(1/2\). Testing identity minus the walk on a centered indicator gives expansion at least \(a/4\). Replace each vertex by a cycle of its ports, keeping the external matching. This gives simple cubic \(H\). A boundary of size \(j\) splits at most \(j/2\) cycles. Rounding cycles to majorities changes at most \(aj/2\) vertices. If the smaller rounded side has \(s\) cycles then \(as/4\le j+aj/2\) and the original smaller side has size at most \(as+aj/2\). This gives expansion. In \(G\) round triangles instead. At most \(3j\) vertices change, the new horizontal boundary is at most \(10j\), and the smaller rounded side of \(s\) triangles has at least \(3h_Hs\) crossings for expansion \(h_H\) of \(H\). This proves expansion of \(G\). Sizes grow by a fixed factor, so one can also take a smaller cubic expander of size \(\Theta(T)\) at will for large \(T\). Everything is polynomial time in the output size.

## 3. Admissible partial answers

A prism consists of the triangles above a base edge and the three matching edges between them. One may first keep any collection of prisms live, fixing the edges outside their union by a single near-solution \(\partial z=\beta-1_v\) with \(v\) in the live giant. Such near-solutions exist by leaf elimination on a spanning tree. Assume at most \(c_1 b\) edges fixed. Deleting \(j<h_0 b/2\) edges leaves a component larger than half since otherwise summing expansion gives \(h_0b\le2j\). Its complement has size at most \(j/h_0\).

A query reads the full value of an affine score over six. On one-hot assignments it is a constant plus unary edge functions. For a list of \(s\le B=\lfloor c_2 b/\ln b\rfloor\) queries take the row spaces \(V_p\) for \(p=2,3\) on live edges, subtracting each unary function's value at zero. A row touches a prism when some edge there has nonzero function. For a set \(A\) of live prisms let \(V_p[A]\) be the rows touching only prisms in \(A\). Choose \(A\) maximizing
\[
       H_0\sum_p\dim V_p[A]-|A|,\qquad H_0=\lceil C\ln(2b)\rceil .
\]
Comparison to the empty set gives \(|A|\le 2sH_0\). The edges in the remaining live prisms are free. At most \(9|A|\) additional edges ceased to be free. For sufficiently small \(c_1,c_2\) the free giant has more than \(3b/4\) vertices. For the projected spaces \(W_p\) on free edges, any subspaces \(U_p\le W_p\) together touch at least \(H_0\sum_p\dim U_p\) remaining prisms. Adding their joint support to \(A\) increases the summed kernel dimensions by at least this sum of dimensions, by lifting bases.

The joint answer set of near-solutions is identical for every defect vertex in this free giant. Indeed, hold nonfree edges at one witness, move its defect along a free path, then randomize uniformly over solutions with the new defect and held values. The kernel characters with both free rows zero are unchanged. A character with rows touching \(j\) prisms has expectation of modulus at most \(\gamma^j\) for a fixed \(\gamma<1\). To see this, greedily take at least \(j/5\) vertex-disjoint touched prisms. Conditional on a coset of the direct sum of their internal circulation spaces, the independent uniform additions each have \(5^4\) choices by the four off-tree edges. On a touched prism the phase \(\exp(2\pi i(f_2/2+f_3/3))\) is nonconstant on every such coset. Otherwise each prime component would be constant by coprimality. Through an edge with nonconstant unary \(u\) take two cycles meeting just in that edge, oriented to add there. Use two rectangles for a horizontal edge and the triangle and a rectangle for a triangle edge. Mixed differences would give
\[
              u(x+i+j)-u(x+i)-u(x+j)+u(x)=0
                      \quad(i,j\in\mathbb F_5).
\]
Then \(u(x+\cdot)-u(x)\) is additive into \(\mathbb F_p\), hence zero. Distinct sixth roots have distance at least one, so the squared modulus of the average is at most \(1-5^{-8}\) by expanding squared pair distances. Take \(\gamma=(1-5^{-8})^{1/10}\).

To sum errors, give the remaining prisms independent rate-one exponential clocks. At time \(t\) retain rows vanishing on all prisms whose clocks have rung. The sum \(d\) of surviving dimensions drops by at least one at rate at least \(H_0d\) by the support property. For \(F(t,a)=\mathbb E a^d,\ a\ge1\), conditioning over a small interval gives \(\partial_t F\le-H_0(a-1)\partial_a F\). Two events cost second order probability on this finite graph. Integrating along \(a(u)=1+2e^{H_0(u-t)}\) gives \(F(t,3)\le(1+2e^{-H_0t})^{2s}\). At \(t=-\ln\gamma\) a pair touching \(j\) survives with probability \(\gamma^j\), and there are at most \(3^d\) surviving pairs. Consequently
\[
        \sum_{0\ne(w_2,w_3)\in W_2\times W_3}\gamma^{j(w_2,w_3)}
          \le (1+2\gamma^{H_0})^{2s}-1<1/2
\]
for \(C\) sufficiently large. Fourier inversion for the old answer sums characters of the two query lists after subtracting that answer and divides by \(6^s\), by the finite geometric sum. The zero pair contributes its kernel cardinality before division. Every other pair has the same number of preimages. The old answer therefore has positive probability, proving the assertion.

Call answers admissible when realized at a defect in their free giant. Fix choices of maximizers for sets of queries. For nested sets within budget, any admissible answer restricts to one and extends to one. Choose a defect in the intersection of the two giants, realize the given answer there and read the other list on the same witness. An input clause holds whenever its queries have been read, since the defect can avoid its vertex. Every Boolean tautology on read queries holds by actual realization. These facts also hold after specializing fresh variables to zero. In particular the mixed-difference argument shows that, for a list of binary rows, the span of its vector changes under circulations on a prism at baseline zero contains the changes from individually varying any edge there. Otherwise a separating binary functional would contradict nonconstancy. This last assertion about spans does not require small lists.

## 4. Unrestricted DAGs and weighted path charges

A non-OR line of depth two cannot first appear. Inputs are clauses, excluded middle and the four recurrence clauses have outer OR, empty tests have depth one, and the expanded biconditional exceeds depth two. The four clauses cannot contain a depth-two modular \(Y\) at this depth, since there is another distinct disjunct. A structural step making a non-OR depth-two line needs it already as a whole line or inside a nonsingleton OR, the latter too deep. Stop at the first false line. Thus no depth-two OR can serve as a cut pivot either, since its negation cannot be supplied. Singleton conventions give the same statements upon removing singleton wrappers. In particular only depth-one modular tests of literals are needed here.

For Frege first restrict as in §3 by deleting base prisms independently with sufficiently small fixed probability \(\delta>0\). Fix the edges outside the live union by a uniform near-solution with defect in the live giant chosen by the pattern alone, using any vertex on bad patterns. By expectation and Markov fewer than \(c_1 b\) fixed edges occur with probability at least \(3/4\). With positive probability also every written OR of literals on more than \(K=\lceil C_1\ln(2S+2)\rceil\) distinct input bits has a fixed true literal. Indeed choose a constant fraction on distinct edges with disjoint incident prism neighborhoods by bounded degree. For each selected edge its at most three covering prisms all disappear with probability at least \(\delta^3\), independently across these edges. Conditional on the pattern the selected labels are independent uniform by adding disjoint cycle circulations in original prisms. The chance of no success is at most \((1-\delta^3/5)^{cK}\), and there are at most \(S\) nodes. Constants and fresh literals may be evaluated first.

Here is the refinement. Flatten positive top ORs, including through pairs of NOTs, just for the representation of lines. Use as predicates the resulting literals, signed modular tests, and negative literal groups \(\neg\bigvee\Gamma\). A flat literal counts only once per sign and bit. A group with a fixed true literal is false, one with no remaining literal is true, and fixed literals can be evaluated throughout. Keep syntactic names for the other groups. A test costs one query and an unevaluated group costs its number \(c\) of distinct remaining bits. Use cost one for a literal. In the previous probability argument also include the union of **all** flat literal disjuncts of each line before applying the restriction. This adds at most \(S\) lists. A line with a fixed true literal can be removed. Thus every remaining line has at most \(2K\) flat literals, regardless of its modular tests.

We may simultaneously arrange
\[
       \sum_{\text{remaining lines}}\ \sum_{\text{nonliteral predicates}} c^5
                                  \ \le C S.                              \tag{5}
\]
Indeed one group on \(u\) distinct original bits contributes at most \(u^5\) and survives with probability at most \(\exp(-c_*u)\) for a fixed \(c_*>0\) by the disjoint-neighborhood calculation above. This gives constant expectation per written occurrence, including tests of cost one. Use Markov for failure probability at most \(1/4\), and choose \(C_1\) for the list failure probability below \(1/4\). No independence between occurrences is assumed. In the affine case skip the restriction, count every atom as a nonliteral predicate of cost one, and take \(K=1\). There the left side of (5) counts distinct atoms within each line, bounded by the total number of occurrences. Use that occurrence count in place of \(S\) on the right of (5) in this case.

The following uses exactly two features of these representations.

1. At most a constant \(C_0\) **nonliteral** predicates from either parent can fail to persist in the child.
2. With the child false, reading \(O(K)\) more queries suffices to find a false parent or contradict an axiom, provided erased predicates are known false. A parent omitted because one of its disjuncts is true cannot be the false parent.

For affine clauses these are the marked rule and §3. For Frege, the two whole-line merges have the same flat union, including \(\Delta\) and any overlaps. Weakening preserves that union or adds to it. For a cut read the pivot. A literal or modular test costs one. For a literal OR or its opposite, use the surviving list, or a known constant if any fixed literal is true or the list is empty. All unmarked contexts persist, even if the sole remaining child is expanded as a whole OR. A positive group can lose many flat literals at once, which is why item 1 excludes them. A cut cannot require a negated depth-two pivot by the syntactic observation above. The excluded middle, signed clauses, empty tests and inputs involve only boundedly many tests or groups with the same conventions. Their validity follows by realization, avoiding the input vertex for a vertex axiom. This explanation includes a whole line used as a singleton premise. Flattening is for the adversary alone, with no new inference rule.

Fix admissible answers on \(F\), initially empty. Call a predicate dead when no admissible extension to \(F\) and its queries makes it true. Erase dead predicates and remove lines with a predicate already read true, then keep the remaining ancestry of the final false line. These operations are monotone under extension by §3. A removed parent of a retained child was true, since otherwise that edge would keep it in the ancestry. A dead predicate need never be read separately, since any admissible answers that do read it extend its restriction to \(F\). Put \(w=\lfloor B/8\rfloor\), keep \(|F|\le B/2\) and suppose \(K=O(\ln n)\), as suffices for \(S<n^3\) in Frege. Some retained line has nonliteral cost at least \(w\) after erasures. Otherwise walk backwards from false, reading all surviving predicates of the current line and the extra queries in item 2, and forgetting all but \(F\) and the selected parent's surviving queries at each step. The parent contexts needed are carried or read, and the budget is at most \(B/2+w+O(K)<B\). This cannot end at an axiom.

On such a line take dyadic buckets \([z,2z)\), \(z=1,2,4,\ldots\). Some bucket contains \(M\ge w/(8 z^2)\) predicates, since otherwise summing \(2zM\) over buckets gives less than \(w\). Follow any retained path toward false. Through the first \(\lfloor M/(2 C_0)\rfloor\) steps at least \(M/2\) of the original bucket persist in common, by item 1. The path must be at least this long and the predicates are still live relative to the same \(F\). Choose one and extend \(F\) to make it true, spending at most \(2z\) queries. This permanently removes all these lines, charging disjoint mass in (5) of at least
\[
                          c' M^2 z^5\ \ge\ c'' w^2 z .
\]
Continue until \(|F|\ge B/3\). Each choice spends at least one new query and the overshoot is at most \(K=o(B)\). Hence the total mass is \(\Omega(B^3)\). In the affine case \(z=1\) and the same segments count \(\Omega(B^2)\) lines. This proves A.

### Why this still stops at a quadratic line count

The shape and persistence information alone permit a sequence of \(\Theta(B)\) disjoint chains on disjoint alphabets, each deleting one of \(B\) predicates per step. Feed their endpoints into a binary join tree. A single name hits at most \(B\) nodes. This is a counting example, with no claim of derivability. Even in a genuine DAG the entire forward neighborhood through distance \(\ell\) from a line with \(M\) surviving names retains at least \(M-C_0\ell\) of those names **at each node**. Double counting gives one name hitting at least half this neighborhood for \(\ell\le M/(2C_0)\). Thus an expansion guarantee of \(B^{1+\eta}\) nodes in such neighborhoods at every round would give \(\Omega(B^{2+\eta})\) lines, but a DAG permits remerging and the proof above gives only a path. A purported amplification counting paths with multiplicity would already fail on serial diamonds.

More precisely, when the affine proof has \(S\) lines, for each of \(\lfloor B/3\rfloor\) rounds maximize the size \(V_i\) of this retained forward neighborhood at radius \(\lfloor w/(2C_0)\rfloor\) among all retained lines with at least \(w\) live atoms. Choose the name by the double count, spending one query. Then \(\sum_i V_i\le 2S\) by permanent removal. Consequently at least half these different admissible stages have **every** such neighborhood of size at most \(4S/\lfloor B/3\rfloor\). This gives a structural requirement on putative short proofs, with the neighborhoods measured after the preceding choices. It gives no guarantee of many distinct nodes just from many branching paths.

### Limitation of one simultaneous block restriction

The following counting test from 46S also applies after replacing inputs by constant-size gadgets. Let \(N\) count actual bits, and fix at most \(2^P\) candidate restriction images \(I\subseteq\{0,1\}^N\) of size at least \(2^{3w}\) with \(w\ge2\). They can be chosen using the gadget, the graph and its near-solutions. There are \(O(P+1)\) width-\(w\) clauses of dense singleton parity equations such that on **every** candidate image at least one clause still realizes all \(2^w\) patterns. Such a clause is neither forced true nor reducible by deleting any one of its atoms on that image.

Indeed choose \(w\) independent uniform affine binary forms, including constant bits. The output vectors at two distinct points are independent and uniform by linear independence of the augmented points. For a fixed output, its count in \(I\) has mean \(|I|2^{-w}\) and variance at most its mean. The squared-deviation inequality and a union bound give probability at most \(2^{2w}/|I|\le1/4\) of any missing pattern. The weights of all forms lie in \([N/4,3N/4]\) except with probability at most \(2w e^{-N/8}\), by the sign exponential moment. Conditioning on these weights leaves failure probability below \(1/2\) for large \(N\). Take \(P+2\) independent trials, rounding up, and union bound over images. An odd test is the singleton equation with coefficients scaled by 3 and the constant moved to the target. The argument permits all polynomial-description restrictions with that image size, including ordinary coordinate fixing and intersections of affine conditions at both primes (retain bases of augmented rows). This rules out one proposed uniform simplification of arbitrary clause lists. It leaves open a proof-sensitive lifting argument exploiting the structure of actual derivations.

## 5. Conditioning in either characteristic

Choose a hidden cubic expander \(H'\) as in §2 on \(t\) vertices with unit charge \(\beta'\), and write \(y\) for its edge labels. We use \(t\to\infty,\ tL=o(n/A)\), with \(n/A\gg L\) in the sense of ratio tending to infinity. Set \(J=\lceil\ln(100(S+2)(n+2))\rceil\). Given any list of at most \((S+n+2)^C\) sets of at most \(k\) original bits (fixed \(C\)), there is a substitution with all the following properties.

* Each original bit depends on at most \(O(L)\) hidden edges. Each listed set together depends on at most
\[
                  C' L\,\min\{k,J+tL/R\}                                \tag{6}
\]
hidden edges.
* Every row of \(E\) is constant modulo \(p\) on the full image. For the \(r\) basis rows, let \(v_{ej}\in\mathbb F_p^r\) denote the vector change when just edge \(e\) changes from zero to \(j\). These changes add across edges.
* Original edge clauses hold identically. Each original vertex condition follows from the hidden stars placed there. The local check needs only \(O(L)\) hidden edges.

### Disjoint correction batches

For each base prism consider the vector changes of its 625 circulations at zero. Their span contains every individual \(v_{ej}\) there. Otherwise a separating functional contradicts the mixed-difference argument of §3 for that prime. Color the base edges greedily with five colors, so each color is a matching. Process the colors in order. For each color prepare \(N=\lfloor c n/A\rfloor\) batches, for sufficiently small fixed \(c\). In each batch use only still available prisms of that color. We require its possible changes to include the entire span of individual changes on every prism of that color still available at the end. Discard selected prisms and their vertex neighbors from all future use. Empty batches are legitimate.

For \(p=2\) start each batch with an empty basis. While a remaining prism supplies a change outside the span, select it and that circulation, discarding as stated. This uses at most \(r\) prisms. Every vector in their span can be realized by a subset, as required.

For \(p=3\) we give a self-contained construction, avoiding any assumption on sums of a constant number of bases. Let \(\mathcal P\) denote the current matching and \(D_i\) the set of vector changes in prism \(i\), including zero. In the dual of \(\mathbb F_3^r\) let the support of a subspace be the prisms on which at least one of its functionals is nonzero somewhere on \(D_i\). Choose \(U\) maximizing
\[
                   H_0\dim U-|\operatorname{supp}U|
\]
with \(H_0=\lceil C_2\ln(2n)\rceil\). Permanently exclude this support of size at most \(rH_0\) from the routing graph and the remaining pool. On the rest, all changes lie in \(W=U^\perp\). Any subspace of \(W^*\) of dimension \(s\) touches at least \(sH_0\) remaining prisms, by adjoining lifts to \(U\). In particular the remaining changes span \(W\). Write \(f=\dim W\).

We can choose \(f H_0\) different prisms there and one available change in each, partitioned into \(H_0\) bases of \(W\). Here is a proof. In \(W^{\oplus H_0}\), give each remaining prism the list consisting of its changes in any one slot. For every subset \(I\) of these prisms, the rank of the union of its lists plus the number of prisms outside \(I\) is at least \(fH_0\). Indeed the annihilator of their original span has dimension \(f-\dim\sum_{i\in I}\langle D_i\rangle\) and touches only outside \(I\). With \(m'\) remaining prisms, append the same \(m'-fH_0\) independent dummy directions in a new summand to every list. Every union now has rank at least the number of lists in it. Such lists have independent representatives by induction. A nonempty proper tight subfamily is solved first, and quotienting by its span preserves the condition on the rest. If there is no such tight subfamily, choose any nonzero representative of the first list and quotient, using the strict slack on all nonempty remaining subfamilies. Empty and one-list cases are immediate. Removing dummy representatives gives the claimed slot bases.

Store those prisms and their indicated circulations and discard selected prisms and neighbors. For independent fair choices between zero and the stored circulation, each nonzero character of \(W\) has expectation of modulus \(2^{-j}\) when it sees \(j\) nonzero columns, since \(|1+\exp(2\pi i/3)|=1\). The sum over nonzero characters is at most
\[
                 (1+2\cdot 2^{-H_0})^f-1<1 .
\]
Indeed apply Hölder across the \(H_0\) bases including the zero character, using independent coordinates for the dual in each basis. Equivalently normalize each factor to have sum of \(H_0\)-th powers one and use the arithmetic-geometric mean pointwise. Fourier inversion gives positive probability at every target in \(W\). This includes the case \(f=0\). Only one circulation per selected prism is switched on or off. When \(r=0\) skip selection altogether.

All selected prisms are mutually vertex-disjoint, including between colors. The matching condition ensures simultaneous selection within a batch. No horizontal edge of a final available prism belongs to any selected prism. Later deletions cannot enlarge the span we need to cover. At most \(O(Nrg)\) base edges were removed, an arbitrarily small fraction by choice of \(c\).

The remaining base graph has a subgraph \(H_*\) with constant expansion on at least half the original vertices. Here is the trimming argument. For original expansion \(h_H\) and \(j\) removed edges, repeatedly discard a set of size at most half the current vertex count having current boundary less than \(h_H/4\) times its size. The union discarded so far has original boundary at most \(j+(h_H/4)|A|\) for discarded union \(A\). While below half, its size is at most \(4j/(3h_H)\). A first crossing of half could reach at most half the original size plus \(2j/(3h_H)\), contradicting original expansion on the complement for sufficiently small \(j/|V(H)|\). This proves the claim by the choice of \(c\).

**Routing estimates.** On any of the constant-degree expanders used here with \(v\) vertices and maximum degree \(\Delta\), the lazy symmetric walk \(P=I-\mathcal L/(2\Delta)\) for graph Laplacian \(\mathcal L\) has entries of \(P^\ell\) at least \(1/(2v)\) for \(\ell=C\ln(2v)\) rounded up. Indeed its spectrum is in \([0,1]\) by squared differences. For \(f\ge0\) supported on at most half, integrate boundaries of level sets of \(f^2\) and apply Cauchy–Schwarz to obtain
\[
 h_0\|f\|^2\le \sum_{ij\in E}|f_i^2-f_j^2|
       \le (2\Delta\|f\|^2\textstyle\sum_{ij\in E}(f_i-f_j)^2)^{1/2}.
\]
Apply this to the two parts after subtracting a median. Their squared norms sum to at least the centered squared norm, their energies to at most the original energy. This gives mean-zero norm at most \(1-h_0^2/(4\Delta^2)\), proving mixing and logarithmic diameter.

Place hidden vertices independently uniformly in \(H_*\). For each hidden edge independently given the placements take a length-\(\ell\) walk bridge between them and erase loops, using a trivial path for equal endpoints. The unconditioned law before erasure is dominated by twice a stationary walk, since the endpoint transition probability is at least \(1/(2v)\). Hence the chance to meet a specified set of \(s\) horizontal edges is at most \(C sL/n\). Split hidden edges into at most five matchings greedily. Within a matching these events are independent since endpoints are disjoint. For independent indicators of total mean \(\mu\), their sum \(X\) satisfies \(\mathbb E e^X\le e^{(e-1)\mu}\), so \(\Pr(X>4\mu+u)\le e^{-u}\). Thus with probability tending to one

* every original edge is used by \(O(L)\) paths and every placement site receives \(O(L)\) hidden vertices, using \(u=C L\), \(tL/n=O(1)\), and the analogous independent vertex estimate,
* every listed bit set meets \(O(J+tkL/n)\) paths on its horizontal edges, using \(u=C J\) and a union bound.

Fix such a routing. Put the hidden value on each path with its traversal signs, adding overlaps in \(\mathbb F_5\). Add a fixed unit path flow from the original charge site to the placement of the hidden charge site in the full \(G\), of length \(O(L)\). This makes the original imbalance
\[
           \partial z-\beta=\pi_*(\partial' y-\beta'),
\]
where \(\pi_*\) sums over placements. Discard from use the \(O(L)\) batches touched by this fixed path. This avoids any assumption about the baseline on a selected prism.

All hidden placements and hidden routes use one chosen horizontal layer. In the following allocation a used edge means a horizontal edge used by a hidden route. Fixed-path-only edges need no correction. Independently for each color draw distinct unused batches of that color uniformly without replacement, one per used horizontal edge. There are \(O(tL)=o(N)\) draws and \(O(L)=o(N)\) discards. If \(j_0\) is the fixed baseline on an edge and \(j\) its value after summing all traversals, add circulations from its batch giving
\[
                               v_{e j_0}-v_{ej}.
\]
All selected edges of this batch start at zero and have no other modifications. Thus the sum of all changes vanishes in the conditioned prime. This accounts both for collisions with the fixed path and for several hidden paths on one original edge. No linearity of the label functions in \(\mathbb F_5\) is used.

For any listed set, at most \(k\) batches have selected edges containing its bits. The conditional chance of hitting one at a draw is at most \(\min(1,2k/N)\). Iterating the same exponential moment estimate bounds the number of hits by \(O(J+tL k A/n)\) simultaneously for all lists with positive probability. Each hit adds at most \(O(L)\) hidden edges, since the batch reads the value of a single horizontal edge. Direct paths meet the bound above, and counting separately per bit gives the other branch of (6). A vertex check uses all incident bits and all placed hidden stars, hence \(O(L)\) hidden edges. Circulations have zero imbalance. This proves the substitution properties.

When \(t\) is polylogarithmic in \(n\), all placements may be required distinct by the \(O(t^2/n)\) pair bound. Within one hidden matching the probability that two routes intersect in an edge is \(O(L^2/n)\) by exposing one and applying the stationary comparison to the other. Union over pairs gives congestion at most five with probability tending to one. Then all outside factors \(L\) in (6) and in the individual bit and vertex costs can be replaced by constants, leaving \(tL/R\) unchanged.

## 6. The local evaluation on the hidden expander

We give details to specify the radius, the field and all identities used by the substitution. We retain 45S’s clipping to improve the polylogarithmic threshold in the corollary. In this section only, use \(v=t\) for the hidden vertex count, \(l=\ln v\), incidence \(\partial\), charge \(\beta\), gradient \(\nabla=\partial^\top\). We construct through
\[
                    D=\lfloor c v^{1/3}/l^{5/2}\rfloor
\]
operators for the hidden indicators on a finite-dimensional space \(V\) over \(K=\mathbb F_q[\omega]\), \(\omega\) a primitive fifth root. On a subspace \(U\) of dimension at least \(\dim V/2\), products through length \(D\) are independent of order and repetitions. All hidden clause failure products kill \(U\).

### Stable phases

The geometric goal is a map \(s\) of mod-five edge arrays to vertex arrays modulo constants with
\[
 s(c+\nabla r)=s(c)+[r],\qquad
 |s(c+z)-s(c)|_{\min}\le v/20 \quad (|\operatorname{supp} z|\le D).       \tag{7}
\]
The second property is required at half the starts, simultaneously over edits. The norm counts minimum representative support. Fix signed paths for every unordered pair with each edge on \(O(vl)\) paths. Independent bridges as in §5, now with one per prescribed pair, suffice. The sum of their expected loads per edge before loop erasure is \(O(vl)\) by averaging the stationary comparison over ordered endpoints. The exponential moment bound for the independent indicators after erasure proves the assertion.

Write \(h_{ij}\) for the path sum from \(i\) to \(j\), antisymmetric and zero on the diagonal. Let \(\zeta=e^{2\pi i/5}\). Take normalized GUE \(A^0\) with independent upper entries \((X+iY)/\sqrt{2v}\) off diagonal and \(X/\sqrt v\) on diagonal, and an independent array of ordered entries \(T^0_I=(X+iY)/\sqrt2\) of order five. All underlying real normals are independent standard. Share them over the entire edge cube and put
\[
 A_{ij}=A^0_{ij}\zeta^{h_{ij}},\qquad
 T_{i_1\ldots i_5}=T^0_{i_1\ldots i_5}
                          \zeta^{-\sum_{j=1}^4 h_{i_j i_5}} .
\]
Each pair has its original law. A gradient conjugates \(A\) by \(D_r=\operatorname{diag}(\zeta^{r_i})\) and cancels from the tensor evaluated on five \(D_r\)-transformed arguments, since \(5r_{i_5}=0\). For a unit top vector \(u\) let \(H=T[u^5]\) denote contraction on five copies and
\[
                         F=(\overline H/|H|)u^{\otimes5}.
\]
This is independent of the phase choice and is the fifth power of a vector oriented to make the contraction positive, unique up to a fifth root. It transforms by \(D_r^{\otimes5}\).

Here are typical conditions of probability at least \(0.98\), with small fixed \(a>0\) and successive large constants. Order the eigenvalues \(\lambda=\lambda_1>\lambda_2\ge\cdots\), with unit eigenvectors \(u_j\), and let \(\eta=v^{-2/3}\).

* \(|\lambda-2|\le C\eta,\ \lambda-\lambda_2\ge4a\eta,\ \sum_{j>1}(\lambda-\lambda_j)^{-2}\le C v^{4/3}\).
* \(\|u\|_\infty\le C\sqrt{l/v}\), with at most \(v/1000\) entries below \(a/\sqrt v\) in modulus.
* For all real \(|x-\lambda|\le a\eta\), the columns of \(G(x)=\sum_{j>1}u_j u_j^*/(x-\lambda_j)\) have norm at most \(B_0=C\sqrt l\,v^{1/6}\), with off-diagonal entries at most \(Clv^{-1/3}\) in modulus.
* \(|H|\ge a\). Every ordered contraction of \(T\) on five choices, with repetitions, from \(u\) and columns of \(G(x)/B_0\) at the same \(x\) has modulus at most \(C'\sqrt l\).

For the first two edge eigenvalues we import precisely the following consequence of [Ramírez, Rider and Virág v4, (1.1), Theorem 1.1 and Proposition 3.5](https://arxiv.org/pdf/math/0607331v4). In density proportional to \(e^{-\sum y_j^2/2}\prod_{i<j}(y_i-y_j)^2\) on ordered real points, the first two \(v^{1/6}(2\sqrt v-y_j)\) converge jointly to finite strictly ordered variables. This applies to \(y_j=\sqrt v\lambda_j\). Indeed the matrix density is proportional to \(e^{-v\operatorname{tr} A^2/2}\), and unitary diagonalization gives two real directions scaled by the eigenvalue difference per off-diagonal pair in the differential at a diagonal matrix. The angular factor is invariant and repeated spectra have measure zero by the discriminant. This proves the location and gap with probability arbitrarily close to one.

For the sum of inverse squares put \(z=2+i\eta,\ s_v=v^{-1}\sum(\lambda_j-z)^{-1},\ \mu=\mathbb E s_v\). In the unordered density integration by parts yields \(\mathbb E s_v^2+z\mu+1=0\). For \(f(x)=(x-z)^{-1}\) the derivative is \(-f^2\), the pair term \(2(f(x)-f(y))/(x-y)=-2f(x)f(y)\), and \(xf=1+zf\). Gaussian decay removes the boundary. Also
\(\mathbb E|s_v-\mu|^2\le\operatorname{Im}\mu/(v\eta)\).
Indeed orthonormalize the first \(v\) monomials in weight \(e^{-vx^2/2}dx\), absorbing its square root into functions \(\phi_i\). The normalized density is \(\det(\phi_i(x_j))^2/v!\) by Vandermonde and integration. With \(K_0(x,y)=\sum_i\phi_i(x)\phi_i(y)\), the single and ordered distinct pair sum densities are \(K_0(x,x)\) and \(K_0(x,x)K_0(y,y)-K_0(x,y)^2\). In the permutation expansion all integrated slots must match, leaving identity and interchange in two slots. Thus the variance of \(\sum f\) is \(\int |f|^2 K_0(x,x)dx-\sum_{ij}|\int f\phi_i\phi_j|^2\), proving the bound. Consequently
\[
 |\mu+z/2|^2 \le |z^2/4-1|+\operatorname{Im}\mu/(v\eta)
                     \le 2\eta+v^{-1/3}|\mu+z/2|.
\]
Hence \(\operatorname{Im}\mu=O(v^{-1/3})\) and \(\mathbb E\sum|\lambda_j-z|^{-2}=O(v^{4/3})\). Apply Markov and \(|\lambda_j-z|\le\lambda-\lambda_j+(C+1)\eta\) on the location and gap event.

By unitary invariance the moduli of each eigenline have the law of a normalized complex Gaussian vector, as can be seen by independently orthogonalizing Gaussian columns to rotate the eigenbasis. The squared unnormalized moduli are independent mean-one exponentials by polar integration. Their sum lies between \(v/2\) and \(2v\) with probability tending to one by variance. The sphere tail for modulus above \(s\) is \((1-s^2)^{v-1}\) by conditioning on the remaining exponentials. This proves the maximum bound for all eigenvectors by union and the small-coordinate count for \(u\) by expectation and Markov. Squared column norms are bounded by \(O(l/v)\sum_{j>1}(\lambda-\lambda_j)^{-2}\). For fixed offset from \(\lambda\), invariance under rotations fixing one coordinate makes the off-axis part of its column uniform in direction conditional on length. The sphere tail gives the additional \(O(\sqrt{l/v})\) factor. Use a mesh of spacing at most \(v^{-12}\) with \(O(v^{12})\) points, interpolating by \(\|G'\|\le(3a\eta)^{-2}\). Conditional on \(A\), \(H\) is standard complex normal. Each normalized contraction has variance at most one by the product of squared norms. Gaussian tails on the same polynomial mesh and \(\|T\|_F\le v^3\) with high probability by its second moment justify the last condition, since multilinearity and the derivative bound control interpolation. Taking the individual probability losses sufficiently small gives the stated typicality. The conditions are gradient-invariant, since columns acquire only the common diagonal action and individual phases.

### Uniformity over sparse edits

Consider two typical pairs agreeing outside a symmetric mask of \(M\ge1\) ordered matrix positions with row counts \(r_i\) and at most \(4v^3 M\) tensor positions. Let \(\delta\) be the Euclidean distance in independent standard real normal coordinates inside the masks. Put \(E_0=A'-A\) and align the new top vector \(w\) to \(u\) with nonnegative inner product. Then
\[
 \|E_0\|_F\le\delta/\sqrt v,\quad\|T'-T\|_F\le\delta,\quad
 |\lambda'-\lambda|\le Cl\sqrt M\,v^{-3/2}\delta,\quad
 \|E_0 w\|_1\le C\sqrt{l M}\,v^{-1}\delta .
\]
Use the two Rayleigh comparisons, flatness and \(\sum|E_{0,ij}|\le\sqrt M\|E_0\|_F\). For small \(x_0=l\sqrt M\,v^{-5/6}\delta\), the eigenvalue stays in the indicated interval and
\(w=\alpha u+G(\lambda')E_0 w,\ \alpha=u^*w\in[0,1]\).
The normalized column coefficients have sum of moduli \(O(x_0)\), so \(1-\alpha=O(x_0^2)\). Expanding in those columns gives \(|T[w^5]-H|\le C\sqrt l\,x_0\). The tensor mask adds at most \(C\delta\sqrt{v^3M}(l/v)^{5/2}\le C\sqrt l\,x_0\). Phase normalization costs at most \(2/a\) times the difference. The off-diagonal resolvent bound times \(\|E_0w\|_1\), and the diagonal bound \(B_0|(E_0w)_i|\le C B_0\sqrt{l r_i}\delta/v\), give
\[
 |w_i-u_i|\le C l^{3/2}\delta(\sqrt M\,v^{-4/3}+\sqrt{r_i}\,v^{-5/6}).
\]
Here the \((1-\alpha)u_i\) term fits by smallness of \(x_0\). Telescoping the tensor factors, with the other four bounded by \(C(l/v)^2\) together, gives coordinate Lipschitz constants for \(F\)
\[
 d_I=Cl^4\left(\sqrt M\,v^{-10/3}
                 +\sum_{i\text{ in }I}\sqrt{r_i}\,v^{-17/6}\right),
 \qquad \|d\|_2\le C'l^4\sqrt M\,v^{-5/6}.                              \tag{8}
\]
For large \(x_0\) use \(2C(l/v)^{5/2}\) directly. The norm bound counts positions with multiplicity and uses \(\sum r_i=M\).

For the final estimate replace \(u\) in the tensor power alone by \(P(u)\), with each coordinate projected to the disk of radius \(1/\sqrt v\). Keep the original \(H\). Disk projection commutes with phases, preserves nonzero arguments and is nonexpanding. For the latter, add the two supporting half-space inequalities of the nearest points and apply Cauchy–Schwarz. Thus the coordinate difference estimate still holds, while the other four factors together cost only \(v^{-2}\). The phase term costs at most \(C v^{-5/2}\sqrt l\,x_0\). For large \(x_0\) use \(2v^{-5/2}\) directly. Consequently for the clipped tensor \(F^\circ=(\overline H/|H|)P(u)^{\otimes5}\), both bounds in (8) hold with \(l^{3/2}\) in place of \(l^4\). Also \(\|P(u)\|\ge a/2\) on typical pairs for \(a<1\).

For a real \(d\)-Lipschitz function of standard normals the two-sided tail at \(du\) around the mean is at most \(2e^{-2u^2/\pi^2}\) for \(d>0\). Interpolate independent standard vectors by \(X\cos t+Y\sin t\) on \([0,\pi/2]\). The velocity is independent standard normal at each time. Jensen bounds the centered exponential moment by that of the difference and then by the average exponential moment of \(\pi/2\) times the derivative. This gives \(\exp(\pi^2 d^2 s^2/8)\) at parameter \(s\). Optimize Markov on both signs. Gaussian smoothing preserves the Lipschitz bound and converges uniformly in fixed dimension, justifying differentiation.

Fix a start and an edit of at most \(2D\) edges. Routing gives \(M=O(Dvl)\) potential changes and the four tensor paths give the stated tensor mask. Zero masks need no bound. Condition on unchanged normal coordinates. The two masked marginals are standard normal related by fixed rotations. Extend each real and imaginary clipped coordinate from the typical subset of this fiber at the improved constant \(d_I\) by \(\inf_y(f(y)+d_I\|x-y\|)\) over typical \(y\), zero if empty. The triangle inequality gives agreement and Lipschitz continuity. The same extension works at both endpoints, hence conditional probability of both typical but difference above \(2d_Iu\) is at most \(4e^{-2u^2/\pi^2}\). Only the measurable endpoint event is integrated. Taking \(u=C\sqrt{Dl}\) and a union over \(2v^5\) real coordinates and at most \((1+5|E(H')|)^{2D}\) edits succeeds with probability \(1-o(1)\). By the clipped version of (8) each typical-to-typical comparison from this start then has
\[
                 \|\Delta F^\circ\|\le C l^{3/2}\sqrt{Dvl}\,v^{-5/6}\sqrt{Dl}\le C D l^{5/2} v^{-1/3}.
\]
Normalize both clipped tensors, losing a constant factor since their norms are at least \((a/2)^5\). They are fifth powers of oriented, normalized clipped vectors. For two such unit vectors with inner product \(r e^{i\theta}\), rotate by a fifth root to make \(|\theta|\le\pi/5\). Then \(1-r\cos\theta\le1-r^5\cos(5\theta)\), so this also bounds vector distance up to that rotation.

Round the oriented phases to fifth roots after independent uniform offsets per vertex shared across all starts. All finitely many top lines have nonzero entries and contractions almost surely, and ties have probability zero. A gradient adds the correct potential modulo constants. The expected fraction within \(\tau\) of a rounding boundary at a typical start is at most \(5\tau/\pi\). Choose \(\tau\) so that with probability \(>0.99\) at most \(v/1000\) coordinates are that close. Apart from those and the \(v/1000\) small entries each changed label costs at least \(a\sin(\tau)/\sqrt v\) in normalized clipped coordinate distance after alignment, since clipping preserves the threshold and normalization can only increase these moduli. Choosing \(c\) sufficiently small permits at most \(v/1000\) more changes. Averaging fixes arrays and offsets with over half of starts typical and successful. Choose a nearest typical labeling for every labeling in edge distance, once per gradient orbit and translated along it, using itself when typical. This is possible by gradient invariance, since translation on arrays is free for gradients modulo constant potentials on a connected graph. Use that neighbor's rounded potential. Every edit within \(D\) of a successful start now uses a typical neighbor within \(2D\) of the start. This proves (7).

### Operators

The field \(K=\mathbb F_q[t]/(1+t+t^2+t^3+t^4)\) has \(q^4\) elements since for both 2 and 3 the Frobenius orbit of a primitive fifth root has length four. Take \(V\) with basis indexed by the classes of edge arrays modulo gradients and \(U\) spanned by classes satisfying (7). Goodness is constant on equal-sized classes. Write \(\nu\) for a deterministic minimum-support representative modulo constants, unique below weight \(v/2\) since two such representatives agree somewhere. For edge unit \(\delta_e\) put
\[
 X_e e_{[c]}=\omega^{\beta\cdot\nu(s(c+\delta_e)-s(c))}e_{[c+\delta_e]},
 \qquad T_{ej}=5^{-1}\sum_{a=0}^4\omega^{-ja} X_e^a .
\]
These are well-defined by equivariance. From a good start put \(d(z)=\nu(s(c+z)-s(c))\). On any word using at most \(D\) distinct edges, each elementary exponent uses \(d(z+\delta_e)-d(z)\), of support at most \(v/10\). Thus phases telescope and only the net shift matters. Fourier inversion gives disjoint Boolean edge projectors summing to identity, with \(X_e T_{ej}=\omega^j T_{ej}\). A gradient of a vertex unit acts by \(\omega^{\beta_v}\) with the subscript here denoting that vertex. On a selected star tuple it acts by the phase of its signed sum. Combining the two on the same edges shows wrong tuples kill \(U\). This proves the promised local evaluation, including the stronger identities for arbitrary words on a bounded set of edges.

## 7. Local replacements and evaluation

### Affine regions

First work on the full Boolean cube, before routing. Use the following construction independently in each region. Preserve ordinary atoms exactly. Keep the \(q\)-row of every atom, its constants and its table. We replace exceptional \(p\)-rows in a way that makes every marked step valid, including a step given only by its Boolean implication.

For one marked step consider its \(s\le256\) affine scores together. Group input coordinates by their **joint** column in \((\mathbb Z/6)^s\). Put all coordinates in types occurring fewer than six times in \(I\), of size at most \(5\cdot6^{256}\). Given the bits on \(I\), the remaining attainable sums are exactly the subgroup generated by the other columns, shifted by the small-type contribution and constants. Indeed every multiplicity from zero through five can be selected separately for each type. This subgroup is the product of its two prime spans by the projections 3 and 4. In particular the actual \(q\)-sum can coexist with **any** \(p\)-sum obeying the linear relations on the large types.

For each linear functional annihilating the large \(p\)-columns, the resulting combination of the original \(p\)-rows is supported on \(I\). Transfer the ordinary terms to the right. This prescribes that a certain combination \(v\) of exceptional rows be fixed, where
\[
                     \operatorname{dist}(v,E)\le 256k_0+5\cdot6^{256}.
\]
Collect all these vectors from the steps of this region, including local tautologies. Take a basis from this list and extend it to a basis of the exceptional row span. Send the first basis identically to itself and the additional basis vectors to zero. Apply that one linear map to the exceptional rows alone. Their new distances are bounded by (1), since at most \(d\) sparse errors need be combined. Indeed it suffices to bound the dimension of the span of the prescribed vectors by \(d\), regardless of the full exceptional rank. Rows used only in passive contexts can instead have arbitrary consistent replacements. Inputs, which use ordinary literal rows, are untouched.

On any Boolean assignment the transformed tuple has the same small-type bits available as witnesses and satisfies every required \(p\)-relation on the residual sum. The \(q\)-tuple is the original one, so the two are jointly attainable on **one** Boolean assignment by the subgroup calculation. Thus the marked implication is pointwise sound. This is a local statement, with no common witnessing Boolean assignment required for different steps. Carried predicates have a consistent formula inside the region. If an exceptional atom is marked somewhere, use its replacement also when carried elsewhere in the same region. No exceptional atom needs to agree between regions at a checkpoint.

### Frege regions

Make one vertex for each distinct multiset of children of a modulus-\(p\) or modulus-six gate in the region, including subformulas of the stopped premises and the concluding checkpoint. One may keep the two moduli separate. Use a common vertex for all targets of the same sum. The recurrence graph has an undirected edge \(U\longleftrightarrow U\cup\{B\}\) (multiset addition) for each used recurrence axiom with this modulus, including each signed version. Include the relevant empty-sum vertices. A vertex is anchored if it occurs at a checkpoint in this region or is empty. Child coordinates are formal syntactic formulas. A vertex has row \(v_U\) of multiplicities reduced modulo \(p\). Neighbors differ by one formal unit, with sign depending on traversal.

On each component choose a single formal row \(b\). Take zero if anchored, otherwise take \(v_{U_*}\) at a gate of minimum formula depth in the component. In each affected gate use \(v_U-b\) in the \(p\)-part only. Keep the full other part including multiplicities. The support of \(b\) consists of children strictly below every gate depth in this component, so all new dependencies decrease depth. Subtracted children can be evaluated from the same finite set of subformulas even if absent from the particular gate. A checkpoint subformula and all its descendants are unaltered there. For each anchored component pick one anchor witnessing the checkpoint bounds (or the empty sum). In an unanchored component the residual has support at most \(m_0\) by walking from \(U_*\). In an anchored component the row differs from an ordinary row by at most \(m_0\) signed edits. For an optional group at the chosen anchor keep only children still present with the same nonzero coefficient at the new gate. Their joint support has not grown and every changed child can be charged to an edit. After converting negative literals to \(1-x\), this proves the claimed bounds on distance and nonliteral count. For an isolated unanchored gate the entire \(p\)-sum can be set to zero. The two endpoints of every recurrence still differ by exactly the appended child's computed bit in the \(p\)-component, and the other prime is exact on computed children. Every empty sum remains empty. This is why arbitrary dense sums in a few layers are possible, including modular gates applied to large computed subformulas. Modulus-\(q\) gates throughout remain unrestricted.

### Size of the simultaneous evaluation

There are at most \(S\) regions and at most \(S\) proof lines per region. For affine proofs the number of distinct atoms before copying is \(O(S)\) after pruning. Follow any occurrence toward false, where it must eventually be dropped as a mark, including deletion of constants. Context unions preserve its name. This also handles arbitrary weakening. For Frege there are at most \(S\) written nodes before copying. Use one key per syntactic formula per region, identifying **all checkpoint subformulas** across regions where they belong to a checkpoint. In the affine case use common keys for checkpoint atoms and lines. Where more than one sparse decomposition works for a shared formula, fix one. At a checkpoint use its own witnessing decomposition. Decomposition is used only to compute the specified sum on the cube and cannot change its value. No identification of noncheckpoint uses in other regions is required. These conventions are compatible with decreasing-depth recursion. In particular a gate anchored elsewhere need not be anchored in a region that uses no such checkpoint. Enlarging the list by all residual supports in all these copies still costs only a polynomial in \(S+n\). Apply §5 **once** after the replacements.

Read each hidden label from its five bits, defaulting to label zero on invalid encodings, and make the same decoding choice everywhere. Every \(\mathbb F_q\)-valued function of \(u\) labels has a multilinear polynomial of degree at most \(5u\) by Boolean interpolation. A pointwise identity on the decoded cube holds on \(U\) of §6 within the degree budget, by uniqueness of multilinearization (evaluate on subsets in increasing size). For input clauses expand failures on the involved hidden edges into assignment projectors. Non-one-hot terms vanish by the edge identities. A failed vertex clause requires a wrong placed hidden star, so that term kills \(U\) as well. This check uses \(O(L)\) edges, or \(O(1)\) under the last paragraph of §5.

Let \(\ell_0=L\) or \(1\) respectively for general or polylogarithmic routing, and put
\[
                    u=\min\{k,J+tL/R\}.
\]
For a transformed \(p\)-literal sum the dictionary part is constant. Its listed error depends on \(O(\ell_0 u)\) hidden edges. Interpolate its cell indicators there. A \(q\)-sum \(P\) gives a residue test \(1-(P-j)^{q-1}\) over \(\mathbb F_q\). A six-table adds disjoint products of the two kinds of cell indicators. Affine atom degrees are thus \(O(\ell_0 u)\). For Frege, evaluate NOT by complement, and add any nonliteral residual children in the \(p\)-part by interpolation of the residue test on their computed bits, separately for each literal-sum residue. This costs at most the sum of their degrees in addition to the literal cost. A modular node therefore costs at most
\[
           O(\ell_0 u)+(b_0+m_0+O(1))\max(\text{child degrees})
\]
including any borrowed children. For the optional group include its joint input set in §5. Each kept child is a subformula at the chosen checkpoint, so all its descendants in that region are unmodified. Once their approximating ORs are fixed, its computed value is a function of its syntactic input bits, by induction since those approximations use only computed child values. The same holds for any nested retained groups by the common decoding. The aggregate residue of the kept children can therefore be interpolated on the listed hidden labels for cost \(O(\ell_0 u)\). This computes exactly their adjusted contribution, without changing the recurrence argument. In depth two every necessary modular test is on literals by §4. Although ORs will be approximated, the computed bits are Boolean on the full cube, which suffices for the recurrence calculation.

### A common vector for OR

Here are the rank details, to make precise why the number of disjuncts costs only a logarithm. Take an integer \(a\) covering every individual degree below, and suppose \(D\ge 2000a\). Let \(\mathcal M_a\) consist of all words through length \(a\) on hidden indicators, including identity, writing \(\mathcal M_a W\) for the span of their images. In \(U\) minimize \(\rho=\dim\mathcal M_a W/\dim W\) over nonzero subspaces \(W\). Testing \(U\) gives \(\rho\le2\). Set \(Z=\mathcal M_a W\). For any stacked polynomial operator \(F\) through degree \(D-a\),
\[
                   \operatorname{rank}(F|_Z)\le\rho\operatorname{rank}(F|_W).
\]
Indeed \(\mathcal M_a\ker(F|_W)\subseteq\ker(F|_Z)\) by commutation, with dimension at least \(\rho\dim\ker(F|_W)\). All identities and input annihilations persist on \(Z\) within the reduced budget by appending the words on the right.

For an OR of Boolean child polynomials \(u_i\) of degree at most \(d_0\), append \(s=\lceil 32J\rceil\) factors \(1-Q^{q-1}\) to a product \(P\) initially one, where \(Q\) is an \(\mathbb F_q\)-linear combination of the children. Assume \(2s d_0\le a\). At each stage let \(F=(Pu_i)_i,\ Y=FW\). Componentwise \(u_i\) have zero common kernel on \(Y\) since each fixes the corresponding component. Put \(Y_j=Y\cap\bigcap_{i<j}\ker u_i\). Choose coefficients backwards. A previously chosen tail \(Q_0\) and \(Q_0+u_j\) agree on \(Y_{j+1}\), with common image killed by \(u_j\). On \(Y_j\) their compositions with \(u_j\) differ by \(u_j\), of rank \(\dim Y_j-\dim Y_{j+1}\), by idempotence. One choice gains at least half that difference over the common image rank. Summing gives \(\operatorname{rank}(Q|_Y)\ge\dim Y/2\). The new stack kernel on \(Z\) contains the old one and \(QW\) since \((1-Q^{q-1})Q=0\). Modulo the old kernel the gain is \(\dim FQW=\dim QY\ge\operatorname{rank}(F|_Z)/(2\rho)\). Thus the final stack has rank at most \((3/4)^s\dim Z\), also valid for empty lists. The truth polynomial \(B_H=1-P\) is Boolean on the cube and telescoping gives \(B_H=\sum_i V_i u_i\) with \(\deg V_i\le 2sd_0\).

Use the construction once per whole clause or distinct OR subformula. For singleton ORs take the child itself, for empty OR take zero. At most \((S+n+2)^3\) error stacks occur, so their kernel intersection in \(Z\) contains a nonzero vector \(\xi\) since \((S+n+2)^3(3/4)^s<1\). Write \(\simeq\) for equality on this vector. Within budget one can multiply on the left and commute factors. In particular
\[
        (1-B_H)u_i\simeq0,\qquad
        [Ru_i\simeq0\ \text{for all }i]\ \Longrightarrow\ RB_H\simeq0.      \tag{9}
\]
The latter uses the telescoping identity. In either implication the multiplier and all displayed factors must fit in the reduced degree budget. For bounded lists the complement agrees on \(\xi\) with the product of child failures. Multiplying the complement by the product leaves it unchanged by the first relation, and the product kills \(B_H\) by the second.

### Local soundness and degrees

Process checkpoints in proof order. Induct within their regions that each line acts as one. The stopped premises already act as one because their keys agree. Inputs use the failure products already checked. For a clause inference let \(R_0\) be the complement of the conclusion. It kills every carried context and output pivot by (9). For each pair \(u,v\) of premise pivots the Boolean identity
\(uv\prod_{w\text{ output pivot}}(1-w)=0\)
holds pointwise. Thus \(R_0uv\simeq0\). Now \(R_0u\) kills every child of the second premise, hence that premise by (9), so \(R_0u\simeq0\) by induction. Repeat for the first premise. Unary and zero-parent steps omit the corresponding factors. This covers empty groups, disjoint cuts, and weakened contexts. No assumption of semantic implication between entire derived lines occurs.

For Frege, a conclusion complement killing every child of a premise kills the premise. This gives weakening, using (9) also when folding an entire OR. For cut with pivot \(A\), \(R_0(1-B_A)\) kills the first premise's children and \(R_0 B_A\) kills the second's. Add the two conclusions. In merging, the flat complement kills the group by (9), hence the grouped line. In the other direction the grouped complement kills each member \(u\) by \(B_{\bigvee\Gamma}u\simeq u\), hence the flat line. This handles arbitrary overlap with \(\Delta\). Excluded middle is immediate. Use the same polynomial for every occurrence of a given subformula within a region, respecting the shared checkpoint keys. No internal expansion or reassociation is used for that identification. The modified modular gates compute the residues of the adjusted sums on the computed children, even when a child is itself an approximate OR. The component offset cancels in each recurrence. Appending \(B\) therefore keeps the residue when its bit is zero and increases it by one when its bit is one. This gives the multiplexer identity and the four signed clauses of §2, including wraparound. Bounded OR evaluation and complement then give the expanded equivalence. Empty tests are literal constants.

For affine clauses take \(a=\lceil C\ell_0 J u\rceil\), covering the atom degrees and one OR. For Frege take
\[
      a=\left\lceil C_h\ell_0
       \big(\max\{J,u,1+b_0+m_0\}\big)^h\right\rceil
\]
omitting \(1+b_0+m_0\) at depth two. This follows by induction over formula depth, taking the constant large enough to include \(2s\) at every OR. A literal OR inside an outer OR can cost two factors of \(J\), even for \(k=1\). This explains the different statements (2) and (3). The rank calculation uses at most \(6a\), (9) adds at most \(3a\) to a multiplier, and the local output product uses at most \(256a\). For a recurrence the bounded outer expansion has fewer than 20 occurrences of computed bits, and each bounded OR can be replaced by the complement product on the vector by (9) inside this constant calculation. Input checks use only \(O(\ell_0)\) edges, absorbed by increasing the constant in \(a\). Inference induction uses each earlier line only via its equality on \(\xi\), including across regions. All calculations fit \(D\ge2000a\). Then false acts as one on a nonzero vector, a contradiction.

### Parameter check

For (2) suppose \(\ln(S+2)\) is at most its displayed scale without the implied constant. In either case this scale exceeds \(L\) by a power up to logarithms, so \(J\) is at most a constant times the same scale.

* If \(k\le R^{1/5}\), then \((R/k^2)^{1/3}\ge R^{1/5}\). Take \(t=\Theta(Rk/L^2)\). Here \(u\le k\), so \(a=O((Rk)^{1/3}/L^7)\), whereas \(D=\Omega((Rk)^{1/3}/L^{2/3+5/2})\).
* If \(k\ge R^{1/5}\), the maximum is \(R^{1/5}\). Take \(t=\Theta(R^{6/5}/L^3)\), which is \(O(Rk/L^3)\). Use the other branch \(u\le J+tL/R=O(R^{1/5}/L^2)\). This gives \(a=O(R^{2/5}/L^9)\) and \(D=\Omega(R^{2/5}/L^{7/2})\).

Both have \(tL=o(Rk)=o(n/A)\), and both give \(a=o(D)\). For (3) take \(t=\Theta(T)\) and suppose \(\ln(S+2)\le Y\). Both terms defining \(T\) grow as powers up to logs. The first gives \(tL=o(n/A)\) and the second gives \(tL/R=O(T^{1/(3h)}/L^9)\). Hence \(J=O(Y)\), \(u=O(Y)\) and \(a=O_h(L^{1-5h}T^{1/3})=o(D)\). The two alternative powers of \(n\) in the minimum follow respectively from \(Rk=n/A\) and \(R\ge n^\epsilon\). In particular \(A\le n^{1-\epsilon}\) in the product-only case. These contradictions prove (2) and (3).

For (4) write \(P_h=L^{3h}(\ln L)^{15/2}\). If \(S\le n^C\) on a subsequence, then \(J=O_C(L)\). Use
\[
       f=\min\{L,\sqrt{n/(A\max\{k,L\}P_h)}\}\to\infty,
        \qquad t=\Theta(P_h f).
\]
Thus \(tL=o(n/A)\) and \(tL/R=o(L)\), including when \(k<L\). Now \(\ell_0=1,\ u=O_C(L)\), so \(a=O_{C,h}(L^h)\). But \(\ln t=\Theta_h(\ln L)\) implies \(D=\Omega_h(L^h f^{1/3})\). This contradiction gives the claimed superpolynomial conclusion.

## 8. Further interfaces, strictness and remaining limitations

### Separating dictionary dimension from residual size

Here is a refinement applicable even without exceptional regions. Use the actual residual lists of §7, choosing all decompositions before the random routes. Suppose that for a choice of the §5 batches each list meets selected prism bits in at most \(b_*\) batches in total. This is checked **before** the fixed path discards and random allocation, so selection of a favorable sample cannot bias the estimate. Define
\[
       R'=\frac{n}{\max\{k,A b_*\}},\qquad
       T'=\min\{n/(A L^2),(R'/L^{10})^{3h/(3h-1)}\}.
\]
If \(n/A,R'\ge n^\epsilon\), the conclusion
\[
                 \ln(S+2)=\Omega_h\big((T')^{1/(3h)}/L^5\big)          \tag{10}
\]
holds in all cases, with \(h=2\) for affine lines, and using the new right-hand scale for the higher-depth cap. In particular for \(A\le n^\rho,\ \max\{k,A b_*\}\le n^\sigma\) with \(\rho,\sigma<1\) the positive exponents below \(\min\{(1-\rho)/(3h),(1-\sigma)/(3h-1)\}\) work. One may take the better of (10) and the earlier applicable bounds, checking the cap separately.

Indeed the direct paths still contribute \(O(J+tkL/n)\) and each draw has hit probability at most \(\min(1,2b_*/N)\). Thus (6) holds with \(R'\) in place of \(R\). Taking \(t=\Theta(T')\) meets the batch budget by the first term, and gives \(tL/R'=O((T')^{1/(3h)}/L^9)\) by the second. The proof of (3) applies verbatim, since \(J u\le\max\{J,u\}^2\) also bounds the affine degree factor. For polynomial-size exclusion it suffices instead that
\[
              \max\{A L,k,A b_*\}=o(n/P_h).
\]
Use \(f=\min\{L,\sqrt{n/(P_h\max\{AL,k,A b_*\})}\}\) and the two estimates from the proof of (4) with \(R'\). Thus \(b_*=0\) costs a maximum in place of a product. This is an incidence condition on **which** bits carry errors. It is not automatic for disjoint lists or arbitrary sparse errors.

**A strict example with ordinary rows alone.** Let \(p=2,\ r=k=\lfloor n^{2/3}\rfloor\). Take \(r\) dense binary generators whose every nonzero combination has weight between \(n/4\) and \(3n/4\). Independent uniform choices work by the exponential tail and union over \(2^r-1\) nonzero indices. Form the §5 batches first. By the choice of the small constant there remain at least \(n/2\) bits outside every selected prism. On this set \(I\) take \(n^3\) rows of weight at most \(k\) as below, and add the first dense generator to each. Include the generators themselves as rows. This is a list of dense rows satisfying \(b_*=0\), even for errors spread over a linear number of coordinates. Hence (10) gives every exponent below \(1/18\) for clauses and depth two. The ternary parts of the scores can be chosen arbitrarily.

We can arrange that **no** binary dictionary with \((r'+1)k'\le n/100,\ k'\ge1\) covers this list, even allowing completely new sparse errors. In choosing the original generators impose also that no dimension-\(\lfloor r/2\rfloor\) dictionary covers them all to distance \(n/100\). The estimate \(\sum_{i\le n/100}\binom ni\le 64^{n/100}(1+1/64)^n<2^{n/6}\) gives covered fraction at most \(2^{\lfloor r/2\rfloor+n/6-n}\) per independent sample. There are at most \(2^{n\lfloor r/2\rfloor}\) dictionaries, so the failure probability is \(o(1)\).

For any putative covering space, \(k'\le n/100\), so \(r'>r/2\) and \(k'\le 2n/r\). Also \(r'\le n/100\). For a fixed candidate space \(E'\) of dimension at most \(n/8\), sample a vector \(z\) on \(I\) with independent one-probability \(\theta=k/(4|I|)\), zero elsewhere. For any affine translate of \(E'\), choose at most \(n/8\) information coordinates on which projection is injective, by pivoting a basis. Conditional on those bits the probability of membership is at most
\[
                    (1-\theta)^{|I|-n/8}\le e^{-c k}.
\]
The bound holds for the translate by the first generator plus **any** error of weight at most \(2n/r\). Union over these errors costs \(\exp(O((n/r)\ln n))=\exp(o(k))\). Conditioning on \(|z|\le k\) loses a factor at most \(4/3\) by Markov. Thus the chance that all \(n^3\) independent conditioned samples are covered by some such space is at most \(2^{n^2}\exp(-\Omega(n^3 k))=o(1)\). If desired, each coordinate of \(I\) occurs in some sample with high probability, since conditional on one selected bit the rest have mean at most \(k/4\), making selection probability at least \(\theta/2\) for large \(k\). Union over coordinates suffices. This proves strict separation from the 46S product regimes for the actual row lists. This is a statement about allowed proof vocabulary, without a claim that a short refutation using that vocabulary exists.

### Arbitrary dense subderivations with small interfaces

For affine proofs there is a second independently usable option at **any** region. Keep the same hypotheses on checkpoint atoms. Keep the original syntax, so the number of distinct atoms is still bounded as in §7. We impose no further restriction on internal rank or length and use only Boolean soundness and the following interface. Let \(C_1,\ldots,C_e\) be the distinct stopped premises and any input clauses used directly in the region. Write the checkpoint conclusion as \(C\). Require a set \(D_0\subseteq C\) of output atoms such that
\[
    e+|D_0|\le J,\qquad
          \bigwedge_{i=1}^e \bigvee(C_i\setminus C)
                         \ \Longrightarrow\ \bigvee D_0                 \tag{11}
\]
on the Boolean cube. One may always take \(D_0=C\) for a sound region, since deleting disjuncts strengthens the premises. Thus bounded numbers of entry clauses and exit atoms suffice regardless of the entry widths. A shared context can also be kept for free whenever (11) holds after its removal. The allowance \(J\) can be replaced by \(O(J)\) with adjusted constants.

Evaluate the input clauses in this boundary directly by §7, without copying the internal proof. Indeed (9) says that \(R_0=1-B_C\) kills all common atoms. For each choice of one atom per reduced premise, its product times \(\prod_{w\in D_0}(1-w)\) vanishes pointwise by (11). Multiplying by \(R_0\) drops this last product on \(\xi\). Remove the chosen premise atoms one at a time, using (9) to reassemble the entire premise, whose common atoms are already killed. That premise acts as one. This gives \(R_0\simeq0\), also for empty groups by the same implication in (9). Each calculation uses at most \(O(J)\) atom factors at degree \(O(\ell_0 u)\) plus a constant number of whole clauses, within the same \(a\) up to a fixed factor. There is no union bound over the possible choices. Use \(k\) for the ordinary regions alone, or \(k=k_0\) if all regions use (11). This covers genuine calculations of arbitrary independent dense rows between small interfaces, even when no short-height hypothesis holds.

### Why this enlarges the family of allowed rows

For a counting witness take \(n\) independent uniform samples of binary rows. With probability tending to one they all have weights in \([n/4,3n/4]\), by the sign exponential moment in §2. They can simultaneously have full rank and resist **every** dictionary of dimension at most \(n/8\) with errors at most \(n/100\). Indeed the rank success probability is \(\prod_{i=1}^n(1-2^{-i})\ge 1/4\), using the first factor and a union bound for the rest. There are at most \(2^{n\lfloor n/8\rfloor}\) candidate spaces by listing padded generators. Each covers at most \(2^{n/8}x^{-n/100}(1+x)^n<2^{n/3}\) rows at that distance, with \(x=1/64\), by the binomial expansion. Union over spaces for the \(n\) samples gives probability \(o(1)\) of such a cover. Thus even \(r,k=o(n)\) cannot give one common dictionary. The rows may be placed independently in separate bounded regions. For example from a clause \(C\), weaken to \(C\vee(P=0)\) and \(C\vee(P=3)\) for a binary score lifted by coefficients 3, then cut back to \(C\). Frege can weaken to the opposite signs of a dense test and cut back. The rows occur as marked pivots. These examples establish strictness of the **hypotheses** only. They do not show that padding helps prove a contradiction. More substantively, (11) accepts even a fully expanded proof computing those rows, when the actual Boolean boundary implication has the stated form.

### Why one exact low-degree substitution cannot suffice in general

For any collection of at most \(2^P\) substitutions to \(n\) bits from \(t\) five-valued inputs, each image of size at least \(2^{ct}\) for fixed \(c>0\), there is a common list of \(O(P+1)\) dense binary rows such that each substitution has some row of exact ternary degree \(\Omega_c(t)\) on the one-hot inputs, for large \(t\). Indeed consider the signs \((-1)^{a\cdot x}\) over characteristic three. If more than half the rows have degree at most \(d\), intersection with translates expresses every index as a sum of two such indices. Multiplication gives degree at most \(2d\) for all signs. They span all functions on the image by character orthogonality since \(2^n\) is invertible. This requires dimension at least \(2^{ct}\). Yet multilinearization, merging indicators in the same coordinate and eliminating the fifth indicator bound that dimension by
\[
             \sum_{i\le 2d}\binom ti4^i\le z^{-2d}(1+4z)^t<2^{ct}
\]
for small fixed \(0<z<1\) and then small \(d/t>0\). This contradiction gives failure probability at least \(1/2\) per random row. Conditioning on the preceding density interval leaves at least \(1/3\) for large \(n\), so a union bound gives the list. The truth bit and sign are affine transforms of each other. This 46S obstruction concerns **exact** simultaneous evaluation. Our changes can differ across uses and preserve only specified relations.

### Boundary of the conclusions

The characteristic cannot be chosen separately at each checkpoint by this proof. The same \(\xi\) is used throughout, and idempotents 3 and 4 in the ring split a module into two unrelated actions. For example \((2=0)\vee(3=0)\) becomes true under each separate projection but is false over six. Nor may one infer a large semantic disjunction for free. The OR of the failure equations \(\sum_{\ell\in C}\ell=0\bmod 6\) over all input clauses is a Boolean tautology by width five and unsatisfiability. A whole-line semantic rule could introduce it and delete each disjunct against its input clause in linear size. Its unbounded output is outside the constant marked rule and need not have a small witness (11).

An unrestricted proof could carry dense tests past every useful checkpoint, link them by many independent relations and have large interfaces. Neither the projection in §7 nor the scalar degree estimate addresses that case. The weighted argument saves logarithms on written depth-two proofs, while the affine segment count still has only \(O(B)\) guaranteed charges of length \(\Theta(B)\). Thus the unrestricted polynomial-versus-superpolynomial questions in the prompt remain open here.


## 9. Exact finite verification

The [probe](probe_seam47s.py) uses integers, rational numbers and finite fields. It adapts the recurrence, prism and rank checks from 46S. These are finite tests of the mechanisms. They do not independently prove the asymptotic statements or test the Gaussian construction.

* There are 845,152 recurrence instances, including 1,442 wraps beyond the first six-period, all 64 table masks on affine residue combinations, overlapping flat merge and grouped cuts. For each choice of conditioned prime there are another 4,608 recurrence checks with a nonzero change to some gate values. A 14-bit mixed tuple has 72 original patterns. Local projection gives 36 or 24 attainable patterns, while naively erasing the exceptional parts produces 18 or 12 impossible ones.
* A 641-line resolution DAG on formal predicates has 128 genuinely reused premises. Its two arms resolve with different side clauses and reconverge. Six charges test the live ancestry and both arms, with neighborhood sizes \(55,37,19,37,25,13\) in buckets 2 and 4. The predicates use private bit blocks for their query costs. This is a test of the combinatorial charge, separate from the hard CNF.
* A 13-rung ladder times a triangle supplies 625 circulations per rung prism. The three dense binary rows have weights 484, 541 and 474 out of 975. A fixed path hits a rank-three batch, which is discarded, and traverses all three routed rail edges in reverse. Each surviving batch has only rank two and still contains the necessary changes. The probe tests lists touching zero, one and four batches. On all 15,625 assignments to a routed hidden \(K_4\), the imbalance identity holds, four distinct response patterns become one, a one-bit residual still varies, and 18,750 corrections use multiple circulations. The host for this check needs no expansion assumption.
* A ternary test maximizes the support penalty over all 28 subspaces of the three-dimensional dual, removes one exceptional direction, then realizes all nine targets in a plane using six bases. The sum of absolute nonzero Fourier coefficients is \(1/64\le65/1024<1\). The non-invariant hyperplane test gives OR stack ranks \(15,7,3,1,0\) in characteristic two and \(15,3,0\) in characteristic three.
* Rational power comparisons test 47 small and 163 large affine cases, 105 cap and 525 routing cases for Frege, and the \(1/18\) exponent in §8. Logarithmic slack is proved separately in §7.

Both invocations from the repository root exited zero, had empty standard error and produced identical 905-byte standard output with SHA-256 `f0e17398034665521523132f1c80925976c23ecfb8c668edd4033c702575cad5`.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/probe_seam47s.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B rhofloor/sketches/blueprints/seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/probe_seam47s.py)
~~~
