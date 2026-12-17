# Seam 46S · Persistent disjuncts and parity cancellation on routed flows

Stage 1, 17 December 2026. This is a proposed mathematical proof, without a priority or formal verification claim. **The unrestricted superpolynomial DAG question stays open.** There are two gains. One removes the naming translation altogether. The other reaches every power below linear support and allows dense binary pivots drawn from a common subspace, with sparse exceptions.

## 1. Results

Use the explicit cubic expanders \(H\) below and \(G=H\square K_3\). Orient by enumeration. Write \(b=|V(G)|,\ m=|E(G)|,\ n=5m\). Use out-minus-in incidence \(\partial\) over \(\mathbb F_5\) and charge \(\beta\) one at the first vertex and zero elsewhere. On each edge use five bits \(x_{ej}\) for the labels \(j\in\mathbb F_5\), their positive OR, and all pairwise negative clauses. At each vertex forbid every tuple of incident labels of incorrect signed sum by the OR of the negated selected bits. This gives linear size and width five. Summing the flow equations gives the contradiction \(0=1\).

**A. Unrestricted DAGs.** For the syntactic rules in §2, even with bounded local Boolean implications between arbitrary mod-six tables, every affine refutation requires
\[
              \Omega(n^2/\ln^2 n)\quad\text{lines},\qquad
              \Omega(n^3/\ln^3 n)\quad\text{atom occurrences}.
\]
Every unrestricted depth-two \(\mathrm{AC}^0[6]\)-Frege refutation requires
\[
                      \Omega(n^3/\ln^5 n)
\]
written nodes. These are DAG bounds. In particular the line bound includes singleton \(\mathrm{Res}(\mathrm{LIN}_{\mathbb Z/6})\). The previous line and Frege bounds in 45S §§3–4 were respectively \(\Omega(n^2/\ln^3 n)\) and \(\Omega(n^2/\ln^5 n)\). The new argument in §4 charges an entire surviving segment of a path at each choice of a query answer.

**B. DAGs with structured binary rows.** Let \(E\) be a single subspace of binary linear forms on the input bits of dimension at most \(r\), chosen after seeing the proof. Take \(k\ge1\). An affine row is allowed if its mod-two part, ignoring constants, is within Hamming distance \(k\) of \(E\). There is **no ternary support bound**. For fixed \(h\ge2\), set
\[
 L=\ln n,\quad R=\frac{n}{(r+1)k},\qquad
 T=\min\left\{\frac{n}{(r+1)L^2},
              (R/L^9)^{3h/(3h-1)}\right\}.
\]
If \(R\ge n^\epsilon\) for fixed \(\epsilon>0\), then
\[
                   \ln (S+2)=\Omega_h(T^{1/(3h)}/L^5).                 \tag{1}
\]
Constants may also depend on fixed degree and graph parameters. This holds for

* affine proofs with all **active** rows allowed, counting DAG lines and taking \(h=2\). Active means used in an axiom or as a pivot, including output pivots. Unused nodes are pruned. A table whose membership depends only on the ternary residue can ignore the binary row entirely.
* the polynomial clause rules of §2 with fixed degree and \(h=2\). Require that each active binary polynomial, as a function on bits, be a function of the \(r\) basis parities together with at most \(k\) other input bits of its choice. Include displayed factors. In particular \(k/d\) arbitrary binary monomials of degree \(\le d\) suffice with \(r=0\). No charge for uncollected products is necessary.
* Frege of depth at most \(h\), counting written nodes. At a binary or six gate reduce multiplicities modulo two. The literal part of this sum must be an allowed row. One may set aside any collection of odd nonliteral children whose combined syntactic input support is at most \(k\) bits, chosen separately at each gate. At most \(\lceil T^{1/(3h)}/L^5\rceil\) other distinct nonliteral children may remain odd. Even multiplicities and all purely ternary gates are unrestricted. For depth two the nonliteral cap can be omitted by §4.

Fresh bits are specialized to zero before testing these conditions, with identical substituted expressions allowed to cancel. Thus for \(r=0,\ k\le n^{1-\epsilon}\), \(0<\epsilon\le1\), the exponent in a bound \(\ln(S+2)\ge n^\delta\) can be **any**
\(\delta<\min\{1/(3h),\epsilon/(3h-1)\}\) with \(\delta>0\) (so for affine lines with \(r=0\), \(\delta<\min\{1/6,\epsilon/5\}\)). More generally, when \(r+1\le n^\rho\) and \((r+1)k\le n^{1-\epsilon}\) (so \(R\ge n^\epsilon\)), equation (1) yields any \(\delta<\min\{(1-\rho)/(3h),\epsilon/(3h-1)\}\), and under \((r+1)k\le n^{1-\epsilon}\) alone it yields any \(\delta<\epsilon/(3h)\). For example the theorem allows arbitrary combinations of \(n^{0.9}\) dense binary rows plus one bit (yielding stretched-exponential size with exponent up to \(1/(30h)\)). Individual support can be \(n\). Arbitrary dense rows with no common structure are outside this conclusion. Section 5 conditions the binary queries by an exact substitution and §7 evaluates their residual functions in characteristic three. No probabilistic degree claim for a dense parity on the full cube is used.

**Near-linear corollary.** With \(r=0\), even
\[
            k=o\!\left(\frac{n}{(\ln n)^6(\ln\ln n)^{15/2}}\right)
\]
forces **superpolynomial** size for the clause systems and depth two. With a dictionary it suffices that \((r+1)\max\{k,\ln n\}\) satisfy the same little-oh bound. See the end of §7 for the general depth dependence. This conclusion uses a second parameter choice and need not meet the power hypothesis of (1).

The same results apply to a constant-block lift in §8. We give obstructions to both unrestricted approaches there. All logarithms are natural unless indicated.

## 2. Syntax, sources and graphs

An atom is \(P\in A\) with \(P\) over \(\mathbb Z/6\) on Boolean bits, \(A\subseteq\mathbb Z/6\). Literals are the equations to one or zero. Lines are disjunctions, empty for false, duplicates dispensable. Count used nodes including axioms. Permit inputs, Boolean alternatives, true constants, weakening, permutation, contraction, deletion of false constants, and the following local steps, with all nonpivot disjuncts retained in the union of the contexts.

* Two tests \(P\in A,Q\in B\), one per premise, can give \(aP+bQ+c\in C\) if \(aA+bB+c\subseteq C\). Allow unary images, table enlargement, splitting and collecting on one polynomial by union, and cut deleting disjoint tables on the same polynomial.
* For polynomial clauses allow \(P=0\) to give \(PF=0\) with a displayed factor. All displayed polynomials have degree at most the fixed \(d\), with formal arithmetic or Boolean multilinear reduction.
* For affine clauses allow any step with zero to two premises having a total of at most 256 marked pivot atoms including the output, provided the conjunction of the premise pivot disjunctions implies the output pivot disjunction on the entire Boolean cube. An absent premise has no condition. An empty pivot disjunction in a present premise is false. Arbitrary extra weakenings are harmless. This includes the affine rules above, with at most 64 distinct tables per polynomial.

For Frege use variables, NOT, OR of sets and residue tests \(M_{p,j}\) of multisets, \(p=2,3,6\). AND is by De Morgan, singleton OR may be identified with its child, empty OR is false. Use inputs, excluded middle, weakening by adding a disjunct to a whole line or enlarging a disjunction, cut on \(A,\neg A\) between two disjunctions yielding the union of their contexts, and both whole-line rules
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

These conventions follow [Xiao v1 §2.2](https://arxiv.org/pdf/2612.22450v1) with the indicated moduli. [Pang v2, Theorem 1.1 and §3](https://arxiv.org/pdf/2610.00837v2) uses ranks modulo degree-bounded consequences over one prime field. It does not supply a simultaneous random affine restriction over six. Xiao §§3–5 provide the local evaluation method. The prior manuscript 45S at local commit `2910176` supplies the prism argument and five-index Gaussian construction. We include proofs of the components used here. The external spectral input is specified in §6.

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

To sum errors, give the remaining prisms independent rate-one exponential clocks. At time \(t\) retain rows vanishing on all rung prisms. The sum \(d\) of surviving dimensions drops by at least one at rate at least \(H_0d\) by the support property. For \(F(t,a)=\mathbb E a^d,\ a\ge1\), conditioning over a small interval gives \(\partial_t F\le-H_0(a-1)\partial_a F\). Two events cost second order probability on this finite graph. Integrating along \(a(u)=1+2e^{H_0(u-t)}\) gives \(F(t,3)\le(1+2e^{-H_0t})^{2s}\). At \(t=-\ln\gamma\) a pair touching \(j\) survives with probability \(\gamma^j\), and there are at most \(3^d\) surviving pairs. Consequently
\[
        \sum_{0\ne(w_2,w_3)\in W_2\times W_3}\gamma^{j(w_2,w_3)}
          \le (1+2\gamma^{H_0})^{2s}-1<1/2
\]
for \(C\) sufficiently large. Fourier inversion for the old answer sums characters of the two query lists after subtracting that answer and divides by \(6^s\), by the finite geometric sum. The zero pair contributes its kernel cardinality before division. Every other pair has the same number of preimages. The old answer therefore has positive probability, proving the assertion.

Call answers admissible when realized at a defect in their free giant. Fix choices of maximizers for sets of queries. For nested sets within budget, any admissible answer restricts to one and extends to one. Choose a defect in the intersection of the two giants, realize the given answer there and read the other list on the same witness. An input clause holds whenever its queries have been read, since the defect can avoid its vertex. Every Boolean tautology on read queries holds by actual realization. These facts also hold after specializing fresh variables to zero. In particular the mixed-difference argument shows that, for a list of binary rows, the span of its vector changes under circulations on a prism at baseline zero contains the changes from individually varying any edge there. Otherwise a separating binary functional would contradict nonconstancy. This last assertion about spans does not require small lists.

## 4. Charging a path in the original DAG

Use flat disjunctions of predicates, each determined by at most \(K\) queries, plus constants. Suppose in each inference all occurrences in a parent except for a set of predicates of total query cost at most \(C_0 K\) persist in the child. Here one counts distinct predicates within a line, giving each cost the maximum of one and the number of its queries, and may keep separate syntactic names for equal functions. The marked predicates across the parents and child have total cost at most \(C_0 K\), increasing the constant as necessary. Whenever the marked predicates are read, truth of the parent pivot disjunctions implies the child pivot disjunction. This includes local axioms using §3. Extra child disjuncts cost nothing for the implication. Assume the sum of costs on any one line is bounded by its written mass, up to an absolute factor. For affine lines take one per atom and \(K=1\).

Maintain an admissible assignment to a set \(F\) of queries, initially empty. Under it, a predicate is dead if no admissible extension to \(F\) and its queries makes it true. It is true if its queries are already read and it evaluates to true. Remove lines with a true predicate, erase dead predicates, and retain only the ancestry of the final empty line in the remaining DAG. These operations are monotone along admissible extensions as long as \( |F|+O(K)\le B\), by restriction. An omitted parent that feeds a retained child has a true marked predicate, since a true context would persist. Thus a retained line falsified on admissible answers extends to a falsified retained parent by reading also the marked predicates of the step. Dead predicates remain false, all unmarked contexts are already false, and no omitted parent can be the falsified one. For an axiom this gives a contradiction. This reasoning does not license arbitrary semantic implications between whole lines.

Put \(w=\lfloor B/8\rfloor\), assume \(C_0K=o(B)\) and keep \(|F|\le B/2\). Some retained line must have cost greater than \(2w\) after erasures. Otherwise start at false and use the preceding backwards step, forgetting all but \(F\) and the new line's queries at each step. This fits the budget \( |F|+2w+C_0 K\) and cannot reach an axiom.

Follow **any** retained path from such a line towards the end. In one step at most \(C_0K\) cost from the starting predicates can disappear, since a surviving context is still the same predicate. For the first \(\lfloor w/(C_0 K)\rfloor\) steps there must be a common surviving predicate, and every line in this segment has cost at least \(w\). The path has that many steps since it ends empty. Choose such a predicate and extend \(F\) to make it true, possible by the definition of dead. This costs at most \(K\) queries and removes the entire segment forever. Repeat for \(\lfloor B/(2K)\rfloor\) choices. Disjointness of the removed segments proves
\[
     \#\text{lines}=\Omega(B^2/K^2),\qquad
                \text{written mass}=\Omega(B^3/K^2).                    \tag{2}
\]
In particular the argument does not pay for the vocabulary of affine forms or a logarithm of the line count. It proves both affine claims.

### Depth two

A non-OR line of depth two cannot first appear. Inputs are clauses, excluded middle and the four recurrence clauses have outer OR, empty tests have depth one, and the expanded biconditional exceeds depth two. The four clauses cannot contain a depth-two modular \(Y\) at this depth, since there is another distinct disjunct. A structural step making a non-OR depth-two line needs it already as a whole line or inside a nonsingleton OR, the latter too deep. Stop at the first false line. Thus no depth-two OR can serve as a cut pivot either, since its negation cannot be supplied. Singleton conventions give the same statements upon removing singleton wrappers. In particular only depth-one modular tests of literals are needed here.

First restrict just as in §3 by deleting base prisms independently with sufficiently small fixed probability \(\delta>0\). Fix the edges outside the live union by a uniform near-solution with defect in the live giant chosen by the pattern alone, using any vertex on bad patterns. By expectation and Markov fewer than \(c_1 b\) fixed edges occur with probability at least \(3/4\). With positive probability also every written OR of literals on more than \(K=\lceil C_1\ln(2S+2)\rceil\) distinct input bits has a fixed true literal. Indeed choose a constant fraction on distinct edges with disjoint incident prism neighborhoods by bounded degree. For each selected edge its at most three covering prisms all disappear with probability at least \(\delta^3\), independently across these edges. Conditional on the pattern the selected labels are independent uniform by adding disjoint cycle circulations in original prisms. The chance of no success is at most \((1-\delta^3/5)^{cK}\), and there are at most \(S\) nodes. Constants and fresh literals may be evaluated first.

Represent each line by the set of its direct OR children, or by itself as a singleton for non-ORs. Each predicate is a literal, a signed affine test, or a signed depth-one OR of literals, with leading NOTs evaluated by their parity. The latter OR costs at most \(K\) queries or is already constant. When a wide literal OR is used as a whole flat line, a fixed true literal makes that line true. For a step involving the group, the implication between that group and the flat list uses only the fixed true literal in this case. More precisely a flat premise known true by a fixed literal can be dropped if the literal is marked, with the corresponding pivot disjunction treated as true. If unmarked, the child is true as well. A flat conclusion containing that literal is removed. Other literal lists can use one occurrence per bit and sign, deleting false constants and duplicates. One may retain the original syntactic identities of compound children. Literal lists with multiple syntactic variants for the same signed bit can be normalized throughout the top sets since union respects this identification. When a pivot coincides with a context, mark a copy, keeping the context.

In a merge the list \(\Gamma\) alone is folded or unfolded, **all** of \(\Delta\) persisting. A genuine group under an OR has depth at most one, so this marks at most \(2K\) literals and a group of cost at most \(K\) after the preceding simplifications. The same fold handles weakening that treats a whole OR as one child. A cut marks its two opposite predicates, with a singleton premise that is a whole OR unfolded into its literal list when needed. If a singleton context union becomes a whole OR line, unfold that one surviving child in the same step, marking it too. Any nontrivial such child previously under OR has depth at most one. A singleton identification involving an entire depth-two OR with no other child just leaves its flat set unchanged. Empty contexts and groups use false. Thus every actual surviving inference satisfies the path argument with a fixed \(C_0\). Excluded middle and recurrences use only constantly many predicates or their literal lists, with the pointwise implications of §2. Written mass bounds predicate costs because formulas are written as trees. For \(S<n^3\), \(K=O(\ln n)\), so (2) proves A. Larger \(S\) already suffices.

## 5. Conditioning by disjoint circulations and random routing

This section constructs a substitution for evaluating a proof. Let \(H'\) be a cubic expander of size \(t=\Theta(T)\) as in §2 with a designated unit charge \(\beta'\). Its edge values are denoted \(y\). Put \(J=\lceil\ln(100(S+2)(n+2))\rceil\). For any list of \(O(S+n)\) sets of at most \(k\) original bits each, we will make the following simultaneous guarantees.

1. Each original bit is a Boolean function of at most \(O(L)\) hidden edges. For any one listed set the total number of hidden edges needed is at most
\[
                        C L(J+tL/R).                                      \tag{3}
\]
2. Every row of \(E\) has a constant binary value on the image, **for all** \(y\).
3. Every original vertex equation follows from the hidden vertex equations whose vertices were placed there. Each such check involves \(O(L)\) hidden edges. Edge clauses hold identically.

Use the vector of \(r\) basis queries (padding by zeros if needed). At all-zero labels let \(v_{ej}\in\mathbb F_2^r\) be its change on changing just edge \(e\) to \(j\). On any collection of edge values the changes add. We use the horizontal edges of one layer of \(G\) for routing.

**Reservoirs.** Prepare \(N=\lfloor c n/(r+1)\rfloor\) batches for small fixed \(c>0\). In each batch start with an empty basis. While some available prism admits a circulation at zero giving a query change outside the current span, select that prism and that circulation, insert the change and discard this prism and all its vertex neighbors from availability. This takes at most \(r\) selections per batch. A new batch restarts the span, with the discarded prisms still unavailable. Empty batches are allowed. At the end of each batch, for every still available prism all its individual edge changes belong to the batch span by §3. This remains true for every final available prism in **every** batch. Each batch can thus realize any one such vector, or any sum of them, by adding the indicated subset of its stored circulations. The chosen prisms are vertex-disjoint across all the batches. The ability to use a basis just once here uses the binary characteristic.

At most \(5rN\) base edges were removed. The remaining base graph has a subgraph \(H_*\) with constant expansion on at least half the original vertices. Here is the trimming argument. For original expansion \(h_H\) and \(j\) removed edges, repeatedly discard a set of size at most half the current vertex count having current boundary less than \(h_H/4\) times its size. The union discarded so far has original boundary at most \(j+(h_H/4)|A|\) for discarded union \(A\). While below half, its size is at most \(4j/(3h_H)\). A first crossing of half could reach at most half the original size plus \(2j/(3h_H)\), contradicting original expansion on the complement for sufficiently small \(j/|V(H)|\). This proves the claim by the choice of \(c\).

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

**Corrections.** There are at most \(C tL\) distinct horizontal edges used by hidden paths. Assign each a different uniformly sampled remaining batch without replacement. This fits since \(t=O(n/((r+1)L^2))\) and \(n/(r+1)\ge n^\epsilon\). For such an edge \(e\) of current value \(j\) and fixed-path baseline \(j_0\), use the batch to add the change \(v_{ej}+v_{ej_0}\) by its stored subset. The values of the selected circulations depend only on the hidden edges routed across \(e\). They introduce zero imbalance. All batches used start at zero, and no hidden path uses a selected prism edge. Thus the binary change cancels exactly. Several hidden paths on one edge are handled **after** summing their labels, so no additivity in a mod-five label is assumed.

For each listed set at most \(k\) batches contain any of its bits on a selected prism. Of the \(O(tL)\) draws, \(O(J+tLk(r+1)/n)\) hit these batches simultaneously for all the lists with positive probability. Indeed at each draw the conditional hit probability is at most \(\min(1,2k/N)\) for large \(n\). Iterating the same exponential moment bound and using the union bound suffices. Each hit needs only the \(O(L)\) hidden edges of one horizontal edge. Together with the direct paths this proves (3). At a vertex with placements there are only \(O(L)\) hidden stars to check. All incident bits together also involve \(O(L)\) hidden edges by bounded degree. This proves all three guarantees. For \(r=0\) use empty batches and no corrections.

Observe that these estimates are uniform over the proof's choice of lists, with the substitution chosen **after** the lists. For active pivots there are only constantly many lists per line, including factors. For Frege take a residual literal set and the optional joint support set of nonliteral children per modular occurrence. A binary polynomial that is a function of the basis and its listed bits becomes a function of just the hidden edges in (3). This is the reason for conditioning before passing to a single field.

## 6. The local evaluation on the hidden expander

We give details to specify the radius, the field and all identities used by the substitution. We retain 45S’s clipping to improve the polylogarithmic threshold in the corollary. In this section only, use \(v=t\) for the hidden vertex count, \(l=\ln v\), incidence \(\partial\), charge \(\beta\), gradient \(\nabla=\partial^\top\). We construct through
\[
                    D=\lfloor c v^{1/3}/l^{5/2}\rfloor
\]
operators for the hidden indicators on a finite-dimensional space \(V\) over \(K=\mathbb F_3[\omega]\), \(\omega\) a primitive fifth root. On a subspace \(U\) of dimension at least \(\dim V/2\), products through length \(D\) are independent of order and repetitions. All hidden clause failure products kill \(U\).

### Stable phases

The geometric goal is a map \(s\) of mod-five edge arrays to vertex arrays modulo constants with
\[
 s(c+\nabla r)=s(c)+[r],\qquad
 |s(c+z)-s(c)|_{\min}\le v/20 \quad (|\operatorname{supp} z|\le D).       \tag{4}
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
 \qquad \|d\|_2\le C'l^4\sqrt M\,v^{-5/6}.                              \tag{5}
\]
For large \(x_0\) use \(2C(l/v)^{5/2}\) directly. The norm bound counts positions with multiplicity and uses \(\sum r_i=M\).

For the final estimate replace \(u\) in the tensor power alone by \(P(u)\), with each coordinate projected to the disk of radius \(1/\sqrt v\). Keep the original \(H\). Disk projection commutes with phases, preserves nonzero arguments and is nonexpanding. For the latter, add the two supporting half-space inequalities of the nearest points and apply Cauchy–Schwarz. Thus the coordinate difference estimate still holds, while the other four factors together cost only \(v^{-2}\). The phase term costs at most \(C v^{-5/2}\sqrt l\,x_0\). For large \(x_0\) use \(2v^{-5/2}\) directly. Consequently for the clipped tensor \(F^\circ=(\overline H/|H|)P(u)^{\otimes5}\), both bounds in (5) hold with \(l^{3/2}\) in place of \(l^4\). Also \(\|P(u)\|\ge a/2\) on typical pairs for \(a<1\).

For a real \(d\)-Lipschitz function of standard normals the two-sided tail at \(du\) around the mean is at most \(2e^{-2u^2/\pi^2}\) for \(d>0\). Interpolate independent standard vectors by \(X\cos t+Y\sin t\) on \([0,\pi/2]\). The velocity is independent standard normal at each time. Jensen bounds the centered exponential moment by that of the difference and then by the average exponential moment of \(\pi/2\) times the derivative. This gives \(\exp(\pi^2 d^2 s^2/8)\) at parameter \(s\). Optimize Markov on both signs. Gaussian smoothing preserves the Lipschitz bound and converges uniformly in fixed dimension, justifying differentiation.

Fix a start and an edit of at most \(2D\) edges. Routing gives \(M=O(Dvl)\) potential changes and the four tensor paths give the stated tensor mask. Zero masks need no bound. Condition on unchanged normal coordinates. The two masked marginals are standard normal related by fixed rotations. Extend each real and imaginary clipped coordinate from the typical subset of this fiber at the improved constant \(d_I\) by \(\inf_y(f(y)+d_I\|x-y\|)\) over typical \(y\), zero if empty. The triangle inequality gives agreement and Lipschitz continuity. The same extension works at both endpoints, hence conditional probability of both typical but difference above \(2d_Iu\) is at most \(4e^{-2u^2/\pi^2}\). Only the measurable endpoint event is integrated. Taking \(u=C\sqrt{Dl}\) and a union over \(2v^5\) real coordinates and at most \((1+5|E(H')|)^{2D}\) edits succeeds with probability \(1-o(1)\). By the clipped version of (5) each typical-to-typical comparison from this start then has
\[
                 \|\Delta F^\circ\|\le C l^{3/2}\sqrt{Dvl}\,v^{-5/6}\sqrt{Dl}\le C D l^{5/2} v^{-1/3}.
\]
Normalize both clipped tensors, losing a constant factor since their norms are at least \((a/2)^5\). They are fifth powers of oriented, normalized clipped vectors. For two such unit vectors with inner product \(r e^{i\theta}\), rotate by a fifth root to make \(|\theta|\le\pi/5\). Then \(1-r\cos\theta\le1-r^5\cos(5\theta)\), so this also bounds vector distance up to that rotation.

Round the oriented phases to fifth roots after independent uniform offsets per vertex shared across all starts. All finitely many top lines have nonzero entries and contractions almost surely, and ties have probability zero. A gradient adds the correct potential modulo constants. The expected fraction within \(\tau\) of a rounding boundary at a typical start is at most \(5\tau/\pi\). Choose \(\tau\) so that with probability \(>0.99\) at most \(v/1000\) coordinates are that close. Apart from those and the \(v/1000\) small entries each changed label costs at least \(a\sin(\tau)/\sqrt v\) in normalized clipped coordinate distance after alignment, since clipping preserves the threshold and normalization can only increase these moduli. Choosing \(c\) sufficiently small permits at most \(v/1000\) more changes. Averaging fixes arrays and offsets with over half of starts typical and successful. Choose a nearest typical labeling for every labeling in edge distance, once per gradient orbit and translated along it, using itself when typical. This is possible by gradient invariance, since translation on arrays is free for gradients modulo constant potentials on a connected graph. Use that neighbor's rounded potential. Every edit within \(D\) of a successful start now uses a typical neighbor within \(2D\) of the start. This proves (4).

### Operators

The field \(K=\mathbb F_3[t]/(1+t+t^2+t^3+t^4)\) has 81 elements since the Frobenius orbit of a primitive fifth root has length four. Take \(V\) with basis indexed by the classes of edge arrays modulo gradients and \(U\) spanned by classes satisfying (4). Goodness is constant on equal-sized classes. Write \(\nu\) for a deterministic minimum-support representative modulo constants, unique below weight \(v/2\) since two such representatives agree somewhere. For edge unit \(\delta_e\) put
\[
 X_e e_{[c]}=\omega^{\beta\cdot\nu(s(c+\delta_e)-s(c))}e_{[c+\delta_e]},
 \qquad T_{ej}=5^{-1}\sum_{a=0}^4\omega^{-ja} X_e^a .
\]
These are well-defined by equivariance. From a good start put \(d(z)=\nu(s(c+z)-s(c))\). On any word using at most \(D\) distinct edges, each elementary exponent uses \(d(z+\delta_e)-d(z)\), of support at most \(v/10\). Thus phases telescope and only the net shift matters. Fourier inversion gives disjoint Boolean edge projectors summing to identity, with \(X_e T_{ej}=\omega^j T_{ej}\). A gradient of a vertex unit acts by \(\omega^{\beta_v}\) with the subscript here denoting that vertex. On a selected star tuple it acts by the phase of its signed sum. Combining the two on the same edges shows wrong tuples kill \(U\). This proves the promised local evaluation, including the stronger identities for arbitrary words on a bounded set of edges.

## 7. Proof simulation after conditioning

Return to the notation of §5. Read each hidden label as a fixed Boolean function of its five indicators, agreeing on one-hot inputs and defaulting to zero otherwise. Any function of \(s\) hidden labels with values in \(\mathbb F_3\) has a polynomial of degree at most \(5s\) by multilinear interpolation. Always use this same default decoding in the interpolation. Thus identities holding for every array \(y\) hold on the entire hidden Boolean cube. Within degree \(D\) they hold on \(U\), since reduction to multilinear monomials is unique by evaluating on subsets in increasing size. The original input failure products kill \(U\). For vertices expand on the \(O(L)\) involved hidden edges into assignments by edge projectors as in §6. Wrong original tuples require a wrong placed hidden star by §5, so each term vanishes. Invalid one-hot choices vanish by the edge identities. For edge clauses validity is pointwise.

Put \(M=J+tL/R\). Represent all original input bits by the substituted functions, of degree \(O(L)\). At an active polynomial test take the binary component by direct interpolation on the hidden edges supplied by (3), and the ternary component by exact substitution in the degree-\(d\) reduction. A table is the sum of its disjoint cell bits, each the appropriate binary bit or complement times \(1-(P_3-j)^2\). This has degree \(O_d(L M)\) and is pointwise exact on the hidden cube. For tables insensitive to parity, sum just the ternary cell tests. In particular every allowed local implication, including multiplication and table operations, holds by a polynomial identity on the cube. There is no need to multiply out the binary monomials of a product. A passive predicate never tested can be set to zero consistently. In a pruned affine or polynomial proof every introduced predicate would in any event have to disappear on a path to false.

At Frege gates represent NOT by complement and ternary tests by the same square test on the sum of child bits, with multiplicities. For a binary or six gate take its literal parity by (3), including the shift for negations. For the set-aside children use a single interpolation for their parity. After the choices of OR polynomials below, each child truth bit is a fixed function of the original input bits in its syntactic support. Indeed each operation is a function of the computed child bits, including the OR product with fixed coefficients. The interpolated literal parity agrees everywhere with that function by the conditioning, even on default-decoded hidden labels. The same observation holds inductively for set-aside groups. Thus their combined parity needs only the hidden edges from their joint support list and costs \(O(LM)\) in degree, regardless of the number of children. For the remaining nonliteral odd children use the exact polynomial XOR, iterating \(x+y-2xy\). The additional degree is at most the **sum** of their degrees, at most \(\lceil T^{1/(3h)}/L^5\rceil\) times their maximum degree. This last cost matters at higher depth. A six gate multiplies the binary and ternary tests on their respective reductions of the requested residue.

The calculation for (1) uses \(M_* = M+\lceil T^{1/(3h)}/L^5\rceil\). At depth two there are no odd nonliteral children after the syntactic observation in §4. There is no such additional cap on the odd **literal** children, which are handled by conditioning.

### A common vector for OR

Here are the rank details, to make precise why the number of disjuncts costs only a logarithm. Set \(a=\lceil C_{h,d} L M_*^h\rceil\) and suppose \(D\ge 2000a\). Let \(\mathcal M_a\) consist of all words through length \(a\) on hidden indicators, including identity, writing \(\mathcal M_a W\) for the span of their images. In \(U\) minimize \(\rho=\dim\mathcal M_a W/\dim W\) over nonzero subspaces \(W\). Testing \(U\) gives \(\rho\le2\). Set \(Z=\mathcal M_a W\). For any stacked polynomial operator \(F\) through degree \(D-a\),
\[
                   \operatorname{rank}(F|_Z)\le\rho\operatorname{rank}(F|_W).
\]
Indeed \(\mathcal M_a\ker(F|_W)\subseteq\ker(F|_Z)\) by commutation, with dimension at least \(\rho\dim\ker(F|_W)\). All identities and input annihilations persist on \(Z\) within the reduced budget by appending the words on the right.

For an OR of Boolean child polynomials \(u_i\) of degree at most \(d_0\), append \(s=\lceil 12J\rceil\) factors \(1-Q^2\) to a product \(P\) initially one, where \(Q\) is a ternary linear combination of the children. Assume \(2s d_0\le a\). At each stage let \(F=(Pu_i)_i,\ Y=FW\). Componentwise \(u_i\) have zero common kernel on \(Y\) since each fixes the corresponding component. Put \(Y_j=Y\cap\bigcap_{i<j}\ker u_i\). Choose coefficients backwards. A previously chosen tail \(Q_0\) and \(Q_0+u_j\) agree on \(Y_{j+1}\), with common image killed by \(u_j\). On \(Y_j\) their compositions with \(u_j\) differ by \(u_j\), of rank \(\dim Y_j-\dim Y_{j+1}\), by idempotence. One choice gains at least half that difference over the common image rank. Summing gives \(\operatorname{rank}(Q|_Y)\ge\dim Y/2\). The new stack kernel on \(Z\) contains the old one and \(QW\) since \((1-Q^2)Q=0\). Modulo the old kernel the gain is \(\dim FQW=\dim QY\ge\operatorname{rank}(F|_Z)/(2\rho)\). Thus the final stack has rank at most \((3/4)^s\dim Z\), also valid for empty lists. The truth polynomial \(B_H=1-P\) is Boolean on the cube and telescoping gives \(B_H=\sum_i V_i u_i\) with \(\deg V_i\le 2sd_0\).

Use the construction once per whole clause or distinct OR subformula. For singleton ORs take the child itself, for empty OR take zero. At most \(S\) error stacks occur, so their kernel intersection in \(Z\) contains a nonzero vector \(\xi\) since \(S(3/4)^s<1\). Write \(\simeq\) for equality on this vector. Within budget one can multiply on the left and commute factors. In particular
\[
        (1-B_H)u_i\simeq0,\qquad
        [Ru_i\simeq0\ \text{for all }i]\ \Longrightarrow\ RB_H\simeq0.      \tag{6}
\]
The latter uses the telescoping identity. In either implication the multiplier and all displayed factors must fit in the reduced degree budget. For bounded lists the complement agrees on \(\xi\) with the product of child failures. Multiplying the complement by the product leaves it unchanged by the first relation, and the product kills \(B_H\) by the second.

### Local soundness and degrees

Induct that every line acts as one. Inputs use the failure products already checked. For a clause inference let \(R_0\) be the complement of the conclusion. It kills every carried context and output pivot by (6). For each pair \(u,v\) of premise pivots the Boolean identity
\(uv\prod_{w\text{ output pivot}}(1-w)=0\)
holds pointwise. Thus \(R_0uv\simeq0\). Now \(R_0u\) kills every child of the second premise, hence that premise by (6), so \(R_0u\simeq0\) by induction. Repeat for the first premise. Unary and zero-parent steps omit the corresponding factors. This covers empty groups, disjoint cuts, and weakened contexts. No assumption of semantic implication between entire derived lines occurs.

For Frege, a conclusion complement killing every child of a premise kills the premise. This gives weakening, using (6) also when folding an entire OR. For cut with pivot \(A\), \(R_0(1-B_A)\) kills the first premise's children and \(R_0 B_A\) kills the second's. Add the two conclusions. In merging, the flat complement kills the group by (6), hence the grouped line. In the other direction the grouped complement kills each member \(u\) by \(B_{\bigvee\Gamma}u\simeq u\), hence the flat line. This handles arbitrary overlap with \(\Delta\). Excluded middle is immediate. Use the same polynomial for every occurrence of a given subformula, keyed after the common specialization of fresh bits to zero. No internal expansion or reassociation is used for that identification. The modular gates compute the true residues of their computed children on every Boolean input, even when a child is itself an approximate OR. Appending \(B\) therefore keeps the residue when its bit is zero and increases it by one when its bit is one. This gives the multiplexer identity and the four signed clauses of §2, including wraparound. Bounded OR evaluation and complement then give the expanded equivalence. Empty tests are literal constants.

Each OR costs a factor \(2s=O(J)\), each modular node a factor \(O(M_*)\) on the maximum child degree or the starting scale \(C L\), and negations cost no degree. The literal parity part costs \(O(L M)\) directly. For clause proofs there is one layer of tests and one OR. Thus the chosen \(a\) covers all individual formulas by increasing \(C_{h,d}\). The rank calculation uses at most \(6a\), (6) adds at most \(3a\) to a multiplier, an output product uses at most \(256a\), and the expanded recurrence has only a bounded outer skeleton with fewer than 20 occurrences of computed children or tests. Each earlier line is reused only via its equality at \(\xi\). This fits \(2000a\), including the input checks for large \(n\). False cannot act as one.

Finally if \(\ln(S+2)\le T^{1/(3h)}/L^5\), then \(J=O(T^{1/(3h)}/L^5)\) since \(T\) grows as a positive power up to logs. Also \(tL/R=O(T^{1/(3h)}/L^8)\) by definition. Hence \(a=O_{h,d}(L^{1-5h}T^{1/3})=o(D)\) for \(h\ge2\). This contradiction proves (1) for all the cases in §1.

### Smaller hidden graphs and the near-linear corollary

Let \(P_h=L^{3h}(\ln L)^{15/2}\). Suppose
\[
       (r+1)\max\{k,L\}=o(n/P_h).
\]
For Frege in this corollary allow \(O(L)\) distinct odd nonliteral children per binary or six gate beyond the optional joint support group, with no such condition needed at depth two. We claim \(S=n^{\omega(1)}\). Otherwise on some subsequence \(S\le n^C\) with fixed \(C\), so \(J=O_C(L)\). Take a hidden graph with
\[
          t=\Theta(P_h f),\qquad
          f=\min\{L,\sqrt{n/((r+1)\max\{k,L\}P_h)}\}\longrightarrow\infty .
\]
In particular \(tL=o(n/(r+1))\), \(tL/R=o(L)\). These are sufficient for the batch count and both list estimates of §5. There is no need for a power gap here.

In this range all placements can be required distinct, since collisions have expectation \(O(t^2/n)=o(1)\). With probability tending to one no two paths of the same matching share an edge. For a fixed pair expose the first path, then the chance the independent second path meets any of its \(O(L)\) edges is \(O(L^2/n)\) by the stationary comparison. Union over \(O(t^2)\) pairs suffices. Thus congestion is at most five. Each original bit depends on constantly many hidden edges, including the corrections. Each listed set uses \(O_C(L)\) hidden edges since both the number of paths hit directly and the number of affected correction batches are \(O_C(L)\). The initial star checks now involve only constantly many hidden inputs.

Consequently the individual gate bounds above start at constant degree, have literal parity cost \(O_C(L)\), and cost at most a factor \(O_C(L)\) per layer including OR. Use \(a=C'_{C,h,d}L^h\) rounded up. But \(\ln t=\Theta_h(\ln L)\), so
\[
                  D=\Omega_h(L^h f^{1/3})\gg a
\]
with ratio tending to infinity. The same common-vector contradiction proves the claim. In particular any polynomial-size affine proof must, for every dictionary of dimension \(r\) with \((r+1)L=o(n/P_2)\), contain a binary row at distance \(\Omega(n/((r+1)P_2))\) from it. Otherwise pass to a subsequence on which the distance ratio tends to zero and apply the argument there. The same is true for the literal rows in depth two.

## 8. Lifting, failed unrestricted steps and semantic checks

**A concrete lift.** Replace each input bit by the XOR of two new bits in its own block. For each old clause include all clauses excluding one full assignment to its blocks on which it fails. This explicit CNF has width at most ten, linear size and is unsatisfiable. Set the second bit everywhere to zero. Surviving clauses are copies of the originals, and deleted clauses are true by fixed literals. The admissible-answer and path proofs apply with these extra fixed bits and the same depth-two restriction. The operator proof uses this initial substitution as well, with the binary dictionary projected onto the first bits. Dimension and residual support cannot increase. Thus A and B hold also for this lift with the original parameter \(n\), within a constant factor of its bit count. The same argument works for the two-data-bit index gadget with a selector fixed to read the first bit and the unused data bit fixed. This inheritance alone gives no size amplification.

**Why hitting all wide lines fails, even for many simultaneous constraints.** A first example uses \(w\) disjoint parity rows, each on a block of \(q\) bits. Take the OR of their odd tests, each a singleton equation with coefficients 3 and target 3 over six. If every block retains a free bit, the clause can still be false. Under independent fixing with probability \(p\) the hit probability is at most \(wp^q\), by union. On the XOR lift one can take rows of block outputs, each still a parity. A separate pathology of tables is the wide OR of the tests \([3x+4y_i=1]\) for distinct bits. All tests are off at \(x=0\), even with every \(y_i\) live. The rows can have large ternary rank while joint falsity has probability at least one half.

Here is a stronger simultaneous version. Write \(N\) for the actual bit count and take any class of at most \(2^P\) possible residual images \(A\subseteq\{0,1\}^N\), with \(P\) polynomial in \(N\). Suppose \(w\ge2,\ |A|\ge 2^{3w}\) for each image. There is a family of \(O(P+1)\) width-\(w\) clauses of singleton binary tests such that **for every image** some clause has all \(2^w\) answer patterns there. In particular a literal cannot be dropped from that clause as redundant on the image and the whole clause cannot be made true there. One may require every row to have weight between \(N/4\) and \(3N/4\) for large \(N\).

Indeed use independent uniform binary affine rows for one clause. For each pattern the number of preimages in \(A\) has mean \(|A|2^{-w}\) and variance at most the mean since two distinct points have independent outputs (the constant coordinate separates scalar multiples). By the second moment bound and union, failure probability is at most \(2^{2w}/|A|\le 2^{-w}\). A row violates the weight condition with probability at most \(2e^{-N/8}\) by the sign exponential moment from §2. Condition on all rows meeting it, retaining failure probability below \(1/2\) for large \(N\). Independent trials and a union bound over images prove the claim. Equivalently take the lexicographically first successful family for any finite enumerated class. No efficient construction of these adversarial lists is needed.

The class can include all coordinate restrictions, all intersections of simultaneous binary and ternary affine systems on Boolean variables (row-reduce each augmented system to at most \(N+1\) rows), the corresponding images on constant-block lifts, and all substitutions with a prescribed polynomial description bound. One can also intersect each image with any fixed set of near-solutions, provided the cardinality condition still holds. The result rules out a blanket simultaneous hitting or redundancy lemma in those regimes. It does not say a refutation needs any of these clauses.

**Why a uniform exact flattening fails.** Fix \(c>0\), and consider any family of at most \(2^P\) substitutions of \(N\) bits by functions on \(t\le N\) five-valued inputs, each image of size at least \(2^{ct}\), for large \(t\). There is a common list of \(O(P+1)\) dense binary rows such that for each substitution some row needs exact ternary degree \(\Omega_c(t)\) in the one-hot inputs on valid tuples. To see this use signs \(\chi_a(x)=(-1)^{a\cdot x}\) in characteristic three. Interconversion with a binary truth bit is affine. If more than half the rows have degree at most \(d\) after the substitution, every row is a sum of two such indices by intersection with a translate. Products give degree at most \(2d\) for every sign. The signs span all functions on the image by character orthogonality, since \(2^N\) is invertible. Their pullbacks thus need dimension at least \(2^{ct}\). Degree at most \(2d\) on the valid tuples has dimension at most
\[
                       \sum_{i\le2d}\binom ti4^i.
\]
Indeed merge repeated labels on each coordinate and eliminate the fifth indicator using the sum-to-one relation. For \(d=\lfloor\delta t\rfloor\) this sum is at most \(x^{-2d}(1+4x)^t<2^{ct}\) by taking \(0<x<1\) small and then \(\delta>0\) small. This contradiction gives a failure fraction at least one half. Conditioning on the same weight range as above leaves at least one third for large \(N\). Union over the substitutions proves the list assertion. It rules out making **all** rows cheap by a single succinct substitution with that much image entropy. It does not apply to approximate rank identities on a vector.

For example the §5 construction can also require at least \(t/2\) different placement sites, since the expected number of colliding pairs is \(O(t^2/n)=o(t)\). Its image on all labels then has size at least \(5^{t/2-1}\) just by the imbalance identity. On a connected graph all zero-sum imbalances are attainable by leaf elimination, and summing onto placement sites gives all zero-sum arrays on those sites. The number of five-valued inputs in this application is \(3t/2\), a constant multiple of the vertex count. The routing, stored circulations and chosen subsets for five possible labels per corrected edge have polynomial descriptions. Thus the exact-degree obstruction is relevant even to this type of substitution.

**Other obstructions.** Projecting the proof twice and taking ranks in \(\mathbb F_{16}\times\mathbb F_{81}\) does not evaluate a joint disjunction. The idempotents 3 and 4 split every module by multiplication and addition. The maps multiplying by them on a free rank-one module have ranks \((1,0),(0,1)\) and zero common kernel. Each projection of the false clause \((2=0)\vee(3=0)\) is true and \(2\cdot3=0\) in the ring. Deletion of false constants gives false from that clause. A scalar polynomial truth bit for equality to zero also cannot exist, since 0 and 2 agree in the binary projection. Section 5 enforces the group of binary conditions on the same hidden input before taking any ranks.

For the signed decoder of 45S consider \(m\) bits all acting as identity, with independent signs, and centered reduction modulo odd \(Q\). At each nonzero frequency the coefficient has modulus \(|\cos(2\pi j/Q)|^m\le e^{-2m/Q^2}\), since the angle is at distance at least \(\pi/Q\) from a multiple of \(\pi\) and \(1-\cos u=2\sin^2(u/2)\ge2u^2/\pi^2\) for \(0\le u\le\pi/2\). Fourier inversion gives total variation from uniform at most \(Qe^{-2m/Q^2}/2\). The decoded parity therefore fails with probability tending to one half when \(Q\to\infty,\ m/(Q^2\ln Q)\to\infty\). Modulo nine even a join of centered 4 and 1 gives \(-4\), reversing parity. Raising the available cube-root radius by logarithmic factors would not fix this example.

**Semantic boundary.** Under arbitrary sound implications of at most two whole parents the original CNF has a linear proof even with singleton equations. For each input clause \(C\) take the affine equation \(\sum_{\ell\in C}\ell=0\bmod6\), using \(1-x\) for negative literals. It tests failure exactly by width five. Their big OR is a tautology by unsatisfiability, so can follow semantically from one input. Delete each equation using that input clause as a second premise. This checks the distinction from semantic resolution over linear equations discussed by [Part and Tzameret, arXiv Proposition 10 for 3-UNSAT](https://arxiv.org/pdf/1806.09383). The derivation here uses no imported semantic theorem. In particular the initial big OR is not licensed merely by local marked implications. Semantic Frege with conjunctions can also collect the inputs and infer false.

**What remains.** Equation (2) spends \(O(B)\) query answers and guarantees a segment of length \(\Theta(B)\) per affine choice. It gives no superpolynomial count. Equation (1) needs binary rows near one low-dimensional space, or a small joint input set after conditioning. It leaves out general dense parity families even for depth two. At higher depth, a parity of many distinct computed children also need not be a function of any small set of routed edges. No unrestricted superpolynomial DAG bound for any of the requested composite systems follows here.


## 9. Finite verification

[The exact probe](probe_seam46s.py) checks the following finite cases.

* The multiplexer and the four recurrence clauses pass 845,152 instances over multisets with repeated inputs, a negation and an inner OR, with 1,442 increments wrapping modulo six past the first period. It also checks all 64 tables on affine combinations of residues, grouped cut, overlapping flat merge, zero divisors and the width-six wrap. On the directed one-edge contradiction the complete truth table verifies the semantic tautology and all 19 binary deletions.
* On a resolution derivation from all ten-bit full clauses the probe checks actual pivots and five disjoint charges, each including a common four-line segment.
* The host is the product of a 13-rung circular ladder with a triangle. On each rung prism it enumerates 625 circulations and checks the span condition for three binary rows. Nine disjoint prisms give three batches of rank three. All 15,625 labelings of a hidden \(K_4\) routed along three overlapping rail edges satisfy the imbalance identity with a nonzero fixed path. Query row weights are 484, 541 and 489 among 975 bits. The eight uncorrected answer patterns become one, with 12,500 uses of at least two corrections in a batch and a nonconstant one-bit residual. This is a finite routing example without an asymptotic expansion assumption.
* Eight dense width-two clauses suffice on all 651 binary plane directions in six dimensions, checked under all 64 translations. The probe also tests a simultaneous mod-two and mod-three restriction, the XOR lift, a fifth-order mixed difference over three, exact binomial signed failure at \(m=100,Q=9\), and OR stack ranks \(15,3,0\) with a non-invariant hyperplane.

The probe uses integer and rational arithmetic, including finite-field reduction. It does not establish any asymptotic estimate or independently certify the Gaussian argument. These two invocations from the repository root gave byte-identical output and exit status zero.

~~~sh
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -W error -B rhofloor/sketches/blueprints/seam_46s_superpoly_dag_res_mod6_and_ac0_6_frege/probe_seam46s.py)
(ulimit -v 1048576 && nice -n 10 taskset -c 5 python3 -O -W error -B rhofloor/sketches/blueprints/seam_46s_superpoly_dag_res_mod6_and_ac0_6_frege/probe_seam46s.py)
~~~
