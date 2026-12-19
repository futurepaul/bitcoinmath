# Seam 66S · A linear game for joint binary and ternary readings

Stage 1 proposal for hostile audit, base `ceacfb5`. [Finite replay](probe_seam66s.py).

**Claims.** On the same mod-five graph contradictions, the new game has budget \(B=\lfloor cn\rfloor\) for an absolute, possibly very small, \(c>0\). It accepts arbitrary affine mod-six queries. This changes both applications.

* **Closed marked Res(MOD₆).** I get \(\Omega(n^2(\log n)^{4/21})\) used DAG lines with the [50S graph lemma](../seam_50s_all_blocked_targets_unrestricted_res_mod6_and_frege/SEAM_REPORT.md). Loop 6 includes a shorter graph proof with exponent \(1/6\) that suffices for \(\omega(n^2)\) on its own. Even the ancestors supplying **one** of the dense complementary units in the 65S suffix need this order of lines, with arbitrary sharing. There is no row, alignment or supplier hypothesis. This bypasses the attempt to exhaust histories at the entire \(n^2\log n\) ceiling.
* **Pure fixed-depth Frege.** Drop the spread test completely in the virtual-residue model of [65S Loop 2](../seam_65s_unmonitored_saturation_frege_and_refutation_avail_resmod6/SEAM_REPORT.md). It suffices that the literal parts of the common equations have total prime rank at most \(\epsilon n\). There is no bound on their number at fixed rank. The pure bound becomes \(\Omega_h(n(n/L^2)^{s-1})\) with the old \(s\), in particular \(\Omega(n^{3/2}/L)\) at depth three. The rank budget and a condition on the syntax of the edits remain. I do **not** obtain unrestricted fixed-depth Frege.
* **65X.intmass → 65S.massavail · PORT.** Loop 5 gives a signed lower bound for the total probability of destroying all continuations, including dependent slots, with a test on the actual earlier histories. It does not imply that enough such cuts exist. The affine lower bound uses the separate game argument.

The main new step is exact joint attainment after deleting a small fraction of sites. Ternary interpolation alone says nothing about a fixed binary fiber. I isolate a top coefficient on **every** binary fiber, then use the small VC dimension of ordered linear tests to pay for **alternating**, adaptively selected support deletions. A prism can offer a menu of changes common to every baseline, even though the actual internal flows implementing a choice depend on that baseline.

## Conventions

Follow [47S §2](../seam_47s_unstructured_dense_parity_res_mod6_ac0_6_frege/SEAM_REPORT.md) and [48S §§2,4](../seam_48s_superquadratic_res_mod6_and_joint_dense_ac0_6_frege/SEAM_REPORT.md). Use their simple cubic expander \(H\), \(G=H\square K_3\), \(n=5|E(G)|\), \(L=\lceil\ln(2n)\rceil\), and arbitrary orientations. Each edge carries one label in \(\mathbb F_5\) encoded by five indicators, a positive clause and binary exclusions. Forbid every wrong incident tuple by the five negative selected indicators. The out-minus-in demand \(\beta\) is a unit at one vertex. A near-solution has boundary \(\beta-1_x\) for one defect \(x\). These exist by tree elimination. The prism of a base edge consists of its endpoint triangles and the three links. An affine reading returns the entire residue mod six, or a single prime component. On one-hot words a vector of readings at prime \(p\) is a constant plus a sum of vector-valued unary edge tables normalized to zero at label zero. Ignore constants only when taking spans and differences. Set fresh variables to zero without changing keys. Count used lines including sources, direct edges from premises to conclusions, and stop at false.

## Loop 1 · A simultaneous subset-sum certificate

Consider labelled switches \(i\), each with two states and difference \((a_i,b_i)\in U\times V\), vector spaces over \(\mathbb F_2,\mathbb F_3\), respectively. Split the switches into \(R,S\). Assume

1. the \(b_i\) in \(S\) contain four disjoint bases of \(V\), disjoint in labels,
2. for every nonzero \(u\in U^*\),
\[
             |\{i\in R:u a_i\ne0\}|>|\{i\in S:u a_i\ne0\}|.            \tag{1}
\]

Then all of \(U\times V\) is attained by subset sums of the **same** switches.

**Algebraic input.** For four nonsingular \(d\times d\) matrices over \(\mathbb F_3\), concatenate them and repeat every row twice. Some \(2d\) labelled columns have nonzero permanent. See [Yang Yu, Theorem 3](https://arxiv.org/pdf/2510.01300#page=2), also [Peter Keevash, Corollary 1.3](https://arxiv.org/pdf/2612.28575#page=2) at three. This is the permanent statement, stronger than just surjectivity of the subset sums. Use the empty minor of permanent one if \(d=0\).

Write \(A,B'\) for the matrices of the two projections in bases, and \(d=\dim V\). On Boolean choices \(x\) the indicator of \(B'x=y\), viewed in \(\mathbb F_3\), is
\[
                   P_y(x)=\prod_{j=1}^d (1-((B'x)_j-y_j)^2).
\]
In the basis \(\chi_T(x)=(-1)^{\sum_{i\in T}x_i}\) substitute \(x_i=(1-\chi_{\{i\}})/2\). Only sets of size \(\le 2d\) occur. For the column set \(T\subset S\) of the minor the coefficient is
\[
      (-1)^d(-1/2)^{2d}\operatorname{per}((B'_{*,T})^{[2]})\ne0,       \tag{2}
\]
where \([2]\) doubles rows. Repeated positions cannot contribute at this degree. The coefficient is independent of \(y\).

By (1) the binary columns span \(U\), so fix **any** affine fiber \(Ax=z\). Two sign characters agree up to a constant on it just when their symmetric difference belongs to the binary row space. For any nonzero \(u\) and \(C=\operatorname{supp}(uA)\),
\[
            |T\triangle C|-|T|\ \ge\ |C\cap R|-|C\cap S|>0 .
\]
Thus no other term can cancel (2) there. Explicitly, sum \(P_y\chi_T\) on the fiber. Every nonconstant sign cancels by translation and the answer is (2) times \(2^{\dim\ker A}\), nonzero in \(\mathbb F_3\). This proves the claim simultaneously for all targets.

**Attack.** Two identical switches of difference \((1,1)\) cover each projection but only three of the six pairs. Even a weak version of (1) allowing ties loses the coefficient proof. With six switches, take \(S=\{1,2,3,4\}\), all ternary entries one, binary support \(\{1,2,5,6\}\) and \(T=\{1,2\}\). At binary target one the equal top coefficients of \(T\) and \(\{5,6\}\) cancel. This is a failure of isolation, without a claim of a missing pair in this latter example.

## Loop 2 · Choosing the switches despite dependent losses

Here a site \(i\) offers a fixed menu \((a_{ij},b_{ij})_{1\le j\le K}\), padded with repetitions if needed. Work with at most \(n\) sites, \(K\) constant, and total ambient dimension \(r\) over the two primes. Say that a functional touches a site if it detects **any** entry in its own projection.

**Selection lemma.** Given \(\delta>0\) fixed and \(r\le c_\delta n\) for sufficiently small \(c_\delta>0\), discard at most \(\delta n\) sites. On at most \(\delta n\) surviving sites select **one** menu entry each, split between \(R,S\). Their subset sums realize the product of the two spans of **all entries at all surviving sites**. In particular the unselected survivors can be used for a separate operation and its score changes compensated by the selected sites.

### An ordering bound

On a finite domain each point has one vector over each field, in dimensions summing to \(D\). A list of any length tests linear functionals, one prime per test. Output the bit written at the first nonzero test, or a default bit. The VC dimension is at most \(2D+1\).

Here are details of the spanning argument. For a family of labelled columns, write the projected spaces as their actual spans. To pack \(k_p\) bases at each prime with all labels disjoint, it suffices that every pair of dual subspaces of dimensions \(e_p\) touch in union at least \(\sum_p k_p e_p\) labels. To see this, give each label the option of its column in each of \(k_p\) distinct slots for prime \(p\). The ranks of slots add. With \(m\) labels and \(t=\sum_p k_p\dim W_p\) places to fill, for any set \(I\) of labels its total slot rank is at least \(t-(m-|I|)\), by the annihilators of its spans. Append the same \(m-t\) independent dummy options in a new slot to every list. Every subfamily has rank at least its size. Solve a proper nonempty tight subfamily first and quotient each slot by its selected span. Adjoining the tight subfamily proves the remaining inequalities. If none exists choose a nonzero representative for one label and quotient by it, using the unit slack for every nonempty remaining subfamily. Induction, including the singleton case, gives independent representatives. They saturate all slots. This is the mixed-field representatives argument of 48S.

Start on any set of more than \(2D+1\) points. Until this test passes for two copies at both primes, remove the union of supports of a violating pair. Recompute spans each time. Each removal costs less than twice the total rank lost, so at least two points survive. If both spans vanish they cannot be distinguished. Otherwise split the packed bases between two disjoint groups, each spanning both projections on the survivors. Give these groups opposite bits. The first test nonzero anywhere on the survivors must hit both groups, an impossibility. A constant default cannot work either. Thus the set is not shattered. By the elementary trace bound the number of outputs on \(m\) points is at most \(\sum_{j\le 2D+1}\binom mj\). Indeed splitting at one point, the common traces on both branches have dimension one less at most, which gives the binomial recursion.

### Random proposals and deterministic deletions

Take \(0<\rho\ll\delta\). At each site independently propose a uniform index and a color, \(R\) with probability \(\rho\), \(S\) with probability \(\sigma=\rho/(4K)\), otherwise unused. Consider **every ordered list** of functional tests. A site's first touch in the list is defined by the whole menu. Count the following three quantities.

* \(X\) counts binary-first sites proposed in \(R\) whose proposed entry the first test detects.
* \(Y\) counts binary-first sites proposed in \(S\) whose proposed entry the first test detects.
* \(Z\) counts ternary-first sites proposed in \(S\) whose proposed entry the first test detects.

If \(m_2,m_3\) count sites first touched by the respective primes, for each fixed list
\[
           \mathbb E X\ge\rho m_2/K,\quad \mathbb E Y\le\sigma m_2,
           \qquad \mathbb E Z\ge\sigma m_3/K.                          \tag{3}
\]
There exists a proposal with at most \(\delta n\) colored sites and all three counts within \(\lambda n\) of their expectations **for every list**, for any fixed sufficiently small \(\lambda>0\) chosen before \(c_\delta\).

The uniformity needs care. Take the domain of all (site, proposed index, color) triples, of size at most \(3Kn\). For each count and prime form a vector by concatenating a first block equal to the proposed column if the prime and color requested by this count match, zero otherwise, then all \(K\) original columns of that prime. Replace each test by one on its first block emitting one, followed by \(K\) separate tests on the menu blocks emitting zero. Use default zero. This realizes the event being counted even if a touched site misses at its proposed index. The dimension sum is \((K+1)r\). By the ordering bound there are at most \(\exp(O_K(c_\delta\ln(1/c_\delta))n+O_K(\ln n))\) possible predicates per count. A fixed predicate on the independent proposals has tail at most \(2e^{-2\lambda^2 n}\) by the bounded Bernoulli sum bound. Union bound and include the total number colored. This argument counts predicates **before** proposing. A union bound over flags of subspaces would be much larger.

Fix such a proposal. Recompute \(U,V\) as the spans of all current menus and perform the following deletions in any order until neither applies.

1. If a nonzero functional on \(U\) violates (1) for the remaining proposed switches, delete **all sites it touches**, recording that binary test.
2. If a dimension-\(e>0\) subspace of \(V^*\) detects fewer than \(4e\) proposed \(S\) entries, delete **all sites it touches**, recording a basis of that subspace as successive ternary tests.

Extend functionals to the original spaces. The first touches of this list partition exactly the discarded sites. Each binary step contributes at most zero to \(X-Y\). Each ternary step contributes less than \(4e\) to \(Z\), since a proposal counted on its first touch is detected by the subspace. The step loses at least \(e\) ternary dimensions. Thus
\[
              (\rho/K-\sigma)m_2\le2\lambda n,\qquad
              (\sigma/K)m_3\le4r+\lambda n.                          \tag{4}
\]
Choose \(\lambda\) then \(c_\delta\) to give \(m_2+m_3\le\delta n\). Rank strictly decreases. At termination the ternary packing test gives four disjoint bases in \(S\), and (1) holds. Apply Loop 1. Zero spans cause no problem.

**Attack.** Seven ternary columns with multiplicities \(2,1,2,2\) on the four projective directions in dimension two pass every one-dimensional test with at least five hits. They fail the required eight in union. Also, discarding a single offending option while leaving other options of that site eligible would leave a gap in the baseline correction below. The deletion unit is a whole site.

## Loop 3 · Menus independent of the incoming flow and a linear budget

**Prism menu.** Use \(K=45\). For each of the nine edges \(e\), choose a simple cycle through it with connected spanning complement inside the prism. Take its triangle for a vertical edge and a rectangle through another link for a horizontal edge. After deleting the rectangle, the two paths via the unused layer are joined by the third link. After deleting a triangle, each of its vertices is joined to the opposite intact triangle.

For each \(a\in\mathbb F_5\) prescribe label \(a\) at \(e\) and zero on the rest of that cycle. This is state zero. For state one add the oriented cycle unit, choosing traversal positive at \(e\). **At any incoming internal boundary** of total zero, complete state zero on the complement by tree elimination. Use exactly its complement labels in state one. The switch has a pair of score changes independent of the boundary. At either prime the menu spans all unary coefficient vectors on the nine edges. Indeed, a functional killing the menu gives a scalar unary \(f\) on \(e\) with \(f(a+1)-f(a)\) independent of \(a\). Summing over five labels kills that constant since the characteristic is two or three. Hence \(f\) vanishes by normalization. Do this for every edge and use annihilator duality. Every arbitrary change on a surviving prism therefore lies in the product of the two menu spans. This includes the possibly large cost of resetting the incoming flow to the chosen state zero.

**Transport theorem.** Optionally start by deleting at most \(\delta n\) base edges, retaining as free the union of the other prisms, and fixing the remaining physical labels. For every list \(F\) of at most \(B=\lfloor cn\rfloor\) affine readings there is a deterministic set \(K_F\) of more than three quarters of the vertices of \(G\) with the following property. A tuple realized by a near-solution with the prescribed fixed labels and defect anywhere in \(K_F\) can be realized at every defect in \(K_F\), with the same fixed labels. Constants are uniform over the initial deletion and list. In fact the construction needs just a sufficiently small linear sum of the two ranks.

Color the remaining base edges greedily into at most five matchings. Process these colors in order. On the still available edges of one color apply Loop 2 to the menus for \(F\), recording its two spans on the survivors and reserving its selected switches. Delete the discarded sites from the routing graph. Also remove the selected base edges and all their base-edge neighbors from routing and future selection. This costs at most \(6\delta n\) base edges per color. Within and across batches the reserved prisms are vertex-disjoint. A routing edge surviving to the end belonged to the surviving menus of its own batch, and its prism shares no vertex with any reserve. A previously selected prism remains usable even when some neighboring edge was subsequently removed from routing. All its labels were free at the start.

The total loss is at most \(31\delta n\). Choose \(\delta\) small for the original base expansion, then \(2c\le c_\delta\). The giant of the remaining base has more than three quarters of the original vertices. Indeed if every component had size at most half, summing expansion would require twice the lost edges to be at least the expansion times the original order. Otherwise apply expansion to the complement of the largest component. Take the three layers of this giant as \(K_F\). Fix all combinatorial choices by enumeration, independently of the answers. The graph using its prisms is connected.

Starting from any realization as in the theorem, move the defect along a path in these routing prisms by adding one unit from old to new defect. Assign each changed edge to a covering surviving routing prism, also for triangle edges. Its score difference lies in the corresponding batch spans. In every batch reset each selected prism to state zero at its current internal boundary. The reset changes also lie in that batch's spans, because **all** its selected sites survived the deletions of Loop 2. Use Loop 1 in each batch to choose a subset summing to the negative of its path and reset changes. No two batches edit a common edge. Every reset and switch preserves boundary. This proves transport.

Call tuples with such a realization admissible. On extending or restricting a query list within budget, move the old defect to the intersection of the two giants and read or forget there. No nesting of routing graphs or choice of the same reserve is needed. Empty realizations exist without initial fixing, and in Loop 4 at the chosen initial fixing. Fully read input clauses hold by moving away from the tested vertex. Joint Boolean implications on read scores hold by actual realization.

**Attack.** A toggle about a completely arbitrary incoming labeling would generally have a different score vector, invalidating a prechosen giant. A reset on a selected site with some deleted menu entries would likewise have an uncontrolled offset. The two-state extension on a cycle and whole-site deletions address both issues. The theorem transports actual answers. It supplies neither near-uniform conditional probabilities nor a right to prescribe every tuple before seeing the fixed contributions. In particular it is not a replacement for the quantitative Fourier estimates in the 65S history experiment.

## Loop 4 · Pure Frege without capped spread

Use the calculus and the virtual tests of 65S Loop 2. Gates are NOT, set OR and multiset residue tests at \(2,3,6\). Expand AND by De Morgan, identify double negation and singleton OR consistently, and count OR and modular gates in depth. Use inputs, excluded middle, weakening, cut with both contexts retained, both whole-line OR merges, signed empty tests, and the four append clauses or their expanded multiplexer equivalence. There is no internal reassociation. Let \(D_F\) be the minimum of the number of used lines and the number of distinct syntactic gates.

Require every used nonliteral nonconstant modular append child up to sign to be among topologically ordered distinguished tests. Their arguments use literals, constants and earlier distinguished tests with either sign. Write the full defining equations
\[
              z_i = c_i + \ell_i(x)+\sum_{j<i}a_{ij}[z_j=e_j]
                                             \pmod {q_i}.              \tag{5}
\]
Here \(\ell_i\) is the literal part after collecting signs and retaining all shifts in \(c_i\), and \(q_i\in\{2,3,6\}\). Let \(r_p\) be the rank of just the normalized physical rows of the \(\ell_i\) for \(p\mid q_i\). Assume
\[
                              r_2+r_3\le\epsilon n.                    \tag{6}
\]
For \(h\ge3\) fixed put \(m=h-2\), \(g_j=2^j-1\), \(s=1+1/(1+g_m+g_{m-1})\). Then
\[
                     D_F=\Omega_h\big(n(n/L^2)^{s-1}\big).             \tag{7}
\]
Every former 65S test with the rank constant taken sufficiently small qualifies, since the virtual equations had independent rows by their last variables.

**Initial readings.** Delete base edges independently at a small constant rate. Abort for more than \(\delta n\) deletions, with probability below \(1/8\). Fix exactly those physical labels no longer covered, from a uniform original near-solution with defect in the deterministic empty giant. On successful trials a literal OR on \(u\) distinct original bits has probability at most \(\exp(-\Omega(u))\) of lacking a fixed true witness, counting probability before conditioning on success. Indeed take a constant fraction on distinct physical edges with disjoint covering trials and disjoint original cycles. Each requires at most three deletions. Conditional on the deletion pattern, independent cycle additions make their labels independent uniform. Thus unwitnessed literal costs have bounded second moments and simultaneous \(O(L)\) maxima over polynomially many active ORs.

Now **read and hold** a basis at each prime in (6), using one admissible extension, with \(\epsilon n\le B/16\). The values can depend on the initial fixing. Every physical realization extending this list fixes the entire vector of literal parts with its correct constants. Induction in (5) fixes every \(z_i\) at its true residue, including mixed moduli. This is a common solution of all equations. No variable or new axiom was introduced into the proof. At a modular score retain all literal and constant contributions and all distinguished occurrences, projecting other nonliteral coordinates consistently to zero. This costs at most one affine query. Every distinguished argument is kept in full. On joint readings an inspected append changes the score by exactly its signed edited truth. In particular for \(X=[U=j], Z=[U=j-1], Y=[U+E=j]\), one has \(Y=X\) when \(E=0\) and \(Y=Z\) when \(E=1\), including wrap. This checks all four clauses and the expanded equivalence. Distinct copies of the same endpoint have the same interpretation.

**Replay and prices.** I use the pure replay of [59S Loop 3](../seam_59s_dense_pure_frege_lines_and_mean_dim_res_mod6/SEAM_REPORT.md) and [64S Loop 5](../seam_64s_moonshot_unrestricted_resmod6_and_nonrouting_frege/SEAM_REPORT.md). The new permanent readings consume part of the game budget and the following choice improves the log accounting. Flatten positive ORs at line roots. Activate pivots, excluded middles and both signs thereof, inspected templates including intermediates, edits, endpoints and signed empty tests. Passive nonliteral flat names copied as contexts can be false. Only gates requiring activation in replay count in its scans. There are \(O_h(D_F+n)\) by separate counts per line and per syntactic gate. An arbitrarily long list of auxiliary distinguished subtests used only for evaluation in (5) requires no additional scan. A near-solution at each vertex forces a separate incident clause with a distinct OR root, so \(D_F=\Omega(n)\).

Set
\[
       X_0=B/L^2,\qquad J_j=\lceil X_0^{g_j(s-1)}\rceil,\qquad
       D_F<\eta B X_0^{s-1}                                           \tag{8}
\]
for a contradiction. At stage \(1\le j\le m\) scan distinct lower flat candidates for depth-\((j+1)\) active ORs. Buy a live truth of stored cost \(v\) with probability \(\min(1,v/J_j)\), taking free truths immediately. Store a witness or the surviving live expansion and its complement. Dead omissions persist by restriction. For a given unwitnessed expansion its survival indicator times \((1-1/J_j)^{-\text{attempted live cost}}\) is a supermartingale, by the coin probability. Thus the costs have second moments \(O_h(J_j^2)\) and simultaneous maxima \(O_h(LJ_j)\) with high probability. The expected payment at stage \(j\) is
\[
          O_h((D_F+n)J_{j-1}^2/J_j)=O_h(\eta B)
\]
eventually since \(g_j=2g_{j-1}+1\). Stop on failed maxima or crossing \(B/8\) in scan payments, charging the crossing and killing aborted potentials. Scratch \(O_h(LJ_m)=o(B)\) suffices. Markov and the initial estimates give a completed choice for small \(\eta\).

With permanent cost below \(B/2\), an unhit line must have live mass \(\Omega_h(B)\). Otherwise walk back from false preserving falsity certificates, reading the pivot, rebuilding the required false side and forgetting. A top negative OR needs just one true lower witness for falsity and is charged the largest such cost. A false positive expansion precludes any compatible true witness. Hits contradict their retained truth, contexts survive merges and weakening, and joint readings check the sources as above. The exceptional whole depth-\(h\) expanded equivalence is checked by its two immediate children. The descent cannot end. Here the full reading list at any step uses only the permanent cost, a constant times the assumed small mass and \(O_h(LJ_m)\) scratch.

Follow the heavier mass part toward false. Lower and direct names lose \(O_h(LJ_m)\) per step and cost \(O_h(LJ_{m-1})\) per hit. Top negative ORs exchange these two bounds, because a positive OR pivot containing top names could not have its negative supplied. Count first losses for a small constant times \(B\) divided by the loss bound and hit a surviving common name permanently. Skip repeats via the last copy of a flat set. Distinct large sets require distinct lines and OR roots, and a hit set cannot recur in the unhit ancestry. Total further cost is
\[
        O_h(D_F L^2 J_mJ_{m-1}/B)=O_h(\eta B),
\]
by \((1+g_m+g_{m-1})(s-1)=1\). This keeps the permanent cost below \(B/2\) while forcing endlessly many disjoint segments. This proves (7).

**Literal OR edits.** One can also allow up to \(\epsilon n\) distinct signed literal ORs up to sign as additional distinguished children, including their use in (5). At the initial fixing, an OR with a fixed witness is already decided. For each other such OR read all its remaining bits permanently before reading the bases. The expected additional bill on successful draws is \(O(\epsilon n)\) by the first-moment bound above. Make \(\epsilon\) sufficiently small that a bill over \(B/16\) costs probability below \(1/8\). Every interpretation of a retained OR child then agrees with its full literal expansion on joint readings. This changes neither scan estimate. In particular at depth three every nonliteral edit has depth one, since the new modular endpoint lies inside the append clause or the expanded equivalence. Thus **any** collection of at most a sufficiently small linear number of distinct nonliteral edits qualifies at that depth. There is no restriction on the other depth-three gates beyond the calculus.

**Strict test and remaining wall.** Begin at the parity of all label-4 indicators. Append one label-3 indicator on each of \(\lfloor\epsilon n/2\rfloor\) different links and use every successive odd test as a ternary edit. These dense prefixes supplied from empty have linear lines and gates. Adjacent binary equations subtract to a row touching just two virtual sites and one prism, failing 65S even in dimension one. They pass (6). Conversely adjoining label indicators on all edges can give linear rank with a constant far above the game budget. In the extreme, exposing all label indicators fixes the entire word, hence its defect. The transport assertion for those simultaneous readings genuinely fails. This is a limit of the simultaneous freezing method. It does not imply that a short refutation with such edits exists.

## Loop 5 · PORT from 65X.intmass to 65S.massavail

Use [65X Loop 1, equation (2)](../seam_65x_residual_or_isolation_and_unrestricted_toeplitz/SEAM_REPORT.md) verbatim on the key point.

> The cell of a child is the **positive intersection** $F\cap E_i$, without conditioning on earlier misses.

Work for this loop only in the **original** [65S Loop 5](../seam_65s_unmonitored_saturation_frege_and_refutation_avail_resmod6/SEAM_REPORT.md) experiment, including its old \(b=\Theta(n/L)\), \(T=\lfloor b^{4/5}\rfloor,\ k=\lfloor L^{1/3}\rfloor,\ d=\lfloor b^{2/5}\rfloor,\ a=\lfloor L^{1/4}\rfloor\). Assume its small-refutation premise and take its simultaneous path satisfying (65S.12). A specification \(J\) true on that path names selected demands and up to \(d\) actual common line-slot pairs, with the other fields allowed there. At prefix \(i\), \(p_i(J)\) is the next-action mass with **no** completion to \(J\). Recall why \(\sum_i p_i(J)\le C ad\ln(2N)\). For fixed \(J\) multiply the indicator of continued viability by \(\exp(\sum_{j<i}p_j(J))\), with zero hazards after death. This is a supermartingale by \((1-p)e^p\le1\). Union bound over the \(\exp(O(ad\ln(2N)))\) possible specifications. The chosen path works simultaneously for all its true \(J\).

**Cut events.** At a prefix, partition any part of its next-action law into disjoint guards \(g\) with masses \(w_g\). For example take the tuple arm, the **ordered** tuple and partial response, with weight \(1/(2M^k)\) times the fraction of attainable words agreeing with the partial response, \(M=2C_0 N\). Drop impossible guards. Use the uniform remaining attainable words on each such guard. This includes all dependencies and all fixed answers. A finite adaptive branch with rational weights can equally use multiplicities in a uniform space.

Inside \(g\), prelist events certifying failure of \(J\). For instance, require a specified set of true readings whose hits cover **every** directed path from a named line to its named target, or every path from that target to false. For the first test the paths may be restricted to those that could still be used in histories satisfying \(J\). Include the endpoints if desired. Hits are permanent and incompatible with individual blockers, so these are sound certificates even when alternative histories reroute. A forced hit on a named lost piece itself suffices. One may use any number of such cuts with overlapping or identical events. A hit just on the observed path need not suffice.

Write \(F\) for a positive intersection and \(U\) for the always-carried OR. At each node absorb any events into \(U\) by an exact representation on \(F\), coalesce duplicates, discard empty restrictions and stop at zero if \(F\subseteq U\). For instance absorb all events decided by a small set of residual coordinates by tabulating their OR. For the remaining list the avoidance identity is
\[
 \mathbf1_F(1-U)\prod_j(1-E_j)
   =\mathbf1_F(1-U)-\sum_j\mathbf1_{F\cap E_j}(1-U)\prod_{l<j}(1-E_l).              \tag{9}
\]
This follows by charging the first hit once. The child retains \(U\) and only the earlier list. With depth cutoff \(H\), let
\[
 D_g=\sum_{h<H}(-1)^h\sum_{v:\,|v|=h}\Pr_g(F_v\setminus U_v),
 \qquad b_{g,H}=\sum_{v:\,|v|=H}\Pr_g(F_v).
\]
Count multiplicities. Repeated application of (9) makes the avoidance probability \(D_g+(-1)^H r_g\) with \(0\le r_g\le b_{g,H}\). Consequently, **for every such choice**, even different after inspecting each prefix of the simultaneous path,
\[
 \boxed{\ \sum_{i=1}^T\sum_{g\text{ at }i}
       w_g\,[\,1-D_g-\mathbf1_{H\ {\rm even}} b_{g,H}\,]_+
           \le \sum_i p_i(J)\le C ad\ln(2N).\ }                      \tag{10}
\]
One can cut off at different depths in different guards. The inequality is one-sided because unlisted events may also destroy \(J\). The union of frontier cells cannot substitute for their sum in the even correction. A residual rank \(r\) over a full affine binary fiber costs \(2^{-r}\) only for consistent new pins there, multiplied by the guard mass. On a general attainable set use the actual fiber ratio.

**Dependent test.** For a guard exposing fair \(x,y\), take four cut indicators \(x,y,x+y,x\) over two. Duplicate removal leaves three events of mass \(1/2\) with three pair intersections of mass \(1/4\) and empty triple. With \(H=3\) one gets exactly \(3/4\), even if the original duplicate was repeated arbitrarily often. On a second guard with indicators \(x,x,0,x\) the answer is \(1/2\). At guard masses \(1/2,1/4\), with the remaining quarter inert, (10) charges \(1/2\) per such stage. The probe checks all orders and five frontiers. This calculation applies, for example, to scores of four pieces of a mandatory line when the next action reads those scores. It does not assert that a particular proof supplies this guard distribution.

More generally, if on a fraction \(\theta_i\) of ordered tuples from a postselected common \(X^k\) the certified lower bound conditional on the tuple is at least \(\xi_i\), then
\[
             \sum_i \theta_i\xi_i (|X|/M)^k\le 2 C ad\ln(2N).
\]
In the 65S size range \((M/|X|)^k=b^{o(1)}\). In particular at most \(b^{2/5+o(1)}\) stages can have both fractions bounded below by fixed positive constants. This is a mass test using cuts on dependent slots. When the alternatives leave even one unhit path per required connection it can charge zero. Nothing in the expansion forces a supply of global cuts.

## Loop 6 · From a linear game to superquadratic DAGs

Return to \(B=\lfloor cn\rfloor\) from Loop 3. An affine line is a disjunction of arbitrary tables on affine mod-six scores. Besides the inputs allow zero to two premises, at most 256 marked occurrences including outputs, and require the conjunction of the present marked premise disjunctions to imply the marked conclusion disjunction on the whole Boolean cube. Preserve unmarked contexts up to contraction and weakening. A missing premise imposes no condition. An empty marked disjunction on a present premise is false.

For an admissible list \(F\), a hit is a retained true disjunct. A live disjunct can be read true on an admissible extension by its score. A blocker leaves no live disjunct. Hits persist and dead disjuncts stay dead with query slack. Fix **any** line \(u\) with a blocker \(F\), \(|F|\le B/8\). Visit its ancestry backwards, stopping before hit lines. On the visited lines with more than \(b_0=\lfloor B/8\rfloor\) distinct live disjuncts keep just the induced graph \(W(F,u)\). I claim
\[
                 |W(F,u)|=\Omega(B^2(\log B)^{4/21}).                \tag{11}
\]
The stronger exponent invokes the purely graph-theoretic (50S.1). Below I also give a direct \(1/6\) version.

### Price and volume

Price means the maximum over individual targets of the minimum peak number of black pebbles, starting empty, placing with parents present and erasing freely. The graph \(W(F',u)\) has price \(>B/4\) for every extension \(F'\) of \(F\) of length at most \(B/4\). Among visited narrow lines take the earliest in proof order admitting joint falsification of all its live scores over \(F'\). The blocked target qualifies. Freeze that falsification, costing at most \(b_0\). If the price bound fails, compute its wide parents in turn, retaining the first result while computing the second, with schedules confined to their ancestors. A pebble stores one true score witness. A needed visited narrow predecessor can be supplied by reading its at most \(b_0\) live scores temporarily, retaining one true witness by minimality. An unvisited predecessor is already hit. At a placement carry any persisting witness, or read all marks jointly. In the latter case each premise has a marked witness, so the marked implication supplies one in the output. Inputs can be checked on their bounded lists. Every new witness was live over \(F'\) by restriction. Erase scratch and discarded pebbles. This works also at the frozen step, contradicting its falsification. The maximum budget is \(B/4+b_0+B/4+b_0+O(256)<B\). This proof uses only transport, extension, restriction and sound joint readings.

Let \(S_0=|W(F,u)|\). For \(\lfloor B/8\rfloor\) rounds hit a maximum forward ball in the current wide graph at radius \(\lfloor B/4096\rfloor\). Indeed at most 256 original names disappear per edge, so every vertex in the ball retains at least half of the center's live names. One such name hits at least half the ball for one additional query. The graphs only shrink. At some stage all these balls have size \(O(S_0/B)\). With \(b=B,\ \ell=\log_2 b,\ f=\max(1,S_0/b^2)\), suppose \(S_0=o(b^2\ell^{4/21})\) along a subsequence. Apply [50S §2, (1)](../seam_50s_all_blocked_targets_unrestricted_res_mod6_and_frege/SEAM_REPORT.md) at this stage. With \(a_0=\lfloor b/(50\cdot4096)\rfloor\) its price bound is
\[
 2a_0+O(1+bf(1+\log\ell)/\ell+b/A^2+
              A b f^{21/4}/\ell+\sqrt{A b f^{21/4}}).
\]
First fix \(A\) sufficiently large, then let \(b\) grow. This contradicts the price bound, proving (11). No property of the old game's logarithmic budget enters this substitution.

### Shorter independent graph argument for \(\omega(n^2)\)

Here are details to separate the superquadratic conclusion from the optimization in 50S. Suppose instead \(f=o(\ell^{1/6})\). Write \(a=a_0\), \(V=O(bf)\) for the ball bound up to \(50a\). Work in the chosen fixed wide graph. All balls are forward shortest-distance balls in that graph unless restricted explicitly.

**Replay facts.** Paying \(z\) exceptional vertices in an indegree-two graph costs at most \(z+O(1)\) beyond the residual price. Prepare them in order, retaining earlier ones and computing needed ordinary parents in their remaining ancestry. Across a one-way partition the two prices add up to constant overhead by calling the earlier part on demand. Recursive calls can retain the already prepared parent, and repeated labels use reference counts. A graph of depth \(a\) and indegree two costs \(a+O(1)\) by depth-first recursion.

For \(m'\) edges and maximum indegree at most \(\sqrt{m'}+2\), price is \(O(1+m'/\log(2+m')+\sqrt{m'})\). For completeness, pay vertices of indegree above \(\log_2 m'\) first as exceptions in topological order as above, allowing additionally the maximum indegree for held parents. Give the remaining topological interval budget \(4m'/\log_2 m'\) for \(m'\) large. If a prefix sends more internal edges across its split than the budget, split there, dividing the budget proportionally to child internal edge counts, stopping zero-edge children. The ratio of edge count to budget drops by more than one on positive-edge branches. There are \(O((m')^{1/4})\) terminal intervals. Sweep each when called, retaining the earlier endpoints of pending internal edges, fetching external parents recursively in earlier intervals. At most one active call per interval is needed. The summed budgets and \(O(\log m')\) overhead per interval suffice.

A part in which each vertex has at most \(V\) **global descendants within the part** costs
\[
                       D=O(1+bf(1+\log\ell)/\ell).
\]
Bin by dyadic inclusive ancestor counts and by inclusive descendant counts in strips of length \(w=\lceil V/\ell\rceil\). A recursive stack visits \(O(\ell)\) distinct cells by monotonicity and the polynomial graph order. A same-cell target's same-cell ancestry has at most \(2V\) vertices. Indeed each has at least half the target's ancestor count, and each of those ancestors covers at most \(V\) of them. Each vertex has at most \(w\) descendants in the cell, by subtracting the proper descendants of a reachable cell member of minimum descendant count, all outside that cell. In this restricted ancestry re-bin its internal ancestor counts starting with \([1,w]\) and doubling. There are \(O(1+\log\ell)\) bins, and the same counting argument bounds each same-bin call by \(2w\) vertices. Apply the edge estimate to each such call with external predecessors fetched on demand. Summing over the stack gives \(D\), taking the upper bound \(V=Cbf\) throughout.

**One cover.** While the uncovered induced graph contains a path of length \(a\), cover the original radius-\(a\) ball of its start and add a smallest original distance layer in \([a+1,2a]\) to \(C\). Each step covers at least \(a\) new vertices and costs at most \(V/a\) cuts. Thus \(|C|=O(b f^2)\). In the graph minus \(C\), the successor closure of the surviving cover is confined. For any one vertex there, choose a covering center reaching it via a covered vertex without crossing the designated layer after entering the cover. Its whole continuation in this graph lies within radius \(2a\) of that center, since distances increase by at most one per step. The rest has depth below \(a\).

**One further cut.** While some original radius-\(8a\) ball contains more than \(k=A f^3\) unassigned members of \(C\), assign all such members there and put a smallest distance layer in \([8a+1,9a]\) in \(Y\). This costs \(O(|C|V/(ka))=O(b/A)\). Pay \(Y\) as exceptions. The successor closure of surviving assigned members in the residual graph is a later part of price at most \(D\), by the same confinement. In the earlier part call the remaining unassigned \(C\) vertices terminals. Each original radius-\(8a\) ball meets at most \(k\) terminals. The nonterminals alone have price \(a+O(1+D)\) by the cover, first shallow then confined.

Compress onto terminals, drawing an edge for any positive-length path with no intervening terminal. From one terminal, endpoints reached through the shallow part alone lie within radius \(a+2\). All possible entrances into the confined part after the shallow part or directly are in the same radius. Within the confined part run a multi-source shortest-distance search from these entrances. Last vertices of that part at distance at most \(2a\) give endpoints in one radius-\(8a\) ball of the starting terminal. For farther ones take a smallest search layer in \([a+1,2a]\). It has \(O(V/a)=O(f)\) vertices since these distances still fit in the original ball. Assign each far last vertex to a layer member on a shortest search path. All endpoints for one member lie in a single radius-\((2a+1)\) ball by confinement. Include direct terminal edges too. Hence compressed outdegree is \(O(f k)\) and the compressed edge count \(m'=O(A b f^6)\).

Pay terminals of compressed indegree above \(\sqrt{m'}\) as exceptions **in the original earlier part**, at cost \(O(1+\sqrt{m'})\). Removing them does not open new paths. Pebble the remaining compressed graph by the edge estimate. At a terminal placement compute its ordinary parents via nonterminal schedules while all required predecessor terminals are present. A nonterminal target uses its own schedule calling this implementation on demand, with at most two nonterminal schedules simultaneously. Thus total price is at most
\[
         2a+O(1+D+b/A+\sqrt{A b f^6}+ A b f^6/\ell).
\]
Here \(x/\log(2+x)\) was bounded at the upper endpoint, with \(\log(2+A b f^6)\gtrsim\ell\). First take \(A\) large and then \(b\) large. This contradicts \(B/4\), giving the claimed independent \(1/6\) version.

### Closed refutations and arbitrary suppliers

Use the empty list and false in (11). Since \(B=\Theta(n)\), every closed refutation has \(\Omega(n^2 L^{4/21})\) lines. Independently the shorter proof gives \(\Omega(n^2 L^{1/6})\). The exponents differ only in the graph estimates used.

Now take any complementary singleton \([h_i=0]\) in [65S Loop 6](../seam_65s_unmonitored_saturation_frege_and_refutation_avail_resmod6/SEAM_REPORT.md), or a complementary unit on a nonzero \(w_{ij}Z\). The normalized binary row is nonzero. Take a defect in the one-query giant and any near-solution there. On a prism containing a nonconstant edge the menu spans the changes, so some pair has binary difference one. Install that pair at the current internal boundary and take the state giving value one. Thus a single reading blocks this singleton. Apply (11) to its **own input ancestry**, before attaching the merging gadget. This bounds even general DAG suppliers, with all other derivations allowed to share their vertices. It gives no multiplication by the number of units. More generally every collection of arbitrary suppliers of the entire suffix needs superquadratic total size by closure and subtraction of its \(O(b_{\rm old}^2)\) downstream lines.

**Scope.** This rules out the 65S behavior in refutations of size \(O(n^2)\) by a larger-budget game. It does not prove failure of the history law as a combinatorial statement, exhaust the interval up to \(n^2L\), or give exponential supply cost. In particular the earlier abstract merging example still works for individual availability. The game here needs no probability comparison between its new admissible lists and the earlier ones.

## Finite verification and scope

Run at the repository root. Both mutation modes use the standalone standard-library probe.

~~~sh
p=rhofloor/sketches/blueprints/seam_66s_uncapped_spread_frege_and_alt_history_resmod6/probe_seam66s.py
taskset -c 5 python3 "$p"
taskset -c 5 python3 -O -W error -B "$p"
taskset -c 5 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt
taskset -c 5 ./tools/mutate "$p" --seed 66 --limit 16 --check-opt --data-checks
~~~

The two baseline runs have empty stderr and byte-identical 192-byte stdout, SHA-256 `5778dc471c8558ee497c463eeec4990e98e9c3e03993f6cf52ec1a824e753e0c`. Exact integers and fractions only, with runtime checks under optimization.

| Test | Independent check |
|---|---|
| Prism | Compare oriented walks to fixed incidence vectors. Enumerate the 625 completions of one boundary, check all 165 state-zero completions of the 45 prescriptions and their paired endpoints. The menu has ranks 36 and 36. |
| Ordered tests | Generate 38 labelings of nine sites by first hits, compare all 512 candidate labelings by monochromatic peeling with projective directions, and find 120 shattered subsets with maximum size four. Compare 3,840 lifted proposal tests with direct menu evaluation. |
| Four bases | Compare the one- and two-dimensional support constraints on 625 multiplicity vectors with disjoint-pair packing. Exactly 50 pass all singleton tests but fail the union. |
| Joint fibers | Compare every multiplicity for 16,384 assignments and 36 targets with incremental convolution. Check the signed sum on each fiber against a repeated-row permanent, 54 nonzero minors out of 70. Check a tied coefficient and a marginal-only failure. Separately compare all \(6^4\) CRT inputs with elimination, including all 72 preimages of zero. |
| Gate semantics | Compare direct and lifted counts on 125 words, both candidate outputs at 196 append cases, and the prices for depths 3 through 42. For the older matching fixture compare 51,200 outputs with explicit label strings using the five literal start/append pairs, including initial 4 before 3. |
| History and sharing | Check all 24 orders at five frontiers with dependent responses, duplicate absorption and disjoint guard weights. Compare the exact set of (weight, leaf) pairs for all 1,251 patterns of up to two forbidden signs with complete paths. A corruption changes a pair preserving both projections. |

All **20/20** witness corruptions were detected at their designated first obligation in both modes. The final seed-66 source sample killed **16/16** by exception in both modes from 1,704 candidates. Development mutations exposed, among other things, a shifted off-edge cycle label, a shared literal convention, a binary coordinate hidden by aggregate counts and overlapping absorptions. Controls now test those cases, including a separate specification of the binary word labels. Some development mutations were algebraically equivalent, including changes of sign on coefficient three mod six.

These are finite regression checks. They do not certify the VC estimate asymptotically, the external permanent theorem, the earlier pure replay and graph estimates, or the new proof as a whole. The main audit points are the ordered-list lift on the enlarged domain, the offset of a prism reset, and the use of the induced wide graph at a single fixed stage.
